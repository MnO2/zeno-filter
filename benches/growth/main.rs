//! Benchmark driver. One process measures one configuration in one pass and
//! prints `key=value` records; `scripts/bench.py` runs the experiments.
//!
//! Every pass looks up all keys that must be present, outside the timed parts,
//! and the process ends with status 3 if one is missing.
//!
//! Without a pass name it runs every pass on a small input and only checks the
//! answers, which is what `cargo bench --features internals` does.

mod baselines;
mod clock;
#[path = "../../tests/support/heap.rs"]
mod heap;

use baselines::{geometric_address, Baseline, Filter, Zeno};
use clock::{cpu_ns, peak_rss, wall_ns};
use std::collections::HashMap;
use std::hint::black_box;
use zeno_filter::{internals, Config, Regime, ZenoFilter};

#[global_allocator]
static HEAP: heap::Counting = heap::Counting;

/// A bijection on 64-bit words, so distinct indices give distinct digests.
fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `MurmurHash64A` of the eight bytes of `key` with seed 0, as upstream uses.
fn murmur(key: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    let k = key.wrapping_mul(M);
    let k = (k ^ (k >> 47)).wrapping_mul(M);
    let h = (8u64.wrapping_mul(M) ^ k).wrapping_mul(M);
    let h = (h ^ (h >> 47)).wrapping_mul(M);
    h ^ (h >> 47)
}

struct Args(HashMap<String, String>);
impl Args {
    fn parse(items: impl Iterator<Item = String>) -> Self {
        Self(
            items
                .filter_map(|a| a.split_once('=').map(|(k, v)| (k.into(), v.into())))
                .collect(),
        )
    }
    fn text(&self, key: &str, default: &str) -> String {
        self.0.get(key).map_or(default, String::as_str).into()
    }
    fn number(&self, key: &str, default: u64) -> u64 {
        self.0.get(key).map_or(default, |v| {
            v.parse().unwrap_or_else(|_| panic!("{key}={v}"))
        })
    }
}

/// The key stream of one run. Inserted keys come from indices below 2^40,
/// queried absent keys from above, so an absent key never equals a stored one.
struct Keys {
    seed: u64,
    skew: bool,
}
impl Keys {
    fn at(&self, i: u64) -> u64 {
        let h = mix(i ^ self.seed << 48);
        if self.skew && i % 2 == 0 {
            // Half of all digests share one sixteenth of the quotients.
            h >> 4
        } else {
            h
        }
    }
    fn present(&self, i: u64) -> u64 {
        self.at(i)
    }
    fn absent(&self, i: u64) -> u64 {
        mix((i | 1 << 41) ^ self.seed << 48)
    }
}

#[derive(Clone, Copy)]
enum Op {
    Insert(u64),
    Remove(u64),
    Query(u64),
}

/// Operations of a workload that ends with `n` inserted keys, plus the live keys.
fn trace(kind: &str, keys: &Keys, n: u64) -> (Vec<Op>, Vec<u64>) {
    let mut live: Vec<u64> = Vec::with_capacity(n as usize);
    let mut ops = Vec::with_capacity(2 * n as usize);
    let mut roll = keys.seed;
    let mut pick = |below: usize| {
        roll = mix(roll);
        (roll >> 20) as usize % below
    };
    for i in 0..n {
        let h = if kind == "repeat" && i % 5 == 0 {
            keys.present(i % 320 / 5)
        } else {
            keys.present(i)
        };
        live.push(h);
        ops.push(Op::Insert(h));
        match kind {
            "mixed" if i % 2 == 0 => ops.push(Op::Query(live[pick(live.len())])),
            "mixed" => ops.push(Op::Query(keys.absent(i))),
            "churn" if i % 2 == 1 => {
                let at = pick(live.len());
                ops.push(Op::Remove(live.swap_remove(at)));
            }
            _ => {}
        }
    }
    (ops, live)
}

fn record(kind: &str, fields: &[(&str, String)]) {
    let body: Vec<String> = fields.iter().map(|(k, v)| format!("{k}={v}")).collect();
    println!("{kind} {}", body.join(" "));
}

macro_rules! fields {
    ($($key:ident: $value:expr),* $(,)?) => { [$((stringify!($key), $value.to_string())),*] };
}

fn per(total: u64, n: usize) -> f64 {
    total as f64 / n.max(1) as f64
}

/// Exit status of a run that lost a key, as in `benches/official.cpp`.
const LOST_KEYS: i32 = 3;

/// How many of `keys` the filter denies although they are present.
fn lost(f: &dyn Filter, keys: impl Iterator<Item = u64>) -> u64 {
    keys.filter(|&h| !f.contains(h)).count() as u64
}

/// Queries `keys`; returns wall and CPU nanoseconds per query and the positives.
fn probe(f: &dyn Filter, keys: &[u64]) -> (f64, f64, u64) {
    let (wall, cpu) = (wall_ns(), cpu_ns());
    let hits: u64 = keys.iter().map(|&h| u64::from(f.contains(h))).sum();
    let hits = black_box(hits);
    let (cpu, wall) = (cpu_ns() - cpu, wall_ns() - wall);
    (per(wall, keys.len()), per(cpu, keys.len()), hits)
}

/// Grows as often as the load demands and reports each step.
fn grow_if_due(f: &mut dyn Filter, sink: &mut dyn FnMut(&dyn Filter, Step)) {
    while f.is_due() {
        let before = f.info();
        let live = heap::live();
        heap::reset_peak();
        let (wall, cpu) = (wall_ns(), cpu_ns());
        f.grow();
        let (cpu, wall) = (cpu_ns() - cpu, wall_ns() - wall);
        let step = Step {
            wall,
            cpu,
            before,
            heap_before: live,
            heap_after: heap::live(),
            heap_peak: heap::peak(),
        };
        sink(f, step);
    }
}

struct Step {
    wall: u64,
    cpu: u64,
    before: baselines::Info,
    heap_before: usize,
    heap_after: usize,
    heap_peak: usize,
}

/// Total time of a workload with its growth steps, then queries and removes.
fn throughput(a: &Args) -> u64 {
    let (n, keys) = (a.number("n", 1 << 16), stream(a));
    let kind = a.text("workload", "uniform");
    let (ops, mut live) = trace(&kind, &keys, n);
    let digest = ops.iter().fold(0, |d, op| {
        mix(d ^ match op {
            Op::Insert(h) => *h,
            Op::Remove(h) => !h,
            Op::Query(h) => h.rotate_left(1),
        })
    });
    let mut steps: Vec<u64> = Vec::with_capacity(256);
    let outside = heap::live();
    let mut f = make(a);
    let hashed = a.number("hash", 0) == 1;
    let hash = |k: u64| if hashed { murmur(k) } else { k };
    let (mut grow_cpu, mut worst_cpu) = (0, 0);
    let mut missed = 0u64;
    let (wall, cpu) = (wall_ns(), cpu_ns());
    for &op in &ops {
        match op {
            Op::Insert(k) => {
                while f.is_due() {
                    let (w, c) = (wall_ns(), cpu_ns());
                    f.grow();
                    let c = cpu_ns() - c;
                    grow_cpu += c;
                    worst_cpu = worst_cpu.max(c);
                    steps.push(wall_ns() - w);
                }
                f.insert(hash(k));
            }
            Op::Remove(k) => f.remove(hash(k)),
            Op::Query(k) => missed += u64::from(!f.contains(hash(k))),
        }
    }
    let (cpu, wall) = (cpu_ns() - cpu, wall_ns() - wall);
    black_box(missed);
    let info = f.info();
    let heap_live = heap::live() - outside;

    // Queries in random order over up to a million keys.
    let some = live.len().min(1 << 20);
    for i in 0..some {
        let j = i + (mix(i as u64) >> 20) as usize % (live.len() - i);
        live.swap(i, j);
    }
    let present: Vec<u64> = live[..some].iter().map(|&k| hash(k)).collect();
    let absent: Vec<u64> = (0..some as u64).map(|i| hash(keys.absent(i))).collect();
    let (pos, pos_cpu, hits) = probe(&*f, &present);
    let (neg, neg_cpu, fp) = probe(&*f, &absent);
    let (mut del, mut del_cpu) = (f64::NAN, f64::NAN);
    let cluster = f.longest_cluster();
    let removed = if f.can_remove() { some / 4 } else { 0 };
    if removed > 0 {
        let gone = &present[..removed];
        let (w, c) = (wall_ns(), cpu_ns());
        for &h in gone {
            f.remove(h);
        }
        del_cpu = per(cpu_ns() - c, gone.len());
        del = per(wall_ns() - w, gone.len());
    }
    let rss_peak = peak_rss();
    // The probe covers the first million keys, this the others, and both that
    // removing took nothing else away.
    let missing = some as u64 - hits + lost(&*f, live[removed..].iter().map(|&k| hash(k)));
    let grow: u64 = steps.iter().sum();
    let row = fields! {
        trace: format!("{digest:016x}"), ops: ops.len(), len: info.len, slots: info.slots,
        used: info.used, bytes: info.bytes, dir_bytes: info.dir_bytes, heap_live: heap_live,
        total_ns: per(wall, ops.len()), total_cpu: per(cpu, ops.len()),
        steady_ns: per(wall - grow, ops.len()), steady_cpu: per(cpu - grow_cpu, ops.len()),
        grow_ns: per(grow, ops.len()), growths: steps.len(),
        worst_grow_ns: steps.iter().max().unwrap_or(&0), worst_grow_cpu: worst_cpu, pos_ns: pos, pos_cpu: pos_cpu,
        neg_ns: neg, neg_cpu: neg_cpu, del_ns: del, del_cpu: del_cpu,
        fn: missing, fp: fp, negatives: some, relocations: info.moved,
        cluster: cluster, rss_peak: rss_peak,
    };
    record("run", &row);
    missing
}

/// One line per growth step: sizes, heap peak, moved slots, the time of one
/// insert since the step before, and optionally query times right before and
/// after. If one insert needs several steps, the first line has the values from
/// before and the last one those from after: in between, new markers can fill
/// the table beyond its logical size, but no caller of insert gets to see that.
fn steps(a: &Args) -> u64 {
    let (n, keys) = (a.number("n", 1 << 16), stream(a));
    let probes = a.number("probes", 0);
    let mut f = make(a);
    let absent: Vec<u64> = (0..probes).map(|i| keys.absent(i)).collect();
    let mut present = Vec::with_capacity(probes as usize);
    // Taken last, so that the probe keys do not count as filter memory.
    let base = heap::live() as i64 - f.info().bytes as i64;
    let mut missing = 0;
    let (mut since, mut started) = (0, cpu_ns());
    for i in 0..n {
        if f.is_due() {
            let insert = per(cpu_ns() - started, (i - since) as usize);
            let mut before = [insert, f.longest_cluster() as f64, f64::NAN, f64::NAN];
            let mut missed = 0;
            if probes > 0 {
                present.clear();
                present.extend((0..probes).map(|k| keys.present(mix(k ^ i) % i)));
                let (_, p, hits) = probe(&*f, &present);
                missed += probes - hits;
                before[2..].copy_from_slice(&[p, probe(&*f, &absent).1]);
            }
            grow_if_due(&mut *f, &mut |f, s| {
                let after = f.info();
                let mut then = [f64::NAN; 2];
                if probes > 0 && !f.is_due() {
                    let (_, p, hits) = probe(f, &present);
                    missed += probes - hits;
                    then = [p, probe(f, &absent).1];
                }
                let top = s.heap_before.max(s.heap_after);
                let [insert, cluster, pos, neg] = std::mem::replace(&mut before, [f64::NAN; 4]);
                let row = fields! {
                    inserted: i, len: after.len, period: after.period, epoch: after.epoch,
                    q: after.q, w: after.w, slots_before: s.before.slots, slots: after.slots,
                    used_before: s.before.used, used: after.used, markers: after.markers,
                    heap_before: s.heap_before as i64 - base, heap_live: s.heap_after as i64 - base,
                    heap_peak: s.heap_peak as i64 - base, peak_extra: s.heap_peak - top,
                    dir_bytes: after.dir_bytes, scratch_peak: after.scratch,
                    relocations: after.moved - s.before.moved, grow_ns: s.wall, grow_cpu: s.cpu,
                    cluster_before: cluster, insert_cpu: insert, pos_before: pos, neg_before: neg, pos_after: then[0],
                    neg_after: then[1], fn: missed,
                };
                record("growth", &row);
            });
            missing += missed;
            (since, started) = (i, cpu_ns());
        }
        f.insert(keys.present(i));
    }
    let info = f.info();
    missing += lost(&*f, (0..n).map(|i| keys.present(i)));
    let row = fields! {
        len: info.len, slots: info.slots, used: info.used, bytes: info.bytes,
        dir_bytes: info.dir_bytes, relocations: info.moved, period: info.period,
        epoch: info.epoch, fn: missing, rss_peak: peak_rss(),
    };
    record("run", &row);
    missing
}

/// Wilson interval for `hits` out of `n` at 95%.
fn wilson(hits: u64, n: u64) -> (f64, f64) {
    let (n, z) = (n as f64, 1.959_964);
    let p = hits as f64 / n;
    let mid = p + z * z / (2.0 * n);
    let half = z * (p * (1.0 - p) / n + z * z / (4.0 * n * n)).sqrt();
    let scale = 1.0 + z * z / n;
    (((mid - half) / scale).max(0.0), (mid + half) / scale)
}

/// False positives, false negatives per cohort and remembered bits, at the end
/// of every period and at the end of the run.
fn fpr(a: &Args) -> u64 {
    let (n, keys) = (a.number("n", 1 << 16), stream(a));
    let negatives = a.number("negatives", 1 << 20);
    let mut f = make(a);
    let mut born = vec![0u64];
    let measure = |f: &dyn Filter, inserted: u64, born: &[u64]| {
        let info = f.info();
        let fp = (0..negatives)
            .filter(|&i| f.contains(keys.absent(i)))
            .count() as u64;
        // Every key, reported by the period it was inserted in.
        let missed: Vec<u64> = born
            .iter()
            .enumerate()
            .map(|(k, &from)| {
                let to = born.get(k + 1).copied().unwrap_or(inserted);
                lost(f, (from..to).map(|i| keys.present(i)))
            })
            .collect();
        let shown: Vec<String> = missed.iter().map(u64::to_string).collect();
        let (low, high) = wilson(fp, negatives);
        let bits: Vec<String> = f.remembered().iter().map(u64::to_string).collect();
        let row = fields! {
            inserted: inserted, len: info.len, period: info.period, epoch: info.epoch,
            q: info.q, w: info.w, slots: info.slots, used: info.used, bytes: info.bytes,
            bits_per_key: 8.0 * info.bytes as f64 / info.len.max(1) as f64,
            fp: fp, negatives: negatives, fpr: fp as f64 / negatives as f64,
            fpr_low: low, fpr_high: high, fn: shown.join("/"), remembered: bits.join("/"),
        };
        record("run", &row);
        missed.iter().sum::<u64>()
    };
    let mut missing = 0;
    for i in 0..n {
        while f.is_due() {
            let period = f.info().period;
            if f.last_step_of_period() {
                missing += measure(&*f, i, &born);
            }
            f.grow();
            if f.info().period != period {
                born.push(i);
            }
        }
        f.insert(keys.present(i));
    }
    missing + measure(&*f, n, &born)
}

/// Time of every single insert, growth included.
fn latency(a: &Args) -> u64 {
    let (n, keys) = (a.number("n", 1 << 16), stream(a));
    let mut f = make(a);
    let mut plain: Vec<u32> = Vec::with_capacity(n as usize);
    let mut all: Vec<u64> = Vec::with_capacity(n as usize);
    let mut last = wall_ns();
    for i in 0..n {
        let h = keys.present(i);
        let mut grew = false;
        while f.is_due() {
            f.grow();
            grew = true;
        }
        f.insert(h);
        // Consecutive readings: the clock is read once per insert.
        let now = wall_ns();
        all.push(now - last);
        if !grew {
            plain.push((now - last).min(u64::from(u32::MAX)) as u32);
        }
        last = now;
    }
    all.sort_unstable();
    plain.sort_unstable();
    let at = |permille: usize| all[(all.len() - 1) * permille / 1000];
    let missing = lost(&*f, (0..n).map(|i| keys.present(i)));
    let row = fields! {
        len: f.info().len, p50: at(500), p95: at(950), p99: at(990), p999: at(999),
        worst: all[all.len() - 1], plain_p50: plain[plain.len() / 2],
        plain_p999: plain[(plain.len() - 1) * 999 / 1000], growths: all.len() - plain.len(),
        fn: missing, clock_ns: clock::resolution(),
    };
    record("run", &row);
    missing
}

/// Old entries worn down to voids, then removed in different orders.
fn voids(a: &Args) -> u64 {
    let (n, keys) = (a.number("n", 1 << 10), stream(a));
    let periods = a.number("periods", 8);
    let order = a.text("order", "reverse");
    let mut f = make(a);
    let mut live: Vec<u64> = (0..n).map(|i| keys.present(i)).collect();
    if order == "churn" {
        // Everything shares few prefixes, so voids nest and repeat.
        for h in &mut live {
            *h &= 0xfc00_0000_0000_ffff;
        }
    }
    for &h in &live {
        f.insert(h);
    }
    let first = f.info().period;
    while f.info().period < first + periods {
        f.grow();
    }
    let start = f.info();
    if order != "reverse" {
        for i in 0..live.len() {
            let j = i + (mix(i as u64) >> 20) as usize % (live.len() - i);
            live.swap(i, j);
        }
    }
    let gone = live.len() * 3 / 4;
    let mut each: Vec<u64> = Vec::with_capacity(gone);
    for _ in 0..gone {
        let h = live.pop().expect("three quarters of the keys");
        let t = wall_ns();
        f.remove(h);
        each.push(wall_ns() - t);
    }
    let after = f.info();
    let missed = lost(&*f, live.iter().copied());
    let positive = (0..1 << 16).filter(|&i| f.contains(keys.absent(i))).count();
    let t = wall_ns();
    f.grow();
    let settle = wall_ns() - t;
    let missed = missed + lost(&*f, live.iter().copied());
    let clean = (0..1 << 16).filter(|&i| f.contains(keys.absent(i))).count();
    let total: u64 = each.iter().sum();
    each.sort_unstable();
    let row = fields! {
        order: order, len: after.len, slots: start.slots, markers_before: start.markers,
        markers_after: after.markers, markers_settled: f.info().markers,
        bytes: after.bytes, del_ns: per(total, gone), del_p50: each[gone / 2],
        del_p99: each[(gone - 1) * 99 / 100], del_worst: each[gone - 1], grow_ns: settle,
        fn: missed, fpr_before_settling: positive as f64 / 65536.0,
        fpr_settled: clean as f64 / 65536.0,
    };
    record("run", &row);
    missed
}

/// Address translation of three directory shapes over the same slots. Stores no
/// keys, so none can be lost.
fn directory(a: &Args) -> u64 {
    let slots = 1usize << a.number("log_slots", 20);
    let unit_bytes = 17 + 8 * a.number("w", 16) as usize;
    let units = (slots + (100 * slots).isqrt()).div_ceil(64);
    let page_units = 4096 / unit_bytes;
    let design = a.text("design", "geometric");
    let sizes: Vec<usize> = match design.as_str() {
        "unit" => vec![1; units],
        "page" => vec![page_units; units.div_ceil(page_units)],
        _ => {
            let mut left = units as i64;
            let mut sizes = Vec::new();
            while left > 0 {
                let k = sizes.len();
                sizes.push(baselines::geometric_units(k));
                left -= sizes[k] as i64;
            }
            sizes
        }
    };
    let blocks: Vec<Box<[u8]>> = sizes
        .iter()
        .map(|&u| vec![1u8; u * unit_bytes].into_boxed_slice())
        .collect();
    let pointers = blocks.len() * std::mem::size_of::<Box<[u8]>>();
    let reserved: usize = sizes.iter().map(|u| u * unit_bytes).sum();
    let rounds = 1u64 << 22;
    let mut u = 1usize;
    let t = wall_ns();
    let c = cpu_ns();
    for i in 0..rounds {
        // Each address depends on the byte read before.
        let (b, at) = match design.as_str() {
            "unit" => (u, 0),
            "page" => (u / page_units, u % page_units),
            _ => geometric_address(u),
        };
        let byte = blocks[b][at * unit_bytes];
        u = ((mix(i ^ u64::from(byte)) as u128 * units as u128) >> 64) as usize;
    }
    black_box(u);
    let (c, t) = (cpu_ns() - c, wall_ns() - t);
    let row = fields! {
        slots: slots, blocks: blocks.len(), dir_bytes: pointers,
        bytes: reserved, waste: reserved - units * unit_bytes,
        ns: per(t, rounds as usize), cpu: per(c, rounds as usize),
    };
    record("run", &row);
    0
}

fn stream(a: &Args) -> Keys {
    Keys {
        seed: a.number("seed", 42),
        skew: a.text("workload", "uniform") == "skew",
    }
}

fn config(a: &Args) -> Config {
    let regime = match a.text("regime", "fixed").as_str() {
        "widening" => Regime::Widening,
        _ => Regime::Fixed,
    };
    let [q, w, r] = [("q0", 8), ("w0", 16), ("r", 4)].map(|(k, d)| a.number(k, d) as u8);
    Config::new(q, w, r)
        .with_regime(regime)
        .with_load_permille(a.number("alpha", 900) as u16)
        .with_auto_grow(false)
}

fn make(a: &Args) -> Box<dyn Filter> {
    let kind = a.text("impl", "zeno");
    if kind == "bloom" {
        let target = a.text("fpr", "0.001").parse().expect("fpr");
        return Box::new(baselines::ScalableBloom::new(
            1 << a.number("q0", 8),
            target,
        ));
    }
    let mut cfg = config(a);
    if kind == "static" {
        // Knows the final size in advance.
        let n = a.number("n", 1 << 16) * 1000 / a.number("alpha", 900) + 1;
        let q = n.next_power_of_two().ilog2() as u8;
        cfg = Config::new(q, a.number("w0", 16) as u8, 1)
            .with_load_permille(950)
            .with_auto_grow(false);
    }
    let mut f = ZenoFilter::new(cfg).expect("supported configuration");
    internals::set_eager_deletes(&mut f, kind == "eager");
    let baseline = match kind.as_str() {
        "zeno" | "eager" | "static" => Baseline::InPlace,
        "copy" => Baseline::Copy,
        _ => panic!("impl={kind}"),
    };
    Box::new(Zeno(f, baseline))
}

/// Returns the number of present keys that a lookup denied.
fn run(pass: &str, a: &Args) -> u64 {
    match pass {
        "throughput" => throughput(a),
        "steps" => steps(a),
        "fpr" => fpr(a),
        "latency" => latency(a),
        "voids" => voids(a),
        "directory" => directory(a),
        _ => panic!("unknown pass {pass}"),
    }
}

/// Runs everything once and checks what can be checked without timing.
fn smoke() {
    for (i, line) in include_str!("../../harness/upstream-hashes.txt")
        .lines()
        .enumerate()
    {
        assert_eq!(murmur(i as u64), u64::from_str_radix(line, 16).unwrap());
    }
    for text in [
        "throughput n=6000 workload=uniform",
        "throughput n=6000 workload=mixed hash=1 r=2",
        "throughput n=6000 workload=churn impl=copy r=1",
        "throughput n=6000 workload=skew r=8",
        "throughput n=6000 workload=repeat impl=static",
        "throughput n=6000 impl=bloom",
        "throughput n=20000 w0=4 r=2",
        "steps n=6000 probes=200",
        "steps n=3000 impl=copy r=2 regime=widening w0=6",
        "steps n=6000 impl=bloom",
        "fpr n=6000 negatives=20000 w0=6 r=2",
        "fpr n=6000 negatives=20000 impl=bloom",
        "latency n=6000",
        "voids n=200 w0=4 r=1",
        "voids n=200 w0=4 r=1 impl=eager order=random",
        "voids n=100 w0=4 r=1 order=churn",
        "directory log_slots=14",
        "directory log_slots=14 design=page",
        "directory log_slots=14 design=unit",
    ] {
        println!("# {text}");
        let (pass, rest) = text.split_once(' ').unwrap();
        let missing = run(pass, &Args::parse(rest.split(' ').map(String::from)));
        assert_eq!(missing, 0, "present keys were denied");
    }
    println!("smoke run complete, timings are meaningless");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().filter(|a| !a.starts_with('-')) {
        Some(pass) => {
            if run(pass, &Args::parse(args[1..].iter().cloned())) > 0 {
                std::process::exit(LOST_KEYS);
            }
        }
        None => smoke(),
    }
}
