use super::baseline::grow_out_of_place;
use super::*;
use crate::config::Regime;
use crate::growth::PARTITIONS;
use crate::internals::{remembered_bits, remove_eagerly, runs as image};
use crate::rng::Rng;
use crate::storage::{stride, FAIL_AFTER};
use crate::table::SHIFTS;
use std::collections::BTreeMap;

#[path = "../../tests/support/prefix_model.rs"]
mod prefix_model;
use prefix_model::PrefixModel;

fn new(cfg: Config) -> ZenoFilter {
    ZenoFilter::new(cfg).unwrap()
}

/// In-place growth must produce exactly the table that a fresh copy would.
#[test]
fn in_place_equals_out_of_place() {
    for (q, w, r, regime) in [
        (6, 4, 1, Regime::Fixed),
        (6, 4, 2, Regime::Widening),
        (7, 5, 4, Regime::Fixed),
        (8, 9, 3, Regime::Widening),
        (6, 16, 8, Regime::Fixed),
    ] {
        let cfg = Config::new(q, w, r)
            .with_regime(regime)
            .with_auto_grow(false);
        let (mut a, mut b) = (new(cfg), new(cfg));
        let mut rng = Rng(u64::from(w) << 8 | u64::from(r));
        let mut live = Vec::new();
        for step in 0..9 * u32::from(r) {
            // Refill to the threshold, with duplicates and skew, then thin out.
            while !a.is_loaded() {
                let h = match rng.below(5) {
                    0 => rng.next() >> 60 << 50,
                    1 => live.get(3).copied().unwrap_or(7),
                    _ => rng.next(),
                };
                a.insert_hash(h).unwrap();
                b.insert_hash(h).unwrap();
                live.push(h);
            }
            for _ in 0..live.len() / 3 {
                let h = live.swap_remove(rng.index(live.len()));
                a.remove_known_hash(h).unwrap();
                b.remove_known_hash(h).unwrap();
            }
            a.grow_one().unwrap();
            grow_out_of_place(&mut b).unwrap();
            assert_eq!(image(&a), image(&b), "step {step}");
            a.validate().unwrap();
            b.validate().unwrap();
        }
        assert!(a.stats().marker_slots > 0 || w > 8);
        assert!(live.iter().all(|&h| a.may_contain_hash(h)));
    }
}

/// Deferred and eager deletes agree bit for bit after every doubling, and the
/// deferred table never misses anything in between.
#[test]
fn lazy_equals_eager() {
    let mut settled = 0;
    for seed in 0..60 {
        let r = [1, 2][seed as usize % 2];
        let regime = [Regime::Fixed, Regime::Widening][seed as usize / 2 % 2];
        let cfg = Config::new(6, 4, r)
            .with_regime(regime)
            .with_auto_grow(false);
        let (mut lazy, mut eager) = (new(cfg), new(cfg));
        let mut model = PrefixModel::default();
        let mut rng = Rng(seed);
        let mut live = Vec::new();
        for step in 0..6 * u32::from(r) {
            let doublings = step / u32::from(r);
            let target = if doublings < 3 { 45 } else { 6 };
            for _ in 0..target / u32::from(r) {
                if eager.is_loaded() || lazy.is_loaded() {
                    break;
                }
                let mut h = rng.next();
                if rng.below(3) == 0 {
                    h &= u64::MAX << 60;
                }
                model.insert(h, lazy.geo.q + lazy.geo.w - 1);
                lazy.insert_hash(h).unwrap();
                eager.insert_hash(h).unwrap();
                live.push(h);
            }
            // Old digests have become voids by the third doubling.
            let deletes = if doublings < 3 { 2 } else { live.len() / 3 };
            for k in 0..deletes {
                let h = live.swap_remove(rng.index(live.len()));
                assert!(model.remove(h));
                lazy.remove_known_hash(h).unwrap();
                remove_eagerly(&mut eager, h).unwrap();
                assert_eq!(remembered_bits(&lazy), remembered_bits(&eager));
                if k % 8 == 0 {
                    lazy.validate().unwrap();
                    eager.validate().unwrap();
                }
                for h in (0..16).map(|_| rng.next()).chain(live.iter().copied()) {
                    let want = model.contains(h);
                    assert_eq!(eager.may_contain_hash(h), want);
                    assert!(lazy.may_contain_hash(h) || !want);
                }
            }
            settled += lazy.deferred;
            lazy.grow_one().unwrap();
            eager.grow_one().unwrap();
            if lazy.geo.e == 0 {
                assert_eq!(image(&lazy), image(&eager), "seed {seed}");
                assert_eq!(lazy.surplus, 0);
            }
        }
    }
    assert!(settled > 1000, "only {settled} deferred deletes exercised");
}

/// Once an insert found no way to grow, a delete leaves the very table that
/// deferring and settling it would, and it never needs the pass over the whole
/// table again. The next growth step goes back to deferring.
#[test]
fn removes_settle_at_once_when_full() {
    for (w, r, regime) in [
        (4, 1, Regime::Fixed),
        (4, 2, Regime::Widening),
        (5, 1, Regime::Fixed),
    ] {
        let cfg = Config::new(6, w, r)
            .with_regime(regime)
            .with_auto_grow(false);
        let (mut a, mut b) = (new(cfg), new(cfg));
        let mut rng = Rng(u64::from(w * r));
        let mut live = Vec::new();
        for _ in 0..5 * r {
            while !a.is_loaded() {
                let h = rng.next();
                a.insert_hash(h).unwrap();
                b.insert_hash(h).unwrap();
                live.push(h);
            }
            a.grow_one().unwrap();
            b.grow_one().unwrap();
        }
        // The oldest tenth are voids by now. Half of them go before the insert
        // that cannot grow, half after it.
        let old = live.len() / 10;
        let mut victims = live[..old].to_vec();
        for h in victims.split_off(old / 2) {
            a.remove_known_hash(h).unwrap();
            b.remove_known_hash(h).unwrap();
        }
        while !a.is_loaded() {
            let h = rng.next();
            a.insert_hash(h).unwrap();
            b.insert_hash(h).unwrap();
            live.push(h);
        }
        assert!(a.deferred > 0 && !a.settle_at_once);
        a.insert_hash(1).unwrap();
        assert_eq!(a.deferred, 0);
        b.settle().unwrap();
        b.insert_hash(1).unwrap();
        assert_eq!(image(&a), image(&b));
        let mut deferred = 0;
        for h in victims {
            a.remove_known_hash(h).unwrap();
            assert_eq!(a.deferred, 0);
            b.remove_known_hash(h).unwrap();
            deferred += b.deferred;
            b.settle().unwrap();
            assert_eq!(image(&a), image(&b));
            assert_eq!((a.marker_slots, a.surplus), (b.marker_slots, 0));
        }
        assert!(deferred > 20, "w={w} r={r}: {deferred}");
        a.validate().unwrap();
        assert!(live[old..].iter().all(|&h| a.may_contain_hash(h)));
        a.grow_one().unwrap();
        assert!(!a.settle_at_once);
    }
}

/// The marks of all quotients once deletes are settled, and how many found no void.
/// From the definition: each delete gives up the shortest void around it that is
/// left. Lists every void, unlike the engine.
fn settled_marks(f: &ZenoFilter) -> (Vec<Marks>, u64) {
    let n = f.geo.quotients() as usize;
    let mut marks = vec![Marks::default(); n];
    for run in f.table.runs() {
        let i = f.geo.quotient_at(run.slot as u64).unwrap();
        marks[i as usize] = void::read_marks(&f.table, run).unwrap().1;
    }
    // voids[d][b]: those covering the b-th block of 2^d quotients.
    let mut voids: Vec<_> = (0..=f.geo.q).map(|d| vec![0u64; n >> d]).collect();
    let mut deletes = vec![0u64; n];
    let mut open: Vec<usize> = Vec::new();
    for (i, m) in marks.iter_mut().enumerate() {
        if i % 2 == 1 {
            for _ in 0..m.ends {
                let len = i + 1 - open.pop().unwrap();
                assert!(len.is_power_of_two() && (i + 1) % len == 0);
                voids[len.ilog2() as usize][i / len] += 1;
            }
        }
        deletes[i] = m.drops + (open.len() as u64 - m.inside);
        if i % 2 == 0 {
            open.extend((0..m.ends).map(|_| i));
        }
        *m = Marks {
            singles: m.singles,
            ..Marks::default()
        };
    }
    assert!(open.is_empty());
    for (d, voids) in voids.iter_mut().enumerate().skip(1) {
        deletes = deletes.chunks(2).map(|pair| pair.iter().sum()).collect();
        for (b, count) in voids.iter_mut().enumerate() {
            let given_up = deletes[b].min(*count);
            deletes[b] -= given_up;
            *count -= given_up;
            let (first, last) = (b << d, (b << d) + (1 << d) - 1);
            for m in &mut marks[first + 1..last] {
                m.inside += *count;
            }
            marks[first].ends += *count;
            marks[last].ends += *count;
        }
    }
    (marks, deletes[0])
}

/// Settling leaves the marks that follow from the definition and does not touch the
/// entries. It never shifts a cluster, or its time would not be linear.
#[test]
fn settling_matches_the_definition() {
    let (mut settled, mut unmatched, mut gone, mut emptied, mut large) = (0, 0, 0, 0, 0);
    for seed in 0..240 {
        let mut rng = Rng(seed);
        let (w, r) = (4 + rng.below(4) as u8, [1, 1, 2][rng.index(3)]);
        let mut f = new(Config::new(6, w, r).with_auto_grow(false));
        // One history in four also removes digests that are not there, from the
        // other half of a void that was just removed.
        let (legal, shape) = (rng.below(4) > 0, rng.below(4));
        let few: Vec<u64> = (0..6).map(|_| rng.next()).collect();
        let (mut live, mut last) = (Vec::new(), 0);
        for step in 0..900 {
            let h = match shape {
                0 => rng.next(),
                1 => few[rng.index(6)] ^ rng.next() >> (6 + rng.below(12)),
                2 => few[rng.index(2)],
                _ => rng.next() & 0xfc00_0000_0000_ffff | rng.below(4) << 50,
            };
            // Mostly inserts and growth first, so that there are voids to remove.
            let young = step < 400;
            match rng.below(100) {
                0..=3 if f.geo.q < 12 => f.grow_one().unwrap(),
                4..=9 if !legal => drop(f.remove_known_hash(last ^ 1 << (64 - f.geo.q))),
                10..=60 if !live.is_empty() && (!young || f.is_loaded()) => {
                    let oldest = rng.below(3) > 0;
                    last = live.remove(if oldest { 0 } else { rng.index(live.len()) });
                    let result = f.remove_known_hash(last);
                    assert!(result.is_ok() || !legal);
                }
                _ if !f.is_loaded() => {
                    f.insert_hash(h).unwrap();
                    live.push(h);
                }
                _ => {}
            }
            if f.deferred == 0 || rng.below(12) > 0 {
                continue;
            }
            let (marks, lost) = settled_marks(&f);
            let mut want = Vec::new();
            for run in f.table.runs() {
                let (at, old) = void::read_marks(&f.table, run).unwrap();
                let new = marks[f.geo.quotient_at(run.slot as u64).unwrap() as usize];
                let mut slots: Vec<_> = (run.start..at).map(|p| f.table.get(p)).collect();
                let section = new.encode(f.table.w());
                slots.extend(section.as_slice().iter().map(|&v| u64::from(v)));
                if slots.is_empty() {
                    gone += 1;
                } else {
                    want.push((run.slot, slots));
                }
                emptied += u32::from(new.is_empty() && run.end + 1 - at > 2);
                large += u32::from(old.ends >> f.geo.w > 0 && new.ends < old.ends);
            }
            let surplus = f.surplus;
            SHIFTS.set(0);
            f.settle().unwrap();
            assert_eq!(SHIFTS.get(), 0);
            let got: Vec<_> = image(&f).into_iter().map(|(s, _, v)| (s, v)).collect();
            assert_eq!(got, want, "seed {seed}");
            assert_eq!(f.surplus - surplus, lost, "seed {seed}");
            // Also checks positions, offsets and the slot counts.
            f.validate().unwrap();
            settled += 1;
            unmatched += u32::from(lost > 0);
        }
        assert!(!legal || live.iter().all(|&h| f.may_contain_hash(h)));
    }
    let seen = [settled, unmatched, gone, emptied, large];
    assert!(settled > 1000 && seen.iter().all(|&n| n >= 5), "{seen:?}");
}

/// Every order of deleting every multiset of voids over eight quotients.
#[test]
fn small_void_forests_exhaustively() {
    // At w = 4 an entry becomes a void in the third doubling and then covers
    // twice as many quotients after each further one.
    let births = [0u8, 1, 2]; // doublings before the insert
    let spots = [0u64, 1, 2, 3, 5, 7]; // eighths of the top 1/8 quotient range
    let mut choices = Vec::new();
    for b in births {
        for s in spots {
            choices.push((b, s));
        }
    }
    let mut cases = 0u32;
    for (x, &a) in choices.iter().enumerate() {
        for (y, &b) in choices.iter().enumerate().skip(x) {
            for &c in choices.iter().skip(y) {
                // Built anew for every order: the filter has no Clone.
                let build = || {
                    let mut f = new(Config::new(6, 4, 1));
                    let mut live = Vec::new();
                    for p in 0..5 {
                        for (birth, spot) in [a, b, c] {
                            if birth == p {
                                // Digests differ only in bits 6..12.
                                let h = spot << 52 | 1 << 40;
                                f.insert_hash(h).unwrap();
                                live.push(h);
                            }
                        }
                        f.grow_one().unwrap();
                    }
                    (f, live)
                };
                for first in 0..3 {
                    for second in 0..2 {
                        let (mut g, mut live) = build();
                        for k in [first, second] {
                            g.remove_known_hash(live.remove(k)).unwrap();
                            g.validate().unwrap();
                            assert!(live.iter().all(|&h| g.may_contain_hash(h)));
                        }
                        g.grow_one().unwrap();
                        g.validate().unwrap();
                        assert!(g.may_contain_hash(live[0]));
                        assert_eq!((g.deferred, g.surplus), (0, 0));
                        g.remove_known_hash(live[0]).unwrap();
                        assert!(g.is_empty() && g.table.used == 0);
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 6 * 18 * 19 * 20 / 6);
}

/// All legal operation strings up to length five over a few related digests,
/// from fresh tables and from tables that already hold voids.
#[test]
fn short_operation_strings_exhaustively() {
    const DIGESTS: [u64; 3] = [0, 1 << 54, 1 << 52]; // share 6, 9 and 11 bits
    fn go(ops: &mut Vec<usize>, seed: &[usize], depth: usize, count: &mut u32) {
        let mut f = ZenoFilter::new(Config::new(6, 4, 1)).unwrap();
        let mut m = PrefixModel::default();
        let mut live = [0u32; 3];
        let mut residue = false;
        for &op in seed.iter().chain(ops.iter()) {
            match op {
                0..=2 => {
                    m.insert(DIGESTS[op], f.geo.q + f.geo.w - 1);
                    f.insert_hash(DIGESTS[op]).unwrap();
                    live[op] += 1;
                }
                3..=5 => {
                    if live[op - 3] == 0 {
                        return; // illegal: covered by its own test
                    }
                    live[op - 3] -= 1;
                    assert!(m.remove(DIGESTS[op - 3]));
                    f.remove_known_hash(DIGESTS[op - 3]).unwrap();
                    residue = !f.is_empty() && !f.settle_at_once;
                }
                6 => {
                    f.grow_one().unwrap();
                    residue = false;
                }
                _ => {
                    f.stop_deferring().unwrap();
                    residue = false;
                }
            }
        }
        f.validate().unwrap();
        assert_eq!(f.len(), m.len());
        for i in 0..64u64 {
            for h in [i << 50, i << 53, i << 58] {
                let (got, want) = (f.may_contain_hash(h), m.contains(h));
                assert!(got == want || residue && got, "{seed:?} {ops:?} {h:016x}");
            }
        }
        *count += 1;
        if ops.len() < depth {
            for op in 0..8 {
                ops.push(op);
                go(ops, seed, depth, count);
                ops.pop();
            }
        }
    }
    let mut count = 0;
    go(&mut Vec::new(), &[], 5, &mut count);
    go(&mut Vec::new(), &[0, 1, 6, 0, 2, 6, 6, 6], 4, &mut count);
    go(&mut Vec::new(), &[0, 0, 1, 2, 6, 6, 6, 6, 6], 4, &mut count);
    assert!(count > 8_000, "{count}");
}

/// One run holding nearly everything: growth has to reorder it in place, and
/// the counters inside must survive slot-width changes.
#[test]
fn single_giant_run() {
    for (w, regime) in [
        (8, Regime::Fixed),
        (8, Regime::Widening),
        (11, Regime::Widening),
    ] {
        for prefix in [0u64, 0x3f << 58, 0x2a << 58] {
            let cfg = Config::new(6, w, 1)
                .with_regime(regime)
                .with_auto_grow(false);
            let mut f = new(cfg);
            let mut live: BTreeMap<u64, u64> = BTreeMap::new();
            let mut rng = Rng(prefix | u64::from(w));
            for round in 0..4 {
                while !f.is_loaded() {
                    let h = prefix | rng.next() >> 6;
                    for _ in 0..1 + rng.below(6) {
                        if f.is_loaded() {
                            break;
                        }
                        f.insert_hash(h).unwrap();
                        *live.entry(h).or_default() += 1;
                    }
                }
                f.validate().unwrap();
                f.grow_one().unwrap();
                f.validate().unwrap();
                assert!(live.keys().all(|&h| f.may_contain_hash(h)), "round {round}");
            }
            for (h, n) in live {
                for _ in 0..n {
                    f.remove_known_hash(h).unwrap();
                }
            }
            assert_eq!((f.len(), f.table.used), (0, 0));
        }
    }
}

/// A run so long that its two halves cannot be written clear of it takes the
/// scratch-free reordering path, and ends up exactly like an ordinary copy.
#[test]
fn overlapping_run_is_reordered_in_place() {
    for (r, regime) in [(4, Regime::Fixed), (8, Regime::Widening)] {
        for prefix in [0u64, 0x155 << 52] {
            let cfg = Config::new(12, 14, r)
                .with_regime(regime)
                .with_auto_grow(false);
            let (mut a, mut b) = (new(cfg), new(cfg));
            let mut rng = Rng(prefix ^ u64::from(r));
            for _ in 1..r {
                a.grow_one().unwrap();
                b.grow_one().unwrap();
            }
            while !a.is_loaded() {
                let h = prefix | rng.next() >> 12;
                for _ in 0..1 + rng.below(4) {
                    if a.is_loaded() {
                        break;
                    }
                    a.insert_hash(h).unwrap();
                    b.insert_hash(h).unwrap();
                }
            }
            let before = PARTITIONS.get();
            a.grow_one().unwrap();
            grow_out_of_place(&mut b).unwrap();
            assert_eq!(PARTITIONS.get(), before + 1, "r={r} prefix={prefix:x}");
            assert_eq!(image(&a), image(&b));
            a.validate().unwrap();
        }
    }
}

/// Counted entries that run out of bits collapse into a short marker section, so
/// a run can shrink and leave the packed runs behind it ahead of their new
/// positions. The plan has to leave room for that.
#[test]
fn shrinking_runs_leave_room() {
    let mut shrunk = 0;
    for regime in [Regime::Fixed, Regime::Widening] {
        for copies in [1, 3, 10, 15, 40] {
            for behind in 1..8u64 {
                for steps in 1..3 {
                    let cfg = Config::new(6, 4, 1)
                        .with_regime(regime)
                        .with_load_permille(950)
                        .with_auto_grow(false);
                    let (mut a, mut b) = (new(cfg), new(cfg));
                    let mut live = Vec::new();
                    // Quotient 0 gets both one-bit prefixes, many times each.
                    let old = [0, 1 << (63 - 6 - steps)];
                    for h in old.into_iter().flat_map(|h| vec![h; copies]) {
                        live.push(h);
                    }
                    for step in 0..steps + 2 {
                        if step == steps {
                            // Quotient 1 is displaced and nothing follows it.
                            let shift = 64 - a.geo.q;
                            live = (0..behind).map(|c| 1 << shift | c << (shift - 3)).collect();
                        }
                        if step == 0 || step == steps {
                            for &h in &live {
                                a.insert_hash(h).unwrap();
                                b.insert_hash(h).unwrap();
                            }
                        }
                        let used = a.table.used;
                        a.grow_one().unwrap();
                        grow_out_of_place(&mut b).unwrap();
                        shrunk += u32::from(a.table.used < used);
                        assert_eq!(image(&a), image(&b), "copies={copies} behind={behind}");
                        a.validate().unwrap();
                        assert!(old.iter().chain(&live).all(|&h| a.may_contain_hash(h)));
                    }
                }
            }
        }
    }
    assert!(shrunk > 50, "{shrunk}");
}

/// Fails the k-th allocation of every operation in turn. The operation must
/// leave length, answers and structure alone and succeed when retried.
#[test]
fn every_allocation_can_fail() {
    let mut hit = [0u32; 3];
    for (w, r, regime) in [
        (4, 1, Regime::Widening),
        (4, 2, Regime::Fixed),
        (8, 1, Regime::Widening),
    ] {
        for k in 0..12 {
            let mut f = new(Config::new(6, w, r).with_regime(regime));
            let mut rng = Rng(k as u64);
            let mut live = Vec::new();
            // Skew to one quotient so that tails overflow as well.
            for step in 0..1300 {
                let op = match step % 9 {
                    8 => 2,
                    3 | 6 if !live.is_empty() => 1,
                    _ => 0,
                };
                if op == 2 && (step % 270 != 269 || f.geo.q > 11) {
                    continue;
                }
                let h = match op {
                    0 if step % 5 == 0 => rng.next(),
                    0 => 0x3f << 58 | rng.next() >> 6,
                    1 => live[rng.index(live.len())],
                    _ => 0,
                };
                let run = |f: &mut ZenoFilter| match op {
                    0 => f.insert_hash(h),
                    1 => f.remove_known_hash(h),
                    _ => f.grow_one(),
                };
                let before = (f.len(), f.stats().growths, f.geo);
                let blocks = f.table.dir.blocks();
                FAIL_AFTER.set(k);
                let r = run(&mut f);
                FAIL_AFTER.set(-1);
                if let Err(e) = r {
                    assert_eq!(e, Error::Allocation);
                    hit[op] += 1;
                    assert_eq!(f.len(), before.0);
                    if op != 0 {
                        assert_eq!((f.stats().growths, f.geo), (before.1, before.2));
                        assert_eq!(f.table.dir.blocks(), blocks);
                    }
                    f.validate().unwrap();
                    assert!(live.iter().all(|&h| f.may_contain_hash(h)));
                    run(&mut f).unwrap();
                }
                match op {
                    0 => live.push(h),
                    1 => drop(live.swap_remove(live.iter().position(|&x| x == h).unwrap())),
                    _ => {}
                }
                if step % 40 == 0 {
                    f.validate().unwrap();
                    assert!(live.iter().all(|&h| f.may_contain_hash(h)));
                }
            }
        }
    }
    assert!(hit[0] > 10 && hit[2] > 10, "injected failures: {hit:?}");
}

/// Failed allocations that nobody retries at once: the history goes on, also over
/// blocks of which only some are laid out for wider slots yet.
#[test]
fn histories_go_on_after_failed_allocations() {
    let (mut failed, mut half_widened) = (0, 0);
    for seed in 0..80 {
        let mut rng = Rng(seed);
        let regime = [Regime::Widening, Regime::Widening, Regime::Fixed][rng.index(3)];
        let cfg = Config::new(6, 4 + rng.below(3) as u8, [1, 2, 4][rng.index(3)])
            .with_regime(regime)
            .with_max_q(9 + rng.below(4) as u8);
        let (mut f, mut model) = (new(cfg), PrefixModel::default());
        let mut live = Vec::new();
        for step in 0..900 {
            // One operation in four may fail, at its first allocations.
            let fuse = if rng.below(4) == 0 {
                rng.below(6) as i64
            } else {
                -1
            };
            let h = match rng.below(3) {
                0 => 0x3f << 58 | rng.next() >> 6,
                _ => rng.next(),
            };
            let at = rng.index(live.len().max(1));
            let kind = rng.below(100);
            let bits = |f: &ZenoFilter| f.geo.q + f.geo.w - 1;
            FAIL_AFTER.set(fuse);
            let result = match kind {
                0..=4 => f.grow_one(),
                5..=39 if !live.is_empty() => f.remove_known_hash(live[at]),
                _ => f.insert_hash(h),
            };
            FAIL_AFTER.set(-1);
            match result {
                Ok(()) if kind < 5 => {}
                Ok(()) if kind < 40 && !live.is_empty() => assert!(model.remove(live.remove(at))),
                Ok(()) => {
                    model.insert(h, bits(&f));
                    live.push(h);
                }
                Err(e) => {
                    assert!(
                        matches!(e, Error::Allocation | Error::CapacityLimit),
                        "{e:?}"
                    );
                    failed += u32::from(e == Error::Allocation);
                }
            }
            let s = f.stats();
            let narrow = s.allocated_slots / 64 * stride(s.slot_bits) as u64;
            half_widened += u32::from(s.capacity_bytes - s.directory_bytes > narrow);
            assert_eq!(f.len(), model.len());
            if step % 30 == 0 {
                f.validate().unwrap();
                assert!(live.iter().all(|&h| f.may_contain_hash(h)));
            }
        }
        f.stop_deferring().unwrap();
        f.validate().unwrap();
        for h in (0..500).map(|_| rng.next()).chain(live) {
            assert_eq!(f.may_contain_hash(h), model.contains(h), "seed {seed}");
        }
    }
    assert!(failed > 50 && half_widened > 100, "{failed} {half_widened}");
}

/// A delete that needs a longer marker section may have to append a block.
#[test]
fn deferred_delete_can_fail_to_allocate() {
    // One void over all quotients of a table filled to its last slot.
    let mut f = new(Config::new(6, 4, 1)
        .with_auto_grow(false)
        .with_load_permille(950));
    f.insert_hash(u64::MAX).unwrap();
    f.insert_hash(u64::MAX).unwrap();
    for _ in 0..4 {
        f.grow_one().unwrap();
    }
    let last = f.geo.quotients() - 1;
    let end = |f: &ZenoFilter| f.table.find(f.geo.slot_of(last) as usize).end.unwrap();
    // Pile distinct codes onto the last quotients until the final cluster ends
    // exactly at the end of the allocation. The very last quotient gets none, so
    // that a delete there can only fall back to its void.
    let shift = 64 - f.geo.q;
    let slots = f.table.dir.slots();
    'fill: for back in 1..=last {
        for code in 0..8u64 {
            if end(&f) + 1 == slots {
                break 'fill;
            }
            assert!(!f.is_loaded(), "table filled up before its tail");
            f.insert_hash((last - back) << shift | code << (shift - 3))
                .unwrap();
        }
    }
    assert_eq!(end(&f) + 1, slots);
    f.validate().unwrap();
    let (len, blocks) = (f.len(), f.table.dir.blocks());
    let victim = u64::MAX;
    FAIL_AFTER.set(0);
    let refused = f.remove_known_hash(victim);
    FAIL_AFTER.set(-1);
    assert_eq!(refused, Err(Error::Allocation));
    assert_eq!((f.len(), f.table.dir.blocks()), (len, blocks));
    f.validate().unwrap();
    assert!(f.may_contain_hash(victim));
    f.remove_known_hash(victim).unwrap();
    f.validate().unwrap();
    assert!(f.table.dir.blocks() > blocks && f.may_contain_hash(victim));
    assert_eq!(f.deferred, 1);
}

/// Contract violations must not corrupt the structure, whatever they do to the
/// answers.
#[test]
fn illegal_removes_stay_memory_safe() {
    for seed in 0..60 {
        let mut rng = Rng(seed);
        let mut f = new(Config::new(6, 4, 1));
        for step in 0..600 {
            let h = rng.next() & (u64::MAX << 48);
            match rng.below(21) {
                0..=8 => f.insert_hash(h).unwrap(),
                9..=18 => {
                    let _ = f.remove_known_hash(h);
                }
                19 => f.stop_deferring().unwrap(),
                _ if f.geo.q < 13 => f.grow_one().unwrap(),
                _ => {}
            }
            if step % 20 == 0 {
                f.validate().unwrap();
            }
        }
        f.validate().unwrap();
        f.clear();
        f.validate().unwrap();
        assert_eq!(f.table.used, 0);
    }
}

/// The validator notices single-bit damage to every kind of metadata.
#[test]
fn validate_detects_damage() {
    let build = || {
        let mut f = new(Config::new(6, 4, 1));
        let mut rng = Rng(5);
        for _ in 0..50 {
            f.insert_hash(rng.next()).unwrap();
        }
        for _ in 0..5 {
            f.grow_one().unwrap();
        }
        f
    };
    build().validate().unwrap();
    let n = build().table.dir.units();
    for u in 0..n {
        for bit in [0, 17, 63] {
            let mut f = build();
            let v = f.table.dir.occupied(u);
            f.table.dir.set_occupied(u, v ^ 1 << bit);
            assert!(f.validate().is_err());
            let mut f = build();
            let v = f.table.dir.ends(u);
            f.table.dir.set_ends(u, v ^ 1 << bit);
            assert!(f.validate().is_err());
        }
        let mut f = build();
        let v = f.table.dir.offset(u);
        f.table.dir.set_offset(u, v ^ 1);
        assert_eq!(f.validate().unwrap_err().kind(), InvariantKind::Offset);
    }
    let mut f = build();
    f.len += 1;
    assert_eq!(f.validate().unwrap_err().kind(), InvariantKind::Count);
    let mut f = build();
    f.geo.n -= 1;
    assert_eq!(f.validate().unwrap_err().kind(), InvariantKind::Geometry);
    // A void with one end removed.
    let mut f = build();
    let (run, at, m) = f
        .table
        .runs()
        .map(|r| {
            let (at, m) = void::read_marks(&f.table, r).unwrap();
            (r, at, m)
        })
        .find(|(_, _, m)| m.ends > 0)
        .unwrap();
    let lowered = Marks {
        ends: m.ends - 1,
        ..m
    };
    let d = void::write_marks(&mut f.table, run, at, lowered).unwrap();
    f.add_marker_slots(d);
    assert!(matches!(
        f.validate().unwrap_err().kind(),
        InvariantKind::Marker | InvariantKind::Count
    ));
}

/// Flips every bit of every slot in turn. Passes on each filter in which the run
/// around that slot no longer decodes, with that run and an undamaged twin.
fn for_each_damaged_run(
    build: impl Fn() -> ZenoFilter,
    mut check: impl FnMut(ZenoFilter, Run, ZenoFilter),
) -> u32 {
    let mut cases = 0;
    let twin = build();
    for run in twin.table.runs() {
        for (at, bit) in (run.start..=run.end).flat_map(|at| (0..4).map(move |b| (at, b))) {
            let mut f = build();
            f.table.dir.set(at, f.table.get(at) ^ 1 << bit);
            if void::read_marks(&f.table, run).is_none() {
                check(f, run, build());
                cases += 1;
            }
        }
    }
    cases
}

/// Voids over four quotients, counters and fresh entries, some in one run, after
/// removing the oldest `deletes` digests. Also returns the live ones.
fn mixed_runs(deletes: usize) -> (ZenoFilter, Vec<u64>) {
    let mut f = new(Config::new(6, 4, 2).with_auto_grow(false));
    let mut rng = Rng(5);
    let mut live = Vec::new();
    for old in [true, false] {
        for k in 0..20 {
            let h = match k % 2 {
                0 if !old => live[k] ^ rng.next() >> 11,
                _ => rng.next(),
            };
            for _ in 0..if k % 5 == 0 { 4 } else { 1 } {
                f.insert_hash(h).unwrap();
                live.push(h);
            }
        }
        for _ in 0..if old { 10 } else { 0 } {
            f.grow_one().unwrap();
        }
    }
    for h in live.drain(..deletes) {
        f.remove_known_hash(h).unwrap();
    }
    (f, live)
}

/// A run that does not decode stops a doubling and a clean-up before anything
/// moves, so its digests keep answering "maybe".
#[test]
fn growth_refuses_a_damaged_run() {
    for deletes in [0, 9] {
        let (f, live) = mixed_runs(deletes);
        assert_eq!(f.deferred > 0, deletes > 0);
        let check = |mut f: ZenoFilter, run, _| {
            // This step moves runs as they are, the next one doubles.
            f.grow_one().unwrap();
            let before = (image(&f), f.stats(), f.deferred);
            assert_eq!(f.grow_one(), Err(Error::Corrupted), "{run:?}");
            // The same through inserts that need room, with and without growth.
            f.cfg.load_permille = 1;
            for auto_grow in [true, false] {
                f.cfg.auto_grow = auto_grow;
                let want = if auto_grow || deletes > 0 {
                    Error::Corrupted
                } else {
                    Error::Full
                };
                assert_eq!(f.insert_hash(live[0]), Err(want), "{run:?}");
            }
            assert_eq!((image(&f), f.stats(), f.deferred), before);
            assert!(live.iter().all(|&h| f.may_contain_hash(h)));
        };
        assert!(for_each_damaged_run(|| mixed_runs(deletes).0, check) > 0);
    }
}

/// Everything a step always allocates comes before the first pass over the table, and
/// before new blocks are zeroed. So an insert refused for lack of memory does no
/// work proportional to the table.
#[test]
fn growth_allocates_before_it_reads() {
    for deletes in [0, 9] {
        let build = || {
            let mut f = mixed_runs(deletes).0;
            // The next step doubles.
            f.grow_one().unwrap();
            f
        };
        let cases = for_each_damaged_run(build, |mut f, run, _| {
            // Whatever reads all runs finds the damage.
            let mut failed = 0;
            loop {
                FAIL_AFTER.set(failed);
                let r = f.grow_one();
                FAIL_AFTER.set(-1);
                if r == Err(Error::Corrupted) {
                    break;
                }
                assert_eq!(r, Err(Error::Allocation), "{run:?} {failed}");
                failed += 1;
            }
            assert!(failed > 0);
        });
        assert!(cases > 0);
    }

    let mut f = new(Config::new(12, 4, 1).with_regime(Regime::Widening));
    let next = f.geo.next().unwrap();
    assert!(next.w > f.geo.w);
    let (blocks, units) = (f.table.dir.blocks(), f.table.dir.units());
    let mut halfway = 0;
    for k in 0.. {
        FAIL_AFTER.set(k);
        let r = growth::prepare(&mut f.table, &next);
        FAIL_AFTER.set(-1);
        if r.is_ok() {
            break;
        }
        assert_eq!(f.table.dir.units(), units, "zeroed too early, {k}");
        halfway += u32::from(f.table.dir.check(next.w).is_err_and(|b| b > 0));
        f.table.dir.truncate(blocks);
        assert!(f.table.dir.check(f.geo.w).is_ok());
    }
    assert!(f.table.dir.units() > units && f.table.dir.check(next.w).is_ok());
    assert!(halfway > 1, "{halfway}");
}

/// A long cluster at the very end needs more blocks than every step gets, which only
/// reading the table can tell. If they cannot be had, deferred deletes have already
/// been settled, next to blocks that are dropped again.
#[test]
fn growth_makes_room_for_a_long_tail() {
    for (r, regime) in [
        (1, Regime::Fixed),
        (1, Regime::Widening),
        (2, Regime::Fixed),
    ] {
        let cfg = Config::new(6, 6, r)
            .with_regime(regime)
            .with_auto_grow(false);
        let (mut a, mut b) = (new(cfg), new(cfg));
        let mut rng = Rng(u64::from(r));
        // All in the last sixteenth.
        let mut last = || 0xf << 60 | rng.next() >> 4;
        let old: Vec<u64> = (0..20).map(|_| last()).collect();
        let mut live = Vec::new();
        for f in [&mut a, &mut b] {
            old.iter().for_each(|&h| f.insert_hash(h).unwrap());
            (0..6 * r).for_each(|_| f.grow_one().unwrap());
        }
        while !a.is_loaded() {
            live.push(last());
            a.insert_hash(live[live.len() - 1]).unwrap();
            b.insert_hash(live[live.len() - 1]).unwrap();
        }
        for &h in &old {
            a.remove_known_hash(h).unwrap();
            b.remove_known_hash(h).unwrap();
        }
        assert!(a.deferred > 0);

        let mut settled = 0;
        for step in 0..2 * r {
            let next = a.geo.next().unwrap();
            let (blocks, before) = (a.table.dir.blocks(), (image(&a), a.stats().growths));
            growth::prepare(&mut b.table, &next).unwrap();
            let enough = b.table.dir.slots();
            let top = b.plan_growth(&next).unwrap().top;
            b.table.dir.truncate(blocks);
            assert!(step > 0 || top > enough, "{top} {enough}");

            for k in 0.. {
                let deferred = a.deferred;
                FAIL_AFTER.set(k);
                let r = a.grow_one();
                FAIL_AFTER.set(-1);
                if r.is_ok() {
                    break;
                }
                assert_eq!(r, Err(Error::Allocation));
                assert_eq!(a.table.dir.blocks(), blocks);
                assert_eq!(a.stats().growths, before.1);
                settled += u32::from(a.deferred < deferred);
                // `b` has settled its deletes if the step needs that.
                let same = if a.deferred > 0 {
                    &before.0
                } else {
                    &image(&b)
                };
                assert!(image(&a) == *same, "step {step}, {k}");
                a.validate().unwrap();
            }
            grow_out_of_place(&mut b).unwrap();
            assert!(image(&a) == image(&b), "step {step}");
            a.validate().unwrap();
            assert!(live.iter().all(|&h| a.may_contain_hash(h)));
        }
        assert_eq!(settled, 1, "failed after settling");
    }
}

/// No delete touches a run that does not decode, even if the digest's own entry
/// does. Taking it out could make the rest decode as something else.
#[test]
fn removes_refuse_a_damaged_run() {
    for deletes in [0, 9] {
        let live = mixed_runs(deletes).1;
        let mut refused = 0;
        for_each_damaged_run(
            || mixed_runs(deletes).0,
            |mut f, run, _| {
                let before = (image(&f), f.stats(), f.deferred);
                for &h in &live {
                    if f.geo.slot_of(f.geo.quotient(h)) as usize == run.slot {
                        assert_eq!(f.remove_known_hash(h), Err(Error::Corrupted), "{run:?}");
                        refused += 1;
                    }
                }
                assert_eq!((image(&f), f.stats(), f.deferred), before);
                assert!(live.iter().all(|&h| f.may_contain_hash(h)));
            },
        );
        assert!(refused > 0);
    }
}

/// Deleting a void at once reads the marks of other runs to find it. If one of
/// them is damaged, the delete is refused or does exactly what it should.
#[test]
fn removes_at_once_ignore_no_damage() {
    let mut rng = Rng(1);
    let live: Vec<u64> = (0..32).map(|_| rng.next()).collect();
    // The first half are voids over eight quotients, the rest are entries.
    let build = || {
        let mut f = new(Config::new(6, 4, 1).with_auto_grow(false));
        for (k, &h) in live.iter().enumerate() {
            for _ in 0..if k == 16 { 6 } else { 0 } {
                f.grow_one().unwrap();
            }
            f.insert_hash(h).unwrap();
        }
        f.settle_at_once = true;
        f
    };
    let mut refused = 0;
    for_each_damaged_run(build, |mut f, run, mut twin| {
        let others = |f: &ZenoFilter| {
            let mut runs = image(f);
            runs.retain(|r| r.0 != run.slot);
            runs.into_iter().map(|r| (r.0, r.2)).collect::<Vec<_>>()
        };
        for &h in &live {
            if f.geo.slot_of(f.geo.quotient(h)) as usize == run.slot {
                continue;
            }
            match f.remove_known_hash(h) {
                Ok(()) => twin.remove_known_hash(h).unwrap(),
                Err(e) => {
                    assert_eq!(e, Error::Corrupted);
                    refused += 1;
                }
            }
            assert_eq!(others(&f), others(&twin), "{run:?}");
            assert_eq!(f.len(), twin.len());
        }
    });
    assert!(refused > 0);
}

/// A run at a slot that no quotient maps to stops both kinds of growth steps and a
/// clean-up. The run is out of its place already, so that it keeps its slots.
#[test]
fn growth_refuses_a_run_at_a_gap() {
    for steps in [1, 3] {
        let mut f = new(Config::new(6, 6, 4));
        for k in 0..52u64 {
            f.insert_hash((k / 4 * 2) << 58 | (k % 4) << 56).unwrap();
        }
        for _ in 0..steps {
            f.grow_one().unwrap();
        }
        let run = f
            .table
            .runs()
            .find(|r| {
                let next = r.slot + 1;
                r.start > r.slot && next % UNIT != 0 && f.geo.quotient_at(next as u64).is_none()
            })
            .unwrap();
        let (u, lane) = (run.slot / UNIT, run.slot % UNIT);
        f.table
            .dir
            .set_occupied(u, f.table.dir.occupied(u) ^ 0b11 << lane);
        assert_eq!(f.validate().unwrap_err().kind(), InvariantKind::Gap);
        assert!(f.table.checked_runs().unwrap().all(|r| r.is_ok()));
        let before = (image(&f), f.stats());
        assert_eq!(f.grow_one(), Err(Error::Corrupted), "steps={steps}");
        // As if a delete were waiting.
        f.deferred = 1;
        assert_eq!(f.stop_deferring(), Err(Error::Corrupted), "steps={steps}");
        assert_eq!((image(&f), f.stats()), before);
    }
}

/// One wrong bit in either bitmap pairs runs with the ends of others, and most of
/// them still decode. No growth step and no clean-up may write anything then.
#[test]
fn growth_refuses_runs_that_do_not_pair_up() {
    let everything = |f: &ZenoFilter| {
        let dir = &f.table.dir;
        let heads: Vec<_> = (0..dir.units())
            .map(|u| (dir.head(u), dir.ends(u)))
            .collect();
        let slots: Vec<_> = (0..dir.slots()).map(|s| dir.raw(s)).collect();
        (heads, slots, f.stats(), f.deferred, f.settle_at_once)
    };
    let occupied = |f: &mut ZenoFilter, s: usize| {
        let bits = f.table.dir.occupied(s / UNIT);
        f.table.dir.set_occupied(s / UNIT, bits ^ 1 << (s % UNIT));
    };
    let end = |f: &mut ZenoFilter, s: usize| {
        let bits = f.table.dir.ends(s / UNIT);
        f.table.dir.set_ends(s / UNIT, bits ^ 1 << (s % UNIT));
    };
    for deletes in [0, 9] {
        for doubling in [false, true] {
            let (mut f, live) = mixed_runs(deletes);
            if doubling {
                f.grow_one().unwrap();
            }
            let sound = everything(&f);
            let refused = |f: &mut ZenoFilter, what: &str, s: usize| {
                let before = everything(f);
                assert_eq!(f.grow_one(), Err(Error::Corrupted), "{what} {s}");
                if deletes > 0 {
                    assert_eq!(f.stop_deferring(), Err(Error::Corrupted), "{what} {s}");
                }
                assert!(everything(f) == before, "{what} {s}");
            };
            for s in 0..f.table.dir.slots() {
                for (what, flip) in [("occupied", &occupied as &dyn Fn(&mut _, _)), ("end", &end)] {
                    flip(&mut f, s);
                    refused(&mut f, what, s);
                    flip(&mut f, s);
                }
            }
            // As many ends as runs, but not where they belong.
            let runs: Vec<Run> = f.table.runs().collect();
            let mut moved = 0;
            for (k, r) in runs.iter().enumerate() {
                let next = runs.get(k + 1).map_or(f.table.dir.slots(), |r| r.start);
                if r.end + 1 < next {
                    let mut moves = vec![
                        ("longer run", &end as &dyn Fn(&mut _, _), r.end, r.end + 1),
                        ("run after its end", &occupied, r.slot, r.end + 1),
                    ];
                    if r.end > r.start {
                        moves.push(("shorter run", &end, r.end, r.end - 1));
                    }
                    for (what, flip, from, to) in moves {
                        flip(&mut f, from);
                        flip(&mut f, to);
                        refused(&mut f, what, r.slot);
                        flip(&mut f, from);
                        flip(&mut f, to);
                        moved += 1;
                    }
                }
            }
            assert!(moved > 20, "{moved}");
            assert!(everything(&f) == sound);
            f.grow_one().unwrap();
            f.validate().unwrap();
            assert!(live.iter().all(|&h| f.may_contain_hash(h)));
        }
    }
}
