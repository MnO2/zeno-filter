//! Replays the operation files of the Lean model and compares every answer and
//! every occupied slot with what the model printed.
#![cfg(feature = "internals")]

use std::fmt::Write;
use std::path::Path;
use zeno_filter::{internals, Config, Error, Regime, ZenoFilter};

fn replay(name: &str) {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean/vectors");
    let read = |ext: &str| std::fs::read_to_string(folder.join(name).with_extension(ext)).unwrap();
    let (ops, expected) = (read("ops"), read("out"));
    let mut lines = ops.lines();
    let head: Vec<&str> = lines.next().unwrap().split(' ').collect();
    let regime = match head[4] {
        "widening" => Regime::Widening,
        _ => Regime::Fixed,
    };
    let number = |k: usize| head[k].parse().unwrap();
    let cfg = Config::new(number(1), number(2), number(3))
        .with_regime(regime)
        .with_load_permille(950)
        .with_auto_grow(false);
    let mut f = ZenoFilter::new(cfg).unwrap();
    let mut out = String::new();
    for (k, line) in lines.enumerate() {
        let digest = || u64::from_str_radix(&line[2..], 16).unwrap();
        match &line[..1] {
            "I" => f.insert_hash(digest()).unwrap(),
            "D" => {
                let removed = match f.remove_known_hash(digest()) {
                    Ok(()) => 1,
                    Err(Error::NoMatch) => 0,
                    Err(e) => panic!("{name}:{}: {e}", k + 2),
                };
                writeln!(out, "D {removed}").unwrap();
            }
            "Q" => writeln!(out, "Q {}", u8::from(f.may_contain_hash(digest()))).unwrap(),
            "G" => f.grow_one().unwrap(),
            "S" => internals::stop_deferring(&mut f).unwrap(),
            "P" => {
                f.validate().unwrap();
                let s = f.stats();
                let (q, e, w, n) = (s.q, s.epoch, s.slot_bits, s.slots);
                writeln!(out, "P {q} {e} {w} {n} {}", f.len()).unwrap();
                for (slot, start, slots) in internals::runs(&f) {
                    let slots: Vec<String> = slots.iter().map(u64::to_string).collect();
                    writeln!(out, "{slot} {start}: {}", slots.join(" ")).unwrap();
                }
            }
            _ => panic!("{name}:{}: {line}", k + 2),
        }
    }
    for (k, (got, want)) in out.lines().zip(expected.lines()).enumerate() {
        assert_eq!(got, want, "{name}.out:{}", k + 1);
    }
    assert_eq!(out.len(), expected.len());
}

macro_rules! vectors {
    ($($test:ident $name:literal,)*) => { $(
        #[test]
        fn $test() {
            replay($name);
        }
    )* };
}

vectors! {
    voids_r1 "voids-r1",
    widening_r2 "widening-r2",
    counters_r3 "counters-r3",
    long_r4 "long-r4",
    reverse_r1 "reverse-r1",
    wide_r8 "wide-r8",
    full_r1 "full-r1",
    full_r2 "full-r2",
}
