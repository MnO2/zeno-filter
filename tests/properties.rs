//! Properties that hold for whole histories rather than single operations.
mod support;
use std::collections::BTreeSet;
use support::Rng;
use zeno_filter::{Config, Error, Regime, ZenoFilter};

fn grown(cfg: Config, steps: u64) -> ZenoFilter {
    let mut f = ZenoFilter::new(cfg).unwrap();
    for _ in 0..steps {
        f.grow_one().unwrap();
    }
    f
}

/// Inserts a mix of old and new digests, removes some, returns the live ones.
fn edit(f: &mut ZenoFilter, rng: &mut Rng, edits: usize) -> Vec<u64> {
    let mut live = Vec::new();
    for _ in 0..edits {
        if rng.below(3) == 0 && !live.is_empty() {
            let h = live.swap_remove(rng.index(live.len()));
            f.remove_known_hash(h).unwrap();
        } else {
            let h = [rng.next(), rng.below(16) << 60][rng.index(2)];
            f.insert_hash(h).unwrap();
            live.push(h);
        }
    }
    live
}

/// After `clear` nothing distinguishes the filter from a new one that was grown
/// to the same geometry.
#[test]
fn clear_leaves_an_empty_filter_of_the_same_geometry() {
    for (seed, (w, r, regime)) in [
        (4, 1, Regime::Fixed),
        (4, 3, Regime::Widening),
        (9, 8, Regime::Fixed),
    ]
    .into_iter()
    .enumerate()
    {
        let cfg = Config::new(6, w, r).with_regime(regime);
        let mut rng = Rng(seed as u64);
        let mut used = ZenoFilter::new(cfg).unwrap();
        for _ in 0..4 {
            edit(&mut used, &mut rng, 400);
            let steps =
                u64::from(used.stats().periods) * u64::from(r) + u64::from(used.stats().epoch);
            let capacity = used.stats().capacity_bytes;
            used.clear();
            used.validate().unwrap();
            assert!(used.is_empty() && used.stats().capacity_bytes == capacity);
            assert!((0..2000).all(|_| !used.may_contain_hash(rng.next())));

            let mut fresh = grown(cfg, steps);
            let (mut a, mut b) = (rng.clone(), rng.clone());
            assert_eq!(edit(&mut used, &mut a, 300), edit(&mut fresh, &mut b, 300));
            for _ in 0..4000 {
                let h = a.next();
                assert_eq!(used.may_contain_hash(h), fresh.may_contain_hash(h));
            }
            let (x, y) = (used.stats(), fresh.stats());
            assert_eq!(
                (
                    x.q,
                    x.epoch,
                    x.slot_bits,
                    x.len,
                    x.used_slots,
                    x.marker_slots
                ),
                (
                    y.q,
                    y.epoch,
                    y.slot_bits,
                    y.len,
                    y.used_slots,
                    y.marker_slots
                )
            );
            used.validate().unwrap();
            used.clear();
        }
    }
}

/// At the size limit inserts are refused without a trace, and room made by
/// removing is usable again, any number of times.
#[test]
fn refused_inserts_change_nothing() {
    // The second kind of table is mostly voids by the time it is full.
    for (w, r, max_q) in [(5, 1, 8), (5, 4, 8), (4, 1, 11), (4, 2, 10)] {
        let mut f = ZenoFilter::new(Config::new(6, w, r).with_max_q(max_q)).unwrap();
        let mut rng = Rng(u64::from(r));
        let mut live = Vec::new();
        for _ in 0..40 {
            let refused = loop {
                let h = rng.next();
                match f.insert_hash(h) {
                    Ok(()) => live.push(h),
                    Err(e) => {
                        assert_eq!(e, Error::CapacityLimit);
                        break h;
                    }
                }
            };
            let before = f.stats();
            assert!(before.used_slots * 1000 >= before.slots * 900);
            for _ in 0..3 {
                assert_eq!(f.insert_hash(refused), Err(Error::CapacityLimit));
                assert_eq!(f.grow_one(), Err(Error::CapacityLimit));
            }
            assert_eq!(f.stats(), before);
            f.validate().unwrap();
            assert!(live.iter().all(|&h| f.may_contain_hash(h)));
            for _ in 0..1 + rng.below(live.len() as u64) {
                let h = live.swap_remove(rng.index(live.len()));
                f.remove_known_hash(h).unwrap();
            }
            assert_eq!(f.len(), live.len() as u64);
        }
    }
}

/// Every step lands on the committed slot count.
#[test]
fn slots_follow_the_schedule() {
    let table = include_str!("../harness/schedule.csv");
    for r in [1u8, 2, 3, 4, 8] {
        let mut f = ZenoFilter::new(Config::new(6, 8, r)).unwrap();
        edit(&mut f, &mut Rng(9), 40);
        for _ in 0..9 * u32::from(r) {
            let s = f.stats();
            let row = format!("\n{},{},{},{}\n", s.q, r, s.epoch, s.slots);
            assert!(table.contains(&row), "{row}");
            f.grow_one().unwrap();
        }
        f.validate().unwrap();
    }
}

/// Share of all digests covered by at least one stored prefix.
fn covered_share(prefixes: &BTreeSet<(u8, u64)>) -> f64 {
    prefixes
        .iter()
        .filter(|&&(bits, p)| !(1..bits).any(|b| prefixes.contains(&(b, p >> (bits - b)))))
        .map(|&(bits, _)| 0.5f64.powi(i32::from(bits)))
        .sum()
}

/// The measured rate agrees with the exact share of digests covered by the
/// stored prefixes, fresh and through growth.
#[test]
fn false_positive_rate_matches_the_stored_prefixes() {
    for (w, r, regime) in [
        (6, 1, Regime::Fixed),
        (8, 4, Regime::Fixed),
        (6, 2, Regime::Widening),
    ] {
        let mut f = ZenoFilter::new(Config::new(8, w, r).with_regime(regime)).unwrap();
        let mut rng = Rng(u64::from(w) * 31 + u64::from(r));
        let mut prefixes = BTreeSet::new();
        for target in [200, 1000, 6000] {
            while f.len() < target {
                let h = rng.next();
                f.insert_hash(h).unwrap();
                let bits = f.stats().q + f.stats().slot_bits - 1;
                prefixes.insert((bits, h >> (64 - bits)));
            }
            let p = covered_share(&prefixes);
            let n = 200_000;
            let hits = (0..n).filter(|_| f.may_contain_hash(rng.next())).count();
            let (mean, n) = (p * f64::from(n), f64::from(n));
            let deviation = (n * p * (1.0 - p)).sqrt();
            assert!(
                (hits as f64 - mean).abs() < 5.0 * deviation + 1.0,
                "w={w} r={r} len={target}: {hits} hits, expected {mean:.1}"
            );
        }
    }
}

/// Runs pushed further from home than a stored offset can tell are still found,
/// while the pile builds up, wears down and grows.
#[test]
fn displacement_beyond_the_stored_offset() {
    let mut f = ZenoFilter::new(Config::new(17, 8, 1).with_auto_grow(false)).unwrap();
    // 120 different codes on each of the first 620 quotients.
    let digest = |quotient: u64, code: u64| quotient << 47 | code << 40;
    let mut live = Vec::new();
    for quotient in 0..620 {
        live.extend((0..120).map(|code| digest(quotient, code)));
        for &h in &live[live.len() - 120..] {
            f.insert_hash(h).unwrap();
        }
        if quotient % 62 == 61 {
            f.validate().unwrap();
        }
    }
    let check = |f: &ZenoFilter, live: &[u64]| {
        f.validate().unwrap();
        assert!(live.iter().all(|&h| f.may_contain_hash(h)));
        // Quotients without a run under and behind the pile.
        assert!((620..80_000).all(|quotient| !f.may_contain_hash(digest(quotient, 1))));
    };
    // The last quotient starts this far to the right of its own slot.
    assert!(live.len() - 120 - 619 > usize::from(u16::MAX));
    check(&f, &live);
    f.grow_one().unwrap();
    check(&f, &live);
    // Taking from the front moves everything behind it back below the limit.
    for (k, h) in live.drain(..9_000).enumerate() {
        f.remove_known_hash(h).unwrap();
        if k % 1_000 == 0 {
            f.validate().unwrap();
        }
    }
    check(&f, &live);
}
