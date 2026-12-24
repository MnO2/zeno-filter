//! Allocations that fail, and what a filter may do before they can.

use super::*;
use crate::storage::{stride, FAIL_AFTER};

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
    let end = |f: &ZenoFilter| f.table.find(f.geo.slot_of(last) as usize).end;
    // Pile distinct codes onto the last quotients until the final cluster ends
    // exactly at the end of the allocation. The very last quotient gets none, so
    // that a delete there can only fall back to its void.
    let shift = 64 - f.geo.q;
    let slots = f.table.dir.slots();
    'fill: for back in 1..=last {
        for code in 0..8u64 {
            if end(&f) == slots {
                break 'fill;
            }
            assert!(!f.is_loaded(), "table filled up before its tail");
            f.insert_hash((last - back) << shift | code << (shift - 3))
                .unwrap();
        }
    }
    assert_eq!(end(&f), slots);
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
    assert_eq!(f.deferred(), 1);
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
        assert!(a.deferred() > 0);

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
                let deferred = a.deferred();
                FAIL_AFTER.set(k);
                let r = a.grow_one();
                FAIL_AFTER.set(-1);
                if r.is_ok() {
                    break;
                }
                assert_eq!(r, Err(Error::Allocation));
                assert_eq!(a.table.dir.blocks(), blocks);
                assert_eq!(a.stats().growths, before.1);
                settled += u32::from(a.deferred() < deferred);
                // `b` has settled its deletes if the step needs that.
                let same = if a.deferred() > 0 {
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
