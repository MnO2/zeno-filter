//! Stored data that no operation of this crate leaves behind. Everything that reads it
//! must notice, or at least lose no digest.

use super::*;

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

/// A run that does not decode stops a doubling and a clean-up before anything
/// moves, so its digests keep answering "maybe".
#[test]
fn growth_refuses_a_damaged_run() {
    for deletes in [0, 9] {
        let (f, live) = mixed_runs(deletes);
        assert_eq!(f.deferred() > 0, deletes > 0);
        let check = |mut f: ZenoFilter, run, _| {
            // This step moves runs as they are, the next one doubles.
            f.grow_one().unwrap();
            let before = (image(&f), f.stats(), f.deferred());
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
            assert_eq!((image(&f), f.stats(), f.deferred()), before);
            assert!(live.iter().all(|&h| f.may_contain_hash(h)));
        };
        assert!(for_each_damaged_run(|| mixed_runs(deletes).0, check) > 0);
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
                let before = (image(&f), f.stats(), f.deferred());
                for &h in &live {
                    if f.geo.slot_of(f.geo.quotient(h)) as usize == run.slot {
                        assert_eq!(f.remove_known_hash(h), Err(Error::Corrupted), "{run:?}");
                        refused += 1;
                    }
                }
                assert_eq!((image(&f), f.stats(), f.deferred()), before);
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
        f.deletes = Deletes::AtOnce;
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
        f.deletes = Deletes::Deferred(1);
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
        (heads, slots, f.stats(), f.deletes)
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
                if r.end < next {
                    let mut moves = vec![
                        ("longer run", &end as &dyn Fn(&mut _, _), r.end - 1, r.end),
                        ("run after its end", &occupied, r.slot, r.end),
                    ];
                    if r.len() > 1 {
                        moves.push(("shorter run", &end, r.end - 1, r.end - 2));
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
