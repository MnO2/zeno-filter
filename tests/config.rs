//! Configuration limits, error contract and basic multiset behaviour.
use zeno_filter::{Config, ConfigError, Error, Regime, ZenoFilter};

fn rejected(cfg: Config) -> ConfigError {
    let e = cfg.validate().unwrap_err();
    match ZenoFilter::new(cfg) {
        Err(Error::InvalidConfig(same)) => assert_eq!(same, e),
        other => panic!("{other:?}"),
    }
    assert!(!e.to_string().is_empty());
    e
}

#[test]
fn every_boundary() {
    let base = Config::new(8, 8, 2);
    assert!(base.validate().is_ok());
    for q in [0, 5, 41, 255] {
        assert!(
            matches!(rejected(Config::new(q, 4, 2)), ConfigError::Quotient { got, .. } if got == q)
        );
    }
    for q in [6, 40] {
        assert!(Config::new(q, 4, 2).validate().is_ok());
    }
    for w in [0, 3, 33, 255] {
        assert!(
            matches!(rejected(Config::new(8, w, 2)), ConfigError::SlotBits { got, .. } if got == w)
        );
    }
    for w in [4, 32] {
        assert!(Config::new(8, w, 2).validate().is_ok());
    }
    for r in 0..=255 {
        let cfg = Config::new(8, 8, r);
        if [1, 2, 3, 4, 8].contains(&r) {
            assert!(cfg.validate().is_ok());
        } else {
            assert_eq!(rejected(cfg), ConfigError::GrowthSteps { got: r });
        }
    }
    assert!(Config::new(33, 32, 2).validate().is_ok()); // exactly 64 bits
    assert_eq!(
        rejected(Config::new(34, 32, 2)),
        ConfigError::HashBits { needed: 65 }
    );
    for a in [0, 499, 951, u16::MAX] {
        assert!(
            matches!(rejected(base.with_load_permille(a)), ConfigError::LoadPermille { got, .. } if got == a)
        );
    }
    for a in [500, 950] {
        assert!(base.with_load_permille(a).validate().is_ok());
    }
    for m in [0, 5, 41, 255] {
        assert!(matches!(rejected(base.with_max_q(m)), ConfigError::MaxQ { got, .. } if got == m));
    }
    assert!(matches!(
        rejected(base.with_max_q(7)),
        ConfigError::Quotient { got: 8, max: 7, .. }
    ));
    assert_eq!(Config::default(), Config::new(12, 16, 2));
}

#[test]
fn full_without_auto_grow_keeps_everything() {
    let mut f = ZenoFilter::new(Config::new(6, 8, 2).with_auto_grow(false)).unwrap();
    let mut live = Vec::new();
    let mut h = 1u64;
    loop {
        h = h
            .wrapping_mul(0x5851_f42d_4c95_7f2d)
            .wrapping_add(0x1405_7b7e_f767_814f);
        match f.insert_hash(h) {
            Ok(()) => live.push(h),
            Err(e) => {
                assert_eq!(e, Error::Full);
                break;
            }
        }
    }
    assert_eq!(f.len(), live.len() as u64);
    assert!(live.len() >= 50);
    assert!(live.iter().all(|&h| f.may_contain_hash(h)));
    f.validate().unwrap();
    f.grow_one().unwrap(); // explicit growth is always allowed
    f.insert_hash(h).unwrap();
    assert!(live.iter().all(|&h| f.may_contain_hash(h)));
}

#[test]
fn limits_leave_the_filter_usable() {
    let mut f = ZenoFilter::new(Config::new(6, 8, 1).with_max_q(6)).unwrap();
    assert_eq!(f.grow_one(), Err(Error::CapacityLimit));
    let before = f.stats();
    let mut live = Vec::new();
    let err = loop {
        let h = (live.len() as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        match f.insert_hash(h) {
            Ok(()) => live.push(h),
            Err(e) => break e,
        }
    };
    assert_eq!(err, Error::CapacityLimit);
    assert_eq!((f.stats().q, f.stats().slots), (before.q, before.slots));
    assert!(live.iter().all(|&h| f.may_contain_hash(h)));
    f.validate().unwrap();

    let mut wide = ZenoFilter::new(Config::new(6, 31, 1).with_regime(Regime::Widening)).unwrap();
    wide.insert_hash(7).unwrap();
    assert_eq!(wide.grow_one(), Err(Error::WidthLimit));
    let mut bits = ZenoFilter::new(Config::new(6, 32, 1).with_max_q(40)).unwrap();
    bits.insert_hash(7).unwrap();
    assert!(wide.may_contain_hash(7) && bits.may_contain_hash(7));
}

/// Old entries leave voids, whose slots only come back once their removal is
/// settled. No doubling does that here, so the refused insert has to.
#[test]
fn room_made_by_removing_voids_is_usable() {
    for (auto_grow, refusal) in [(true, Error::CapacityLimit), (false, Error::Full)] {
        let cfg = Config::new(6, 4, 1).with_max_q(12);
        let mut f = ZenoFilter::new(cfg.with_auto_grow(auto_grow)).unwrap();
        let digest = |i: u64| (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut n = 0;
        loop {
            match f.insert_hash(digest(n)) {
                Ok(()) => n += 1,
                Err(e) if f.stats().q == 12 => {
                    assert_eq!(e, refusal);
                    break;
                }
                Err(e) => {
                    assert_eq!(e, Error::Full);
                    f.grow_one().unwrap();
                }
            }
        }
        let (first, full) = (100, f.stats());
        assert!(full.marker_slots > 0);
        for i in 0..first {
            f.remove_known_hash(digest(i)).unwrap();
        }
        assert_eq!(f.insert_hash(digest(n)), Ok(()));
        assert!(f.stats().used_slots < full.used_slots);
        assert_eq!((f.stats().q, f.stats().growths), (12, full.growths));
        f.validate().unwrap();
        assert!((first..=n).all(|i| f.may_contain_hash(digest(i))));
    }
}

#[test]
fn empty_filter_behaviour() {
    let mut f = ZenoFilter::new(Config::new(6, 8, 2)).unwrap();
    assert_eq!(f.remove_known_hash(1), Err(Error::NoMatch));
    assert!(f.is_empty());
    for _ in 0..4 {
        f.grow_one().unwrap(); // growing an empty table is legal
        f.validate().unwrap();
    }
    assert_eq!((f.stats().q, f.stats().growths), (8, 4));
    f.insert_hash(1).unwrap();
    f.insert_hash(1).unwrap();
    f.clear();
    assert!(f.is_empty() && !f.may_contain_hash(1));
    assert_eq!((f.stats().q, f.stats().growths), (8, 0));
    f.validate().unwrap();
    f.insert_hash(1).unwrap();
    f.remove_known_hash(1).unwrap();
    assert!(!f.may_contain_hash(1));
    let shown = format!("{f:?}");
    assert!(shown.contains("q: 8"));
}

/// Two digests share a prefix when the older one was stored with fewer bits.
/// Deleting must consume the longer stored prefix, in either order.
#[test]
fn deletes_consume_the_longest_prefix() {
    let old = 1u64 << 52;
    for order in [[0, old], [old, 0]] {
        let mut f = ZenoFilter::new(Config::new(8, 4, 1)).unwrap();
        f.insert_hash(old).unwrap(); // 11 bits
        f.grow_one().unwrap();
        f.insert_hash(0).unwrap(); // 12 bits
        f.remove_known_hash(order[0]).unwrap();
        assert!(f.may_contain_hash(order[1]));
        f.validate().unwrap();
        f.remove_known_hash(order[1]).unwrap();
        assert!(f.is_empty());
    }
}

#[test]
fn growth_never_changes_answers() {
    for r in [1, 2, 3, 4, 8] {
        for regime in [Regime::Fixed, Regime::Widening] {
            let mut f = ZenoFilter::new(Config::new(6, 5, r).with_regime(regime)).unwrap();
            for i in 1..=40u64 {
                f.insert_hash(i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
                    .unwrap();
            }
            let probe = |f: &ZenoFilter| -> Vec<bool> {
                (0..1024u64).map(|i| f.may_contain_hash(i << 54)).collect()
            };
            let before = probe(&f);
            for _ in 0..7 * r {
                f.grow_one().unwrap();
                f.validate().unwrap();
                assert_eq!(before, probe(&f));
            }
        }
    }
}
