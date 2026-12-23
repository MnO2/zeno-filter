//! Differential tests of the filter against two independent models.
mod support;
use std::collections::VecDeque;
use support::{Lockstep, Op, Rng};
use zeno_filter::{Config, Regime};

const REGIMES: [Regime; 2] = [Regime::Fixed, Regime::Widening];

fn lockstep(q: u8, w: u8, r: u8, regime: Regime) -> Lockstep {
    Lockstep::new(Config::new(q, w, r), q, w, r, regime)
}

/// Every answer over the whole representable prefix domain, at every step of a
/// frozen cohort followed by a fresh one.
#[test]
fn frozen_and_fresh_cohorts() {
    for r in [1, 2, 3, 4, 8] {
        for regime in REGIMES {
            let mut s = lockstep(6, 4, r, regime);
            let mut rng = Rng(u64::from(r));
            for _ in 0..30 {
                assert!(s.step(Op::Insert(rng.next())));
            }
            for step in 0..6 * u64::from(r) {
                assert!(s.step(Op::Grow));
                for i in 0..4096 {
                    s.probe(i << 52);
                }
                if step == 2 * u64::from(r) {
                    for _ in 0..30 {
                        assert!(s.step(Op::Insert(rng.next())));
                    }
                }
                s.check();
            }
        }
    }
}

/// Random legal edits with growth, uniform and skewed digests.
#[test]
fn random_edits() {
    for (seed, w) in [(1u64, 4u8), (2, 5), (3, 8), (4, 13)] {
        for r in [1, 3, 8] {
            for regime in REGIMES {
                let mut rng = Rng(seed * 97 + u64::from(r));
                let mut s = lockstep(6, w, r, regime);
                let mut live: Vec<u64> = Vec::new();
                for step in 0..1500 {
                    let roll = rng.below(100);
                    let op = if roll < 38 && !live.is_empty() {
                        Op::Delete(live.swap_remove(rng.index(live.len())))
                    } else if roll < 40 {
                        Op::Grow
                    } else {
                        let h = match rng.below(4) {
                            0 => rng.next() >> 58 << 52, // few distinct
                            1 => rng.next() >> 9,        // top bits zero
                            _ => rng.next(),
                        };
                        Op::Insert(h)
                    };
                    if s.filter.stats().q >= 13 && op == Op::Grow {
                        continue;
                    }
                    if s.step(op) {
                        if let Op::Insert(h) = op {
                            live.push(h);
                        }
                    }
                    for _ in 0..4 {
                        s.probe(rng.next());
                    }
                    if step % 50 == 0 {
                        s.check();
                    }
                }
                s.check();
                while let Some(h) = live.pop() {
                    s.step(Op::Delete(h));
                }
                s.check();
                assert!(s.filter.is_empty());
            }
        }
    }
}

/// A full filter that cannot double keeps trading old digests for new ones, and
/// from the first refused insert on its answers are exact.
#[test]
fn churn_at_the_limit() {
    for (q, w, r, regime, max_q) in [
        (6, 4, 1, Regime::Fixed, 11),
        (6, 4, 2, Regime::Widening, 11),
        (7, 5, 3, Regime::Fixed, 11),
        (6, 6, 1, Regime::Fixed, 13),
    ] {
        for auto_grow in [true, false] {
            let cfg = Config::new(q, w, r)
                .with_max_q(max_q)
                .with_auto_grow(auto_grow);
            let mut s = Lockstep::new(cfg, q, w, r, regime);
            let mut rng = Rng(u64::from(w) << 8 | u64::from(r));
            let mut live = VecDeque::new();
            // Fill it up, oldest digests first in line for removal.
            loop {
                let h = rng.next();
                if s.step(Op::Insert(h)) {
                    live.push_back(h);
                } else if s.filter.stats().q == max_q {
                    break;
                } else {
                    assert!(!auto_grow && s.step(Op::Grow));
                }
            }
            let mut accepted = 0;
            for round in 0..12 {
                for _ in 0..1 + rng.below(80) {
                    let h = live.pop_front().unwrap();
                    assert!(s.step(Op::Delete(h)));
                    s.probe(h);
                }
                loop {
                    let h = rng.next();
                    if !s.step(Op::Insert(h)) {
                        break;
                    }
                    live.push_back(h);
                    accepted += 1;
                }
                let now = s.filter.stats();
                assert!(now.used_slots * 1000 >= now.slots * 900, "{now:?}");
                for _ in 0..200 {
                    s.probe(rng.next());
                }
                if round % 4 == 0 {
                    s.check();
                }
            }
            assert!(accepted > 100, "w={w} r={r}: {accepted} inserts accepted");
            s.check();
        }
    }
}
