//! Differential tests of the filter against two independent models.
mod support;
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
                        Op::Delete(live.swap_remove(rng.below(live.len() as u64) as usize))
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
