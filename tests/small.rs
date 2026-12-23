//! One short history through every code path, small enough for an interpreter:
//!
//! ```bash
//! cargo +nightly miri test --test small
//! ```
mod support;
use support::{Lockstep, Op, Rng};
use zeno_filter::{Config, Regime};

#[test]
fn every_path_once() {
    for (r, regime) in [(1, Regime::Widening), (2, Regime::Fixed)] {
        let mut s = Lockstep::new(Config::new(6, 4, r), 6, 4, r, regime);
        let mut rng = Rng(5);
        let mut live = Vec::new();
        for k in 0..70 {
            // One quotient gets a long run with a counter and nested voids.
            let h = match k % 3 {
                0 => rng.next(),
                1 => 7 << 58 | rng.below(16) << 54,
                _ => 7 << 58,
            };
            assert!(s.step(Op::Insert(h)));
            live.push(h);
        }
        s.check();
        for step in 0..5 * u64::from(r) {
            s.step(Op::Grow);
            for _ in 0..6 {
                let h = live.swap_remove(rng.below(live.len() as u64) as usize);
                s.step(Op::Delete(h));
            }
            if step % 2 == 0 {
                let h = rng.next();
                s.step(Op::Insert(h));
                live.push(h);
            }
            s.check();
        }
        for h in live {
            s.step(Op::Delete(h));
        }
        s.check();
        s.filter.clear();
        assert!(s.filter.is_empty());
    }
}
