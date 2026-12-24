//! Legal histories in lockstep with the independent models.
#![no_main]
use libfuzzer_sys::fuzz_target;
use zeno_filter::{Config, Regime};

#[path = "../../tests/support/mod.rs"]
mod support;
use support::{Lockstep, Op};

/// Few distinct leading bits, so that runs, counters and voids are common.
fn digest(b: &[u8]) -> u64 {
    let mixed = u64::from(b[1]).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    u64::from(b[0]) << 56 | u64::from(b[1]) << 48 | mixed >> 16
}

fuzz_target!(|data: &[u8]| {
    let [shape, slots, ops @ ..] = data else {
        return;
    };
    let q = 6 + shape % 3;
    let r = [1, 2, 3, 4, 8][usize::from(shape / 3 % 5)];
    let w = 4 + slots % 6;
    let regime = [Regime::Fixed, Regime::Widening][usize::from(slots / 6 % 2)];
    let permille = [600, 750, 900, 950][usize::from(slots / 12 % 4)];
    let cfg = Config::new(q, w, r)
        .with_max_q(8 + shape / 15 % 5)
        .with_load_permille(permille);
    let mut s = Lockstep::new(cfg, regime);
    let mut live = Vec::new();
    for (k, op) in ops.as_chunks::<3>().0.iter().take(600).enumerate() {
        match op[0] % 8 {
            0..=2 => {
                if s.step(Op::Insert(digest(&op[1..]))) {
                    live.push(digest(&op[1..]));
                }
            }
            3..=5 if !live.is_empty() => {
                let at = (usize::from(op[1]) << 8 | usize::from(op[2])) % live.len();
                s.step(Op::Delete(live.swap_remove(at)));
            }
            6 => {
                s.step(Op::Grow);
            }
            _ => {
                s.probe(digest(&op[1..]));
            }
        }
        if k % 32 == 31 {
            s.check();
        }
    }
    s.check();
});
