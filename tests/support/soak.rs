//! Long random histories that shrink when they fail.

use super::{Lockstep, Op, Rng};
use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use zeno_filter::{Config, Regime};

/// Everything needed to replay a failure.
#[derive(Clone, Debug)]
pub struct Case {
    pub q: u8,
    pub w: u8,
    pub r: u8,
    pub regime: Regime,
    pub permille: u16,
    pub ops: Vec<Op>,
}

thread_local! {
    /// Operation index, quotient bits and epoch of the replay on this thread.
    static AT: Cell<(usize, u8, u8)> = const { Cell::new((0, 0, 0)) };
}

/// Runs the history against both models. Deletes of digests that are not live
/// at that point are skipped, so every subsequence is a legal history too.
pub fn replay(case: &Case) {
    let cfg = Config::new(case.q, case.w, case.r)
        .with_load_permille(case.permille)
        .with_max_q(14);
    let mut s = Lockstep::new(cfg, case.q, case.w, case.r, case.regime);
    for (k, &op) in case.ops.iter().enumerate() {
        let stats = s.filter.stats();
        AT.set((k, stats.q, stats.epoch));
        match op {
            Op::Delete(h) if !s.live.contains_key(&h) => continue,
            Op::Delete(h) | Op::Insert(h) => {
                s.step(op);
                s.probe(h);
                s.probe(h ^ 1 << (k % 64));
            }
            Op::Grow => {
                s.step(op);
                s.check();
            }
        }
        if k % 512 == 511 {
            s.check();
        }
    }
    s.check();
}

/// A history of `edits` operations whose size swings between a handful and a
/// thousand digests.
pub fn random_case(seed: u64, edits: usize) -> Case {
    let mut rng = Rng(seed);
    let q = 6 + rng.below(3) as u8;
    let r = [1, 2, 3, 4, 8][rng.below(5) as usize];
    let w = [4, 4, 5, 6, 8, 12][rng.below(6) as usize];
    let regime = [Regime::Fixed, Regime::Widening][rng.below(2) as usize];
    let permille = [600, 750, 900, 950][rng.below(4) as usize];
    let (shape, order) = (rng.below(4), rng.below(3));
    let hot: Vec<u64> = (0..12).map(|_| rng.next()).collect();
    let mut live: Vec<u64> = Vec::new();
    let mut ops = Vec::with_capacity(edits);
    let mut target = 256;
    while ops.len() < edits {
        if rng.below(edits as u64 / 8 + 1) == 0 {
            target = 4 << rng.below(9);
        }
        if rng.below(edits as u64 / 6 + 1) == 0 {
            ops.push(Op::Grow);
        } else if rng.below(100) < if live.len() > target { 70 } else { 30 } && !live.is_empty() {
            let at = match order {
                0 => live.len() - 1,
                1 => 0,
                _ => rng.below(live.len() as u64) as usize,
            };
            ops.push(Op::Delete(live.remove(at)));
        } else {
            let h = match shape {
                0 => rng.next(),
                // Eight quotients at the start, long runs.
                1 => rng.below(8) << 61 | rng.next() >> 40,
                2 => hot[rng.below(12) as usize],
                // Few distinct bits right after the quotient, nested voids.
                _ => rng.below(32) << 59 | rng.below(4) << 52 | rng.next() >> 14,
            };
            live.push(h);
            ops.push(Op::Insert(h));
        }
    }
    Case {
        q,
        w,
        r,
        regime,
        permille,
        ops,
    }
}

fn failure(case: &Case, run: fn(&Case)) -> Option<String> {
    let caught = catch_unwind(AssertUnwindSafe(|| run(case))).err()?;
    let text = caught
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| caught.downcast_ref::<&str>().map(ToString::to_string))
        .unwrap_or_default();
    let (k, q, e) = AT.get();
    Some(format!("operation {k}, q={q}, epoch={e}: {text}"))
}

/// Panics with a shrunk history if `run` panics on `case`.
pub fn run_or_shrink(seed: u64, case: Case, run: fn(&Case)) {
    let Some(first) = failure(&case, run) else {
        return;
    };
    let mut best = case;
    let mut size = best.ops.len().div_ceil(2);
    let mut attempts = 0;
    while size > 0 && attempts < 4000 {
        let mut at = 0;
        let mut removed = false;
        while at < best.ops.len() && attempts < 4000 {
            let mut less = best.clone();
            less.ops.drain(at..(at + size).min(best.ops.len()));
            attempts += 1;
            if failure(&less, run).is_some() {
                best = less;
                removed = true;
            } else {
                at += size;
            }
        }
        if !removed || size > best.ops.len() {
            size /= 2;
        }
    }
    let last = failure(&best, run).unwrap_or_default();
    panic!("seed {seed} failed at {first}\nshrunk to {best:#x?}\nwhich fails at {last}");
}
