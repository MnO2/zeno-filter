//! Long legal histories against both models.
//!
//! ```bash
//! cargo test --release --test soak -- --ignored
//! ```
//!
//! `ZENO_SOAK_CASES`, `ZENO_SOAK_EDITS`, `ZENO_SOAK_SEED` and
//! `ZENO_SOAK_THREADS` change the defaults of 100, 10000, 1 and 4.
mod support;
use std::sync::atomic::{AtomicU64, Ordering};
use support::soak::{random_case, replay, run_or_shrink, Case};
use support::Op;

fn histories(first: u64, cases: u64, edits: usize, threads: u64) {
    let next = AtomicU64::new(first);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| loop {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                if seed >= first + cases {
                    break;
                }
                run_or_shrink(seed, random_case(seed, edits), replay);
            });
        }
    });
}

#[test]
fn short_histories() {
    histories(1000, 24, 1500, 2);
}

#[test]
#[ignore = "nightly: 100 histories of 10000 edits"]
fn long_histories() {
    let var = |name: &str, default: u64| {
        std::env::var(name).map_or(default, |v| v.parse().expect("a number"))
    };
    let edits = var("ZENO_SOAK_EDITS", 10_000) as usize;
    let threads = var("ZENO_SOAK_THREADS", 4);
    histories(
        var("ZENO_SOAK_SEED", 1),
        var("ZENO_SOAK_CASES", 100),
        edits,
        threads,
    );
}

/// The report of a failing history names the few operations that matter.
#[test]
fn failures_shrink() {
    fn picky(case: &Case) {
        let grown = case.ops.iter().position(|op| *op == Op::Grow);
        let deleted = case.ops.iter().rposition(|op| matches!(op, Op::Delete(_)));
        assert!(!(grown.is_some() && grown < deleted), "delete after growth");
    }
    let mut case = random_case(3, 400);
    case.ops.insert(10, Op::Grow);
    let result = std::panic::catch_unwind(|| run_or_shrink(3, case, picky));
    let text = *result.unwrap_err().downcast::<String>().unwrap();
    let shrunk = text.split("shrunk to").nth(1).unwrap();
    assert_eq!(shrunk.matches("Grow").count(), 1, "{text}");
    assert_eq!(shrunk.matches("Delete").count(), 1, "{text}");
    assert_eq!(shrunk.matches("Insert").count(), 0, "{text}");
}
