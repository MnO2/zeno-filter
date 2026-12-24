//! Expandable approximate-membership filter that grows in place by fractional
//! steps.
//!
//! A [`ZenoFilter`] stores a multiset of 64-bit digests in a few bits each. It
//! answers "definitely not present" or "maybe", which saves lookups in an
//! expensive store for keys that are not there.
//!
//! ```rust
//! use zeno_filter::{Config, ZenoFilter};
//! let mut f = ZenoFilter::new(Config::new(8, 8, 4))?;
//! let digest = 0x91ab_f37d_1020_0042;
//! f.insert_hash(digest)?;
//! f.grow_one()?;
//! f.insert_hash(digest)?;
//! f.remove_known_hash(digest)?;
//! assert_eq!(f.len(), 1);
//! assert!(f.may_contain_hash(digest));
//! # Ok::<(), zeno_filter::Error>(())
//! ```
//!
//! # Contract
//!
//! As long as the caller keeps the rules below, a digest that was inserted more
//! often than removed always answers `true`, whatever growth happened in
//! between.
//!
//! * **Digests are complete and evenly distributed**, and always come from the
//!   same hash function and seed. The filter does not hash. Skewed digests cost
//!   time, never correctness.
//! * **Every insert counts**, also when the filter already answers `true`. An
//!   insert that is skipped for that reason is missing later.
//! * **Only digests known to be present are removed.** A positive answer is not
//!   enough: removing a digest that was never inserted may take away the entry of
//!   another one. That cannot corrupt the structure, but the guarantee above ends.
//!
//! After the last copy of a digest is removed, it may still answer `true`.
//!
//! # Growth
//!
//! An insert that finds the load threshold reached first grows the table, by a
//! factor of `2^(1/growth_steps)`. The step rewrites the table inside its own
//! memory. Beyond the memory of the grown table it needs at most a second copy of
//! one data block, about the square root of the table, or of the block directory.
//! It is synchronous and takes time linear in the table.
//!
//! Each doubling moves one remembered digest bit of every entry into its
//! position, so the false-positive rate rises with the number of doublings.
//! [`Regime::Widening`] gives newer entries more bits.
//!
//! An entry starts with `slot_bits - 1` bits. Once doublings have used them up, it
//! matches everything at its position, and every further doubling doubles the
//! number of adjacent positions it covers, at the cost of one marker in each.
//! Such stretches hold more slots than positions. The longest cluster grows with
//! them, even if the digests are perfectly distributed, and with it the time to
//! insert and remove. Lookups follow once entries sit more than about 65,000 slots
//! away from their position. Prefer `slot_bits` above the expected number of
//! doublings. Widening does not help here, because the oldest entries keep the
//! width they were born with.
//!
//! # Errors
//!
//! An operation that returns an [`Error`] has changed neither
//! [`len`](ZenoFilter::len) nor the answer for any digest still present. A growth
//! step checks all limits and allocations before it moves the first slot.
//!
//! # Not provided
//!
//! Keys, values, exact counts, shrinking, persistence, and interior concurrency.
//! Wrap the filter in a lock to share it.
#![forbid(unsafe_code)]
#![deny(missing_docs)]

#[cfg(not(target_pointer_width = "64"))]
compile_error!("zeno-filter supports 64-bit targets only");

mod check;
mod codec;
mod config;
mod error;
mod filter;
mod geometry;
mod growth;
#[cfg(any(test, feature = "internals"))]
#[doc(hidden)]
pub mod internals;
mod rank_select;
#[cfg(test)]
#[path = "../tests/support/rng.rs"]
mod rng;
mod runs;
mod schedule;
mod storage;
mod table;
mod void;

pub use config::{Config, ConfigError, Regime};
pub use error::{Error, InvariantError, InvariantKind};
pub use filter::{Stats, ZenoFilter};

/// Runs the examples of both READMEs as documentation tests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
#[doc = include_str!("../README.zh-TW.md")]
struct Readme;
