//! Unstable hooks for this crate's own benchmarks and experiments.
//!
//! Exempt from semantic versioning. Enabled by the `internals` feature.

use crate::codec::payload_bits;
use crate::filter::baseline;
use crate::runs::Entries;
use crate::{Error, ZenoFilter};

/// What an insert does when the filter is full and cannot grow: settles all
/// deferred removes, and lets later ones do all their work at once until the
/// next growth step.
///
/// # Errors
///
/// [`Error::Corrupted`] if the stored data does not decode.
pub fn stop_deferring(filter: &mut ZenoFilter) -> Result<(), Error> {
    filter.stop_deferring()
}

/// [`ZenoFilter::remove_known_hash`] without deferring any work.
///
/// # Errors
///
/// As [`ZenoFilter::remove_known_hash`].
pub fn remove_eagerly(filter: &mut ZenoFilter, h: u64) -> Result<(), Error> {
    filter.stop_deferring()?;
    filter.remove_known_hash(h)
}

/// One growth step that builds a complete second table.
///
/// # Errors
///
/// As [`ZenoFilter::grow_one`].
pub fn grow_out_of_place(filter: &mut ZenoFilter) -> Result<(), Error> {
    baseline::grow_out_of_place(filter)
}

/// Whether the next insert would have to grow first.
#[must_use]
pub fn is_loaded(filter: &ZenoFilter) -> bool {
    filter.is_loaded()
}

/// Canonical slot, first slot and raw slot contents of every run, ascending.
#[must_use]
pub fn runs(filter: &ZenoFilter) -> Vec<(usize, usize, Vec<u64>)> {
    let table = filter.table();
    table
        .runs()
        .map(|r| {
            let slots = (r.start..=r.end).map(|p| table.get(p)).collect();
            (r.slot, r.start, slots)
        })
        .collect()
}

/// Slots of the longest stretch of runs without a free slot in between. Every
/// operation that lands in it takes time proportional to its length.
#[must_use]
pub fn longest_cluster(filter: &ZenoFilter) -> usize {
    let (mut longest, mut from, mut next) = (0, 0, 0);
    for run in filter.table().runs() {
        if run.start != next {
            from = run.start;
        }
        next = run.end + 1;
        longest = longest.max(next - from);
    }
    longest
}

/// Copies stored per number of remembered digest bits: index 0 counts voids,
/// index `m` entries with `m` bits left. A void is gone from the count as soon as
/// it is deleted, even while its markers still wait to be settled.
#[must_use]
pub fn remembered_bits(filter: &ZenoFilter) -> [u64; 33] {
    let table = filter.table();
    let mut out = [0; 33];
    let mut stored = 0;
    for run in table.runs() {
        for e in Entries::new(table, run.start, run.end) {
            out[payload_bits(e.code, table.w()) as usize] += e.count;
            stored += e.count;
        }
    }
    out[0] = filter.len().saturating_sub(stored);
    out
}
