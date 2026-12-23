//! Full structural validation, independent of the shortcuts used by lookups.

use crate::codec::{encode_entry, mid_code, Marks};
use crate::error::{InvariantError, InvariantKind};
use crate::geometry::Geometry;
use crate::runs::Entries;
use crate::storage::{SATURATED, UNIT};
use crate::table::{Run, Table};

/// Totals recomputed from the stored runs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Totals {
    /// Slots in use.
    pub used: u64,
    /// Slots in marker sections.
    pub marker_slots: u64,
    /// Entries and voids, before subtracting deferred deletes.
    pub tokens: u64,
    /// Deletes recorded but not settled.
    pub deferred: u64,
}

fn broken<T>(kind: InvariantKind, index: usize) -> Result<T, InvariantError> {
    Err(InvariantError::new(kind, index as u64))
}

/// Checks everything that can be checked without knowing the inserted digests.
pub(crate) fn check(table: &Table, geo: &Geometry) -> Result<Totals, InvariantError> {
    use InvariantKind as K;
    if !geo.is_consistent() || table.width != geo.w {
        return broken(K::Geometry, 0);
    }
    if let Err(k) = table.dir.check(table.width) {
        return broken(K::Directory, k);
    }
    if (table.dir.slots() as u64) < geo.n {
        return broken(K::Directory, table.dir.blocks());
    }
    let mut totals = Totals::default();
    let mut voids = Voids::default();
    // Run ends in physical order, paired with occupied slots in theirs.
    let (mut end_unit, mut end_bits) = (0, table.dir.ends(0));
    let mut next = 0;
    for u in 0..table.dir.units() {
        let reach = usize::saturating_sub(next, u * UNIT);
        if usize::from(table.dir.offset(u)) != reach.min(SATURATED.into()) {
            return broken(K::Offset, u);
        }
        let mut occupied = table.dir.occupied(u);
        while occupied != 0 {
            let slot = u * UNIT + occupied.trailing_zeros() as usize;
            occupied &= occupied - 1;
            while end_bits == 0 {
                end_unit += 1;
                if end_unit >= table.dir.units() {
                    return broken(K::RunCount, slot);
                }
                end_bits = table.dir.ends(end_unit);
            }
            let end = end_unit * UNIT + end_bits.trailing_zeros() as usize;
            end_bits &= end_bits - 1;
            let start = slot.max(next);
            if end < start {
                return broken(K::RunBounds, slot);
            }
            let quotient = if (slot as u64) < geo.n {
                geo.quotient_at(slot as u64)
            } else {
                None
            };
            let Some(i) = quotient else {
                return broken(K::Gap, slot);
            };
            let marks = check_run(table, Run { slot, start, end }, &mut totals)?;
            voids.visit(i, &marks)?;
            totals.tokens += marks.singles;
            next = end + 1;
        }
    }
    if end_bits != 0 || (end_unit + 1..table.dir.units()).any(|u| table.dir.ends(u) != 0) {
        return broken(K::RunCount, end_unit * UNIT);
    }
    if voids.open != 0 {
        return broken(K::Marker, geo.quotients() as usize);
    }
    totals.tokens += voids.closed;
    totals.deferred = voids.deferred;
    if totals.used != table.used {
        return broken(K::Count, table.used as usize);
    }
    Ok(totals)
}

/// Decodes one run and checks that it is ordered and canonically encoded.
fn check_run(table: &Table, run: Run, totals: &mut Totals) -> Result<Marks, InvariantError> {
    let bad = |at: usize| broken(InvariantKind::Encoding, at);
    let w = table.w();
    let same = |at: usize, slots: &[u32]| {
        slots
            .iter()
            .enumerate()
            .all(|(k, &v)| table.get(at + k) == u64::from(v))
    };
    let mut it = Entries::new(table, run.start, run.end);
    let mut last = None;
    for e in it.by_ref() {
        let buf = encode_entry(e.code, e.count, w);
        if last >= Some(e.code) || buf.as_slice().len() != e.len || !same(e.at, buf.as_slice()) {
            return bad(e.at);
        }
        debug_assert!(e.code < mid_code(w));
        last = Some(e.code);
        totals.tokens += e.count;
    }
    let at = it.at;
    let marks = it.marks();
    if it.broken {
        return bad(at);
    }
    let section = run.end + 1 - at;
    let buf = marks.encode(w);
    if buf.as_slice().len() != section || !same(at, buf.as_slice()) {
        return bad(at);
    }
    totals.used += (run.end + 1 - run.start) as u64;
    totals.marker_slots += section as u64;
    Ok(marks)
}

/// Left-to-right reconstruction of the void intervals.
#[derive(Default)]
struct Voids {
    /// Left ends still open, with multiplicity.
    stack: Vec<(u64, u64)>,
    open: u64,
    closed: u64,
    deferred: u64,
    next: u64,
}

impl Voids {
    fn visit(&mut self, i: u64, m: &Marks) -> Result<(), InvariantError> {
        let bad = broken(InvariantKind::Marker, i as usize);
        // Every quotient without a run has had all passing voids deleted.
        let skipped = self.open.saturating_mul(i - self.next);
        self.deferred = self.deferred.saturating_add(skipped);
        self.next = i + 1;
        if i & 1 == 1 {
            let mut left = m.ends;
            while left > 0 {
                let Some((start, count)) = self.stack.last_mut() else {
                    return bad;
                };
                let len = i + 1 - *start;
                if !len.is_power_of_two() || *start % len != 0 {
                    return bad;
                }
                let n = left.min(*count);
                *count -= n;
                left -= n;
                self.open -= n;
                self.closed += n;
                if *count == 0 {
                    self.stack.pop();
                }
            }
        }
        if m.inside > self.open || m.drops > m.ends {
            return bad;
        }
        let missing = self.open - m.inside;
        // Deletes use up singles, then ends, then inside counts.
        if m.drops > 0 && m.singles > 0 || missing > 0 && (m.drops != m.ends || m.singles > 0) {
            return bad;
        }
        self.deferred = self.deferred.saturating_add(m.drops + missing);
        if i & 1 == 0 && m.ends > 0 {
            self.stack.push((i, m.ends));
            self.open += m.ends;
        }
        Ok(())
    }
}
