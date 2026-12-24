//! Voids: entries that have no remembered bits left inside their slot.
//!
//! A void covers an aligned power-of-two interval of quotients. The runs only
//! record, per covered quotient, how many intervals of each kind touch it
//! ([`Marks`]); no list of intervals exists anywhere. The ends behave like nested
//! parentheses, which is enough to recover every interval.
//!
//! A delete touches one run ([`Marks::consume`]). Just before a doubling, or when
//! an insert needs room and the table cannot grow, [`clean_up`] settles all
//! outstanding deletes in two linear passes:
//!
//! 1. Right to left, matching parentheses on a stack. A quotient tells how many
//!    deletes happened there: its drop marks plus however far its inside count
//!    falls short of the open intervals. Closing an interval consumes one
//!    outstanding delete from within it, innermost first, or keeps the interval.
//!    Removing a consumed pair of parentheses leaves all others matched.
//! 2. Left to right, rewriting every inside count from the surviving ends.
//!
//! Open intervals are nested and have distinct lengths, so the stack never holds
//! more than [`STACK`] entries. Neither pass ever raises a count, and shorter
//! counts never need more slots, so cleaning up cannot run out of room. It fails
//! only on damaged runs, and looks for them before it writes.
//!
//! While the table cannot grow, [`remove_shortest`] deletes a void from all runs
//! it covers instead. Apart from finding the void it visits only runs whose marks
//! it lowers, so all such deletes together visit no run more often than voids
//! covered it.

use crate::codec::{mask, Marks};
use crate::error::Error;
use crate::geometry::Geometry;
use crate::runs::Entries;
use crate::table::{Place, Run, Table};

/// Nesting bound: one open interval length per quotient bit, plus one.
const STACK: usize = 42;

/// Reads the marker section of a run. Returns its first slot as well, or `None` if
/// the run does not decode.
pub(crate) fn read_marks(table: &Table, run: Run) -> Option<(usize, Marks)> {
    let mut it = Entries::new(table, run.start, run.end);
    it.by_ref().for_each(drop);
    let marks = it.marks();
    (!it.broken).then_some((it.at, marks))
}

/// Replaces the marker section of `run`, which starts at `at`. Returns the change
/// in marker slots.
///
/// # Errors
///
/// Only if the new section is longer and the table cannot be extended.
pub(crate) fn write_marks(
    table: &mut Table,
    run: Run,
    at: usize,
    marks: Marks,
) -> Result<i64, Error> {
    let new = marks.encode(table.w());
    let old = run.end + 1 - at;
    let place = Place {
        start: run.start,
        end: Some(run.end),
    };
    table.splice(run.slot, place, at, old, new.as_slice())?;
    Ok(new.as_slice().len() as i64 - old as i64)
}

/// What a clean-up did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Settled {
    /// Change in marker slots, never positive.
    pub marker_slots: i64,
    /// Deletes that found no void to consume. Zero for legal histories.
    pub unmatched: u64,
}

/// Open intervals sharing the right end `right`.
#[derive(Clone, Copy, Default)]
struct Open {
    right: u64,
    /// Intervals not closed yet.
    count: u64,
    /// Deletes inside them not matched yet.
    pending: u64,
}

struct Editor<'a> {
    table: &'a mut Table,
    geo: &'a Geometry,
    settled: Settled,
}

impl Editor<'_> {
    fn run(&self, slot: usize) -> Run {
        let Place { start, end } = self.table.find(slot);
        debug_assert!(end.is_some(), "no run at {slot}");
        Run {
            slot,
            start,
            end: end.unwrap_or(start),
        }
    }

    /// Marks of a run that is known to decode.
    fn marks(&self, slot: usize) -> Marks {
        let read = read_marks(self.table, self.run(slot));
        debug_assert!(read.is_some(), "malformed run at {slot}");
        read.map_or_else(Marks::default, |(_, marks)| marks)
    }

    /// Lowers marks in place. A run that does not decode is left as it is, so its
    /// digests keep answering "maybe".
    fn lower(&mut self, slot: usize, f: impl FnOnce(&mut Marks)) {
        let run = self.run(slot);
        let Some((at, old)) = read_marks(self.table, run) else {
            return;
        };
        let mut new = old;
        f(&mut new);
        if new != old {
            // Never longer than before, so no allocation is involved.
            match write_marks(self.table, run, at, new) {
                Ok(d) => self.settled.marker_slots += d,
                Err(_) => debug_assert!(false, "lowering marks needed room"),
            }
        }
    }

    fn lower_ends(&mut self, quotient: u64, by: u64) {
        let slot = self.geo.slot_of(quotient) as usize;
        self.lower(slot, |m| m.ends = m.ends.saturating_sub(by));
    }
}

/// Deletes the shortest void of more than one quotient that covers `quotient`
/// from all its runs. Requires exact marks and leaves them exact. Returns the
/// change in marker slots.
///
/// # Errors
///
/// [`Error::NoMatch`] if there is no such void, [`Error::Corrupted`] if a run
/// needed to find it does not decode. Nothing has changed then.
pub(crate) fn remove_shortest(
    table: &mut Table,
    geo: &Geometry,
    quotient: u64,
) -> Result<i64, Error> {
    let marks_at = |i: u64| {
        let slot = geo.slot_of(i) as usize;
        let Place { start, end } = table.find(slot);
        let Some(end) = end else {
            return Ok(Marks::default());
        };
        read_marks(table, Run { slot, start, end })
            .map(|(_, marks)| marks)
            .ok_or(Error::Corrupted)
    };
    let here = marks_at(quotient)?;
    let mut longer = here.ends + here.inside;
    // Blocks of 2^d quotients around it, until one is a void of its own.
    let mut d = 0;
    loop {
        d += 1;
        if d > u32::from(geo.q) {
            return Err(Error::NoMatch);
        }
        // The end of the block that no larger aligned interval shares, so that
        // everything longer passes through it.
        let block = quotient >> d;
        let probe = block << d | if block & 1 == 0 { mask(d) } else { 0 };
        let through = marks_at(probe)?.inside;
        if through < longer {
            break;
        }
        longer = through;
    }
    let first = quotient >> d << d;
    let last = first | mask(d);
    let mut ed = Editor {
        table,
        geo,
        settled: Settled::default(),
    };
    ed.lower_ends(first, 1);
    for i in first + 1..last {
        let slot = geo.slot_of(i) as usize;
        ed.lower(slot, |m| m.inside = m.inside.saturating_sub(1));
    }
    ed.lower_ends(last, 1);
    Ok(ed.settled.marker_slots)
}

/// Settles every deferred delete. Afterwards all marks are exact.
///
/// # Errors
///
/// [`Error::Corrupted`] if occupied slots and run ends do not pair up, or if a run
/// does not decode or belongs to no quotient. Nothing has changed then.
pub(crate) fn clean_up(table: &mut Table, geo: &Geometry) -> Result<Settled, Error> {
    for run in table.checked_runs()? {
        let run = run?;
        if geo.quotient_at(run.slot as u64).is_none() || read_marks(table, run).is_none() {
            return Err(Error::Corrupted);
        }
    }
    let mut ed = Editor {
        table,
        geo,
        settled: Settled::default(),
    };
    match_deletes(&mut ed);
    recount_inside(&mut ed);
    Ok(ed.settled)
}

/// Pass 1: right to left, removes consumed ends in pairs.
fn match_deletes(ed: &mut Editor<'_>) {
    let mut stack = [Open::default(); STACK];
    let mut depth = 0;
    let mut open = 0u64; // sum of `count` over the stack
    let mut previous = ed.geo.quotients();
    let mut below = ed.table.dir.slots();
    while let Some(slot) = ed.table.occupied_before(below) {
        below = slot;
        let Some(i) = ed.geo.quotient_at(slot as u64) else {
            debug_assert!(false, "run at a gap");
            continue;
        };
        let marks = ed.marks(slot);
        // Quotients without a run cannot have lost ends, so each of them saw
        // one delete per open interval.
        let gap = previous - i - 1;
        previous = i;
        if open > 0 && gap > 0 {
            let top = &mut stack[depth - 1].pending;
            *top = top.saturating_add(open.saturating_mul(gap));
        }
        let closing = if i & 1 == 0 { marks.ends.min(open) } else { 0 };
        let through = open - closing;
        let deletes = marks.drops + through.saturating_sub(marks.inside);
        if i & 1 == 1 && marks.ends > 0 && depth < STACK {
            stack[depth] = Open {
                right: i,
                count: marks.ends,
                pending: 0,
            };
            depth += 1;
            open += marks.ends;
        }
        if deletes > 0 {
            if marks.drops > 0 {
                ed.lower(slot, |m| m.drops = 0);
            }
            if depth > 0 {
                let top = &mut stack[depth - 1].pending;
                *top = top.saturating_add(deletes);
            } else {
                ed.settled.unmatched += deletes;
            }
        }
        let mut left = closing;
        let mut consumed = 0;
        while left > 0 {
            let top = &mut stack[depth - 1];
            let n = left.min(top.count);
            let hit = n.min(top.pending);
            left -= n;
            open -= n;
            top.count -= n;
            top.pending -= hit;
            let done = *top;
            if hit > 0 {
                consumed += hit;
                ed.lower_ends(done.right, hit);
            }
            if done.count == 0 {
                depth -= 1;
                if depth > 0 {
                    let outer = &mut stack[depth - 1].pending;
                    *outer = outer.saturating_add(done.pending);
                } else {
                    ed.settled.unmatched += done.pending;
                }
            }
        }
        if consumed > 0 {
            ed.lower_ends(i, consumed);
        }
    }
    debug_assert!(depth == 0 && open == 0, "unbalanced void ends");
}

/// Pass 2: left to right, sets every inside count to the open intervals.
fn recount_inside(ed: &mut Editor<'_>) {
    let mut open = 0u64;
    for u in 0..ed.table.dir.units() {
        let mut occupied = ed.table.dir.occupied(u);
        while occupied != 0 {
            let slot = u * crate::storage::UNIT + occupied.trailing_zeros() as usize;
            occupied &= occupied - 1;
            let marks = ed.marks(slot);
            if marks.is_empty() {
                continue;
            }
            let odd = ed.geo.quotient_at(slot as u64).is_some_and(|i| i & 1 == 1);
            if odd {
                open = open.saturating_sub(marks.ends);
            }
            if marks.inside != open {
                debug_assert!(open < marks.inside, "an inside count would grow");
                ed.lower(slot, |m| m.inside = m.inside.min(open));
            }
            if !odd {
                open += marks.ends;
            }
        }
    }
}
