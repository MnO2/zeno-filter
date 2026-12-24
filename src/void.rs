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
//! 1. [`match_deletes`], right to left, matching parentheses on a stack. A quotient
//!    tells how many deletes happened there: its drop marks plus however far its
//!    inside count falls short of the open intervals. Closing an interval consumes
//!    one outstanding delete from within it, innermost first, or keeps the
//!    interval. Removing a consumed pair of parentheses leaves all others matched.
//!    Only end counts change, and where they are stored, so nothing moves and the
//!    stack can remember where the right ends are.
//! 2. [`recount_inside`], left to right, rewriting every inside count from the
//!    surviving ends and moving the runs down over the slots that are no longer
//!    needed. This is how a growth step ends, too.
//!
//! Open intervals are nested and have distinct lengths, so the stack never holds
//! more than [`STACK`] entries. In the end no count is higher than before, and lower
//! counts never need more slots, so cleaning up cannot run out of room. It fails
//! only on damaged runs, and looks for them before it writes.
//!
//! While the table cannot grow, [`remove_shortest`] deletes a void from all runs
//! it covers instead. Apart from finding the void it visits only runs whose marks
//! it lowers, so all such deletes together visit no run more often than voids
//! covered it.

use crate::codec::{lower_ends, mask, Marks, MAX_MARK_SLOTS};
use crate::error::Error;
use crate::geometry::Geometry;
use crate::growth::spread;
use crate::runs::Entries;
use crate::table::{Place, Run, RunsDown, Table};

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

/// Open intervals with the same right end.
#[derive(Clone, Copy, Default)]
struct Open {
    /// First and last slot of the marker section there.
    section: (usize, usize),
    /// Intervals not closed yet.
    count: u64,
    /// Deletes inside them not matched yet.
    pending: u64,
}

/// Lowers marks of the run at `slot`, which exists, and closes the gap. A run that
/// does not decode is left as it is, so its digests keep answering "maybe". Returns
/// the change in marker slots.
fn lower(table: &mut Table, slot: usize, f: impl FnOnce(&mut Marks)) -> i64 {
    let Place { start, end } = table.find(slot);
    debug_assert!(end.is_some(), "no run at {slot}");
    let run = Run {
        slot,
        start,
        end: end.unwrap_or(start),
    };
    let Some((at, old)) = read_marks(table, run) else {
        return 0;
    };
    let mut new = old;
    f(&mut new);
    if new == old {
        return 0;
    }
    // Never longer than before, so no allocation is involved.
    let change = write_marks(table, run, at, new);
    debug_assert!(change.is_ok(), "lowering marks needed room");
    change.unwrap_or(0)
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
    let mut change = 0;
    for i in first..=last {
        change += lower(table, geo.slot_of(i) as usize, |m| {
            let count = if i == first || i == last {
                &mut m.ends
            } else {
                &mut m.inside
            };
            *count = count.saturating_sub(1);
        });
    }
    Ok(change)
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
    let unmatched = match_deletes(table, geo);
    let used = table.used;
    recount_inside(table, geo);
    Ok(Settled {
        marker_slots: table.used as i64 - used as i64,
        unmatched,
    })
}

/// Takes `by` off the end count in the marker section `at..=end`, in place.
fn cut_ends(table: &mut Table, (at, end): (usize, usize), by: u64) {
    let w = table.w();
    let mut slots = [0; MAX_MARK_SLOTS];
    let section = &mut slots[..=end - at];
    table.dir.read(at, w, section);
    let marks = Marks::decode(|k| u64::from(section[k]), 0, end - at, w);
    debug_assert!(marks.is_some_and(|m| m.ends >= by), "ends cut twice");
    if let Some(ends) = marks.and_then(|m| m.ends.checked_sub(by)) {
        lower_ends(section, ends, w);
        table.dir.write(at, section);
    }
}

/// Pass 1: right to left, takes consumed voids off both their ends. Every run keeps
/// its slots, and inside counts may be too high afterwards. Returns the number of
/// deletes that found no void.
fn match_deletes(table: &mut Table, geo: &Geometry) -> u64 {
    let mut stack = [Open::default(); STACK];
    let mut depth = 0;
    let mut open = 0u64; // sum of `count` over the stack
    let mut unmatched = 0;
    let mut previous = geo.quotients();
    let mut runs = RunsDown::new(table);
    while let Some(run) = runs.next(table) {
        let i = geo.quotient_at(run.slot as u64);
        let (Some(i), Some((at, marks))) = (i, read_marks(table, run)) else {
            debug_assert!(false, "every run has been checked");
            continue;
        };
        let section = (at, run.end);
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
                section,
                count: marks.ends,
                pending: 0,
            };
            depth += 1;
            open += marks.ends;
        }
        if deletes > 0 {
            if depth > 0 {
                let top = &mut stack[depth - 1].pending;
                *top = top.saturating_add(deletes);
            } else {
                unmatched += deletes;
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
                cut_ends(table, done.section, hit);
            }
            if done.count == 0 {
                depth -= 1;
                if depth > 0 {
                    let outer = &mut stack[depth - 1].pending;
                    *outer = outer.saturating_add(done.pending);
                } else {
                    unmatched += done.pending;
                }
            }
        }
        if consumed > 0 {
            cut_ends(table, section, consumed);
        }
    }
    debug_assert!(depth == 0 && open == 0, "unbalanced void ends");
    unmatched
}

/// Pass 2: left to right, sets every inside count to the open intervals, forgets the
/// drops and closes all gaps.
fn recount_inside(table: &mut Table, geo: &Geometry) {
    let w = table.w();
    let (mut open, mut freed) = (0u64, 0);
    spread(table, 0, |table, run| {
        let (at, mut marks) = read_marks(table, run)?;
        if at > run.end {
            // No section. One that has come down to no marks still takes slots.
            return None;
        }
        let odd = geo.quotient_at(run.slot as u64).is_some_and(|i| i & 1 == 1);
        if odd {
            open = open.saturating_sub(marks.ends);
        }
        debug_assert!(open <= marks.inside, "an inside count would grow");
        marks.inside = marks.inside.min(open);
        marks.drops = 0;
        if !odd {
            open += marks.ends;
        }
        let new = marks.encode(w);
        freed += (run.end + 1 - at - new.as_slice().len()) as u64;
        Some((at, new))
    });
    table.used -= freed;
}
