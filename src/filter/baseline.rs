//! Simpler variants of growth and removal, for comparison only.
//!
//! Tests compare the real operations with these slot by slot, benchmarks measure
//! what the difference is worth. A normal build of the crate contains none of
//! this.

use super::ZenoFilter;
use crate::codec::{encode_entry, mask, sacrifice, Marks, Split};
use crate::error::Error;
use crate::geometry::Geometry;
use crate::growth::{layout_slots, Plan};
use crate::runs::Entries;
use crate::storage::UNIT;
use crate::table::{Place, Run, Table};
use crate::void::{read_marks, write_marks};

/// [`ZenoFilter::grow_one`], but builds the grown table next to the old one.
pub(crate) fn grow_out_of_place(f: &mut ZenoFilter) -> Result<(), Error> {
    let (new, plan) = f.plan_growth()?;
    let table = copy(&f.table, &f.geo, &new, &plan)?;
    f.peak_scratch = f.peak_scratch.max(f.table.dir.capacity_bytes() as u64);
    f.table = table;
    f.finish_growth(new, &plan);
    Ok(())
}

fn copy(table: &Table, old: &Geometry, new: &Geometry, plan: &Plan) -> Result<Table, Error> {
    let mut out = Table::new(layout_slots(new, plan.top as u64)?, new.w)?;
    let to = u32::from(new.w);
    let mut next = 0;
    let mut place = |out: &mut Table, slot: usize, slots: &[u64]| {
        if slots.is_empty() {
            return;
        }
        let start = slot.max(next);
        for (k, &v) in slots.iter().enumerate() {
            out.dir.set(start + k, v);
        }
        next = start + slots.len();
        let bits = out.dir.occupied(slot / UNIT);
        out.dir.set_occupied(slot / UNIT, bits | 1 << (slot % UNIT));
        out.put_end(next - 1, true);
        for u in slot / UNIT + 1..=(next - 1) / UNIT {
            out.put_offset(u, next - u * UNIT);
        }
    };
    for run in table.runs() {
        let i = old
            .quotient_at(run.slot as u64)
            .ok_or(Error::LayoutOverflow)?;
        if new.q == old.q {
            let all: Vec<u64> = (run.start..=run.end).map(|p| table.get(p)).collect();
            place(&mut out, new.slot_of(i) as usize, &all);
            continue;
        }
        let (mut lists, mut voids) = ([Vec::new(), Vec::new()], [0; 2]);
        let mut it = Entries::new(table, run.start, run.end);
        for e in it.by_ref() {
            match sacrifice(e.code, table.w(), to) {
                Split::Entry(d, code) => {
                    let buf = encode_entry(code, e.count, to);
                    lists[d].extend(buf.as_slice().iter().map(|&v| u64::from(v)));
                }
                Split::Void(d) => voids[d] += e.count,
            }
        }
        let marks = it.marks().split(i & 1 == 1, voids);
        for (d, list) in lists.iter_mut().enumerate() {
            let buf = marks[d].encode(to);
            list.extend(buf.as_slice().iter().map(|&v| u64::from(v)));
            place(&mut out, new.slot_of(2 * i + d as u64) as usize, list);
        }
    }
    out.used = plan.used as u64;
    Ok(out)
}

/// [`ZenoFilter::remove_known_hash`], but takes a void out of every quotient it
/// covers at once instead of deferring that to the next doubling. Must not be
/// mixed with deferred removes.
pub(crate) fn remove_eagerly(f: &mut ZenoFilter, h: u64) -> Result<(), Error> {
    f.remove_with(h, |f, run, at, marks| {
        if marks.singles > 0 {
            return f.remove_void(run, at, marks);
        }
        debug_assert!(f.deferred == 0);
        let change = remove_shortest(&mut f.table, &f.geo, f.geo.quotient(h))?;
        f.add_marker_slots(change);
        Ok(())
    })
}

/// Finds the shortest void covering quotient `i` and removes it. Requires exact
/// marks. Returns the change in marker slots.
fn remove_shortest(table: &mut Table, geo: &Geometry, i: u64) -> Result<i64, Error> {
    let marks_at = |j: u64| match run_of(table, geo, j) {
        Some(run) => read_marks(table, run).1,
        None => Marks::default(),
    };
    let here = marks_at(i);
    let mut longer = here.ends + here.inside;
    for d in 1..=u32::from(geo.q) {
        // The end of the 2^d block that no longer aligned interval shares:
        // everything longer passes through it.
        let block = i >> d;
        let probe = block << d | if block & 1 == 0 { mask(d) } else { 0 };
        let through = marks_at(probe).inside;
        if through < longer {
            let (first, last) = (block << d, block << d | mask(d));
            return lower_all(table, geo, first, last);
        }
        longer = through;
    }
    Err(Error::NoMatch)
}

/// Takes one void that covers exactly the quotients `first..=last` out of all
/// their runs.
fn lower_all(table: &mut Table, geo: &Geometry, first: u64, last: u64) -> Result<i64, Error> {
    let mut change = 0;
    for j in first..=last {
        let run = run_of(table, geo, j).ok_or(Error::Corrupted)?;
        let (at, mut marks) = read_marks(table, run);
        if j == first || j == last {
            marks.ends -= 1;
        } else {
            marks.inside -= 1;
        }
        // Never longer than before, so no allocation is involved.
        change += write_marks(table, run, at, marks)?;
    }
    Ok(change)
}

fn run_of(table: &Table, geo: &Geometry, quotient: u64) -> Option<Run> {
    let slot = geo.slot_of(quotient) as usize;
    let Place { start, end } = table.find(slot);
    end.map(|end| Run { slot, start, end })
}
