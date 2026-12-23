//! A simpler variant of growth, for comparison only.
//!
//! Tests compare the real operation with it slot by slot, benchmarks measure what
//! the difference is worth. A normal build of the crate contains none of this.

use super::ZenoFilter;
use crate::codec::{encode_entry, sacrifice, Split};
use crate::error::Error;
use crate::geometry::Geometry;
use crate::growth::{layout_slots, Plan};
use crate::runs::Entries;
use crate::storage::UNIT;
use crate::table::Table;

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
