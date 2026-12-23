//! One growth step, in place.
//!
//! A step is split so that everything that can fail happens before anything is
//! overwritten:
//!
//! 1. [`plan`] reads the table once and computes the exact slots needed.
//! 2. [`prepare`] appends data blocks and, when slots get wider, re-lays out
//!    existing blocks one at a time. The table stays readable throughout; if an
//!    allocation fails the old geometry simply remains in force.
//! 3. [`commit`] moves the runs. It allocates nothing and cannot fail:
//!    * [`gather`] walks runs from the highest quotient down, rewrites each for
//!      the new geometry and packs the results against the top of the planned
//!      area. New canonical slots are never left of old ones and are written in
//!      the same descending order, so the occupied bits still to be read stay
//!      intact as well.
//!    * [`spread`] walks the packed runs upwards and drops each at its final
//!      position, rebuilding the unit offsets on the way.
//!
//! With `S(i)` the new slots of quotients `>= i`, `T` the top of the packed area and
//! `start(i)` the old first slot of run `i`, the plan guarantees
//! `start(i) + S(i) <= T` for all `i`, so gathering run `i` writes at or after its
//! own first slot and never into an unread one. It also guarantees that the final
//! layout ends at or before `T`, which gives `final start(i) + S(i) <= T`: when
//! spreading, no run is written past the position it is read from.

use crate::codec::{
    decode_entry, encode_entry, entry_len, mid_code, sacrifice, Marks, Split, MAX_MARK_SLOTS,
};
use crate::error::Error;
use crate::geometry::Geometry;
use crate::runs::Entries;
use crate::storage::{stride, Directory, UNIT};
use crate::table::{Run, Table};

/// Slots allocated past the canonical ones for displaced runs. Only a starting
/// point: the table appends more when a cluster needs them.
pub(crate) fn tail_slots(n: u64) -> u64 {
    // ceil(10 * sqrt(n))
    let x = 100 * n;
    let r = x.isqrt();
    r + u64::from(r * r < x)
}

/// Slots to allocate for a geometry, checked against the address space.
pub(crate) fn layout_slots(geo: &Geometry, needed: u64) -> Result<usize, Error> {
    let slots = needed.max(geo.n + tail_slots(geo.n));
    let units = slots.div_ceil(UNIT as u64);
    // Rounding up to whole data blocks adds less than a factor of two.
    units
        .checked_mul(2 * stride(geo.w) as u64)
        .filter(|&b| b <= isize::MAX as u64)
        .and_then(|_| usize::try_from(units * UNIT as u64).ok())
        .ok_or(Error::LayoutOverflow)
}

/// Exact consequences of a growth step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Plan {
    /// Lowest top of the packed area that makes the step possible.
    pub top: usize,
    /// Top that would also keep every rewritten run clear of its own source.
    pub clear_top: usize,
    /// Slots in use afterwards.
    pub used: usize,
    /// Marker slots afterwards.
    pub marker_slots: usize,
}

/// Longest list of alternating child segments in a run: two per remembered
/// length.
const SEGMENTS: usize = 64;

/// Slots moved through the stack at a time. Runs up to this length, which is
/// nearly all of them, are rewritten there as well.
const CHUNK: usize = 32;

/// Fixed-size working memory of a step.
struct Buffers {
    run: [u32; CHUNK],
    /// Rewritten entries and markers of both children.
    out: [[u32; CHUNK + MAX_MARK_SLOTS]; 2],
}

/// Sizes of both children of one run.
#[derive(Clone, Copy, Debug, Default)]
struct Children {
    /// Slots of the entries of each child.
    entries: [usize; 2],
    marks: [Marks; 2],
    /// Slots of each child's marker section.
    marker_len: [usize; 2],
}

impl Children {
    fn len(&self, d: usize) -> usize {
        self.entries[d] + self.marker_len[d]
    }
}

/// What doubling does to a run, without writing anything.
fn survey(table: &Table, run: Run, odd: bool, to: u32) -> Children {
    let w = table.w();
    let mut out = Children::default();
    let mut voids = [0u64; 2];
    let mut it = Entries::new(table, run.start, run.end);
    for e in it.by_ref() {
        match sacrifice(e.code, w, to) {
            Split::Entry(d, _) => out.entries[d] += entry_len(e.count, to),
            Split::Void(d) => voids[d] += e.count,
        }
    }
    let marks = it.marks();
    debug_assert!(!it.broken);
    if voids != [0; 2] || !marks.is_empty() {
        out.marks = marks.split(odd, voids);
        out.marker_len = out.marks.map(|m| m.encode(to).as_slice().len());
    }
    out
}

/// Computes the slots a step to `new` needs. Marks must be exact if the step
/// ends a period.
pub(crate) fn plan(table: &Table, old: &Geometry, new: &Geometry) -> Plan {
    let doubling = new.q != old.q;
    let to = u32::from(new.w);
    let mut p = Plan::default();
    let mut next = 0; // end of the final layout so far
                      // Largest distance by which an old run is ahead of the new slots before it,
                      // measured at its start and after its end.
    let (mut lead, mut clear) = (0usize, 0usize);
    let mut place = |slot: usize, len: usize| {
        if len > 0 {
            next = slot.max(next) + len;
        }
    };
    for run in table.runs() {
        lead = lead.max(run.start.saturating_sub(p.used));
        clear = clear.max((run.end + 1).saturating_sub(p.used));
        let Some(i) = old.quotient_at(run.slot as u64) else {
            debug_assert!(false, "run at a gap");
            continue;
        };
        if doubling {
            let kids = survey(table, run, i & 1 == 1, to);
            for d in 0..2 {
                place(new.slot_of(2 * i + d as u64) as usize, kids.len(d));
                p.used += kids.len(d);
                p.marker_slots += kids.marker_len[d];
            }
        } else {
            let len = run.end + 1 - run.start;
            place(new.slot_of(i) as usize, len);
            p.used += len;
        }
    }
    p.top = next.max(p.used + lead);
    p.clear_top = p.top.max(p.used + clear);
    p
}

/// Acquires everything `commit` needs. Returns the largest number of bytes that
/// existed in two layouts at once.
///
/// # Errors
///
/// Allocation or layout limits. The table still holds the same runs at the same
/// slots; blocks already laid out for wider slots stay that way and are reused
/// by the next attempt.
pub(crate) fn prepare(table: &mut Table, new: &Geometry, plan: &Plan) -> Result<usize, Error> {
    let slots = layout_slots(new, plan.top as u64)?;
    let before = table.dir.blocks();
    table.dir.extend_to(slots / UNIT, new.w)?;
    let mut scratch = 0;
    if new.w != table.width {
        for k in 0..before {
            match table.dir.widen_block(k, new.w) {
                Ok(n) => scratch = scratch.max(n),
                Err(e) => {
                    table.dir.truncate(before);
                    return Err(e);
                }
            }
        }
    }
    Ok(scratch)
}

/// Rewrites the table for `new`. Requires a successful `prepare` with the plan
/// of exactly this step.
pub(crate) fn commit(table: &mut Table, old: &Geometry, new: &Geometry, plan: &Plan) {
    // Use spare slots that exist anyway to avoid reordering long runs in place.
    let top = plan.clear_top.min(table.dir.slots());
    let bottom = gather(table, old, new, top);
    debug_assert_eq!(top - bottom, plan.used);
    table.width = new.w;
    let end = spread(table, bottom);
    debug_assert!(end <= top);
    table.used = plan.used as u64;
}

/// Collects bits written in monotone order into whole words. Each word written
/// must be zero in storage beforehand.
struct BitsOut {
    unit: usize,
    bits: u64,
    store: fn(&mut Directory, usize, u64),
}

impl BitsOut {
    fn new(store: fn(&mut Directory, usize, u64)) -> Self {
        Self {
            unit: 0,
            bits: 0,
            store,
        }
    }

    #[inline]
    fn set(&mut self, dir: &mut Directory, p: usize) {
        if p / UNIT != self.unit {
            self.flush(dir);
            self.unit = p / UNIT;
        }
        self.bits |= 1 << (p % UNIT);
    }

    fn flush(&mut self, dir: &mut Directory) {
        if self.bits != 0 {
            (self.store)(dir, self.unit, self.bits);
            self.bits = 0;
        }
    }
}

/// Takes run ends out of storage, highest first, one word at a time.
struct EndsDown {
    unit: usize,
    bits: u64,
}

impl EndsDown {
    #[inline]
    fn next(&mut self, dir: &mut Directory) -> Option<usize> {
        while self.bits == 0 {
            if self.unit == 0 {
                return None;
            }
            self.unit -= 1;
            self.bits = dir.ends(self.unit);
            if self.bits != 0 {
                dir.set_ends(self.unit, 0);
            }
        }
        let lane = 63 - self.bits.leading_zeros() as usize;
        self.bits ^= 1 << lane;
        Some(self.unit * UNIT + lane)
    }
}

/// Bitmaps of the packed area under construction.
struct Packed {
    occupied: BitsOut,
    ends: BitsOut,
}

impl Packed {
    /// Records a rewritten run at canonical slot `slot` that ends before
    /// `limit`.
    #[inline]
    fn close_run(&mut self, dir: &mut Directory, slot: usize, limit: usize) {
        self.occupied.set(dir, slot);
        self.ends.set(dir, limit - 1);
    }
}

/// Packs the rewritten runs against `top`, highest quotient first. Returns the
/// first slot of the packed area.
///
/// Words of both bitmaps are taken out of storage when the walk first reaches
/// them. At that moment they hold old bits only: rewritten runs have canonical
/// slots no lower than their old ones and lie after every run still unread.
fn gather(table: &mut Table, old: &Geometry, new: &Geometry, top: usize) -> usize {
    let doubling = new.q != old.q;
    let mut buf = Buffers {
        run: [0; CHUNK],
        out: [[0; CHUNK + MAX_MARK_SLOTS]; 2],
    };
    let mut packed = Packed {
        occupied: BitsOut::new(Directory::set_occupied),
        ends: BitsOut::new(Directory::set_ends),
    };
    let mut ends = EndsDown {
        unit: table.dir.units(),
        bits: 0,
    };
    let mut write = top;
    let mut end = ends.next(&mut table.dir);
    for u in (0..table.dir.units()).rev() {
        let mut occupied = table.dir.occupied(u);
        if occupied == 0 {
            continue;
        }
        table.dir.set_occupied(u, 0);
        while occupied != 0 {
            let lane = 63 - occupied.leading_zeros() as usize;
            occupied ^= 1 << lane;
            let slot = u * UNIT + lane;
            let (Some(last), Some(i)) = (end, old.quotient_at(slot as u64)) else {
                debug_assert!(false, "occupied bits and run ends disagree");
                break;
            };
            end = ends.next(&mut table.dir);
            let run = Run {
                slot,
                start: end.map_or(slot, |e| slot.max(e + 1)),
                end: last,
            };
            let len = last + 1 - run.start;
            if !doubling {
                write -= len;
                move_up(table, &mut buf.run, run.start, write, len);
                packed.close_run(&mut table.dir, new.slot_of(i) as usize, write + len);
                continue;
            }
            let lens = if len <= CHUNK {
                double_short_run(table, &mut buf, run, i & 1 == 1, new, write)
            } else {
                double_long_run(table, &mut buf, run, i & 1 == 1, new, write)
            };
            for d in [1, 0] {
                if lens[d] > 0 {
                    let slot = new.slot_of(2 * i + d as u64) as usize;
                    packed.close_run(&mut table.dir, slot, write);
                    write -= lens[d];
                }
            }
        }
    }
    packed.occupied.flush(&mut table.dir);
    packed.ends.flush(&mut table.dir);
    write
}

/// Rewrites a run that fits the buffers, placing its children right below
/// `write`. Returns their lengths.
fn double_short_run(
    table: &mut Table,
    buf: &mut Buffers,
    run: Run,
    odd: bool,
    new: &Geometry,
    write: usize,
) -> [usize; 2] {
    let (w, to) = (table.w(), u32::from(new.w));
    let slots = &mut buf.run[..=run.end - run.start];
    table.dir.read(run.start, w, slots);
    let last = slots.len() - 1;
    let get = |k: usize| u64::from(slots[k]);
    let mut lens = [0; 2];
    let mut voids = [0; 2];
    let mut marks = Marks::default();
    let mut at = 0;
    while at <= last {
        let code = get(at);
        if code >= mid_code(w) {
            let got = Marks::decode(get, at, last, w);
            debug_assert!(got.is_some(), "malformed marker section");
            marks = got.unwrap_or_default();
            break;
        }
        let entry = decode_entry(get, at, last, w);
        debug_assert!(entry.is_some(), "malformed entry");
        let (count, len) = entry.unwrap_or((1, 1));
        at += len;
        match sacrifice(code, w, to) {
            Split::Void(d) => voids[d] += count,
            Split::Entry(d, code) if count == 1 => {
                buf.out[d][lens[d]] = code as u32;
                lens[d] += 1;
            }
            Split::Entry(d, code) => {
                append(
                    &mut buf.out[d],
                    &mut lens[d],
                    encode_entry(code, count, to).as_slice(),
                );
            }
        }
    }
    if voids != [0; 2] || !marks.is_empty() {
        for (d, m) in marks.split(odd, voids).into_iter().enumerate() {
            append(&mut buf.out[d], &mut lens[d], m.encode(to).as_slice());
        }
    }
    let second = write - lens[1];
    table.dir.write(second, &buf.out[1][..lens[1]]);
    table.dir.write(second - lens[0], &buf.out[0][..lens[0]]);
    lens
}

fn append(out: &mut [u32], len: &mut usize, slots: &[u32]) {
    out[*len..*len + slots.len()].copy_from_slice(slots);
    *len += slots.len();
}

/// As [`double_short_run`] for runs of any length.
fn double_long_run(
    table: &mut Table,
    buf: &mut Buffers,
    run: Run,
    odd: bool,
    new: &Geometry,
    write: usize,
) -> [usize; 2] {
    let to = u32::from(new.w);
    let kids = survey(table, run, odd, to);
    let second = write - kids.len(1);
    let first = second - kids.len(0);
    if first > run.end {
        distribute(table, run, to, [first, second]);
    } else {
        // The packed area has caught up with this run, which takes one run
        // holding a large share of the table.
        let split = partition(table, run, to);
        debug_assert_eq!(split, kids.entries[0]);
        move_up(
            table,
            &mut buf.run,
            run.start + split,
            second,
            kids.entries[1],
        );
        move_up(table, &mut buf.run, run.start, first, kids.entries[0]);
    }
    for (d, base) in [first, second].into_iter().enumerate() {
        let marks = kids.marks[d].encode(to);
        table.dir.write(base + kids.entries[d], marks.as_slice());
    }
    [kids.len(0), kids.len(1)]
}

/// Copies the rewritten entries of `run` to two disjoint areas after it.
fn distribute(table: &mut Table, run: Run, to: u32, mut at: [usize; 2]) {
    let w = table.w();
    let mut from = run.start;
    while let Some(e) = Entries::new(table, from, run.end).next() {
        from += e.len;
        if let Split::Entry(d, code) = sacrifice(e.code, w, to) {
            at[d] = put_entry(table, at[d], code, e.count, to);
        }
    }
}

#[inline]
fn put_entry(table: &mut Table, at: usize, code: u64, count: u64, w: u32) -> usize {
    if count == 1 {
        table.dir.set(at, code);
        return at + 1;
    }
    let buf = encode_entry(code, count, w);
    table.dir.write(at, buf.as_slice());
    at + buf.as_slice().len()
}

#[cfg(test)]
thread_local! {
    /// Times the in-place reordering ran on this thread.
    pub(crate) static PARTITIONS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Rewrites the entries of `run` where they are and reorders them so that all
/// entries of the first child precede those of the second. Returns the slots of
/// the first child. Needs no scratch: entries never get longer, and there are at
/// most two segments per remembered length to rotate into place.
fn partition(table: &mut Table, run: Run, to: u32) -> usize {
    #[cfg(test)]
    PARTITIONS.set(PARTITIONS.get() + 1);
    let w = table.w();
    // Alternating segments, starting with the first child; each entry is the
    // end of a segment relative to the run.
    let mut segments = [0usize; SEGMENTS];
    let mut n = 0;
    let (mut from, mut at) = (run.start, run.start);
    while let Some(e) = Entries::new(table, from, run.end).next() {
        from += e.len;
        if let Split::Entry(d, code) = sacrifice(e.code, w, to) {
            at = put_entry(table, at, code, e.count, to);
            debug_assert!(at <= from);
            while n % 2 != d {
                n += 1;
                segments[n] = segments[n - 1];
            }
            segments[n] = at - run.start;
        }
    }
    let mut split = segments[0];
    for k in (2..=n).step_by(2) {
        // [.. split][second child .. segments[k-1]][first child .. segments[k]]
        let (mid, end) = (segments[k - 1], segments[k]);
        rotate(table, run.start + split, run.start + mid, run.start + end);
        split += end - mid;
    }
    split
}

/// Swaps the adjacent ranges `lo..mid` and `mid..hi` by three reversals.
fn rotate(table: &mut Table, lo: usize, mid: usize, hi: usize) {
    if lo == mid || mid == hi {
        return;
    }
    for (a, b) in [(lo, mid), (mid, hi), (lo, hi)] {
        for k in 0..(b - a) / 2 {
            let (x, y) = (table.dir.raw(a + k), table.dir.raw(b - 1 - k));
            table.dir.set(a + k, y);
            table.dir.set(b - 1 - k, x);
        }
    }
}

/// Copies `len` slots to an equal or higher position.
fn move_up(table: &mut Table, buf: &mut [u32; CHUNK], from: usize, to: usize, mut len: usize) {
    debug_assert!(from <= to);
    if from == to {
        return;
    }
    while len > 0 {
        let n = len.min(CHUNK);
        len -= n;
        table.dir.read(from + len, 32, &mut buf[..n]);
        table.dir.write(to + len, &buf[..n]);
    }
}

/// Copies `len` slots to a lower position.
fn move_down(table: &mut Table, buf: &mut [u32; CHUNK], from: usize, to: usize, len: usize) {
    for done in (0..len).step_by(CHUNK) {
        let n = (len - done).min(CHUNK);
        table.dir.read(from + done, 32, &mut buf[..n]);
        table.dir.write(to + done, &buf[..n]);
    }
}

/// Drops the runs packed from `read` on at their final positions, lowest first,
/// and rebuilds every offset. Returns the slot after the last run.
///
/// Final ends never lie after the packed ones, so a word of run ends has been
/// taken out of storage by the time the first new bit goes into it.
fn spread(table: &mut Table, mut read: usize) -> usize {
    let mut buf = [0; CHUNK];
    let mut ends = BitsOut::new(Directory::set_ends);
    let (mut unit, mut bits) = (read / UNIT, 0);
    if unit < table.dir.units() {
        bits = table.dir.ends(unit);
        table.dir.set_ends(unit, 0);
    }
    let mut next = 0;
    for u in 0..table.dir.units() {
        let reach = usize::saturating_sub(next, u * UNIT);
        table
            .dir
            .set_offset(u, reach.min(usize::from(u8::MAX)) as u8);
        let mut occupied = table.dir.occupied(u);
        while occupied != 0 {
            let slot = u * UNIT + occupied.trailing_zeros() as usize;
            occupied &= occupied - 1;
            while bits == 0 {
                unit += 1;
                bits = table.dir.ends(unit);
                table.dir.set_ends(unit, 0);
            }
            let end = unit * UNIT + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let start = slot.max(next);
            debug_assert!(start <= read);
            let len = end + 1 - read;
            if start != read {
                move_down(table, &mut buf, read, start, len);
            }
            next = start + len;
            ends.set(&mut table.dir, next - 1);
            read = end + 1;
        }
    }
    ends.flush(&mut table.dir);
    next
}

/// Comparison baseline: builds the grown table next to the old one.
#[cfg(any(test, feature = "internals"))]
pub(crate) fn copy_out_of_place(
    table: &Table,
    old: &Geometry,
    new: &Geometry,
    plan: &Plan,
) -> Result<Table, Error> {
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
            out.dir.set_offset(u, (next - u * UNIT).min(255) as u8);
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
        let kids = survey(table, run, i & 1 == 1, to);
        let mut lists = [Vec::new(), Vec::new()];
        for e in Entries::new(table, run.start, run.end) {
            if let Split::Entry(d, code) = sacrifice(e.code, table.w(), to) {
                let buf = encode_entry(code, e.count, to);
                lists[d].extend(buf.as_slice().iter().map(|&v| u64::from(v)));
            }
        }
        for (d, list) in lists.iter_mut().enumerate() {
            let buf = kids.marks[d].encode(to);
            list.extend(buf.as_slice().iter().map(|&v| u64::from(v)));
            place(&mut out, new.slot_of(2 * i + d as u64) as usize, list);
        }
    }
    out.used = plan.used as u64;
    Ok(out)
}
