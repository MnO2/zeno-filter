//! The rank-and-select quotient filter: runs over packed slots.
//!
//! The `j`-th occupied canonical slot owns the run closed by the `j`-th run-end
//! bit. A run starts at its canonical slot or right after the previous run,
//! whichever is later, and there is no wraparound. Each unit stores how far runs
//! from earlier units reach into it, so a lookup never starts more than one
//! unit away unless that offset is saturated.
//!
//! A slot is free exactly if all runs whose canonical slot does not exceed it
//! end before it.

use crate::codec::{mask, SlotBuf, MAX_MARK_SLOTS};
use crate::error::Error;
use crate::rank_select::select;
use crate::storage::{Directory, CHUNK, SATURATED, UNIT};

#[cfg(test)]
thread_local! {
    /// Times a slot was opened or closed on this thread, which shifts the rest of
    /// its cluster.
    pub(crate) static SHIFTS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Packed runs without any notion of geometry or digests.
pub(crate) struct Table {
    pub dir: Directory,
    /// Logical slot width. Blocks may already be laid out for wider slots.
    pub width: u8,
    /// Physical slots in use.
    pub used: u64,
}

impl Table {
    pub fn new(slots: usize, width: u8) -> Result<Self, Error> {
        let mut dir = Directory::new();
        dir.extend_to(slots.div_ceil(UNIT), width)?;
        Ok(Self {
            dir,
            width,
            used: 0,
        })
    }

    #[inline]
    pub fn w(&self) -> u32 {
        u32::from(self.width)
    }

    #[inline]
    pub fn get(&self, s: usize) -> u64 {
        self.dir.get(s, self.w())
    }

    /// Slots of unit `u` onward claimed by runs of earlier units, given the
    /// stored offset.
    #[inline]
    fn widen_offset(&self, u: usize, stored: u16) -> usize {
        if stored == SATURATED {
            self.true_offset(u)
        } else {
            usize::from(stored)
        }
    }

    /// Recomputes a saturated offset from the nearest exact one before it.
    /// Unit 0 is always exact because nothing precedes it.
    #[cold]
    fn true_offset(&self, u: usize) -> usize {
        let mut v = u - 1;
        while self.dir.offset(v) == SATURATED {
            v -= 1;
        }
        let mut next = v * UNIT + usize::from(self.dir.offset(v));
        for v in v..u {
            let runs = self.dir.occupied(v).count_ones();
            if runs > 0 {
                next = Ends::from(self, next).nth(self, runs) + 1;
            }
        }
        next.saturating_sub(u * UNIT)
    }

    /// Where the run of canonical slot `s` is, or would be.
    #[inline]
    pub fn find(&self, s: usize) -> Place {
        let (u, lane) = (s / UNIT, (s % UNIT) as u32);
        let (stored, occupied) = self.dir.head(u);
        let base = u * UNIT + self.widen_offset(u, stored);
        let earlier = (occupied & mask(lane)).count_ones();
        let mut ends = Ends::from(self, base);
        let mut start = base;
        if earlier > 0 {
            start = ends.nth(self, earlier) + 1;
        }
        let end = (occupied >> lane & 1 == 1).then(|| ends.nth(self, 1));
        Place {
            start: start.max(s),
            end,
        }
    }

    /// First slot at or after `f` that no run claims, given that all runs of
    /// canonical slots up to `s` end before `f`. With `shiftable`, instead the
    /// first slot where the run after it, if any, sits at its canonical slot.
    ///
    /// Every run that starts later but reaches the current frontier pushes it to
    /// its own end. May return a slot just past the allocation.
    fn frontier_from(&self, s: usize, mut f: usize, shiftable: bool) -> usize {
        let last_unit = self.dir.units();
        let mut unit = s / UNIT;
        let mut occupied = self.dir.occupied(unit) & !mask((s % UNIT) as u32 + 1);
        let mut ends = Ends::from(self, f);
        loop {
            // Runs whose canonical slot the frontier has reached.
            let limit = f - usize::from(shiftable);
            let mut runs = 0;
            while unit < limit / UNIT {
                runs += occupied.count_ones();
                unit += 1;
                if unit >= last_unit {
                    break;
                }
                occupied = self.dir.occupied(unit);
            }
            if unit < last_unit {
                let reached = mask((limit % UNIT) as u32 + 1);
                runs += (occupied & reached).count_ones();
                occupied &= !reached;
            }
            if runs == 0 {
                return f;
            }
            f = ends.nth(self, runs) + 1;
            if f >= self.dir.slots() {
                return f;
            }
        }
    }

    /// Finds the free slot that opening one slot at `f` consumes, appending
    /// blocks if there is none before the end of the allocation. Looks `extra`
    /// slots ahead, so that opening that many cannot fail halfway. All runs of
    /// canonical slots up to `s` must end before `f`.
    fn make_room(&mut self, s: usize, f: usize, extra: usize) -> Result<usize, Error> {
        let free = self.frontier_from(s, f, false);
        let mut last = free;
        for _ in 1..extra {
            if last + 1 < self.dir.slots() {
                last = self.frontier_from(last, last + 1, false);
            } else {
                last += 1;
            }
        }
        // The overflow past the canonical slots never exceeds the slots in use.
        self.dir.extend_to(last / UNIT + 1, self.width)?;
        Ok(free)
    }

    /// Replaces `old` slots at `at` in the run of canonical slot `s`, which must
    /// currently be at `place`.
    ///
    /// Without a run at `s`, `at` must be `place.start`, and a run is created. A
    /// run that loses its last slot disappears. The only failure is extending the
    /// allocation, which happens before anything is modified.
    pub fn splice(
        &mut self,
        s: usize,
        place: Place,
        at: usize,
        old: usize,
        new: &[u32],
    ) -> Result<(), Error> {
        debug_assert_eq!(place, self.find(s));
        #[cfg(test)]
        SHIFTS.set(SHIFTS.get() + new.len().abs_diff(old) as u32);
        let Place { start, mut end } = place;
        if new.len() > old {
            let from = at + old;
            let after = |end: Option<usize>| end.map_or(start, |end| end + 1);
            let mut free = self.make_room(s, after(end), new.len() - old)?;
            for k in from..at + new.len() {
                if k > from {
                    free = self.frontier_from(s, after(end), false);
                }
                self.open(s, k, free, end);
                end = Some(after(end));
            }
        } else if let Some(end) = end {
            for gone in 0..old - new.len() {
                self.close(s, at + new.len(), start, end - gone);
            }
        }
        for (k, &v) in new.iter().enumerate() {
            self.dir.set(at + k, u64::from(v));
        }
        Ok(())
    }

    /// Adds one slot at `at` to the run of `s` that ends at `end`, creating the
    /// run if there is none. `free` is the first free slot from `at`.
    fn open(&mut self, s: usize, at: usize, free: usize, end: Option<usize>) {
        self.shift_right(at, free);
        match end {
            None => {
                let u = s / UNIT;
                self.dir
                    .set_occupied(u, self.dir.occupied(u) | 1 << (s % UNIT));
                self.put_end(at, true);
            }
            Some(end) if at > end => {
                self.put_end(end, false);
                self.put_end(at, true);
            }
            Some(_) => {}
        }
        for u in s / UNIT + 1..=free / UNIT {
            self.put_offset(u, usize::from(self.dir.offset(u)) + 1);
        }
        self.used += 1;
    }

    /// Removes slot `at` from the run of `s`, which occupies `start..=end`.
    fn close(&mut self, s: usize, at: usize, start: usize, end: usize) {
        // Runs up to `last` are displaced and move left; whatever follows is
        // either free or already at its canonical slot.
        let last = self.frontier_from(s, end + 1, true) - 1;
        if at == end {
            if start == end {
                let u = s / UNIT;
                self.dir
                    .set_occupied(u, self.dir.occupied(u) & !(1 << (s % UNIT)));
            } else {
                self.put_end(end - 1, true);
            }
        }
        self.shift_left(at, last);
        self.lower_offsets(s / UNIT + 1, last / UNIT);
        self.used -= 1;
    }

    /// Takes one off the offsets of units `from..=to` after their runs moved.
    /// Saturated ones are recomputed, each from the one before it.
    fn lower_offsets(&mut self, from: usize, to: usize) {
        // Slot after the last run of the units before `u`, and the run ends from
        // there on.
        let mut known: Option<(usize, Ends)> = None;
        for u in from..=to {
            let stored = self.dir.offset(u);
            if stored != SATURATED {
                self.dir.set_offset(u, stored - 1);
                known = None;
                continue;
            }
            let (mut next, mut ends) = known.unwrap_or_else(|| {
                let v = u - 1;
                let next = v * UNIT + self.widen_offset(v, self.dir.offset(v));
                (next, Ends::from(self, next))
            });
            let runs = self.dir.occupied(u - 1).count_ones();
            if runs > 0 {
                next = ends.nth(self, runs) + 1;
            }
            self.put_offset(u, next.saturating_sub(u * UNIT));
            known = Some((next, ends));
        }
    }

    /// Stores how far earlier runs reach into unit `u`.
    #[inline]
    pub fn put_offset(&mut self, u: usize, reach: usize) {
        self.dir
            .set_offset(u, reach.min(usize::from(SATURATED)) as u16);
    }

    #[inline]
    pub fn put_end(&mut self, p: usize, on: bool) {
        let (u, bit) = (p / UNIT, 1u64 << (p % UNIT));
        let old = self.dir.ends(u);
        self.dir
            .set_ends(u, if on { old | bit } else { old & !bit });
    }

    /// Moves slots `at..free` and their end bits up by one.
    fn shift_right(&mut self, at: usize, free: usize) {
        let (first, last) = (at / UNIT, free / UNIT);
        let mut u = last;
        loop {
            let lo = if u == first { at % UNIT } else { 0 };
            let hi = if u == last { free % UNIT } else { UNIT - 1 };
            let (carry, bit) = if u > first {
                (self.dir.raw(u * UNIT - 1), self.dir.ends(u - 1) >> 63)
            } else {
                (0, 0)
            };
            self.dir.shift_up(u, lo, hi, carry);
            let ends = self.dir.ends(u);
            let m = mask(hi as u32 + 1) & !mask(lo as u32);
            self.dir.set_ends(
                u,
                ends & !m | (ends << 1 | bit) & m & !(1 << lo) | bit << lo,
            );
            if u == first {
                break;
            }
            u -= 1;
        }
    }

    /// Moves slots `at+1..=last` and their end bits down by one. No run ends at
    /// `last` afterwards.
    fn shift_left(&mut self, at: usize, last: usize) {
        for u in at / UNIT..=last / UNIT {
            let lo = if u == at / UNIT { at % UNIT } else { 0 };
            let hi = if u == last / UNIT {
                last % UNIT
            } else {
                UNIT - 1
            };
            let (carry, bit) = if u < last / UNIT {
                (self.dir.raw((u + 1) * UNIT), self.dir.ends(u + 1) & 1)
            } else {
                (0, 0)
            };
            self.dir.shift_down(u, lo, hi, carry);
            let ends = self.dir.ends(u);
            let m = mask(hi as u32 + 1) & !mask(lo as u32);
            self.dir
                .set_ends(u, ends & !m | (ends >> 1) & m & !(1 << hi) | bit << hi);
        }
    }

    /// Like [`runs`](Self::runs), for tables that may be damaged. Unless the two
    /// bitmaps describe the same runs, it fails at once, or yields an error at some
    /// point: there must be as many ends as occupied slots, no run may end before it
    /// starts, and all runs together fill `used` slots.
    ///
    /// One wrong bit pairs every later run with the end of another, and most of
    /// them still decode. So whatever rewrites the table reads it like this first.
    pub fn checked_runs(&self) -> Result<CheckedRuns<'_>, Error> {
        let (mut runs, mut ends) = (0, 0);
        for u in 0..self.dir.units() {
            runs += u64::from(self.dir.occupied(u).count_ones());
            ends += u64::from(self.dir.ends(u).count_ones());
        }
        if runs != ends {
            return Err(Error::Corrupted);
        }
        Ok(CheckedRuns {
            runs: self.runs(),
            left: self.used,
        })
    }

    /// Visits every run in canonical order. There must be an end for each.
    pub fn runs(&self) -> Runs<'_> {
        Runs {
            table: self,
            unit: 0,
            occupied: self.dir.occupied(0),
            next: 0,
            ends: Ends::from(self, 0),
        }
    }

    /// Moves every run down to its final position, lowest first, and rebuilds the
    /// offsets. Returns the slot after the last run.
    ///
    /// The runs are packed from `read` on, or `read` is 0 and each is where it belongs
    /// or right after the one before. `marks` may shorten a run: it returns where the
    /// marker section starts and a new one that is no longer. A run left with no slots
    /// disappears. [`used`](Self::used) is up to the caller.
    ///
    /// No run ends later than before, so a word of run ends has been taken out of
    /// storage by the time the first new bit goes into it.
    pub fn spread(
        &mut self,
        mut read: usize,
        mut marks: impl FnMut(&Self, Run) -> Option<(usize, SlotBuf<MAX_MARK_SLOTS>)>,
    ) -> usize {
        let mut buf = [0; CHUNK];
        let mut ends = BitsOut::new(Directory::set_ends);
        let (mut unit, mut bits) = (read / UNIT, 0);
        if unit < self.dir.units() {
            bits = self.dir.ends(unit);
            self.dir.set_ends(unit, 0);
        }
        let mut next = 0;
        for u in 0..self.dir.units() {
            let reach = usize::saturating_sub(next, u * UNIT);
            self.put_offset(u, reach);
            let mut occupied = self.dir.occupied(u);
            while occupied != 0 {
                let slot = u * UNIT + occupied.trailing_zeros() as usize;
                occupied &= occupied - 1;
                while bits == 0 {
                    unit += 1;
                    bits = self.dir.ends(unit);
                    self.dir.set_ends(unit, 0);
                }
                let end = unit * UNIT + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                read = read.max(slot);
                let start = slot.max(next);
                debug_assert!(start <= read);
                let run = Run {
                    slot,
                    start: read,
                    end,
                };
                let new = marks(self, run);
                let mut len = new.as_ref().map_or(end + 1, |&(at, _)| at) - read;
                self.dir.move_down(&mut buf, read, start, len);
                if let Some((_, new)) = new {
                    self.dir.write(start + len, new.as_slice());
                    len += new.as_slice().len();
                    debug_assert!(read + len <= end + 1);
                }
                read = end + 1;
                if len > 0 {
                    next = start + len;
                    ends.set(&mut self.dir, next - 1);
                } else {
                    let others = self.dir.occupied(u) & !(1 << (slot % UNIT));
                    self.dir.set_occupied(u, others);
                }
            }
        }
        ends.flush(&mut self.dir);
        next
    }

    pub fn clear(&mut self) {
        self.dir.zero();
        self.used = 0;
    }
}

/// Position of a run or of the hole where it belongs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Place {
    /// First slot of the run, or the slot it would start at.
    pub start: usize,
    /// Last slot of the run. `None` if the canonical slot is not occupied.
    pub end: Option<usize>,
}

/// A run: canonical slot, first and last physical slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Run {
    pub slot: usize,
    pub start: usize,
    pub end: usize,
}

/// Forward iterator over runs. Uses only the two bitmaps, not the offsets.
pub(crate) struct Runs<'a> {
    table: &'a Table,
    unit: usize,
    occupied: u64,
    next: usize,
    ends: Ends,
}

impl Iterator for Runs<'_> {
    type Item = Run;

    #[inline]
    fn next(&mut self) -> Option<Run> {
        while self.occupied == 0 {
            self.unit += 1;
            if self.unit >= self.table.dir.units() {
                return None;
            }
            self.occupied = self.table.dir.occupied(self.unit);
        }
        let slot = self.unit * UNIT + self.occupied.trailing_zeros() as usize;
        self.occupied &= self.occupied - 1;
        let start = slot.max(self.next);
        let end = self.ends.nth(self.table, 1);
        self.next = end + 1;
        Some(Run { slot, start, end })
    }
}

/// [`Runs`] that notices when they do not add up. See [`Table::checked_runs`].
pub(crate) struct CheckedRuns<'a> {
    runs: Runs<'a>,
    /// Slots in use that no run has covered so far.
    left: u64,
}

impl Iterator for CheckedRuns<'_> {
    type Item = Result<Run, Error>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let Some(run) = self.runs.next() else {
            return (self.left > 0).then_some(Err(Error::Corrupted));
        };
        let slots = run.end.checked_sub(run.start).map(|n| n as u64 + 1);
        match slots.and_then(|n| self.left.checked_sub(n)) {
            Some(left) => self.left = left,
            None => return Some(Err(Error::Corrupted)),
        }
        Some(Ok(run))
    }
}

/// Backward cursor over runs. Like [`Runs`] it does without the offsets.
pub(crate) struct RunsDown {
    unit: usize,
    occupied: u64,
    ends_unit: usize,
    ends: u64,
    /// Where the next run ends, if that has been looked up.
    end: Option<usize>,
}

/// The bitmap a word belongs to.
#[derive(Clone, Copy)]
enum Bitmap {
    Occupied,
    Ends,
}

impl RunsDown {
    pub fn new(table: &Table) -> Self {
        let units = table.dir.units();
        Self {
            unit: units,
            occupied: 0,
            ends_unit: units,
            ends: 0,
            end: None,
        }
    }

    /// The highest run not visited yet. Neither bitmap may have changed since the
    /// cursor was made.
    pub fn next(&mut self, table: &Table) -> Option<Run> {
        self.step(|map, u| match map {
            Bitmap::Occupied => table.dir.occupied(u),
            Bitmap::Ends => table.dir.ends(u),
        })
    }

    /// Like [`next`](Self::next), but every word of both bitmaps is zero in storage
    /// once the cursor has reached it. From then on it may be written again. After
    /// the last run both bitmaps have been taken out completely.
    #[inline]
    pub fn take_next(&mut self, table: &mut Table) -> Option<Run> {
        let dir = &mut table.dir;
        self.step(|map, u| {
            let (bits, clear): (_, fn(&mut Directory, usize, u64)) = match map {
                Bitmap::Occupied => (dir.occupied(u), Directory::set_occupied),
                Bitmap::Ends => (dir.ends(u), Directory::set_ends),
            };
            if bits != 0 {
                clear(dir, u, 0);
            }
            bits
        })
    }

    /// Visits one run. `word` is asked for each word of either bitmap once.
    #[inline]
    fn step(&mut self, mut word: impl FnMut(Bitmap, usize) -> u64) -> Option<Run> {
        while self.occupied == 0 {
            self.unit = self.unit.checked_sub(1)?;
            self.occupied = word(Bitmap::Occupied, self.unit);
        }
        let lane = 63 - self.occupied.leading_zeros() as usize;
        self.occupied ^= 1 << lane;
        let slot = self.unit * UNIT + lane;
        // Only the first run has not been looked up by the one above it.
        let end = self.end.or_else(|| self.lower_end(&mut word));
        debug_assert!(end.is_some(), "more occupied slots than run ends");
        let end = end?;
        self.end = self.lower_end(&mut word);
        let start = self.end.map_or(slot, |e| slot.max(e + 1));
        Some(Run { slot, start, end })
    }

    #[inline]
    fn lower_end(&mut self, word: &mut impl FnMut(Bitmap, usize) -> u64) -> Option<usize> {
        while self.ends == 0 {
            self.ends_unit = self.ends_unit.checked_sub(1)?;
            self.ends = word(Bitmap::Ends, self.ends_unit);
        }
        let lane = 63 - self.ends.leading_zeros() as usize;
        self.ends ^= 1 << lane;
        Some(self.ends_unit * UNIT + lane)
    }
}

/// Collects bits written in monotone order into whole words. Each word written
/// must be zero in storage beforehand.
pub(crate) struct BitsOut {
    unit: usize,
    bits: u64,
    store: fn(&mut Directory, usize, u64),
}

impl BitsOut {
    pub fn new(store: fn(&mut Directory, usize, u64)) -> Self {
        Self {
            unit: 0,
            bits: 0,
            store,
        }
    }

    #[inline]
    pub fn set(&mut self, dir: &mut Directory, p: usize) {
        if p / UNIT != self.unit {
            self.flush(dir);
            self.unit = p / UNIT;
        }
        self.bits |= 1 << (p % UNIT);
    }

    pub fn flush(&mut self, dir: &mut Directory) {
        if self.bits != 0 {
            (self.store)(dir, self.unit, self.bits);
            self.bits = 0;
        }
    }
}

/// Visits run ends upwards, reading each word once.
struct Ends {
    unit: usize,
    bits: u64,
}

impl Ends {
    /// Starts at physical slot `from`. If a run ends at or after it, some later
    /// call finds it.
    #[inline]
    fn from(table: &Table, from: usize) -> Self {
        let unit = from / UNIT;
        let bits = if unit < table.dir.units() {
            table.dir.ends(unit) & !mask((from % UNIT) as u32)
        } else {
            0
        };
        Self { unit, bits }
    }

    /// Skips to and returns the `n`-th next run end, `n >= 1`. It must exist.
    #[inline]
    fn nth(&mut self, table: &Table, mut n: u32) -> usize {
        loop {
            let here = self.bits.count_ones();
            if n <= here {
                break;
            }
            n -= here;
            self.unit += 1;
            self.bits = table.dir.ends(self.unit);
        }
        let lane = if n == 1 {
            self.bits.trailing_zeros()
        } else {
            select(self.bits, n - 1)
        };
        self.bits &= !mask(lane + 1);
        self.unit * UNIT + lane as usize
    }
}

#[cfg(test)]
mod tests;
