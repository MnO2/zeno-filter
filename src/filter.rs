//! The public filter: digests in, membership answers out.

use crate::check::{check, Totals};
use crate::codec::{covers, encode_entry, Marks, MAX_COUNT};
use crate::config::Config;
use crate::error::{Error, InvariantError, InvariantKind};
use crate::geometry::Geometry;
use crate::growth;
use crate::runs::{longest_match, Entries, Hit};
use crate::storage::UNIT;
use crate::table::{Run, Table};
use crate::void;
use core::fmt;

#[cfg(any(test, feature = "internals"))]
pub(crate) mod baseline;

/// An expandable approximate-membership multiset over 64-bit digests.
///
/// See the [crate documentation](crate) for the contract. All operations are
/// synchronous; growth happens inside the insert that needs it.
pub struct ZenoFilter {
    cfg: Config,
    geo: Geometry,
    table: Table,
    /// Successful inserts minus successful removes.
    len: u64,
    marker_slots: u64,
    deletes: Deletes,
    /// Tokens kept although `len` no longer counts them. Only an illegal remove
    /// can cause any; dropping them instead could lose a live digest.
    surplus: u64,
    growths: u64,
    moved: u64,
    peak_scratch: u64,
}

/// How deletes of voids that cover several runs are treated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Deletes {
    /// Only the run at hand is changed. This many are still to be settled.
    Deferred(u64),
    /// Each is settled as it comes. From the insert that found no way to grow until
    /// the next growth step, so that a full filter does not go through the whole
    /// table again for every delete that frees no slot.
    AtOnce,
}

/// Point-in-time measurements of a filter.
///
/// `growths`, `moved_entries` and `peak_scratch_bytes` accumulate until
/// [`ZenoFilter::clear`]; everything else describes the current state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Stats {
    /// Quotient bits.
    pub q: u8,
    /// Physical slot width used for new entries.
    pub slot_bits: u8,
    /// Growth step within the current period, below `growth_steps`.
    pub epoch: u8,
    /// Growth steps per doubling.
    pub growth_steps: u8,
    /// Completed doublings.
    pub periods: u8,
    /// Canonical slots, the denominator of the load factor.
    pub slots: u64,
    /// Logical copies: successful inserts minus successful removes.
    pub len: u64,
    /// Physical slots holding entries, counters or markers.
    pub used_slots: u64,
    /// Physical slots allocated, including the overflow tail.
    pub allocated_slots: u64,
    /// Data blocks.
    pub blocks: u64,
    /// Bytes requested from the allocator for data blocks and directory.
    pub capacity_bytes: u64,
    /// The part of `capacity_bytes` taken by the directory.
    pub directory_bytes: u64,
    /// The part of `used_slots` taken by void markers.
    pub marker_slots: u64,
    /// Growth steps performed.
    pub growths: u64,
    /// Physical slots rewritten by growth steps.
    pub moved_entries: u64,
    /// Most bytes a growth step held in two copies at once.
    pub peak_scratch_bytes: u64,
}

impl ZenoFilter {
    /// Creates an empty filter.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidConfig`] for an unsupported configuration,
    /// [`Error::LayoutOverflow`] or [`Error::Allocation`] if the initial table
    /// cannot be allocated.
    pub fn new(cfg: Config) -> Result<Self, Error> {
        cfg.validate()?;
        let geo = Geometry::new(&cfg);
        let slots = growth::layout_slots(&geo, 0)?;
        Ok(Self {
            cfg,
            geo,
            table: Table::new(slots, geo.w)?,
            len: 0,
            marker_slots: 0,
            deletes: Deletes::Deferred(0),
            surplus: 0,
            growths: 0,
            moved: 0,
            peak_scratch: 0,
        })
    }

    /// Adds one occurrence of `h`.
    ///
    /// Always adds, also when `h` or a colliding digest is already present. If
    /// the load threshold is reached, the filter first grows until it is not. If
    /// it cannot grow, it reclaims what removed digests still occupy, which may
    /// take a pass over the table, and reports an error only if that is not enough.
    ///
    /// # Errors
    ///
    /// The digest was not added. Growth steps completed before the failure are
    /// kept.
    ///
    /// [`Error::Full`] if growth is needed but disabled, or the error of
    /// [`grow_one`](Self::grow_one) that stopped it. [`Error::LayoutOverflow`] or
    /// [`Error::Allocation`] also if the digest itself needed more slots,
    /// [`Error::CountOverflow`] if [`len`](Self::len) is at its limit of 2^60, and
    /// [`Error::Corrupted`] if the stored data does not decode.
    pub fn insert_hash(&mut self, h: u64) -> Result<(), Error> {
        if self.is_loaded() {
            self.make_room()?;
        }
        if self.len >= MAX_COUNT {
            return Err(Error::CountOverflow);
        }
        let slot = self.geo.slot_of(self.geo.quotient(h)) as usize;
        let fresh = self.geo.fresh_code(h);
        let run = self.table.find(slot);
        // Damage behind the insertion point can go unnoticed here: neighbours keep
        // different codes, so what did not decode before still does not.
        let mut it = Entries::new(&self.table, run);
        let mut at = run.start;
        for e in it.by_ref() {
            if e.code == fresh {
                let buf = encode_entry(fresh, e.count + 1, self.table.w());
                self.table.splice(run, e.at, e.len, buf.as_slice())?;
                self.len += 1;
                return Ok(());
            }
            if e.code > fresh {
                break;
            }
            at = e.at + e.len;
        }
        if it.broken {
            return Err(Error::Corrupted);
        }
        self.table.splice(run, at, 0, &[fresh as u32])?;
        self.len += 1;
        Ok(())
    }

    /// Gets the load below the threshold, by growing if possible.
    #[cold]
    fn make_room(&mut self) -> Result<(), Error> {
        while self.is_loaded() {
            let grown = if self.cfg.auto_grow {
                self.grow_one()
            } else {
                Err(Error::Full)
            };
            if let Err(e) = grown {
                // Voids that no doubling is going to settle may hold the room.
                self.stop_deferring()?;
                if self.is_loaded() {
                    return Err(e);
                }
            }
        }
        Ok(())
    }

    /// Settles all deletes so far, and later ones at once until the next growth
    /// step. Changes nothing if the stored data does not decode.
    pub(crate) fn stop_deferring(&mut self) -> Result<(), Error> {
        self.settle()?;
        self.deletes = Deletes::AtOnce;
        Ok(())
    }

    /// Whether `h` may be present.
    ///
    /// `false` is definitive: as long as every remove followed the contract, no
    /// occurrence of `h` is stored. `true` must be confirmed elsewhere.
    #[must_use]
    pub fn may_contain_hash(&self, h: u64) -> bool {
        let slot = self.geo.slot_of(self.geo.quotient(h)) as usize;
        let run = self.table.find(slot);
        if run.is_empty() {
            return false;
        }
        let mut it = Entries::new(&self.table, run);
        let (w, fresh) = (self.table.w(), self.geo.fresh_code(h));
        // Undecodable data answers "maybe".
        it.any(|e| covers(e.code, fresh, w)) || it.marks().is_live() || it.broken
    }

    /// Removes one occurrence of a digest that is known to be present.
    ///
    /// The caller must hold proof, such as an authoritative index, that at least
    /// one occurrence of `h` is stored. Removing a digest that merely tests
    /// positive may take away the entry of another digest, after which the filter
    /// can no longer promise the absence of false negatives.
    ///
    /// `h` may still test positive afterwards, because part of the work can be left
    /// to the next doubling. Once an insert has found the filter unable to grow,
    /// removes leave nothing behind until the next growth step, but take longer.
    ///
    /// # Errors
    ///
    /// The filter is unchanged. [`Error::NoMatch`] if nothing stored covers
    /// `h`, [`Error::LayoutOverflow`] or [`Error::Allocation`] if recording the
    /// removal needed more slots that could not be had, and [`Error::Corrupted`]
    /// if the stored data does not decode.
    pub fn remove_known_hash(&mut self, h: u64) -> Result<(), Error> {
        let quotient = self.geo.quotient(h);
        let run = self.table.find(self.geo.slot_of(quotient) as usize);
        if run.is_empty() || self.len == 0 {
            return Err(Error::NoMatch);
        }
        match longest_match(&self.table, run, self.geo.fresh_code(h)) {
            Hit::Broken => return Err(Error::Corrupted),
            Hit::Entry(e) => {
                let buf = encode_entry(e.code, e.count - 1, self.table.w());
                self.table.splice(run, e.at, e.len, buf.as_slice())?;
            }
            // Singles cover one run only and are never deferred.
            Hit::Marks(_, marks) if self.deletes == Deletes::AtOnce && marks.singles == 0 => {
                let change = void::remove_shortest(&mut self.table, &self.geo, quotient)?;
                self.add_marker_slots(change);
            }
            Hit::Marks(at, marks) => self.remove_void(run, at, marks)?,
        }
        self.len -= 1;
        if self.len == 0 && self.table.used > 0 {
            // Only deletes still to be settled are left.
            self.reset();
        }
        Ok(())
    }

    /// Takes one void off the marks of `run`, which start at `at`. If it covers
    /// other runs as well, they follow when deletes are settled.
    fn remove_void(&mut self, run: Run, at: usize, mut marks: Marks) -> Result<(), Error> {
        let deferred = marks.consume().ok_or(Error::NoMatch)?;
        let change = void::write_marks(&mut self.table, run, at, marks)?;
        self.add_marker_slots(change);
        match &mut self.deletes {
            Deletes::Deferred(waiting) => *waiting += u64::from(deferred),
            Deletes::AtOnce => debug_assert!(!deferred, "a delete left to nobody"),
        }
        Ok(())
    }

    fn add_marker_slots(&mut self, change: i64) {
        self.marker_slots = self.marker_slots.saturating_add_signed(change);
    }

    /// Performs exactly one growth step, whatever the load or the automatic
    /// growth setting.
    ///
    /// Answers do not change, except that digests which still tested positive
    /// after their removal may stop doing so when the step completes a doubling.
    ///
    /// One step does not have to bring the load below the threshold. With narrow
    /// slots and several steps per doubling, the step that completes a doubling
    /// can add so many void markers that the table is fuller than before and
    /// slow, until the next insert or call grows it further.
    ///
    /// # Errors
    ///
    /// The geometry and all answers for live digests are unchanged. The limits
    /// are checked in the order [`Error::CapacityLimit`], [`Error::WidthLimit`],
    /// [`Error::HashBitsExhausted`], [`Error::LayoutOverflow`], before
    /// [`Error::Allocation`]. [`Error::Corrupted`] if the stored runs do not add up,
    /// or one that the step has to rewrite does not decode.
    pub fn grow_one(&mut self) -> Result<(), Error> {
        let new = self.geo.next()?;
        let blocks = self.table.dir.blocks();
        let grown = self.grow_to(new);
        if grown.is_err() {
            self.table.dir.truncate(blocks);
        }
        grown
    }

    /// Leaves blocks it has appended behind if it fails.
    fn grow_to(&mut self, new: Geometry) -> Result<(), Error> {
        let directory = self.table.dir.directory_bytes();
        let mut scratch = growth::prepare(&mut self.table, &new)?;
        let plan = self.plan_growth(&new)?;
        let slots = growth::layout_slots(&new, plan.top as u64)?;
        self.table.dir.extend_to(slots / UNIT, new.w)?;
        if self.table.dir.directory_bytes() != directory {
            // The directory may have been reallocated.
            scratch = scratch.max(directory);
        }
        growth::commit(&mut self.table, &self.geo, &new, &plan);
        self.peak_scratch = self.peak_scratch.max(scratch as u64);
        self.finish_growth(new, &plan);
        Ok(())
    }

    /// Settles deferred deletes if the step to `new` needs exact marks, then sizes
    /// the step.
    fn plan_growth(&mut self, new: &Geometry) -> Result<growth::Plan, Error> {
        if new.q != self.geo.q {
            self.settle()?;
        }
        growth::plan(&self.table, &self.geo, new, self.marker_slots as usize)
    }

    fn finish_growth(&mut self, new: Geometry, plan: &growth::Plan) {
        self.geo = new;
        self.deletes = Deletes::Deferred(self.deferred());
        self.marker_slots = plan.marker_slots as u64;
        self.growths += 1;
        self.moved = self.moved.saturating_add(plan.used as u64);
    }

    /// Deletes still to be settled.
    fn deferred(&self) -> u64 {
        match self.deletes {
            Deletes::Deferred(waiting) => waiting,
            Deletes::AtOnce => 0,
        }
    }

    fn settle(&mut self) -> Result<(), Error> {
        if self.deferred() > 0 {
            let done = void::clean_up(&mut self.table, &self.geo)?;
            self.add_marker_slots(done.marker_slots);
            self.surplus = self.surplus.saturating_add(done.unmatched);
            self.deletes = Deletes::Deferred(0);
        }
        Ok(())
    }

    /// Logical copies stored: successful inserts minus successful removes.
    #[must_use]
    pub fn len(&self) -> u64 {
        self.len
    }

    /// Whether [`len`](Self::len) is zero. An empty filter answers `false` for
    /// every digest.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Removes everything and resets the accumulated statistics.
    ///
    /// Keeps the current geometry and its allocation for reuse.
    pub fn clear(&mut self) {
        if self.table.used > 0 {
            self.reset();
        }
        self.len = 0;
        self.growths = 0;
        self.moved = 0;
        self.peak_scratch = 0;
    }

    fn reset(&mut self) {
        self.table.clear();
        self.marker_slots = 0;
        // `AtOnce` outlasts this. Only growth ends it.
        if self.deferred() > 0 {
            self.deletes = Deletes::Deferred(0);
        }
        self.surplus = 0;
    }

    /// Current measurements. Takes time proportional to the number of data
    /// blocks, about the square root of the slots.
    #[must_use]
    pub fn stats(&self) -> Stats {
        let dir = &self.table.dir;
        Stats {
            q: self.geo.q,
            slot_bits: self.geo.w,
            epoch: self.geo.e,
            growth_steps: self.geo.r,
            periods: self.geo.p,
            slots: self.geo.n,
            len: self.len,
            used_slots: self.table.used,
            allocated_slots: (dir.units() * UNIT) as u64,
            blocks: dir.blocks() as u64,
            capacity_bytes: dir.capacity_bytes() as u64,
            directory_bytes: dir.directory_bytes() as u64,
            marker_slots: self.marker_slots,
            growths: self.growths,
            moved_entries: self.moved,
            peak_scratch_bytes: self.peak_scratch,
        }
    }

    /// Checks the whole structure in linear time.
    ///
    /// Covers geometry, block layout, the pairing and bounds of runs, stored
    /// offsets, decodability and canonical form of every run, the nesting of void
    /// markers, and all counters. It cannot detect a digest that was removed
    /// although it was never inserted.
    ///
    /// # Errors
    ///
    /// The first violation, with its class and an internal index. Never digest
    /// contents.
    pub fn validate(&self) -> Result<(), InvariantError> {
        let Totals {
            marker_slots,
            tokens,
            deferred,
            ..
        } = check(&self.table, &self.geo)?;
        let fail = |v: u64| Err(InvariantError::new(InvariantKind::Count, v));
        if marker_slots != self.marker_slots {
            return fail(self.marker_slots);
        }
        if deferred != self.deferred() {
            return fail(self.deferred());
        }
        if tokens != self.len + self.deferred() + self.surplus {
            return fail(self.len);
        }
        Ok(())
    }

    /// Whether the next insert has to grow first.
    #[inline]
    pub(crate) fn is_loaded(&self) -> bool {
        // used < 2^42 and n < 2^41, so neither product overflows.
        self.table.used * 1000 >= self.geo.n * u64::from(self.cfg.load_permille)
    }

    /// The stored runs, for [`internals`](crate::internals).
    #[cfg(any(test, feature = "internals"))]
    pub(crate) fn table(&self) -> &Table {
        &self.table
    }
}

impl fmt::Debug for ZenoFilter {
    /// Shows measurements only, never stored contents.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("ZenoFilter").field(&self.stats()).finish()
    }
}

#[cfg(test)]
mod tests;
