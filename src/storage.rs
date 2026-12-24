//! Bit-packed slot storage behind a two-level resizable directory.
//!
//! Slots are grouped into units of 64. A unit of slot width `w` is
//! `18 + 8 * w` bytes: a two-byte offset, the occupied bits, the run-end bits, and
//! the slots. Units live in data blocks whose number and size double
//! alternately, so `n` units need about `sqrt(n)` directory entries and appending
//! capacity never moves existing units. Every data block records the width it is
//! laid out for, which lets a widening replace them one at a time.

use crate::codec::mask;
use crate::error::Error;

/// Slots per unit.
pub(crate) const UNIT: usize = 64;
/// Position of the occupied bits in a unit, right after the offset.
const OCCUPIED: usize = 2;
/// Position of the run-end bits in a unit.
const ENDS: usize = OCCUPIED + 8;
/// Bytes of a unit ahead of its slots.
pub(crate) const HEADER: usize = ENDS + 8;

/// Slots copied through the stack at a time.
pub(crate) const CHUNK: usize = 32;

/// Offset meaning "this much or more, recompute". Unit tests lower it, so that
/// small tables get there as well; `tests/properties.rs` reaches the real one.
pub(crate) const SATURATED: u16 = if cfg!(test) { 255 } else { u16::MAX };

/// Bytes per unit for slot width `w`.
pub(crate) const fn stride(w: u8) -> usize {
    HEADER + 8 * w as usize
}

/// Data block index and unit within it for unit `u`.
#[inline]
pub(crate) const fn locate(u: usize) -> (usize, usize) {
    let j = u + 1;
    let l = j.ilog2();
    let a = l / 2;
    let b = l - a;
    let base = ((2 + (l as usize & 1)) << a) - 2;
    (base + ((j - (1 << l)) >> b), j & ((1 << b) - 1))
}

/// Units in data block `k`.
pub(crate) const fn units_in(k: usize) -> usize {
    // Levels start at 0, 1, 2, 4, 6, 10, ...: two levels per power of two.
    let half = (k + 2).ilog2() - 1;
    let odd = (k + 2) >> half & 1;
    1 << (half as usize + odd)
}

/// One allocation of consecutive units with a common layout.
pub(crate) struct DataBlock {
    bytes: Vec<u8>,
    width: u8,
}

#[cfg(test)]
thread_local! {
    /// Remaining allocations before an injected failure. Negative disables.
    pub(crate) static FAIL_AFTER: std::cell::Cell<i64> = const { std::cell::Cell::new(-1) };
}

/// Fails on request in unit tests; every allocation of the crate passes here.
#[inline]
fn gate() -> Result<(), Error> {
    #[cfg(test)]
    {
        let left = FAIL_AFTER.get();
        if left == 0 {
            return Err(Error::Allocation);
        }
        if left > 0 {
            FAIL_AFTER.set(left - 1);
        }
    }
    Ok(())
}

impl DataBlock {
    /// Memory for `units` units. Holds none until [`fill`](Self::fill).
    fn reserved(units: usize, width: u8) -> Result<Self, Error> {
        let len = units
            .checked_mul(stride(width))
            .filter(|&n| n <= isize::MAX as usize)
            .ok_or(Error::LayoutOverflow)?;
        gate()?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(len)
            .map_err(|_| Error::Allocation)?;
        Ok(Self { bytes, width })
    }

    /// Puts `units` empty units into the memory reserved for them.
    fn fill(&mut self, units: usize) {
        self.bytes.resize(units * stride(self.width), 0);
    }

    fn units(&self) -> usize {
        self.bytes.len() / stride(self.width)
    }
}

/// The directory and all data blocks.
pub(crate) struct Directory {
    blocks: Vec<DataBlock>,
    units: usize,
}

#[inline]
fn word(bytes: &[u8], at: usize) -> u64 {
    let mut b = [0; 8];
    b.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(b)
}

#[inline]
fn put_word(bytes: &mut [u8], at: usize, v: u64) {
    bytes[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

/// Byte offset and bit shift of a slot inside a unit. The eight bytes from the
/// offset always lie inside the unit and contain the whole slot, since a slot has
/// at most 32 bits.
#[inline]
const fn slot_at(lane: usize, width: usize) -> (usize, u32) {
    let bit = lane * width;
    let last = 8 * width - 8;
    let byte = if bit / 8 < last { bit / 8 } else { last };
    (HEADER + byte, (bit - 8 * byte) as u32)
}

impl Directory {
    pub const fn new() -> Self {
        Self {
            blocks: Vec::new(),
            units: 0,
        }
    }

    /// Allocated units.
    #[inline]
    pub fn units(&self) -> usize {
        self.units
    }

    /// Allocated slots.
    #[inline]
    pub fn slots(&self) -> usize {
        self.units * UNIT
    }

    /// Number of data blocks.
    pub fn blocks(&self) -> usize {
        self.blocks.len()
    }

    /// Requested bytes of the directory itself.
    pub fn directory_bytes(&self) -> usize {
        self.blocks.capacity() * size_of::<DataBlock>()
    }

    /// Requested bytes of the directory and every data block.
    pub fn capacity_bytes(&self) -> usize {
        self.directory_bytes()
            + self
                .blocks
                .iter()
                .map(|b| b.bytes.capacity())
                .sum::<usize>()
    }

    /// Appends data blocks until at least `units` exist. On failure nothing is
    /// kept.
    pub fn extend_to(&mut self, units: usize, width: u8) -> Result<(), Error> {
        if units <= self.units {
            // Nearly every insert ends up here.
            return Ok(());
        }
        let before = self.blocks.len();
        let r = self.reserve_to(units, width);
        if r.is_ok() {
            self.fill_reserved();
        } else {
            self.truncate(before);
        }
        r
    }

    /// Acquires the memory [`extend_to`](Self::extend_to) needs without touching
    /// it, so failing takes no longer for large blocks. The new blocks hold no units
    /// until [`fill_reserved`](Self::fill_reserved). On failure, and if they are not
    /// wanted after all, the caller drops them with [`truncate`](Self::truncate).
    pub fn reserve_to(&mut self, units: usize, width: u8) -> Result<(), Error> {
        let mut reserved = self.units;
        while reserved < units {
            if self.blocks.len() == self.blocks.capacity() {
                gate()?;
                self.blocks.try_reserve(1).map_err(|_| Error::Allocation)?;
            }
            let more = units_in(self.blocks.len());
            self.blocks.push(DataBlock::reserved(more, width)?);
            reserved += more;
        }
        Ok(())
    }

    /// Makes all reserved blocks usable. Allocates nothing.
    pub fn fill_reserved(&mut self) {
        for (k, b) in self.blocks.iter_mut().enumerate().rev() {
            if b.units() > 0 {
                break;
            }
            b.fill(units_in(k));
            self.units += b.units();
        }
    }

    /// Drops every data block from index `keep` on. Nothing may be stored there.
    pub fn truncate(&mut self, keep: usize) {
        for b in self.blocks.drain(keep..) {
            debug_assert!(b.bytes.iter().all(|&v| v == 0), "dropped slots in use");
            self.units -= b.units();
        }
    }

    /// Lays data block `k` out for wider slots, preserving all contents.
    /// Returns the size of the block that briefly existed twice.
    pub fn widen_block(&mut self, k: usize, width: u8) -> Result<usize, Error> {
        let old = &self.blocks[k];
        if old.width >= width {
            return Ok(0);
        }
        let mut new = DataBlock::reserved(old.units(), width)?;
        new.fill(old.units());
        let (from, to) = (old.width as usize, width as usize);
        let pairs = old
            .bytes
            .chunks_exact(stride(old.width))
            .zip(new.bytes.chunks_exact_mut(stride(width)));
        for (src, dst) in pairs {
            dst[..HEADER].copy_from_slice(&src[..HEADER]);
            for lane in 0..UNIT {
                let (at, shift) = slot_at(lane, from);
                let v = word(src, at) >> shift & mask(from as u32);
                let (at, shift) = slot_at(lane, to);
                let old = word(dst, at);
                put_word(dst, at, old | v << shift);
            }
        }
        let extra = old.bytes.capacity();
        self.blocks[k] = new;
        Ok(extra)
    }

    /// Whether block sizes match the layout rule.
    pub fn check(&self, min_width: u8) -> Result<(), usize> {
        let mut units = 0;
        for (k, b) in self.blocks.iter().enumerate() {
            if b.width < min_width || b.bytes.len() != units_in(k) * stride(b.width) {
                return Err(k);
            }
            units += b.units();
        }
        if units == self.units {
            Ok(())
        } else {
            Err(self.blocks.len())
        }
    }

    pub fn zero(&mut self) {
        for b in &mut self.blocks {
            b.bytes.fill(0);
        }
    }

    #[inline]
    fn unit(&self, u: usize) -> (&[u8], usize) {
        let (k, inside) = locate(u);
        let b = &self.blocks[k];
        let s = stride(b.width);
        (&b.bytes[inside * s..][..s], b.width as usize)
    }

    #[inline]
    fn unit_mut(&mut self, u: usize) -> (&mut [u8], usize) {
        let (k, inside) = locate(u);
        let b = &mut self.blocks[k];
        let s = stride(b.width);
        (&mut b.bytes[inside * s..][..s], b.width as usize)
    }

    /// Stored offset of unit `u`.
    #[inline]
    pub fn offset(&self, u: usize) -> u16 {
        self.head(u).0
    }

    #[inline]
    pub fn set_offset(&mut self, u: usize, v: u16) {
        self.unit_mut(u).0[..OCCUPIED].copy_from_slice(&v.to_le_bytes());
    }

    /// Stored offset and occupied bits of unit `u`.
    #[inline]
    pub fn head(&self, u: usize) -> (u16, u64) {
        let (b, _) = self.unit(u);
        (u16::from_le_bytes([b[0], b[1]]), word(b, OCCUPIED))
    }

    /// Occupied bits: lane `j` is set if canonical slot `64 u + j` has a run.
    #[inline]
    pub fn occupied(&self, u: usize) -> u64 {
        word(self.unit(u).0, OCCUPIED)
    }

    #[inline]
    pub fn set_occupied(&mut self, u: usize, v: u64) {
        put_word(self.unit_mut(u).0, OCCUPIED, v);
    }

    /// Run-end bits: lane `j` is set if a run ends at physical slot `64 u + j`.
    #[inline]
    pub fn ends(&self, u: usize) -> u64 {
        word(self.unit(u).0, ENDS)
    }

    #[inline]
    pub fn set_ends(&mut self, u: usize, v: u64) {
        put_word(self.unit_mut(u).0, ENDS, v);
    }

    /// Reads slot `s`, keeping the low `w` bits.
    #[inline]
    pub fn get(&self, s: usize, w: u32) -> u64 {
        let (b, width) = self.unit(s / UNIT);
        let (at, shift) = slot_at(s % UNIT, width);
        word(b, at) >> shift & mask(w)
    }

    /// Reads slot `s` at the full width its block is laid out for.
    #[inline]
    pub fn raw(&self, s: usize) -> u64 {
        let (b, width) = self.unit(s / UNIT);
        lane(b, s % UNIT, width)
    }

    /// Writes slot `s`.
    #[inline]
    pub fn set(&mut self, s: usize, v: u64) {
        let (b, width) = self.unit_mut(s / UNIT);
        put_lane(b, s % UNIT, width, v);
    }

    /// Reads consecutive slots from `at` on, keeping the low `w` bits.
    #[inline]
    pub fn read(&self, at: usize, w: u32, out: &mut [u32]) {
        let mut r = Reader::new(self, w);
        for (k, v) in out.iter_mut().enumerate() {
            *v = r.get(at + k) as u32;
        }
    }

    /// Writes consecutive slots from `at` on.
    #[inline]
    pub fn write(&mut self, mut at: usize, mut slots: &[u32]) {
        while !slots.is_empty() {
            let lane = at % UNIT;
            let (now, rest) = slots.split_at(slots.len().min(UNIT - lane));
            let (b, width) = self.unit_mut(at / UNIT);
            for (k, &v) in now.iter().enumerate() {
                put_lane(b, lane + k, width, u64::from(v));
            }
            at += now.len();
            slots = rest;
        }
    }

    /// Copies `len` slots to an equal or higher position.
    pub fn move_up(&mut self, buf: &mut [u32; CHUNK], from: usize, to: usize, mut len: usize) {
        debug_assert!(from <= to);
        if from == to {
            return;
        }
        while len > 0 {
            let n = len.min(CHUNK);
            len -= n;
            self.read(from + len, 32, &mut buf[..n]);
            self.write(to + len, &buf[..n]);
        }
    }

    /// Copies `len` slots to an equal or lower position.
    pub fn move_down(&mut self, buf: &mut [u32; CHUNK], from: usize, to: usize, len: usize) {
        debug_assert!(from >= to);
        if from == to {
            return;
        }
        for done in (0..len).step_by(CHUNK) {
            let n = (len - done).min(CHUNK);
            self.read(from + done, 32, &mut buf[..n]);
            self.write(to + done, &buf[..n]);
        }
    }

    /// Moves lanes `lo..hi` of unit `u` up by one, over lane `hi`, and stores
    /// `carry` in lane `lo`.
    #[inline]
    pub fn shift_up(&mut self, u: usize, lo: usize, hi: usize, carry: u64) {
        let (b, width) = self.unit_mut(u);
        let (from, to) = (lo * width, (hi + 1) * width);
        for i in (from / 64..=(to - 1) / 64).rev() {
            let at = HEADER + 8 * i;
            let x = word(b, at);
            let below = if i > 0 {
                word(b, at - 8) >> (64 - width)
            } else {
                0
            };
            let m = window(from, to, i);
            put_word(b, at, x & !m | (x << width | below) & m);
        }
        put_lane(b, lo, width, carry);
    }

    /// Moves lanes `lo+1..=hi` of unit `u` down by one, over lane `lo`, and stores
    /// `carry` in lane `hi`.
    #[inline]
    pub fn shift_down(&mut self, u: usize, lo: usize, hi: usize, carry: u64) {
        let (b, width) = self.unit_mut(u);
        let (from, to) = (lo * width, (hi + 1) * width);
        for i in from / 64..=(to - 1) / 64 {
            let at = HEADER + 8 * i;
            let x = word(b, at);
            let above = if i + 1 < width {
                word(b, at + 8) << (64 - width)
            } else {
                0
            };
            let m = window(from, to, i);
            put_word(b, at, x & !m | (x >> width | above) & m);
        }
        put_lane(b, hi, width, carry);
    }
}

/// Read access that keeps the current unit resolved. Neighbouring slots are
/// usually read together, and resolving a unit costs more than reading a slot.
pub(crate) struct Reader<'a> {
    dir: &'a Directory,
    unit: usize,
    bytes: &'a [u8],
    width: usize,
    mask: u64,
}

impl<'a> Reader<'a> {
    #[inline]
    pub fn new(dir: &'a Directory, w: u32) -> Self {
        Self {
            dir,
            unit: usize::MAX,
            bytes: &[],
            width: 0,
            mask: mask(w),
        }
    }

    /// Reads slot `s`.
    #[inline]
    pub fn get(&mut self, s: usize) -> u64 {
        if s / UNIT != self.unit {
            self.unit = s / UNIT;
            (self.bytes, self.width) = self.dir.unit(self.unit);
        }
        lane(self.bytes, s % UNIT, self.width) & self.mask
    }
}

/// Bits of word `i` that fall into the bit range `from..to`.
#[inline]
const fn window(from: usize, to: usize, i: usize) -> u64 {
    let lo = from.saturating_sub(64 * i);
    let hi = if to < 64 * i + 64 { to - 64 * i } else { 64 };
    mask(hi as u32) & !mask(lo as u32)
}

#[inline]
fn lane(b: &[u8], lane: usize, width: usize) -> u64 {
    let (at, shift) = slot_at(lane, width);
    word(b, at) >> shift & mask(width as u32)
}

#[inline]
fn put_lane(b: &mut [u8], lane: usize, width: usize, v: u64) {
    debug_assert!(v <= mask(width as u32));
    let (at, shift) = slot_at(lane, width);
    let old = word(b, at);
    put_word(b, at, old & !(mask(width as u32) << shift) | v << shift);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn directory_addresses_are_dense() {
        let mut k = 0;
        let mut inside = 0;
        for u in 0..200_000 {
            assert_eq!(locate(u), (k, inside), "u={u}");
            inside += 1;
            if inside == units_in(k) {
                k += 1;
                inside = 0;
            }
        }
        let first: Vec<_> = (0..=10).map(locate).collect();
        let want = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)];
        assert_eq!(first[..7], want);
        assert_eq!(first[7..], [(4, 0), (4, 1), (4, 2), (4, 3)]);
        // Every level boundary, far beyond what can be allocated here.
        for l in 1..40 {
            let u = (1usize << l) - 1; // first unit of level l
            let (k, inside) = locate(u);
            let (before, last) = locate(u - 1);
            assert_eq!((before + 1, inside), (k, 0));
            assert_eq!(last + 1, units_in(before));
        }
    }

    fn filled(width: u8, salt: u64) -> (Directory, Vec<u64>) {
        let mut d = Directory::new();
        d.extend_to(3, width).unwrap();
        let v: Vec<u64> = (0..d.slots() as u64)
            .map(|s| (s + salt).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - u32::from(width)))
            .collect();
        for (s, &x) in v.iter().enumerate() {
            d.set(s, x);
        }
        (d, v)
    }

    #[test]
    fn packed_access_touches_one_slot() {
        for width in 4..=32 {
            let (mut d, mut v) = filled(width, 1);
            let heads: Vec<_> = (0..3).map(|u| (d.head(u), d.ends(u))).collect();
            for s in [0, 1, 62, 63, 64, 65, 100, 127, 128, 191] {
                for x in [0, mask(u32::from(width)), 5] {
                    d.set(s, x);
                    v[s] = x;
                    let all: Vec<u64> = (0..v.len()).map(|s| d.get(s, width.into())).collect();
                    assert_eq!(all, v, "w={width} s={s}");
                }
            }
            let after: Vec<_> = (0..3).map(|u| (d.head(u), d.ends(u))).collect();
            assert_eq!(heads, after);
        }
    }

    #[test]
    fn shifts_match_a_vector() {
        for width in 4..=32u8 {
            for (lo, hi) in [
                (0, 63),
                (0, 0),
                (63, 63),
                (5, 40),
                (1, 2),
                (31, 32),
                (0, 1),
                (62, 63),
            ] {
                let (mut d, mut v) = filled(width, 7);
                d.shift_up(1, lo, hi, 3);
                v.remove(64 + hi);
                v.insert(64 + lo, 3);
                let all: Vec<u64> = (0..v.len()).map(|s| d.get(s, width.into())).collect();
                assert_eq!(all, v, "up w={width} {lo}..{hi}");
                d.shift_down(1, lo, hi, 9);
                v.remove(64 + lo);
                v.insert(64 + hi, 9);
                let all: Vec<u64> = (0..v.len()).map(|s| d.get(s, width.into())).collect();
                assert_eq!(all, v, "down w={width} {lo}..{hi}");
            }
        }
    }

    #[test]
    fn widening_keeps_contents_with_mixed_layouts() {
        for width in 4..=30u8 {
            let (mut d, v) = filled(width, 3);
            d.set_occupied(1, 0x1234);
            d.set_ends(2, 0x8000_0000_0000_0001);
            d.set_offset(1, 200);
            for k in 0..d.blocks() {
                assert!(d.widen_block(k, width + 2).unwrap() > 0);
                assert!(d.check(width).is_ok());
                let all: Vec<u64> = (0..v.len()).map(|s| d.get(s, width.into())).collect();
                assert_eq!(all, v);
                assert_eq!(
                    (d.occupied(1), d.ends(2), d.offset(1)),
                    (0x1234, 0x8000_0000_0000_0001, 200)
                );
            }
            assert_eq!(d.widen_block(0, width + 2), Ok(0));
        }
    }

    #[test]
    fn failed_extension_leaves_no_trace() {
        let (mut d, _) = filled(8, 0);
        let before = (d.units(), d.blocks());
        for k in 0..8 {
            FAIL_AFTER.set(k);
            assert_eq!(d.extend_to(200, 8), Err(Error::Allocation));
            FAIL_AFTER.set(-1);
            assert_eq!((d.units(), d.blocks()), before);
        }
        d.extend_to(200, 8).unwrap();
        assert!(d.units() >= 200 && d.check(8).is_ok());
    }
}
