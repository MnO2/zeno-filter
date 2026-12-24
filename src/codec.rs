//! Slot codes, counted entries and void markers.
//!
//! A `w`-bit slot holding an entry with `m` remembered digest bits (`1..w`)
//! reads, from the most significant bit, `w-m-1` ones, a zero, and the `m`
//! bits. Fresh entries have `m = w - 1`; each doubling moves the first of those
//! bits into the quotient. The two codes left over, with no remembered bits,
//! never denote an entry and introduce the marker section of a run instead.
//!
//! A run is a sequence of counted entries in ascending code order, optionally
//! followed by one marker section that extends to the end of the run:
//!
//! | entry count | slots |
//! |---|---|
//! | 1, 2 | the code, once or twice |
//! | 3 or more | the code three times, a digit count, then `count - 3` in base `2^w` |
//!
//! Codes ascend strictly between entries, so three equal slots cannot arise in
//! any other way and decoding never needs to look past the entry.

/// Largest count of one code. Leaves room for four counters in a marker.
pub(crate) const MAX_COUNT: u64 = 1 << 60;
/// Slots of the longest counted entry (`w = 4`).
pub(crate) const MAX_ENTRY_SLOTS: usize = 4 + 15;
/// Slots of the longest marker section (`w = 4`).
pub(crate) const MAX_MARK_SLOTS: usize = 1 + 4 * 21;

/// `n` low bits set.
#[inline]
pub(crate) const fn mask(n: u32) -> u64 {
    if n >= 64 {
        u64::MAX
    } else {
        (1 << n) - 1
    }
}

/// Marker code for the end of a void sequence, `B` in the paper.
#[inline]
pub(crate) const fn end_code(w: u32) -> u64 {
    mask(w)
}

/// Marker code for the inside of a void sequence, `C` in the paper.
/// Every code at or above it belongs to a marker section.
#[inline]
pub(crate) const fn mid_code(w: u32) -> u64 {
    mask(w) - 1
}

/// Remembered digest bits of an ordinary code.
#[inline]
pub(crate) const fn payload_bits(code: u64, w: u32) -> u32 {
    w - 1 - (!(code << (64 - w))).leading_zeros()
}

/// The ordinary code holding the low `m` bits of `payload`.
#[inline]
pub(crate) const fn make_code(payload: u64, m: u32, w: u32) -> u64 {
    (mask(w - m - 1) << (m + 1)) | (payload & mask(m))
}

/// Whether an ordinary code covers the digest whose fresh code is `fresh`.
#[inline]
pub(crate) const fn covers(code: u64, fresh: u64, w: u32) -> bool {
    let ones = (!(code << (64 - w))).leading_zeros();
    fresh >> ones == code & mask(w - 1 - ones)
}

/// What an ordinary code becomes when its quotient gains a bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Split {
    /// Belongs to child `.0` with the new code `.1`.
    Entry(usize, u64),
    /// Has no bits left and becomes a void at child `.0`.
    Void(usize),
}

/// Moves the first remembered bit of `code` into the quotient and re-encodes the
/// rest for slot width `to`.
#[inline]
pub(crate) const fn sacrifice(code: u64, from: u32, to: u32) -> Split {
    let m = payload_bits(code, from);
    let child = (code >> (m - 1) & 1) as usize;
    if m == 1 {
        Split::Void(child)
    } else {
        Split::Entry(child, make_code(code, m - 1, to))
    }
}

/// Slots written on the stack before they are copied into a table.
#[derive(Clone, Copy)]
pub(crate) struct SlotBuf<const N: usize> {
    data: [u32; N],
    len: usize,
}

impl<const N: usize> SlotBuf<N> {
    pub const fn new() -> Self {
        Self {
            data: [0; N],
            len: 0,
        }
    }
    #[inline]
    pub fn push(&mut self, v: u64) {
        self.data[self.len] = v as u32;
        self.len += 1;
    }
    #[inline]
    pub fn as_slice(&self) -> &[u32] {
        &self.data[..self.len]
    }
}

/// Base-`2^w` digits needed for `v`; zero needs none.
#[inline]
const fn digits(v: u64, w: u32) -> u32 {
    (64 - v.leading_zeros()).div_ceil(w)
}

/// Slots taken by `count >= 1` copies of one code.
#[inline]
pub(crate) const fn entry_len(count: u64, w: u32) -> usize {
    match count {
        0..=2 => count as usize,
        _ => 4 + digits(count - 3, w) as usize,
    }
}

/// Encodes `count` copies of `code`.
#[inline]
pub(crate) fn encode_entry(code: u64, count: u64, w: u32) -> SlotBuf<MAX_ENTRY_SLOTS> {
    debug_assert!(code < mid_code(w) && count <= MAX_COUNT);
    let mut out = SlotBuf::new();
    for _ in 0..count.min(3) {
        out.push(code);
    }
    if count >= 3 {
        let n = digits(count - 3, w);
        out.push(u64::from(n));
        for k in (0..n).rev() {
            out.push((count - 3) >> (k * w) & mask(w));
        }
    }
    out
}

/// Decodes the entry at `at` in a run that ends before `end`. Returns its count and
/// slot length, or `None` if the run ends inside it.
#[inline]
pub(crate) fn decode_entry(
    mut get: impl FnMut(usize) -> u64,
    at: usize,
    end: usize,
    w: u32,
) -> Option<(u64, usize)> {
    let code = get(at);
    if at + 1 == end || get(at + 1) != code {
        return Some((1, 1));
    }
    if at + 2 == end || get(at + 2) != code {
        return Some((2, 2));
    }
    if at + 3 >= end {
        return None;
    }
    let n = get(at + 3) as usize;
    if n > end - (at + 4) {
        return None;
    }
    let mut extra = 0;
    for k in 0..n {
        if extra > MAX_COUNT >> w {
            return None;
        }
        extra = extra << w | get(at + 4 + k);
    }
    (extra <= MAX_COUNT - 3).then_some((extra + 3, 4 + n))
}

/// Void bookkeeping of one quotient.
///
/// A void whose remembered prefix is `d` bits shorter than the quotient covers
/// the `2^d` aligned quotients starting at a multiple of `2^d`. Each covered
/// quotient counts it once: as a single (`d = 0`), as an end if it is the first
/// or last of the interval, or as inside. Because the intervals are aligned and
/// nested, all ends at one quotient are shorter than everything counted inside.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Marks {
    /// Voids covering only this quotient.
    pub singles: u64,
    /// Longer voids starting or ending here.
    pub ends: u64,
    /// Voids that merely pass through, less those already deleted from here.
    pub inside: u64,
    /// Ends deleted from here whose sequence has not been cleaned up yet.
    pub drops: u64,
}

impl Marks {
    /// Nothing to record.
    #[inline]
    pub fn is_empty(&self) -> bool {
        *self == Self::default()
    }

    /// Whether a void may still cover this quotient. Never negative while a
    /// live void covers it; may stay positive after a delete elsewhere.
    #[inline]
    pub fn is_live(&self) -> bool {
        self.singles > 0 || self.ends > self.drops || self.inside > 0
    }

    /// Consumes the shortest void covering this quotient. Returns whether the
    /// delete was deferred, or `None` if nothing is left to consume.
    ///
    /// Singles are exact and go first. Ends only gain a drop mark, because the
    /// matching end of the sequence still counts on finding them. An inside
    /// count carries no structure and is reduced directly.
    #[inline]
    pub fn consume(&mut self) -> Option<bool> {
        if self.singles > 0 {
            self.singles -= 1;
            return Some(false);
        }
        if self.ends > self.drops {
            self.drops += 1;
        } else if self.inside > 0 {
            self.inside -= 1;
        } else {
            return None;
        }
        Some(true)
    }

    /// Marks of both children after a doubling, given the voids created there.
    /// Requires `drops == 0`.
    #[inline]
    pub fn split(&self, odd: bool, new_singles: [u64; 2]) -> [Self; 2] {
        debug_assert!(self.drops == 0);
        // The child on the outer side of the pair keeps the old ends as ends;
        // the inner child sees them pass through.
        let outer = usize::from(odd);
        let mut out = [Self::default(); 2];
        for (child, mark) in out.iter_mut().enumerate() {
            mark.singles = new_singles[child];
            mark.ends = self.singles;
            mark.inside = self.inside;
            if child == outer {
                mark.ends += self.ends;
            } else {
                mark.inside += self.ends;
            }
        }
        out
    }

    /// Encodes the marker section for slot width `w`.
    ///
    /// The section always runs to the end of its run, so its length is known to
    /// the decoder and selects the layout. `b` and `c` are the marker codes,
    /// `P(x, y)` packs two small numbers into one slot and `V` is a varint:
    ///
    /// | slots | layout | meaning |
    /// |---|---|---|
    /// | 1 | `C`; `B` | one inside; one end |
    /// | 2 | `C B`; `B C`; `C C`; `B B` | one single; one end, one inside; two inside; two ends |
    /// | 3 | `B e i` | ends, inside |
    /// | 3 | `C s P(e,i)`; `C 0 P(e,d)` | with singles; with drops |
    /// | 4 | `C s e i`; `C 0 P(e,d) i` | the same with a larger inside count |
    /// | 4+ | `B V(e) V(i)` | large ends, inside |
    /// | 5+ | `C V(s) V(e) V(i) V(d)` | anything |
    ///
    /// Lowering any field never lengthens the section, so cleaning up never
    /// needs a free slot.
    pub fn encode(&self, w: u32) -> SlotBuf<MAX_MARK_SLOTS> {
        let (b, c) = (end_code(w), mid_code(w));
        let Self {
            singles: s,
            ends: e,
            inside: i,
            drops: d,
        } = *self;
        let mut out = SlotBuf::new();
        let mut put = |slots: &[u64]| slots.iter().for_each(|&v| out.push(v));
        let raw = 1u64 << w;
        let (hi, lo) = (1u64 << (w / 2), 1u64 << (w - w / 2));
        let pack = |x: u64, y: u64| x << (w - w / 2) | y;
        match (s, e, i, d) {
            (0, 0, 0, 0) => {}
            (0, 0, 1, 0) => put(&[c]),
            (0, 1, 0, 0) => put(&[b]),
            (1, 0, 0, 0) => put(&[c, b]),
            (0, 1, 1, 0) => put(&[b, c]),
            (0, 0, 2, 0) => put(&[c, c]),
            (0, 2, 0, 0) => put(&[b, b]),
            (0, _, _, 0) if e < raw && i < raw => put(&[b, e, i]),
            (0, _, _, 0) => {
                put(&[b]);
                put_varint(&mut out, e, w);
                put_varint(&mut out, i, w);
            }
            (_, _, _, 0) if s < raw && e < hi && i < lo => put(&[c, s, pack(e, i)]),
            (0, _, 0, _) if e < hi && d < lo => put(&[c, 0, pack(e, d)]),
            (_, _, _, 0) if s < raw && e < raw && i < raw => put(&[c, s, e, i]),
            (0, _, _, _) if e < hi && d < lo && i < raw => put(&[c, 0, pack(e, d), i]),
            _ => {
                put(&[c]);
                for v in [s, e, i, d] {
                    put_varint(&mut out, v, w);
                }
            }
        }
        out
    }

    /// Decodes the marker section occupying `at..end`, which is not empty. `None` if
    /// malformed.
    pub fn decode(
        mut get: impl FnMut(usize) -> u64,
        at: usize,
        end: usize,
        w: u32,
    ) -> Option<Self> {
        let (b, c) = (end_code(w), mid_code(w));
        let mark = |singles, ends, inside, drops| {
            Some(Self {
                singles,
                ends,
                inside,
                drops,
            })
        };
        let first = get(at);
        if first < c {
            return None;
        }
        let unpack = |v: u64| (v >> (w - w / 2), v & mask(w - w / 2));
        match end - at {
            1 if first == c => mark(0, 0, 1, 0),
            1 => mark(0, 1, 0, 0),
            2 => match (first == b, get(end - 1) == b) {
                (false, true) => mark(1, 0, 0, 0),
                (true, false) if get(end - 1) == c => mark(0, 1, 1, 0),
                (false, false) if get(end - 1) == c => mark(0, 0, 2, 0),
                (true, true) => mark(0, 2, 0, 0),
                _ => None,
            },
            3 if first == b => mark(0, get(at + 1), get(end - 1), 0),
            3 => {
                let (s, (e, y)) = (get(at + 1), unpack(get(end - 1)));
                if s > 0 {
                    mark(s, e, y, 0)
                } else {
                    mark(0, e, 0, y)
                }
            }
            4 if first == c => {
                let (s, v) = (get(at + 1), get(at + 2));
                if s > 0 {
                    mark(s, v, get(end - 1), 0)
                } else {
                    let (e, d) = unpack(v);
                    mark(0, e, get(end - 1), d)
                }
            }
            _ => {
                let mut at = at + 1;
                let mut next = || take_varint(&mut get, &mut at, end, w);
                let m = if first == b {
                    mark(0, next()?, next()?, 0)
                } else {
                    mark(next()?, next()?, next()?, next()?)
                };
                if at == end {
                    m
                } else {
                    None
                }
            }
        }
    }
}

/// Overwrites the end count of an encoded marker section by a smaller one.
///
/// The section keeps its length and still decodes, with the same singles and drops.
/// Forms without a field for the ends turn each missing one into an inside, so the
/// inside count may come out higher, never lower. A section may say that there are
/// no marks at all, which [`Marks::encode`] never writes.
pub(crate) fn lower_ends(section: &mut [u32], ends: u64, w: u32) {
    let (b, c) = (end_code(w) as u32, mid_code(w) as u32);
    let low = w - w / 2;
    let repack = |old: u32| (ends << low) as u32 | old & mask(low) as u32;
    let first = section[0];
    match section.len() {
        1 | 2 => {
            for (k, v) in section.iter_mut().enumerate() {
                if *v == b && k as u64 >= ends {
                    *v = c;
                }
            }
        }
        3 if first == b => section[1] = ends as u32,
        4 if first == c && section[1] > 0 => section[2] = ends as u32,
        3 => section[2] = repack(section[2]),
        4 if first == c => section[2] = repack(section[2]),
        _ => {
            let more = 1u32 << (w - 1);
            let mut at = 1;
            if first == c {
                // Past the singles.
                while section[at] >= more {
                    at += 1;
                }
                at += 1;
            }
            // Leading zeros fill the digits that are no longer needed.
            let mut v = ends;
            while section[at] >= more {
                section[at] = more | v as u32 & (more - 1);
                v >>= w - 1;
                at += 1;
            }
            section[at] = v as u32;
        }
    }
}

fn put_varint<const N: usize>(out: &mut SlotBuf<N>, mut v: u64, w: u32) {
    let more = 1u64 << (w - 1);
    while v >= more {
        out.push(more | (v & (more - 1)));
        v >>= w - 1;
    }
    out.push(v);
}

fn take_varint(
    mut get: impl FnMut(usize) -> u64,
    at: &mut usize,
    end: usize,
    w: u32,
) -> Option<u64> {
    let more = 1u64 << (w - 1);
    let (mut v, mut shift) = (0, 0);
    loop {
        if *at >= end || shift > 60 {
            return None;
        }
        let digit = get(*at);
        *at += 1;
        let part = digit & (more - 1);
        if shift > 0 && part > mask(63 - shift.min(63)) {
            return None;
        }
        v |= part << shift;
        if digit < more {
            return Some(v);
        }
        shift += w - 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(slots: &[u32]) -> impl Fn(usize) -> u64 + '_ {
        |k| u64::from(slots[k])
    }

    #[test]
    fn worked_example() {
        // 0|1011 in five bits, then a doubling moves the leading 1 out.
        assert_eq!(payload_bits(0b01011, 5), 4);
        assert_eq!(sacrifice(0b01011, 5, 5), Split::Entry(1, 0b10011));
        assert_eq!(sacrifice(0b01011, 5, 7), Split::Entry(1, 0b111_0011));
        assert_eq!(sacrifice(0b1100, 4, 4), Split::Void(0));
        assert_eq!(sacrifice(0b1101, 4, 6), Split::Void(1));
    }

    #[test]
    fn every_code_round_trips() {
        for w in 4..=10 {
            let mut seen = vec![false; 1 << w];
            for m in 1..w {
                for v in 0..1u64 << m {
                    let code = make_code(v, m, w);
                    assert!(code < mid_code(w));
                    assert!(!std::mem::replace(&mut seen[code as usize], true));
                    assert_eq!((payload_bits(code, w), code & mask(m)), (m, v));
                }
            }
            // Exactly the two marker codes are unused.
            let free: Vec<usize> = (0..1 << w).filter(|&k| !seen[k]).collect();
            assert_eq!(free, [mid_code(w) as usize, end_code(w) as usize]);
        }
    }

    #[test]
    fn covering_is_prefix_comparison() {
        for w in 4..=8 {
            for fresh in 0..1u64 << (w - 1) {
                for m in 1..w {
                    for v in 0..1u64 << m {
                        let want = fresh >> (w - 1 - m) == v;
                        assert_eq!(covers(make_code(v, m, w), fresh, w), want);
                    }
                }
            }
        }
    }

    #[test]
    fn sacrifice_keeps_the_prefix_and_child_order() {
        for w in 4..=9 {
            for to in [w, w + 2] {
                let mut last = [None; 2];
                for code in 0..mid_code(w) {
                    let m = payload_bits(code, w);
                    let v = code & mask(m);
                    match sacrifice(code, w, to) {
                        Split::Void(d) => assert_eq!((m, v as usize), (1, d)),
                        Split::Entry(d, new) => {
                            let n = payload_bits(new, to);
                            assert_eq!(n, m - 1);
                            assert_eq!((d as u64) << n | (new & mask(n)), v);
                            // Ascending parents give ascending children.
                            assert!(last[d].is_none_or(|x| x < new));
                            last[d] = Some(new);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn counted_entries() {
        for w in 4..=10 {
            let base = 1u64 << w;
            let counts = [1, 2, 3, 4, 5, base + 1, base + 2, base + 3, base + 4]
                .into_iter()
                .chain([base * base + 2, base * base + 3, MAX_COUNT - 1, MAX_COUNT]);
            for count in counts {
                for code in [0, 1, base / 2, mid_code(w) - 1] {
                    let buf = encode_entry(code, count, w);
                    let mut s = buf.as_slice().to_vec();
                    assert_eq!(s.len(), entry_len(count, w));
                    let whole = decode_entry(read(&s), 0, s.len(), w);
                    assert_eq!(whole, Some((count, s.len())), "w={w} n={count}");
                    // Any legal successor leaves the entry unchanged.
                    let n = s.len();
                    for next in [code + 1, mid_code(w), end_code(w)] {
                        s.push(next as u32);
                        assert_eq!(decode_entry(read(&s), 0, n + 1, w), Some((count, n)));
                        s.pop();
                    }
                    // Truncated counters are refused, never read past the end.
                    for cut in 3..n {
                        assert_eq!(decode_entry(read(&s), 0, cut, w), None);
                    }
                }
            }
        }
    }

    fn samples(w: u32) -> Vec<u64> {
        let (r, h) = (1u64 << w, 1u64 << (w - 1));
        let (hi, lo) = (1u64 << (w / 2), 1u64 << (w - w / 2));
        let mut v = vec![0, 1, 2, 3, 4, hi - 1, hi, lo - 1, lo, h - 1, h, r - 1, r];
        v.extend([h.saturating_mul(h), (h * h).saturating_mul(h), MAX_COUNT]);
        v.retain(|&x| x <= MAX_COUNT);
        v.sort_unstable();
        v.dedup();
        v
    }

    #[test]
    fn marks_round_trip_and_never_grow_when_lowered() {
        for w in [4, 5, 6, 7, 9, 16, 32] {
            let v = samples(w);
            let mut size = std::collections::HashMap::new();
            for (si, &singles) in v.iter().enumerate() {
                for (ei, &ends) in v.iter().enumerate() {
                    for (ii, &inside) in v.iter().enumerate() {
                        for (di, &drops) in v.iter().enumerate() {
                            let m = Marks {
                                singles,
                                ends,
                                inside,
                                drops,
                            };
                            let buf = m.encode(w);
                            let s = buf.as_slice();
                            assert!(s.iter().all(|&x| u64::from(x) <= mask(w)));
                            assert_eq!(s.is_empty(), m.is_empty());
                            if !s.is_empty() {
                                let back = Marks::decode(read(s), 0, s.len(), w);
                                assert_eq!(back, Some(m), "w={w} {s:?}");
                            }
                            // Compare with each field one sample lower.
                            for (a, b, c, d) in
                                [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
                            {
                                if si >= a && ei >= b && ii >= c && di >= d {
                                    let below: usize = size[&(si - a, ei - b, ii - c, di - d)];
                                    assert!(below <= s.len(), "w={w} {m:?}");
                                } else {
                                    continue;
                                }
                            }
                            size.insert((si, ei, ii, di), s.len());
                        }
                    }
                }
            }
        }
    }

    /// Exhaustive over small counts: one less of anything never takes more room,
    /// so settling deferred removals cannot run out of slots.
    #[test]
    fn every_smaller_mark_fits() {
        for (w, top) in [(4, 36), (5, 40)] {
            let n = top + 1;
            let mut sizes = Vec::with_capacity(n * n * n * n);
            for id in 0..n * n * n * n {
                let digit = |step: usize| (id / step % n) as u64;
                let m = Marks {
                    singles: digit(1),
                    ends: digit(n),
                    inside: digit(n * n),
                    drops: digit(n * n * n),
                };
                let size = m.encode(w).as_slice().len();
                for step in [1, n, n * n, n * n * n] {
                    let fits = digit(step) == 0 || sizes[id - step] <= size;
                    assert!(fits, "w={w} {m:?}");
                }
                sizes.push(size);
            }
        }
    }

    #[test]
    fn ends_are_lowered_in_place() {
        let mut emptied = 0;
        for w in [4, 5, 6, 7, 9, 16, 32] {
            let v = samples(w);
            for m in v.iter().flat_map(|&singles| {
                let v = &v;
                v.iter().flat_map(move |&ends| {
                    v.iter().flat_map(move |&inside| {
                        v.iter().map(move |&drops| Marks {
                            singles,
                            ends,
                            inside,
                            drops,
                        })
                    })
                })
            }) {
                let fewer = v.iter().copied().chain(m.ends.checked_sub(1));
                for ends in fewer.filter(|&x| x < m.ends) {
                    let mut s = m.encode(w).as_slice().to_vec();
                    lower_ends(&mut s, ends, w);
                    let got = Marks::decode(read(&s), 0, s.len(), w).unwrap();
                    let want = Marks {
                        ends,
                        inside: got.inside,
                        ..m
                    };
                    assert_eq!(got, want, "w={w} {m:?}");
                    assert!(got.inside >= m.inside, "w={w} {m:?} {ends}");
                    emptied += u32::from(got.is_empty());
                }
            }
        }
        assert!(emptied > 0);
    }

    /// Exhaustive over short marker sections: decoding is total and bounded, and
    /// what decodes has no shorter encoding than ours.
    #[test]
    fn arbitrary_marker_sections_never_panic() {
        for w in 4..=5 {
            for len in 1..=4usize {
                for bits in 0..1u64 << (w * len as u32) {
                    let s: Vec<u32> = (0..len)
                        .map(|k| (bits >> (w * k as u32) & mask(w)) as u32)
                        .collect();
                    let get = |k: usize| u64::from(*s.get(k).expect("read past the section"));
                    if let Some(m) = Marks::decode(get, 0, len, w) {
                        assert!(m.encode(w).as_slice().len() <= len, "w={w} {s:?}");
                    }
                    let _ = decode_entry(get, 0, len, w);
                }
            }
        }
        let ones = [0xffff_ffffu32; 200];
        assert_eq!(Marks::decode(|_| u64::from(ones[0]), 0, 200, 32), None);
        // Fifteen digits of fifteen: the largest four-bit counter is refused
        // because it exceeds the count limit.
        assert_eq!(decode_entry(|_| 15, 0, 200, 4), None);
    }

    #[test]
    fn split_matches_the_interval_definition() {
        // Enumerate voids over 16 quotients and recount after a doubling.
        let count = |iv: &[(u32, u64)], i: u64| {
            let mut m = Marks::default();
            for &(d, b) in iv {
                if i >> d == b {
                    let low = i & mask(d);
                    if d == 0 {
                        m.singles += 1;
                    } else if low == 0 || low == mask(d) {
                        m.ends += 1;
                    } else {
                        m.inside += 1;
                    }
                }
            }
            m
        };
        let all: Vec<(u32, u64)> = (0..=4)
            .flat_map(|d| (0..16 >> d).map(move |b| (d, b)))
            .collect();
        for x in &all {
            for y in &all {
                let old = [*x, *y, *x];
                let new: Vec<_> = old.iter().map(|&(d, b)| (d + 1, b)).collect();
                for i in 0..16 {
                    let kids = count(&old, i).split(i & 1 == 1, [0, 0]);
                    assert_eq!(kids, [count(&new, 2 * i), count(&new, 2 * i + 1)]);
                }
            }
        }
    }
}
