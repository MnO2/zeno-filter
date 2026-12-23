//! M2 model: uncompressed runs, explicit void intervals, out-of-place growth.
//!
//! Follows the published algorithm step by step with none of the packing:
//! canonical slots, intermediate stretches, payload sacrifice, widening, and
//! voids kept as dyadic quotient intervals that are deleted eagerly. Shares no
//! code with the crate. Every growth step builds a complete second table.

use std::collections::BTreeMap;

/// Significant payload bits and their value.
type Entry = (u8, u64);

#[derive(Clone, Debug)]
pub struct RunsModel {
    pub q: u8,
    pub w: u8,
    pub e: u8,
    pub p: u8,
    r: u8,
    w0: u8,
    widen: bool,
    pub n: u64,
    /// One uncompressed run per canonical slot.
    runs: Vec<Vec<Entry>>,
    /// `(level, block)` covers quotients `block << level ..` for `2^level`.
    voids: BTreeMap<(u8, u64), u64>,
    len: u64,
}

fn table_size(q: u8, e: u8, r: u8) -> u64 {
    // Largest n with n^r <= 2^(q*r + e).
    let goal = u32::from(q) * u32::from(r) + u32::from(e);
    let mut n = 1u64 << q;
    for bit in (0..q).rev() {
        let t = n | 1 << bit;
        let mut pow = vec![1u64]; // little-endian base 2^32 digits
        for _ in 0..r {
            let mut out = vec![0u64; pow.len() + 2];
            for (i, &d) in pow.iter().enumerate() {
                let mut carry = 0;
                for (j, part) in [t & 0xffff_ffff, t >> 32].into_iter().enumerate() {
                    let v = out[i + j] + d * part + carry;
                    out[i + j] = v & 0xffff_ffff;
                    carry = v >> 32;
                }
                let mut k = i + 2;
                while carry > 0 {
                    let v = out[k] + carry;
                    out[k] = v & 0xffff_ffff;
                    carry = v >> 32;
                    k += 1;
                }
            }
            pow = out;
        }
        let top = pow.iter().rposition(|&d| d != 0).unwrap();
        let bits = top as u32 * 32 + (64 - pow[top].leading_zeros());
        let exact = pow[..top].iter().all(|&d| d == 0) && pow[top].is_power_of_two();
        if bits <= goal || (bits == goal + 1 && exact) {
            n = t;
        }
    }
    n
}

impl RunsModel {
    pub fn new(q: u8, w: u8, r: u8, widen: bool) -> Self {
        Self {
            q,
            w,
            e: 0,
            p: 0,
            r,
            w0: w,
            widen,
            n: 1 << q,
            runs: vec![Vec::new(); 1 << q],
            voids: BTreeMap::new(),
            len: 0,
        }
    }

    fn home(&self, h: u64) -> (u64, usize) {
        let i = h >> (64 - self.q);
        (i, ((u128::from(i) * u128::from(self.n)) >> self.q) as usize)
    }

    fn covers(&self, (m, v): Entry, h: u64) -> bool {
        (h << self.q) >> (64 - m) == v
    }

    pub fn insert(&mut self, h: u64) {
        let m = self.w - 1;
        let (_, s) = self.home(h);
        self.runs[s].push((m, (h << self.q) >> (64 - m)));
        self.len += 1;
    }

    pub fn contains(&self, h: u64) -> bool {
        let (i, s) = self.home(h);
        self.runs[s].iter().any(|&t| self.covers(t, h))
            || (0..=self.q).any(|d| self.voids.contains_key(&(d, i >> d)))
    }

    pub fn remove(&mut self, h: u64) -> bool {
        let (i, s) = self.home(h);
        let best = (0..self.runs[s].len())
            .filter(|&k| self.covers(self.runs[s][k], h))
            .max_by_key(|&k| self.runs[s][k].0);
        if let Some(k) = best {
            self.runs[s].swap_remove(k);
        } else {
            // The shortest interval is the longest remaining prefix.
            let hit = (0..=self.q)
                .map(|d| (d, i >> d))
                .find(|key| self.voids.contains_key(key));
            let Some(key) = hit else { return false };
            let count = self.voids.get_mut(&key).unwrap();
            *count -= 1;
            if *count == 0 {
                self.voids.remove(&key);
            }
        }
        self.len -= 1;
        true
    }

    pub fn grow(&mut self) {
        let old = self.clone();
        let stretch = self.e + 1 < self.r;
        if stretch {
            self.e += 1;
        } else {
            self.e = 0;
            self.q += 1;
            self.p += 1;
            if self.widen {
                self.w = self.w0 + 2 * (u32::from(self.p) + 1).ilog2() as u8;
            }
        }
        self.n = table_size(self.q, self.e, self.r);
        self.runs = vec![Vec::new(); self.n as usize];
        for (s, run) in old.runs.iter().enumerate() {
            if run.is_empty() {
                continue;
            }
            // Recover the quotient from the old address, never by re-rounding.
            let i = (s as u128 * (1u128 << old.q)).div_ceil(u128::from(old.n)) as u64;
            for &(m, v) in run {
                if stretch {
                    let t = ((u128::from(i) * u128::from(self.n)) >> self.q) as usize;
                    self.runs[t].push((m, v));
                } else {
                    let child = 2 * i + (v >> (m - 1));
                    if m > 1 {
                        self.runs[child as usize].push((m - 1, v & ((1 << (m - 1)) - 1)));
                    }
                }
            }
        }
        if !stretch {
            // Existing voids cover both children; new ones start at one quotient.
            let mut voids: BTreeMap<(u8, u64), u64> = old
                .voids
                .iter()
                .map(|(&(d, b), &c)| ((d + 1, b), c))
                .collect();
            for (s, run) in old.runs.iter().enumerate() {
                let i = (s as u128 * (1u128 << old.q)).div_ceil(u128::from(old.n)) as u64;
                for &(m, v) in run {
                    if m == 1 {
                        *voids.entry((0, 2 * i + v)).or_default() += 1;
                    }
                }
            }
            self.voids = voids;
        }
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    /// Slots the published marker encoding would use, without counters.
    pub fn uncompressed_slots(&self) -> u64 {
        let voids: u64 = self
            .voids
            .iter()
            .map(|(&(d, _), &c)| if d == 0 { 2 * c } else { c << d })
            .sum();
        self.runs.iter().map(|r| r.len() as u64).sum::<u64>() + voids
    }

    /// Bytes of the plain representation, for the out-of-place comparison.
    pub fn heap_bytes(&self) -> usize {
        self.runs.capacity() * size_of::<Vec<Entry>>()
            + self
                .runs
                .iter()
                .map(|r| r.capacity() * size_of::<Entry>())
                .sum::<usize>()
    }
}
