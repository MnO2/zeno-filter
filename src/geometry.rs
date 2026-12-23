//! Quotient-to-slot geometry and its growth schedule.
//!
//! With `B = 2^q` quotients and `N = floor(2^(q + e/r))` canonical slots,
//! quotient `i` lives at slot `floor(i * N / B)`. Because `N >= B` the mapping is
//! strictly increasing, so it can be inverted exactly; slots without a preimage
//! are gaps that only ever hold displaced entries. All arithmetic is integral.

use crate::config::{Config, Regime, MAX_SLOT_BITS};
use crate::error::Error;
use crate::schedule::{MIN_Q, SLOTS};

/// Canonical slot count `floor(2^(q + e/r))` from the committed table.
///
/// `r` must be one of 1, 2, 3, 4, 8 with `e < r`, and `q` must be tabulated.
pub(crate) fn slots(q: u8, r: u8, e: u8) -> u64 {
    debug_assert!(e < r);
    let start = match r {
        1 => 0,
        2 => 1,
        3 => 3,
        4 => 6,
        _ => 10,
    };
    SLOTS[usize::from(q - MIN_Q)][start + usize::from(e)]
}

/// One state of the growth schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Geometry {
    /// Quotient bits.
    pub q: u8,
    /// Physical slot width for newly written entries.
    pub w: u8,
    /// Step within the current period, `0..r`.
    pub e: u8,
    /// Completed doublings.
    pub p: u8,
    /// Steps per doubling.
    pub r: u8,
    /// Canonical slots, `floor(2^(q + e/r))`.
    pub n: u64,
    w0: u8,
    regime: Regime,
    max_q: u8,
}

impl Geometry {
    /// Initial geometry of an already validated configuration.
    pub fn new(cfg: &Config) -> Self {
        Self {
            q: cfg.q,
            w: cfg.slot_bits,
            e: 0,
            p: 0,
            r: cfg.growth_steps,
            n: slots(cfg.q, cfg.growth_steps, 0),
            w0: cfg.slot_bits,
            regime: cfg.regime,
            max_q: cfg.max_q,
        }
    }

    /// The geometry one growth step later, or the first limit in the way.
    pub fn next(&self) -> Result<Self, Error> {
        let mut g = *self;
        if self.e + 1 < self.r {
            g.e += 1;
        } else {
            if self.q >= self.max_q {
                return Err(Error::CapacityLimit);
            }
            g.e = 0;
            g.q += 1;
            g.p += 1;
            if self.regime == Regime::Widening {
                g.w = self.w0 + 2 * (u32::from(g.p) + 1).ilog2() as u8;
            }
            if g.w > MAX_SLOT_BITS {
                return Err(Error::WidthLimit);
            }
            if u16::from(g.q) + u16::from(g.w) - 1 > 64 {
                return Err(Error::HashBitsExhausted);
            }
        }
        g.n = slots(g.q, g.r, g.e);
        Ok(g)
    }

    /// Whether the recorded fields agree with the schedule.
    pub fn is_consistent(&self) -> bool {
        let w = match self.regime {
            Regime::Fixed => self.w0,
            Regime::Widening => self.w0 + 2 * (u32::from(self.p) + 1).ilog2() as u8,
        };
        self.e < self.r && self.w == w && self.n == slots(self.q, self.r, self.e)
    }

    /// Number of quotients, `2^q`.
    #[inline]
    pub fn quotients(&self) -> u64 {
        1 << self.q
    }

    /// The leading `q` bits of a digest.
    #[inline]
    pub fn quotient(&self, h: u64) -> u64 {
        h >> (64 - self.q)
    }

    /// The `w - 1` digest bits after the quotient, which is also the slot code
    /// of a fresh entry.
    #[inline]
    pub fn fresh_code(&self, h: u64) -> u64 {
        (h << self.q) >> (65 - self.w)
    }

    /// Canonical slot of quotient `i < 2^q`.
    #[inline]
    pub fn slot_of(&self, i: u64) -> u64 {
        debug_assert!(i < self.quotients());
        // i < 2^40 and n < 2^41, so the product needs at most 81 bits.
        ((u128::from(i) * u128::from(self.n)) >> self.q) as u64
    }

    /// Quotient stored at canonical slot `s`, or `None` if `s` is a gap.
    #[inline]
    pub fn quotient_at(&self, s: u64) -> Option<u64> {
        let i = if self.q <= 31 {
            // s < 2^32 and 2^q <= 2^31, so 64 bits are enough.
            (s << self.q).div_ceil(self.n)
        } else {
            (u128::from(s) << self.q).div_ceil(u128::from(self.n)) as u64
        };
        (i < self.quotients() && self.slot_of(i) == s).then_some(i)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn geometry(q: u8, r: u8, e: u8) -> Geometry {
        let mut g = Geometry::new(&Config::new(q, 8, r));
        g.e = e;
        g.n = slots(q, r, e);
        g
    }

    #[test]
    fn table_matches_every_committed_row() {
        let mut rows = 0;
        for line in include_str!("../harness/schedule.csv").lines().skip(1) {
            let v: Vec<u64> = line.split(',').map(|x| x.parse().unwrap()).collect();
            assert_eq!(slots(v[0] as u8, v[1] as u8, v[2] as u8), v[3], "{line}");
            rows += 1;
        }
        assert_eq!(rows, 630);
    }

    #[test]
    fn small_domains_invert_exactly() {
        for q in 6..=13 {
            for r in [1, 2, 3, 4, 8] {
                for e in 0..r {
                    let g = geometry(q, r, e);
                    let mut image = 0;
                    let mut next = 0;
                    for s in 0..g.n {
                        if let Some(i) = g.quotient_at(s) {
                            assert_eq!((i, g.slot_of(i)), (next, s));
                            next += 1;
                            image += 1;
                        }
                    }
                    assert_eq!(image, g.quotients(), "q={q} r={r} e={e}");
                }
            }
        }
    }

    #[test]
    fn large_domains_invert_at_boundaries() {
        let mut z = 0x9e37_79b9_7f4a_7c15_u64;
        for q in 14..=40u8 {
            for r in [1, 2, 3, 4, 8] {
                for e in 0..r {
                    let g = geometry(q, r, e);
                    let b = g.quotients();
                    let mut probes = vec![0, 1, b - 1];
                    for k in 1..q {
                        probes.extend([(1 << k) - 1, 1 << k, (1 << k) + 1]);
                    }
                    for _ in 0..64 {
                        z ^= z << 13;
                        z ^= z >> 7;
                        z ^= z << 17;
                        probes.push(z >> (64 - q));
                    }
                    for i in probes.into_iter().filter(|&i| i < b) {
                        let s = g.slot_of(i);
                        assert!(s >= i && s < g.n);
                        assert_eq!(g.quotient_at(s), Some(i), "q={q} r={r} e={e} i={i}");
                        // The neighbour is either the next quotient or a gap.
                        if s + 1 < g.n {
                            let t = g.quotient_at(s + 1);
                            assert!(t.is_none() || t == Some(i + 1));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn deliberate_difference_from_the_paper_figure() {
        // Fig. 5 draws q=2, r=2 with 3 -> 4; floor(2^(2.5)) = 5 gives 3 -> 3.
        assert_eq!((3 * 5) >> 2, 3);
        // Upstream rounds the running product and gets 361.
        assert_eq!(slots(8, 4, 2), 362);
    }

    #[test]
    fn limits_are_reported_in_order() {
        let cap = Geometry::new(&Config::new(6, 32, 1).with_max_q(6));
        assert_eq!(cap.next(), Err(Error::CapacityLimit));
        let width = Geometry::new(&Config::new(6, 32, 1).with_regime(Regime::Widening));
        assert_eq!(width.next(), Err(Error::WidthLimit));
        let bits = Geometry::new(&Config::new(33, 32, 1));
        assert_eq!(bits.next(), Err(Error::HashBitsExhausted));
        // A stretch inside a period needs no further digest bits.
        assert!(Geometry::new(&Config::new(33, 32, 2)).next().is_ok());
    }

    #[test]
    fn widening_from_wide_slots_ends_growth_early() {
        for (w, doublings) in [
            (26, 14),
            (27, 6),
            (28, 6),
            (29, 2),
            (30, 2),
            (31, 0),
            (32, 0),
        ] {
            for r in [1, 4] {
                let cfg = Config::new(8, w, r).with_regime(Regime::Widening);
                let mut g = Geometry::new(&cfg);
                let end = loop {
                    match g.next() {
                        Ok(next) => g = next,
                        Err(e) => break e,
                    }
                };
                assert_eq!((g.p, end), (doublings, Error::WidthLimit), "w={w} r={r}");
            }
        }
    }

    #[test]
    fn widening_schedule() {
        let cfg = Config::new(6, 4, 1).with_regime(Regime::Widening);
        let mut g = Geometry::new(&cfg);
        let mut widths = vec![g.w];
        for _ in 0..8 {
            g = g.next().unwrap();
            assert!(g.is_consistent());
            widths.push(g.w);
        }
        assert_eq!(widths, [4, 6, 6, 8, 8, 8, 8, 10, 10]);
    }
}
