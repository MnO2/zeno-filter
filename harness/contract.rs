#![allow(dead_code)]
pub trait Subject: Sized {
    fn new(q: u8, w: u8, r: u8, widen: bool) -> Self;
    fn add(&mut self, h: u64);
    fn del(&mut self, h: u64);
    fn has(&self, h: u64) -> bool;
    fn grow(&mut self);
    fn state(&self) -> (u8, u8, u8, u64, u64); // q,w,e,N,logical copies
    fn check(&self);
}
pub fn top(h: u64, n: u8) -> u64 {
    h >> (64 - n)
}
pub fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
// Deliberately independent: tokens keep the prefix seen at birth, no RSQF.
#[derive(Default)]
pub struct Tokens(Vec<(u64, u8)>);
impl Tokens {
    pub fn add(&mut self, h: u64, bits: u8) {
        self.0.push((top(h, bits), bits))
    }
    pub fn has(&self, h: u64) -> bool {
        self.0.iter().any(|&(v, n)| top(h, n) == v)
    }
    pub fn del(&mut self, h: u64) {
        let idx = self
            .0
            .iter()
            .enumerate()
            .filter(|&(_, &(v, n))| top(h, n) == v)
            .max_by_key(|x| x.1 .1)
            .unwrap()
            .0;
        self.0.swap_remove(idx);
    }
}
// floor(2^q * 2^(e/r)) via exact integer root for small tests.
pub fn slots(q: u8, e: u8, r: u8) -> u64 {
    assert!(r >= 1 && e < r && u32::from(q + 1) * u32::from(r) < 128);
    let goal = 1_u128 << (q * r + e);
    let (mut lo, mut hi) = (1_u64 << q, 2_u64 << q);
    while hi - lo > 1 {
        let m = (lo + hi) / 2;
        if (m as u128).pow(r as u32) <= goal {
            lo = m
        } else {
            hi = m
        }
    }
    lo
}
pub fn cohort<S: Subject>() {
    for r in [1, 2, 3, 4, 8] {
        for widen in [true, false] {
            let mut s = S::new(8, 4, r, widen);
            let mut o = Tokens::default();
            for i in 0..48 {
                s.add(mix(i));
                o.add(mix(i), 11)
            }
            for g in 0..=5 * r {
                let p = g / r;
                let e = g % r;
                let w = if widen {
                    4 + 2 * (p + 1).ilog2() as u8
                } else {
                    4
                };
                assert_eq!(
                    s.state(),
                    (8 + p, w, e, slots(8 + p, e, r), 48),
                    "r={r} step={g}"
                );
                s.check();
                for i in 0..2048 {
                    let h = i << 53;
                    assert_eq!(s.has(h), o.has(h), "r={r} g={g} prefix={i}")
                }
                if g < 5 * r {
                    s.grow()
                }
            }
        }
    }
}
pub fn collision<S: Subject>() {
    let mut s = S::new(8, 4, 1, false);
    let a = 0;
    let b = 1u64 << 52;
    s.add(b);
    s.grow();
    s.add(a);
    s.del(a);
    assert!(s.has(b), "removed broader prefix");
    for _ in 0..4 {
        s.grow();
        s.check();
        assert!(s.has(b))
    }
    s.add(b);
    s.add(b);
    s.del(b);
    s.del(b);
    s.grow();
    s.check();
    assert!(s.has(b));
    s.del(b);
    assert_eq!(s.state().4, 0);
}
pub fn churn<S: Subject>() {
    for seed in [0, 42, 1234] {
        let mut s = S::new(8, 8, 4, false);
        let mut live = Vec::new();
        let mut old = 8;
        for i in 0..4096u64 {
            let k = mix(i + seed);
            if i % 4 == 3 {
                let h = live.swap_remove(k as usize % live.len());
                s.del(h)
            } else {
                let h = if i % 13 == 0 { 0 } else { k };
                live.push(h);
                s.add(h)
            }
            let (q, w, e, n, len) = s.state();
            assert_eq!(len, live.len() as u64);
            assert_eq!(n, slots(q, e, 4));
            assert_eq!(w, 8);
            assert!(q >= old);
            old = q;
            if i % 47 == 0 || i == 4095 {
                s.check();
                for &h in &live {
                    assert!(s.has(h), "seed={seed} i={i} h={h:x}")
                }
            }
        }
        assert!(old > 8);
    }
}
pub fn regression<S: Subject>() {
    let mut s = S::new(8, 4, 4, false);
    let hashes: Vec<u64> = include_str!("upstream-hashes.txt")
        .lines()
        .map(|x| u64::from_str_radix(x, 16).unwrap())
        .collect();
    assert_eq!(hashes.len(), 4096);
    for (j, &h) in hashes.iter().enumerate() {
        s.add(h);
        if j % 64 == 63 || j == 1616 {
            s.check();
            for &x in &hashes[..=j] {
                assert!(s.has(x), "regression i={j} h={x:x}")
            }
        }
    }
}
#[test]
fn prefix_tests() {
    let mut o = Tokens::default();
    o.add(0, 11);
    o.add(0, 12);
    o.del(0);
    assert!(o.has(1 << 52));
    assert!(!o.has(1 << 53));
    o.del(0);
    assert!(!o.has(0));
}
#[test]
fn stretch_exhaustive() {
    assert_eq!(
        (0..4).map(|e| slots(8, e, 4)).collect::<Vec<_>>(),
        [256, 304, 362, 430]
    );
    for q in 6..=13 {
        for r in [1, 2, 3, 4, 8] {
            for e in 0..r {
                let b = 1u64 << q;
                let n = slots(q, e, r);
                let mut prev = None;
                for i in 0..b {
                    let s = i * n / b;
                    assert!(s >= i && s < n);
                    assert_eq!((s * b).div_ceil(n), i);
                    if let Some(p) = prev {
                        assert!(p < s)
                    }
                    prev = Some(s);
                }
            }
        }
    }
}
