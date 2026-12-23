//! The filter and what it is compared with, behind one interface.

use zeno_filter::{internals, ZenoFilter};

/// Sizes of a filter at one moment.
#[derive(Clone, Copy, Debug, Default)]
pub struct Info {
    pub len: u64,
    pub q: u8,
    pub w: u8,
    pub period: u64,
    pub epoch: u64,
    pub slots: u64,
    pub used: u64,
    pub markers: u64,
    pub bytes: u64,
    pub dir_bytes: u64,
    pub scratch: u64,
    /// Slots rewritten by growth so far.
    pub moved: u64,
}

pub trait Filter {
    /// Whether the next insert has to grow first.
    fn is_due(&self) -> bool;
    fn grow(&mut self);
    fn insert(&mut self, h: u64);
    fn contains(&self, h: u64) -> bool;
    fn can_remove(&self) -> bool {
        true
    }
    fn remove(&mut self, h: u64);
    fn info(&self) -> Info;
    fn last_step_of_period(&self) -> bool;
    /// Copies by remembered digest bits.
    fn remembered(&self) -> Vec<u64> {
        Vec::new()
    }
    /// Longest stretch of slots without a free one. Zero if there are no slots.
    fn longest_cluster(&self) -> usize {
        0
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Baseline {
    InPlace,
    /// Every growth step builds a second table.
    Copy,
    /// Removing a void settles it at once.
    Eager,
}

pub struct Zeno(pub ZenoFilter, pub Baseline);

impl Filter for Zeno {
    #[inline]
    fn is_due(&self) -> bool {
        internals::is_loaded(&self.0)
    }
    fn grow(&mut self) {
        match self.1 {
            Baseline::Copy => internals::grow_out_of_place(&mut self.0),
            Baseline::InPlace | Baseline::Eager => self.0.grow_one(),
        }
        .expect("growth within the limits");
    }
    #[inline]
    fn insert(&mut self, h: u64) {
        self.0.insert_hash(h).expect("room for one more");
    }
    #[inline]
    fn contains(&self, h: u64) -> bool {
        self.0.may_contain_hash(h)
    }
    #[inline]
    fn remove(&mut self, h: u64) {
        match self.1 {
            Baseline::Eager => internals::remove_eagerly(&mut self.0, h),
            Baseline::InPlace | Baseline::Copy => self.0.remove_known_hash(h),
        }
        .expect("a live digest");
    }
    fn info(&self) -> Info {
        let s = self.0.stats();
        Info {
            len: s.len,
            q: s.q,
            w: s.slot_bits,
            period: u64::from(s.periods),
            epoch: u64::from(s.epoch),
            slots: s.slots,
            used: s.used_slots,
            markers: s.marker_slots,
            bytes: s.capacity_bytes,
            dir_bytes: s.directory_bytes,
            scratch: s.peak_scratch_bytes,
            moved: s.moved_entries,
        }
    }
    fn last_step_of_period(&self) -> bool {
        let s = self.0.stats();
        s.epoch + 1 == s.growth_steps
    }
    fn remembered(&self) -> Vec<u64> {
        let bits = internals::remembered_bits(&self.0);
        bits[..usize::from(self.0.stats().slot_bits)].to_vec()
    }
    fn longest_cluster(&self) -> usize {
        internals::longest_cluster(&self.0)
    }
}

/// Scalable Bloom filter (Almeida et al. 2007): each new layer doubles the
/// capacity and halves the allowed false-positive rate, so the sum stays below
/// the target. Never moves anything, cannot remove.
pub struct ScalableBloom {
    layers: Vec<Layer>,
    first: u64,
    target: f64,
}

struct Layer {
    bits: Box<[u64]>,
    hashes: u32,
    capacity: u64,
    len: u64,
}

impl Layer {
    fn new(capacity: u64, rate: f64) -> Self {
        let hashes = (-rate.log2()).ceil().max(1.0);
        // Optimal size for this many hash functions.
        let bits = -(hashes * capacity as f64) / (1.0 - rate.powf(1.0 / hashes)).ln();
        Self {
            bits: vec![0; (bits / 64.0).ceil() as usize].into(),
            hashes: hashes as u32,
            capacity,
            len: 0,
        }
    }
    #[inline]
    fn positions(&self, h: u64) -> impl Iterator<Item = (usize, u64)> {
        let bits = self.bits.len() as u128 * 64;
        let step = h.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        (0..u64::from(self.hashes)).map(move |i| {
            let g = h
                .wrapping_add(i.wrapping_mul(step))
                .wrapping_mul(0xbf58_476d_1ce4_e5b9);
            let p = ((u128::from(g ^ g >> 32) * bits) >> 64) as u64;
            ((p / 64) as usize, 1 << (p % 64))
        })
    }
}

impl ScalableBloom {
    pub fn new(first: u64, target: f64) -> Self {
        Self {
            layers: vec![Layer::new(first, target / 2.0)],
            first,
            target,
        }
    }
    fn last(&self) -> &Layer {
        self.layers.last().expect("never empty")
    }
}

impl Filter for ScalableBloom {
    fn is_due(&self) -> bool {
        self.last().len >= self.last().capacity
    }
    fn grow(&mut self) {
        let k = self.layers.len() as i32;
        self.layers.push(Layer::new(
            self.first << k,
            self.target * 0.5f64.powi(k + 1),
        ));
    }
    fn insert(&mut self, h: u64) {
        let layer = self.layers.last_mut().expect("never empty");
        for (at, bit) in layer.positions(h) {
            layer.bits[at] |= bit;
        }
        layer.len += 1;
    }
    fn contains(&self, h: u64) -> bool {
        self.layers
            .iter()
            .rev()
            .any(|l| l.positions(h).all(|(at, bit)| l.bits[at] & bit != 0))
    }
    fn can_remove(&self) -> bool {
        false
    }
    fn remove(&mut self, _: u64) {
        panic!("a Bloom filter cannot remove");
    }
    fn info(&self) -> Info {
        let capacity: u64 = self.layers.iter().map(|l| l.capacity).sum();
        let bytes: usize = self.layers.iter().map(|l| l.bits.len() * 8).sum();
        let dir = self.layers.capacity() * std::mem::size_of::<Layer>();
        let len = self.layers.iter().map(|l| l.len).sum();
        Info {
            len,
            period: self.layers.len() as u64 - 1,
            slots: capacity,
            used: len,
            bytes: (bytes + dir) as u64,
            dir_bytes: dir as u64,
            ..Info::default()
        }
    }
    fn last_step_of_period(&self) -> bool {
        true
    }
}

/// Units in block `k` of the geometric directory: 1, 1, 2, 2, 2, 4, 4, ...
/// Written out here because the crate keeps its own copy private.
pub fn geometric_units(k: usize) -> usize {
    let (mut block, mut level) = (0, 0u32);
    loop {
        let blocks = 1usize << (level / 2);
        if k < block + blocks {
            return 1 << level.div_ceil(2);
        }
        block += blocks;
        level += 1;
    }
}

/// Block and position inside it of unit `u`.
#[inline]
pub fn geometric_address(u: usize) -> (usize, usize) {
    let x = u + 1;
    let level = x.ilog2();
    let low = level.div_ceil(2);
    let first = if level % 2 == 0 {
        2 * ((1usize << (level / 2)) - 1)
    } else {
        3 * (1usize << (level / 2)) - 2
    };
    let rest = x ^ (1 << level);
    (first + (rest >> low), rest & ((1 << low) - 1))
}
