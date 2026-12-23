//! Independent models and generators shared by the integration tests.
#![allow(dead_code)]
pub mod prefix_model;
pub mod rng;
pub mod runs_model;
pub mod soak;

use prefix_model::PrefixModel;
pub use rng::Rng;
use runs_model::RunsModel;
use std::collections::BTreeMap;
use zeno_filter::{Config, Error, Regime, ZenoFilter};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Insert(u64),
    Delete(u64),
    Grow,
}

/// The filter, both models and the exact multiset, advanced together.
pub struct Lockstep {
    pub filter: ZenoFilter,
    pub prefix: PrefixModel,
    pub runs: RunsModel,
    pub live: BTreeMap<u64, u64>,
    /// Lazily deleted voids may still answer positive.
    pub residue: bool,
    /// An insert was refused and no growth followed, so removes leave nothing.
    refused: bool,
    grown: u64,
}

impl Lockstep {
    /// `regime` replaces the one in `cfg`, which cannot be read back.
    pub fn new(cfg: Config, regime: Regime) -> Self {
        let filter = ZenoFilter::new(cfg.with_regime(regime)).unwrap();
        let s = filter.stats();
        let widen = regime == Regime::Widening;
        Self {
            prefix: PrefixModel::default(),
            runs: RunsModel::new(s.q, s.slot_bits, s.growth_steps, widen),
            filter,
            live: BTreeMap::new(),
            residue: false,
            refused: false,
            grown: 0,
        }
    }

    /// Applies one legal operation; returns whether it was accepted.
    pub fn step(&mut self, op: Op) -> bool {
        match op {
            Op::Insert(h) => {
                if let Err(e) = self.filter.insert_hash(h) {
                    assert!(
                        matches!(
                            e,
                            Error::Full
                                | Error::CapacityLimit
                                | Error::WidthLimit
                                | Error::HashBitsExhausted
                        ),
                        "{e:?}"
                    );
                    self.sync();
                    // The room of removed digests was reclaimed before giving up.
                    self.residue = false;
                    self.refused = true;
                    return false;
                }
                self.sync();
                self.prefix.insert(h, self.runs.q + self.runs.w - 1);
                self.runs.insert(h);
                *self.live.entry(h).or_default() += 1;
            }
            Op::Delete(h) => {
                let copies = self
                    .live
                    .get_mut(&h)
                    .expect("illegal delete in a test trace");
                *copies -= 1;
                if *copies == 0 {
                    self.live.remove(&h);
                }
                self.filter
                    .remove_known_hash(h)
                    .expect("legal delete refused");
                assert!(self.prefix.remove(h) && self.runs.remove(h));
                self.residue = !self.filter.is_empty() && (self.residue || !self.refused);
                self.sync();
            }
            Op::Grow => {
                if self.filter.grow_one().is_err() {
                    self.sync();
                    return false;
                }
                self.sync();
            }
        }
        let len = self.filter.len();
        assert_eq!((len, len), (self.prefix.len(), self.runs.len()));
        true
    }

    /// Replays the filter's growth steps on the models.
    fn sync(&mut self) {
        let s = self.filter.stats();
        while self.grown < s.growths {
            self.runs.grow();
            self.grown += 1;
            self.refused = false;
            if self.runs.e == 0 {
                self.residue = false;
            }
        }
        assert_eq!(
            (s.q, s.slot_bits, s.epoch, s.slots, s.periods),
            (
                self.runs.q,
                self.runs.w,
                self.runs.e,
                self.runs.n,
                self.runs.p
            )
        );
    }

    /// Compares answers for `h` and returns the filter's.
    pub fn probe(&self, h: u64) -> bool {
        let want = self.prefix.contains(h);
        assert_eq!(want, self.runs.contains(h), "models disagree on {h:016x}");
        let got = self.filter.may_contain_hash(h);
        assert!(got || !want, "false negative for {h:016x}");
        assert!(
            got == want || self.residue,
            "unexpected positive for {h:016x}"
        );
        got
    }

    /// Validates the structure and looks up every live digest.
    pub fn check(&self) {
        self.filter.validate().unwrap();
        for &h in self.live.keys() {
            assert!(self.probe(h));
        }
    }
}
