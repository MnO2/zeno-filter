use super::contract::Subject;
use zeno_filter::{Config, Regime, ZenoFilter};
pub struct Candidate(ZenoFilter);
impl Subject for Candidate {
    fn new(q: u8, w: u8, r: u8, widen: bool) -> Self {
        Self(
            ZenoFilter::new(Config::new(q, w, r).with_regime(if widen {
                Regime::Widening
            } else {
                Regime::Fixed
            }))
            .unwrap(),
        )
    }
    fn add(&mut self, h: u64) {
        self.0.insert_hash(h).unwrap()
    }
    fn del(&mut self, h: u64) {
        self.0.remove_known_hash(h).unwrap()
    }
    fn has(&self, h: u64) -> bool {
        self.0.may_contain_hash(h)
    }
    fn grow(&mut self) {
        self.0.grow_one().unwrap()
    }
    fn state(&self) -> (u8, u8, u8, u64, u64) {
        let s = self.0.stats();
        (s.q, s.slot_bits, s.epoch, s.slots, s.len)
    }
    fn check(&self) {
        self.0.validate().unwrap()
    }
}
