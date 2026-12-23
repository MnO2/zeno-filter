//! Birth-prefix multiset: the simplest correct model of the filter.
//!
//! Every insert records the digest prefix that was representable at that moment
//! and nothing ever changes it. Queries look for any recorded prefix of the
//! digest, deletes consume the longest one.

use std::collections::BTreeMap;

/// Multiset of digest prefixes keyed by `(bits, prefix)`.
#[derive(Clone, Debug, Default)]
pub struct PrefixModel {
    tokens: BTreeMap<(u8, u64), u64>,
    len: u64,
}

impl PrefixModel {
    /// Adds one copy of the leading `bits` bits of `h`.
    pub fn insert(&mut self, h: u64, bits: u8) {
        *self.tokens.entry((bits, h >> (64 - bits))).or_default() += 1;
        self.len += 1;
    }

    /// Whether any recorded prefix covers `h`.
    pub fn contains(&self, h: u64) -> bool {
        self.longest(h).is_some()
    }

    /// Consumes one copy of the longest recorded prefix of `h`.
    pub fn remove(&mut self, h: u64) -> bool {
        let Some(key) = self.longest(h) else {
            return false;
        };
        let count = self.tokens.get_mut(&key).expect("key was just found");
        *count -= 1;
        if *count == 0 {
            self.tokens.remove(&key);
        }
        self.len -= 1;
        true
    }

    /// Number of recorded copies.
    pub fn len(&self) -> u64 {
        self.len
    }

    /// Forgets everything.
    pub fn clear(&mut self) {
        self.tokens.clear();
        self.len = 0;
    }

    fn longest(&self, h: u64) -> Option<(u8, u64)> {
        (1..=64)
            .rev()
            .map(|bits| (bits, h >> (64 - bits)))
            .find(|key| self.tokens.contains_key(key))
    }
}
