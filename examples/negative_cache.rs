//! Skipping lookups in an expensive store for keys that are not there.
//!
//! ```bash
//! cargo run --release --example negative_cache
//! ```

use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};
use zeno_filter::{Config, Error, ZenoFilter};

/// The store decides; the filter only saves trips to it.
struct Store {
    records: HashMap<String, String>,
    filter: ZenoFilter,
    /// One hasher for the life of the filter. A new one needs a new filter.
    hasher: RandomState,
    lookups: u64,
}

impl Store {
    fn new() -> Result<Self, Error> {
        Ok(Self {
            records: HashMap::new(),
            filter: ZenoFilter::new(Config::new(8, 12, 4))?,
            hasher: RandomState::new(),
            lookups: 0,
        })
    }

    fn put(&mut self, key: &str, value: &str) -> Result<(), Error> {
        // Announce the key first: a reader must never find it missing in the
        // filter while the store already has it. Only new keys are announced, so
        // that one removal undoes one insertion.
        if !self.records.contains_key(key) {
            self.filter.insert_hash(self.hasher.hash_one(key))?;
        }
        self.records.insert(key.into(), value.into());
        Ok(())
    }

    fn get(&mut self, key: &str) -> Option<&String> {
        if !self.filter.may_contain_hash(self.hasher.hash_one(key)) {
            return None;
        }
        self.lookups += 1;
        self.records.get(key)
    }

    fn delete(&mut self, key: &str) -> Result<(), Error> {
        // The store proves that the key is present; the filter cannot.
        if self.records.remove(key).is_some() {
            self.filter.remove_known_hash(self.hasher.hash_one(key))?;
        }
        Ok(())
    }
}

fn main() -> Result<(), Error> {
    let mut store = Store::new()?;
    for i in 0..50_000 {
        store.put(&format!("user:{i}"), "record")?;
    }
    for i in 0..10_000 {
        store.delete(&format!("user:{i}"))?;
    }
    let found = (0..100_000)
        .filter(|i| store.get(&format!("user:{i}")).is_some())
        .count();
    assert_eq!(found, 40_000);
    let stats = store.filter.stats();
    println!(
        "100000 reads, {found} hits, {} store lookups, {:.1} bits per key after {} growth steps",
        store.lookups,
        8.0 * stats.capacity_bytes as f64 / stats.len as f64,
        stats.growths
    );
    Ok(())
}
