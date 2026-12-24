//! What the allocator sees.
#[path = "support/heap.rs"]
mod heap;
use zeno_filter::{Config, Regime, ZenoFilter};

#[global_allocator]
static HEAP: heap::Counting = heap::Counting;

/// The reported capacity is exactly what is allocated, no operation but growth
/// allocates, and no growth step holds a second copy of the table.
#[test]
fn heap_use_is_what_the_filter_reports() {
    for (w, r, regime) in [
        (16, 1, Regime::Fixed),
        (8, 4, Regime::Fixed),
        (8, 2, Regime::Widening),
        (6, 8, Regime::Widening),
    ] {
        let outside = heap::live();
        let cfg = Config::new(8, w, r)
            .with_regime(regime)
            .with_auto_grow(false);
        let mut f = ZenoFilter::new(cfg).unwrap();
        let mut key = 0u64;
        while f.stats().q < 17 {
            let s = f.stats();
            heap::reset_peak();
            while f.len() < s.slots * 7 / 10 {
                key = key.wrapping_add(0x9e37_79b9_7f4a_7c15);
                f.insert_hash(key ^ key >> 31).unwrap();
            }
            assert!(f.may_contain_hash(key ^ key >> 31));
            let before = f.stats().capacity_bytes as isize;
            assert_eq!(heap::live() - outside, before);
            assert_eq!(
                heap::peak() - outside,
                before.max(s.capacity_bytes as isize)
            );

            heap::reset_peak();
            f.grow_one().unwrap();
            let after = f.stats();
            let capacity = after.capacity_bytes as isize;
            assert_eq!(heap::live() - outside, capacity);
            let extra = heap::peak() - outside - before.max(capacity);
            // At most one data block exists twice, or the directory while it
            // is reallocated. The largest block is about sqrt(slots) units.
            let largest = 8
                * (after.allocated_slots as f64).sqrt() as isize
                * (18 + 8 * isize::from(after.slot_bits))
                / 64;
            let allowed = largest.max(2 * after.directory_bytes as isize);
            assert!(
                extra <= allowed,
                "w={w} r={r} q={} e={}: {extra} extra bytes, {allowed} expected at most",
                after.q,
                after.epoch
            );
            if after.q >= 15 {
                assert!(extra * 20 < capacity, "{extra} of {capacity}");
            }
            assert!(after.peak_scratch_bytes as isize >= extra);
        }
        f.clear();
        drop(f);
        assert_eq!(heap::live(), outside);
    }
}

/// The test harness allocates on its own thread at any time.
#[test]
fn other_threads_do_not_count() {
    const LARGE: isize = 1 << 20;
    let before = heap::live();
    heap::reset_peak();
    let theirs = std::thread::spawn(|| {
        let start = heap::live();
        let block = vec![0u8; LARGE as usize];
        assert_eq!(heap::live() - start, LARGE);
        block
    });
    let block = theirs.join().unwrap();
    // Starting a thread allocates a little here.
    assert!(heap::peak() - before < LARGE / 2);
    let held = heap::live();
    drop(block);
    assert_eq!(held - heap::live(), LARGE);
}
