//! A counting allocator. Shared by the memory test and the benchmark driver.
//!
//! Every thread has its own counters, because the test harness allocates on another
//! thread whenever it likes. They are signed: a thread may free what another one
//! allocated.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// Counts requested bytes, not what the system allocator rounds them up to.
pub struct Counting;

thread_local! {
    // Constants without a destructor, so using them allocates nothing.
    static LIVE: Cell<isize> = const { Cell::new(0) };
    static PEAK: Cell<isize> = const { Cell::new(0) };
}

// No allocation is larger than `isize::MAX`.
fn add(bytes: usize) {
    LIVE.set(LIVE.get() + bytes as isize);
    PEAK.set(PEAK.get().max(LIVE.get()));
}

fn sub(bytes: usize) {
    LIVE.set(LIVE.get() - bytes as isize);
}

// SAFETY: every call is forwarded unchanged to the system allocator.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = System.alloc(layout);
        if !p.is_null() {
            add(layout.size());
        }
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = System.alloc_zeroed(layout);
        if !p.is_null() {
            add(layout.size());
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        System.dealloc(p, layout);
        sub(layout.size());
    }
    unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let new = System.realloc(p, layout, size);
        if !new.is_null() {
            // Old and new may exist side by side while the contents are copied.
            add(size);
            sub(layout.size());
        }
        new
    }
}

/// Bytes this thread has allocated less those it has freed.
pub fn live() -> isize {
    LIVE.get()
}

/// Largest value of [`live`] since the last [`reset_peak`].
pub fn peak() -> isize {
    PEAK.get()
}

/// Starts a new peak measurement at the current level.
pub fn reset_peak() {
    PEAK.set(live());
}
