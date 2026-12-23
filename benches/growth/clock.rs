//! Clocks and process counters from the C library.

#[repr(C)]
struct Timespec {
    sec: i64,
    nsec: i64,
}

#[cfg(target_os = "macos")]
const THREAD_CPU: i32 = 16;
#[cfg(not(target_os = "macos"))]
const THREAD_CPU: i32 = 3;
#[cfg(target_os = "macos")]
const WALL: i32 = 8; // CLOCK_UPTIME_RAW
#[cfg(not(target_os = "macos"))]
const WALL: i32 = 1; // CLOCK_MONOTONIC

extern "C" {
    fn clock_gettime(clock: i32, out: *mut Timespec) -> i32;
    fn getrusage(who: i32, out: *mut [i64; 32]) -> i32;
}

fn read(clock: i32) -> u64 {
    let mut t = Timespec { sec: 0, nsec: 0 };
    // SAFETY: `t` is a valid timespec on 64-bit targets.
    let code = unsafe { clock_gettime(clock, &mut t) };
    assert_eq!(code, 0);
    t.sec as u64 * 1_000_000_000 + t.nsec as u64
}

/// Monotonic time.
pub fn wall_ns() -> u64 {
    read(WALL)
}

/// Processor time of this thread. Excludes waiting for a busy machine.
pub fn cpu_ns() -> u64 {
    read(THREAD_CPU)
}

/// Highest resident set size of the process in bytes, trace data included.
pub fn peak_rss() -> u64 {
    // struct rusage: two timevals (two words each), then ru_maxrss.
    let mut usage = [0i64; 32];
    // SAFETY: the buffer is larger than struct rusage on supported targets.
    let code = unsafe { getrusage(0, &mut usage) };
    assert_eq!(code, 0);
    let unit = if cfg!(target_os = "macos") { 1 } else { 1024 };
    usage[4] as u64 * unit
}

/// Smallest non-zero difference between two readings.
pub fn resolution() -> u64 {
    (0..1000)
        .map(|_| {
            let t = wall_ns();
            loop {
                let d = wall_ns() - t;
                if d > 0 {
                    return d;
                }
            }
        })
        .min()
        .unwrap_or(0)
}
