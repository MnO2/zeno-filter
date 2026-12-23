//! What each growth step does to size and slack, for several step counts.
//!
//! ```bash
//! cargo run --release --example growth
//! ```

use zeno_filter::{Config, Error, ZenoFilter};

fn main() -> Result<(), Error> {
    println!("steps/doubling  growths  slots/key after growth  bits/key  slots moved/insert");
    for r in [1, 2, 3, 4, 8] {
        let mut f = ZenoFilter::new(Config::new(8, 16, r))?;
        let (mut slack, mut growths) = (0.0, 0);
        for i in 0u64..200_000 {
            // Any good 64-bit hash works; this one is a bijection.
            let mut h = i.wrapping_mul(0x9e37_79b9_7f4a_7c15);
            h = (h ^ (h >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
            f.insert_hash(h ^ (h >> 32))?;
            let s = f.stats();
            if s.growths > growths {
                growths = s.growths;
                slack += s.slots as f64 / s.len as f64;
            }
        }
        let s = f.stats();
        println!(
            "{r:14}  {growths:7}  {:22.2}  {:8.1}  {:18.2}",
            slack / growths as f64,
            8.0 * s.capacity_bytes as f64 / s.len as f64,
            s.moved_entries as f64 / s.len as f64
        );
    }
    Ok(())
}
