#[path = "contract.rs"]
mod contract;
use contract::mix;
use std::io::{self, Write};
fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert_eq!(args.len(), 3, "profile seed operations");
    let seed = args[1].parse::<u64>().unwrap();
    let n = args[2].parse::<u64>().unwrap();
    assert!(n > 0 && n < 1 << 48);
    let mut out = io::BufWriter::new(io::stdout().lock());
    writeln!(out, "seq,op,hash")?;
    let mut live = Vec::new();
    for i in 0..n {
        let h = mix(seed ^ i);
        let neg = mix(seed ^ i ^ (1 << 63));
        let (op, x) = match (args[0].as_str(), i % 8) {
            ("insert", _) => ("I", h),
            ("churn", 3 | 7) => ("D", live.swap_remove(h as usize % live.len())),
            ("churn" | "mixed", 2 | 5) => ("Q", neg),
            ("churn" | "mixed", 4) => ("Q", live[h as usize % live.len()]),
            ("churn" | "mixed", _) => {
                live.push(h);
                ("I", h)
            }
            ("hot", _) => ("I", h >> 12),
            ("duplicates", _) => ("I", mix(i % 32)),
            _ => panic!("bad profile"),
        };
        writeln!(out, "{i},{op},{x:016x}")?;
    }
    out.flush()
}
