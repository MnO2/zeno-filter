#[path = "contract.rs"]
mod contract;
#[cfg(candidate)]
mod subject;
#[cfg(candidate)]
use contract::Subject;
use std::collections::BTreeMap;
use std::io::{self, BufRead};
fn main() {
    let mut lines = io::stdin().lock().lines();
    assert_eq!(lines.next().unwrap().unwrap(), "seq,op,hash");
    let mut live = BTreeMap::<u64, u64>::new();
    let (mut n, mut queries, mut negatives, mut total) = (0u64, 0, 0, 0u64);
    #[cfg(candidate)]
    let mut s = subject::Candidate::new(8, 8, 4, false);
    #[cfg(candidate)]
    let mut fp = 0;
    for line in lines {
        let l = line.unwrap();
        let fields: Vec<_> = l.split(',').collect();
        assert_eq!(fields.len(), 3);
        assert_eq!(fields[0].parse::<u64>().unwrap(), n);
        assert_eq!(fields[2].len(), 16);
        let x = u64::from_str_radix(fields[2], 16).unwrap();
        match fields[1] {
            "I" => {
                *live.entry(x).or_default() += 1;
                total += 1;
                #[cfg(candidate)]
                s.add(x);
            }
            "D" => {
                let c = live.get_mut(&x).expect("invalid deletion");
                *c -= 1;
                if *c == 0 {
                    live.remove(&x);
                }
                total -= 1;
                #[cfg(candidate)]
                s.del(x);
            }
            "Q" => {
                queries += 1;
                let pos = live.contains_key(&x);
                if !pos {
                    negatives += 1;
                }
                #[cfg(candidate)]
                {
                    let y = s.has(x);
                    assert!(!pos || y, "false negative at {n}");
                    if !pos && y {
                        fp += 1
                    }
                }
            }
            _ => panic!("invalid trace"),
        }
        n += 1;
    }
    assert!(n > 0);
    #[cfg(candidate)]
    {
        s.check();
        assert_eq!(s.state().4, total);
        for h in live.keys() {
            assert!(s.has(*h))
        }
        eprintln!("candidate fp={fp}/{negatives}");
    }
    println!(
        "ops={n} copies={total} distinct={} queries={queries} negatives={negatives}",
        live.len()
    )
}
