use super::*;
use crate::codec::SlotBuf;
use crate::growth::spread;
use crate::rng::Rng;
use std::collections::BTreeMap;

/// Reference layout: runs as vectors, positions recomputed from scratch.
#[derive(Default, Clone)]
struct Naive(BTreeMap<usize, Vec<u32>>);

impl Naive {
    fn check(&self, t: &Table) {
        let (n, units) = (t.dir.slots(), t.dir.units());
        let mut occupied = vec![0u64; units];
        let mut ends = vec![0u64; units];
        let mut slots = vec![None; n];
        let mut next = 0;
        let mut spans = Vec::new();
        for (&s, run) in &self.0 {
            let start = next.max(s);
            next = start + run.len();
            occupied[s / 64] |= 1 << (s % 64);
            ends[(next - 1) / 64] |= 1 << ((next - 1) % 64);
            for (k, &v) in run.iter().enumerate() {
                slots[start + k] = Some(v);
            }
            spans.push(Run {
                slot: s,
                start,
                end: next - 1,
            });
        }
        for u in 0..units {
            let reach = spans
                .iter()
                .filter(|r| r.slot < u * 64)
                .map(|r| r.end + 1)
                .max();
            let offset = reach.unwrap_or(0).saturating_sub(u * 64);
            assert_eq!(t.dir.occupied(u), occupied[u], "occupied {u}");
            assert_eq!(t.dir.ends(u), ends[u], "ends {u}");
            assert_eq!(
                usize::from(t.dir.offset(u)),
                offset.min(SATURATED.into()),
                "offset {u}"
            );
            assert_eq!(
                t.widen_offset(u, t.dir.offset(u)),
                offset,
                "wide offset {u}"
            );
        }
        for (p, v) in slots.iter().enumerate() {
            if let Some(v) = v {
                assert_eq!(t.get(p), u64::from(*v), "slot {p}");
            }
            let free = (p..n).find(|&q| slots[q].is_none()).unwrap_or(n);
            // `p` as canonical slot: everything up to it ends before its frontier.
            let before = spans
                .iter()
                .filter(|r| r.slot <= p)
                .map(|r| r.end + 1)
                .max();
            let f = before.unwrap_or(0).max(p);
            assert_eq!(
                t.frontier_from(p, f, false).min(n),
                free,
                "first free from {p}"
            );
        }
        assert_eq!(t.used as usize, slots.iter().flatten().count());
        assert_eq!(t.runs().collect::<Vec<_>>(), spans);
        let mut down = RunsDown::new(t);
        for r in spans.iter().rev() {
            assert_eq!(down.next(t), Some(*r));
        }
        assert_eq!(down.next(t), None);
        for r in &spans {
            let place = Place {
                start: r.start,
                end: Some(r.end),
            };
            assert_eq!(t.find(r.slot), place);
        }
    }

    fn splice(&mut self, t: &mut Table, s: usize, at: usize, old: usize, new: &[u32]) {
        let place = t.find(s);
        t.splice(s, place, place.start + at, old, new).unwrap();
        let run = self.0.entry(s).or_default();
        run.splice(at..at + old, new.iter().copied());
        if run.is_empty() {
            self.0.remove(&s);
        }
    }
}

fn random_run(
    rng: &mut Rng,
    n: &Naive,
    w: u32,
    spread: usize,
    max: usize,
) -> (usize, usize, usize, Vec<u32>) {
    let s = rng.index(spread);
    let len = n.0.get(&s).map_or(0, Vec::len);
    let at = rng.index(len + 1);
    let old = rng.index(len - at + 1).min(max);
    let new = (0..rng.index(max + 1))
        .map(|_| rng.below(1 << w.min(30)) as u32)
        .collect();
    (s, at, old, new)
}

#[test]
fn random_splices_match_the_naive_layout() {
    for (seed, w, spread) in [
        (1, 4, 60),
        (2, 5, 130),
        (3, 8, 256),
        (4, 16, 256),
        (5, 32, 200),
        (6, 13, 20),
    ] {
        let mut rng = Rng(seed * 0x9e37_79b9);
        let mut t = Table::new(336, w as u8).unwrap();
        let mut n = Naive::default();
        for step in 0..700 {
            let (s, at, old, new) = random_run(&mut rng, &n, w, spread, 5);
            // Bias towards a full table, then let it drain.
            let new = if t.used > 260 { &new[..0] } else { &new[..] };
            n.splice(&mut t, s, at, old, new);
            if step % 7 == 0 {
                n.check(&t);
            }
        }
        n.check(&t);
    }
}

/// Cutting the tails of many runs at once and closing all gaps in one pass.
#[test]
fn spreading_closes_gaps() {
    let mut gone = 0;
    for seed in 0..300 {
        let mut rng = Rng(seed);
        let (w, reach) = ([4, 7, 16][rng.index(3)], [20, 130, 500][rng.index(3)]);
        let mut t = Table::new(640, w).unwrap();
        let mut n = Naive::default();
        while t.used < 40 + seed {
            let (s, at, _, new) = random_run(&mut rng, &n, w.into(), reach, 7);
            n.splice(&mut t, s, at, 0, &new);
        }
        let (every, mut freed) = (1 + rng.below(4), 0);
        spread(&mut t, 0, |_, run| {
            if rng.below(every) > 0 {
                return None;
            }
            let keep = rng.index(run.end + 2 - run.start);
            let mut tail = SlotBuf::new();
            for _ in 0..rng.index((run.end + 2 - run.start - keep).min(5)) {
                tail.push(rng.below(1 << w.min(30)));
            }
            let slots = n.0.get_mut(&run.slot).unwrap();
            let before = slots.len();
            slots.truncate(keep);
            slots.extend(tail.as_slice());
            freed += before - slots.len();
            if slots.is_empty() {
                n.0.remove(&run.slot);
                gone += 1;
            }
            Some((run.start + keep, tail))
        });
        t.used -= freed as u64;
        n.check(&t);
    }
    assert!(gone > 100, "{gone}");
}

/// Offsets around the saturation value, and runs across many units.
#[test]
fn saturated_offsets() {
    // The second set leaves the units under the long run without runs of their
    // own, so that offsets have to be carried across them.
    for others in [&[0, 5, 63, 64, 70, 200][..], &[0, 5, 63, 450]] {
        let mut t = Table::new(600, 7).unwrap();
        let mut n = Naive::default();
        for &s in others {
            n.splice(&mut t, s, 0, 0, &[s as u32 & 63]);
        }
        for k in 0..330u32 {
            n.splice(&mut t, 63, 1, 0, &[k & 127]);
            if (180..200).contains(&k) || (245..260).contains(&k) || k % 40 == 0 {
                n.check(&t);
            }
        }
        n.check(&t);
        for k in 0..330u32 {
            n.splice(&mut t, 63, 1, 1, &[]);
            if (5..15).contains(&k)
                || (60..90).contains(&k)
                || (130..150).contains(&k)
                || k % 40 == 0
            {
                n.check(&t);
            }
        }
        n.check(&t);
    }
}

/// A cluster at the very end extends the allocation instead of wrapping.
#[test]
fn tail_overflow_appends_blocks() {
    let mut t = Table::new(64, 8).unwrap();
    let mut n = Naive::default();
    let before = t.dir.units();
    for k in 0..400u32 {
        n.splice(&mut t, 63, k as usize, 0, &[k & 255]);
    }
    assert!(t.dir.units() > before);
    n.check(&t);
    let blocks = t.dir.blocks();
    crate::storage::FAIL_AFTER.set(0);
    let mut kept = 0;
    let failed = loop {
        let (place, len) = (t.find(63), n.0[&63].len());
        match t.splice(63, place, place.start + len, 0, &[1]) {
            Ok(()) => n.0.get_mut(&63).unwrap().push(1),
            Err(e) => break e,
        }
        kept += 1;
    };
    crate::storage::FAIL_AFTER.set(-1);
    assert_eq!((failed, t.dir.blocks()), (Error::Allocation, blocks));
    assert!(kept < 1000);
    n.check(&t);
}

/// Exhaustive small shapes: every pair of runs near a unit boundary.
#[test]
fn boundary_shapes() {
    for a in 60..66 {
        for b in a + 1..68 {
            for la in 1..5 {
                for lb in 1..5 {
                    let mut t = Table::new(200, 6).unwrap();
                    let mut n = Naive::default();
                    n.splice(&mut t, b, 0, 0, &vec![9; lb]);
                    n.splice(&mut t, a, 0, 0, &vec![7; la]);
                    n.check(&t);
                    n.splice(&mut t, a, la - 1, 1, &[]);
                    n.check(&t);
                    n.splice(&mut t, b, 0, 1, &[1, 2]);
                    n.check(&t);
                    n.splice(&mut t, b, 0, lb + 1, &[]);
                    n.check(&t);
                }
            }
        }
    }
}
