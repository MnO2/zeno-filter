# zeno-filter

[繁體中文](README.zh-TW.md)

An approximate-membership filter for 64-bit digests that grows in place, in small steps. Use it in front of an expensive store to skip lookups for keys that are not there.

- **No false negatives.** After any legal history of inserts, removes and growth, every digest still present answers `true`.
- **Growth without a second table.** A step rewrites the table inside its own memory. With 16-bit slots the measured extra peak is below 0.1 %; building a new table next to the old one costs 52–95 %.
- **Fractional growth.** One doubling is split into 1, 2, 3, 4 or 8 steps, so capacity follows the data more closely.
- **Removes**, duplicates included, for digests you know are present.
- Safe Rust, no dependencies.

This is an independent Rust implementation of the *Zeno Filter* by Hyuhng Min Kim, Navid Eslami and Niv Dayan ([PACMMOD 4(3), 2026](https://doi.org/10.1145/3802128)). It is not the authors' code, and it differs from the paper where [docs/decisions.md](docs/decisions.md) says so.

**Status: release candidate, not published.** What has and has not been verified is listed [below](#what-has-been-verified).

## Use

```rust
use zeno_filter::{Config, ZenoFilter};

// 2^8 slots of 12 bits to start with, four growth steps per doubling.
let mut filter = ZenoFilter::new(Config::new(8, 12, 4))?;
let digest = 0x91ab_f37d_1020_0042; // from your own 64-bit hash

filter.insert_hash(digest)?;
assert!(filter.may_contain_hash(digest));

filter.remove_known_hash(digest)?;
assert!(filter.is_empty());
# Ok::<(), zeno_filter::Error>(())
```

[examples/negative_cache.rs](examples/negative_cache.rs) shows a complete setup in front of a store, [examples/growth.rs](examples/growth.rs) what the number of steps changes.

## The contract

1. **Hash first.** Pass complete, evenly distributed 64-bit digests, always from the same hash function and seed. Sequential IDs or digests that share their leading bits make inserts and removals slow, and in large filters lookups too.
2. **Every insert counts.** Insert the same digest twice and it takes two removes. Never skip an insert because the filter already answers `true`.
3. **Remove only what you can prove is present**, for example because the store just deleted it. Removing a digest that merely tests positive can take away another digest's entry, and the first promise above no longer holds.
4. **`true` means "maybe".** Check the store.

The filter is a plain in-memory value. To share it, wrap it in an `RwLock`. It keeps no keys and has no file format; rebuild it from the store after a restart or when you change the hash function.

## Choosing parameters

`Config::new(q, slot_bits, growth_steps)`:

| Parameter | Meaning | Start with |
|---|---|---|
| `q` | starts with `2^q` slots, 6–40 | 8–12; it grows on its own |
| `slot_bits` | width of a slot, 4–32 | from the table below; more than the doublings you expect |
| `growth_steps` | steps per doubling: 1, 2, 3, 4, 8 | 2 or 4 |

With `Regime::Fixed`, the default, entries lose one digest bit at each doubling. After `p` doublings, with `r` growth steps each, the false-positive rate climbs to about `0.9 · 2^(1-1/r) · (p/2 + 1) · 2^-(slot_bits - 1)` just before the next doubling, where 0.9 is the default load threshold. More steps put more entries on each position before that doubling, which costs up to 1.8 times the rate of one step. Measured rates were within 7 % of this with 8 to 16 slot bits; with 4 bits it is far too high, because it ignores overlaps. With `Regime::Widening`, slots get wider as the filter doubles: the rate rises more slowly, memory per key rises instead. Measured after inserting 2²⁰ keys into a filter that started with 2⁸ slots, two steps per doubling:

| `slot_bits` | fixed: rate | fixed: bits/key | widening: rate | widening: bits/key |
|---|---|---|---|---|
| 8 | 6.5 % | 14.8 | 1.4 % | 23.4 |
| 12 | 0.42 % | 20.5 | 0.088 % | 29.1 |
| 16 | 0.026 % | 26.2 | 0.0056 % | 34.8 |

If you know the final size in advance, start with a large enough `q` instead: entries keep all their bits and nothing has to grow.

## Measured

2²⁰ inserts on an Apple M4 Pro, 16-bit slots, starting from 2⁸ slots. Times are CPU time and include growth and hashing:

| | ns per insert | longest growth step | hit / miss | peak bits/key | false positives |
|---|---|---|---|---|---|
| 1 step per doubling | 159 | 34 ms | 44 / 28 ns | 47.8 | 0.019 % |
| 2 steps | 185 | 23 ms | 52 / 36 ns | 33.8 | 0.026 % |
| 4 steps | 251 | 26 ms | 51 / 35 ns | 28.4 | 0.030 % |
| 8 steps | 377 | 28 ms | 51 / 35 ns | 26.0 | 0.033 % |
| 1 step, building a new table | 210 | 61 ms | 45 / 27 ns | 71.6 | – |
| published C++ filter, 4 steps | 754 | 101 ms | 63 / 43 ns | 30.1 | 0.032 % |
| table of the right size from the start | 61 | none | 42 / 26 ns | 36.9 | 0.0015 % |
| scalable Bloom filter | 34 | none | 46 / 139 ns | 68.4 | 0.036 % |

More steps save memory. Beyond two they do not shorten the longest pause, because every step rewrites the whole table. The C++ filter ran without its x86 vector code here. [docs/benchmarks.md](docs/benchmarks.md) has the method, more sizes and workloads, and the cases this crate loses.

## Limits

- **Growth is synchronous.** The insert that triggers it waits for the whole step, which takes time proportional to the table. There is no hard real-time bound.
- **More steps mean more work.** Eight steps per doubling move each entry about 12 times, one step about twice.
- **Skewed digests are slow.** Inserts and removals slow down in proportion to the longest cluster. With half of all digests in one sixteenth of the range, an insert took 0.6 µs at 4,096 keys and 6 µs at 65,536, a removal 9 µs. Lookups stayed below 0.1 µs up to 131,072 keys. Once entries sit more than about 65,000 slots away from their position they slow down as well, to 4–6 µs at 262,144 keys.
- **Very narrow slots get slow as the filter grows**, even with uniform digests. An entry starts with `slot_bits - 1` digest bits and loses one per doubling. After that it needs a marker on every position it might belong to, and the longest cluster roughly doubles with each further doubling. With 4-bit slots, starting from 2⁸, an insert took 0.15 µs at 2¹⁶ slots, 1.0 µs at 2²¹ and 6 µs at 2²⁴. Lookups hardly suffer: a miss took 0.05 µs at 2²¹ slots and 0.13 µs at 2²⁴. With 8-bit slots the clusters were five times as long as with 16 bits at 2²³ slots, but operations were not slower yet. Widening does not prevent this.
- The false-positive rate is not constant. It depends on the number of doublings and assumes that digests do not depend on the filter's contents. It is no protection against someone who can choose keys and observe answers.
- A digest can still test positive after its last copy was removed, until the next doubling settles the removal. If the filter cannot grow, the insert that needs room settles all removals in one pass over the table. From then on, removals settle at once, until the filter grows again.
- The table does not shrink.
- `q + slot_bits - 1` cannot exceed 64, `q` cannot exceed 40, and slots cannot exceed 32 bits. Beyond that, inserts report an error and change nothing. `Regime::Widening` adds two bits at doublings 1, 3, 7, 15 and so on, so a filter that starts with 31 or 32 bits can never double, one with 29 or 30 only twice, one with 27 or 28 six times.
- 64-bit targets only.

## What has been verified

| | How |
|---|---|
| No false negatives | Lean 4 proof about a model of the algorithm, including slot codes, void markers, delayed removes and in-place growth |
| The code follows the model | Tests, not a proof: both run the same operations and every occupied slot is compared; two more independent models run in lockstep; exhaustive small cases; fuzzing |
| Error safety | Every allocation made to fail in turn |
| The tests notice mistakes | 44 deliberate errors, each caught |

Verified on Apple Silicon with macOS and Rust 1.97; all tests also pass with the declared minimum version 1.85. In CI, the full check also passes on x86-64 Linux (Ubuntu 24.04) and ARM64 macOS 15, and Miri and 41 of the 44 deliberate errors on Linux. **Not yet measured:** speed and memory on Linux; the numbers above come from Apple Silicon. [lean/REFINEMENT.md](lean/REFINEMENT.md) maps theorems to code and lists the gaps between them.

## Development

```bash
./scripts/check.sh candidate
```

runs everything except benchmarks and long tests. It needs stable Rust, Python 3.9+ and Lean 4.36.0 through elan. Design notes, test plan and benchmark protocol are in [docs/](docs/), in Chinese. Current state: [STATUS.md](STATUS.md).

## Licence

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT licence](LICENSE-MIT), at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in this work by you, as defined in the Apache-2.0 licence, shall be dual licensed as above, without any additional terms or conditions.

The published C++ filter under `reference/upstream` is BSD-3-Clause and only used for comparison; it is not part of this package. See [NOTICE.md](NOTICE.md).
