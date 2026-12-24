# Benchmark results

Apple M4 Pro (12 cores, 24 GB), macOS 27.0.1, Rust 1.97, 22 December 2026, source id
`src-683adf2491aa`. Other programs were running: the load average was 11 to 16 on
12 cores. The licence was added to `Cargo.toml` afterwards, which changes the source id but
no code.

On 23 December the stored offsets went from one byte to two, 18 instead of 17 bytes
per 64 slots besides the slots themselves. All memory figures of this crate, the
false-positive rates, the narrow slots and the skewed digests were measured again as
`6db63dbc90b6-src-a7c611f0a9da`, with a load average of 13 to 38. **The other times are
still those of one-byte offsets.** In a direct comparison at 2^20 slots, 8-bit and
16-bit slots showed no difference in time. Neither did the section on removing old
entries when it was repeated.

**In short**

- Growth in place needs almost no extra memory. Building a new table needs 52–95 %
  more at the peak and takes about twice as long per step.
- Two steps per doubling is the best compromise here: 29 % less peak memory than one
  step for 17 % more time, and the shortest longest pause.
- More steps than two save memory, not time. They do **not** make pauses shorter.
- If you know the final size, a table of that size is faster and far more precise. If
  you only insert and memory does not matter, a Bloom filter inserts faster.
- With slots of 4 bits, inserts get slower with every doubling, because old entries
  spread out over more and more positions. Lookups stay fast much longer. With 8 bits
  and more neither showed up to 2^23 slots.
- No key was missed in any completed run. The published C++ filter crashed in every
  run with eight steps per doubling.

## What was measured

Every measurement is its own process of `benches/growth` (or `benches/official.cpp`
for the published C++ filter). Keys are generated before the clock starts. A run
counts only if no inserted key was missed; failed runs are listed below. At first the
driver did not count misses in the runs behind the percentiles and only sampled them
in the runs that log each step. Those 36 configurations of this crate and its
baselines were repeated with a complete check, and none missed a key.

| Name | What it is |
|---|---|
| zeno r=1, 2, 4, 8 | this crate, that many growth steps per doubling, 16-bit slots |
| copy r=1 | same table, but each growth step builds a new table and then frees the old one |
| official r=1, 2, 4, 8 | the published C++ filter, commit `ce10422`, same slot width |
| static | this crate, created large enough for all keys, so it never grows |
| bloom | a scalable Bloom filter written for this comparison, target rate 0.03 % |

- **Load threshold** 90 %. Growing filters start with 2^8 slots, 2^12 in the 2^24-key runs.
- **Workloads:** *uniform* inserts only; *mixed* adds one query per insert, half of
  them for absent keys; *churn* removes a random present key after every second
  insert; *repeat* takes every fifth insert from 64 hot keys; *skew* puts half of all
  digests into one sixteenth of the range.
- **Time** is CPU time of the measuring thread per operation, unless a table says
  wall time. It is much less sensitive to other programs than wall time, but not
  immune: caches, memory bandwidth and clock speed are shared.
- **Hashing:** the published filter hashes keys itself. In the *uniform* tables all
  competitors therefore hash with the same MurmurHash64A. The other workloads
  use finished digests.
- **Compilers:** cargo's release settings without extra flags; the C++ filter with
  `-O3 -mcpu=native`.
- **Seven trials** with seeds 7, 42 and 2026; the order of competitors rotates.
  Tables show the median and the interquartile range. Ratios are paired by trial
  and carry a bootstrap 95 % interval.
- **Memory** comes from an allocator that counts live and peak bytes, so short
  peaks inside a growth step are included.

## Growing to 2^20 keys

Inserts only, 16-bit slots, starting from 2^8 slots. Time includes growth and hashing.

| | ns per insert | longest step, ms | hit, ns | miss, ns | peak bits/key | final bits/key | false positives |
|---|---|---|---|---|---|---|---|
| zeno r=1 | 159 | 34 | 44 | 28 | 47.8 | 36.9 | 0.019 % |
| zeno r=2 | 185 | 23 | 52 | 36 | 33.8 | 26.2 | 0.026 % |
| zeno r=4 | 251 | 26 | 51 | 35 | 28.4 | 22.1 | 0.030 % |
| zeno r=8 | 377 | 28 | 51 | 35 | 26.0 | 22.1 | 0.033 % |
| copy r=1 | 210 | 61 | 45 | 27 | 71.6 | 36.9 | not measured |
| official r=1 | 297 | 106 | 44 | 22 | 50.8 | 40.4 | 0.021 % |
| official r=2 | 453 | 92 | 61 | 42 | 35.6 | 28.6 | 0.027 % |
| official r=4 | 754 | 101 | 63 | 43 | 30.1 | 24.1 | 0.032 % |
| official r=8 | crashed | | | | | | |
| static, 16 bits | 61 | none | 42 | 26 | 36.9 | 36.9 | 0.0015 % |
| static, 13 bits | not timed | | | | 30.9 | 30.9 | 0.012 % |
| bloom | 34 | none | 46 | 139 | 68.4 | 68.4 | 0.036 % |

Peak bits per key is the maximum over all growth steps that end with at least 2^14
slots. It is higher than the final value because a filter is largest, relative to its
keys, right after a step.

![Peak bits per key while growing](plots/growth-memory.svg)

The measured slots per key right after a step, 2.222, 1.571, 1.400, 1.321 and 1.212
for r=1, 2, 3, 4 and 8, equal the ideal `2^(1/r) / 0.9`.

## Growing to 2^24 keys

Starting from 2^12 slots, median of seven trials, CPU time.

| | ns per insert | without growth | longest step, ms | hit, ns | miss, ns | remove, ns |
|---|---|---|---|---|---|---|
| zeno r=1 | 192 | 128 | 537 | 93 | 61 | 171 |
| zeno r=2 | 233 | 159 | 361 | 121 | 86 | 193 |
| zeno r=4 | 299 | 181 | 409 | 118 | 86 | 223 |
| zeno r=8 | 435 | 216 | 439 | 116 | 80 | 229 |
| copy r=1 | 270 | 154 | 967 | 95 | 63 | 179 |
| static | 150 | 150 | none | 92 | 61 | 173 |

![Peak memory against the longest pause](plots/peak-pause.svg)

**Every step rewrites the whole table**, however little it adds. That is why the pause
follows the number of keys, not the number of steps. Between steps an insert is
quick: with 2^22 keys the 99.9th percentile was 0.8–1.0 µs of wall time for every r,
the worst insert 90–135 ms, and 242 ms for the copying table.

## Which number of steps

| What matters most | Best r | Evidence at 2^20 keys |
|---|---|---|
| Total time, any workload | 1 | 0.51–0.66 of the time of r=4 for uniform, mixed, churn and repeat |
| Shortest longest pause | 2 | 23 ms against 34, 26 and 28; the same order for uniform, mixed and churn |
| Lowest peak memory | 8 | 26.0 bits per key |
| A balance | 2 or 4 | see the steps below |

- from 1 to 2: 17 % more time, 29 % less peak memory
- from 2 to 4: 36 % more time, 16 % less peak memory
- from 4 to 8: 50 % more time, 8 % less peak memory

With many repeated keys (*repeat*) the filter grows later and the longest pause was
shortest for r=8, 14 ms against 17, 23 and 26. Where the final size falls between two
steps probably decides that, not the step count itself.

The load threshold moves peak memory as well. With r=4 it was 34.1, 30.1, 28.4 and
26.9 bits per key at 75, 85, 90 and 95 %, without a clear effect on lookups.

## False positives and memory

2^20 keys, r=2, starting from 2^8 slots, median of three seeds. The raw data has the
95 % interval of every run.

| Slot bits at the start | fixed: rate | fixed: bits/key | widening: rate | widening: bits/key |
|---|---|---|---|---|
| 4 | 57 % | 18.0 | 20 % | 17.6 |
| 8 | 6.5 % | 14.8 | 1.4 % | 23.4 |
| 12 | 0.42 % | 20.5 | 0.088 % | 29.1 |
| 16 | 0.026 % | 26.2 | 0.0056 % | 34.8 |

![False positives against memory](plots/rate-memory.svg)

Four fixed bits are a stress test, not a sensible choice: after a few doublings old
entries have no bits left, match everything at their position and take up extra slots.
That is why four bits need more memory than eight.

Widening costs a little memory during a step because one block exists twice: 2.5 % at
the peak, against 51–87 % for building a new table.

## Narrow slots

One step per doubling, starting from 2^8 slots, uniform digests, median of three
seeds. Measured right before a growth step, when the table is fullest: longest
cluster in slots, then CPU ns per insert and per miss.

| Slots | 4 bits | 4 bits, widening | 8 bits | 12 bits | 16 bits |
|---|---|---|---|---|---|
| 2^16 | 2,538; 145, 40 | 2,208; 125, 34 | 801; 89, 30 | 750; 88, 30 | 750; 91, 31 |
| 2^18 | 9,913; 241, 43 | 7,778; 198, 40 | 706; 92, 34 | 653; 107, 32 | 653; 92, 34 |
| 2^20 | 40,073; 551, 49 | 31,046; 407, 45 | 1,530; 99, 36 | 961; 96, 36 | 973; 99, 34 |
| 2^21 | 80,191; 987, 50 | – | 2,265; 113, 41 | 1,129; 104, 44 | 1,129; 124, 41 |
| 2^23 | 236,817; 3169, 78 | – | 7,049; 184, 68 | – | 1,428; 186, 86 |
| 2^24 | 474,253; 6015, 129 | – | 16,206; 243, 87 | – | – |

The entries for 4 bits at 2^23 slots and the whole last row come from a single run
each, with seed 7, outside `bench.py`.

An entry starts with one bit less than the slot has and loses one per doubling. Once
all are gone, it needs a marker on every position it might belong to, and that
stretch of positions doubles each time. Inside it there are more slots than
positions, so one cluster spans all of it and often runs into the next stretch. With
4 bits this starts after three doublings, with 8 bits after seven, at 2^15 slots.

- **Four bits** make every insert shift ever longer clusters, so its time roughly
  doubles with each further doubling. The three seeds differ by up to a factor of two,
  but all show the same trend. Four steps per doubling behave alike, with 1.7 µs per
  insert at 3 million slots.
- **Lookups** find their run from the stored offset and do not walk the cluster. That
  works while a run starts less than 65,535 slots behind its own unit. With one-byte
  offsets the limit was 255 slots, and a miss took 1.8 µs at 2^21 slots.
- **Widening does not prevent it**, because the oldest entries keep the few bits they
  started with.
- **Eight bits** follow the same path later: from 2^20 slots on, clusters grow by 1.5 to
  1.9 times per doubling, but the times are still those of 16-bit slots.

## Directory

Block pointers and one random access, 16-bit slots.

| Slots | geometric blocks (this crate) | 4 KiB pages | one block per 64 slots |
|---|---|---|---|
| 2^18 | 2.0 kB, 2.1 ns | 2.4 kB, 2.6 ns | 67 kB, 8.4 ns |
| 2^22 | 8.2 kB, 2.8 ns | 38 kB, 9.0 ns | 1.1 MB, 14 ns |
| 2^26 | 33 kB, 15 ns | 600 kB, 33 ns | 17 MB, 58 ns |

![Directory size](plots/directory.svg)

At 2^16 slots, pages have the smaller directory. The geometric layout left 111 kB
unused at 2^26 slots, less than 0.1 % of the table.

## Removing old entries

1,024 keys, r=1, worn down by eight doublings; then three quarters are removed and the
table doubles once more. Wall time; the clock ticks every 42 ns. *Eager* settles every
removal at once, this crate settles them at the next doubling.

| Slot bits, order | median remove, ns | slowest remove, ns | next doubling, ms | false positives until then |
|---|---|---|---|---|
| 4, random: this crate | 42 | 667 | 3.09 | 5.9 % |
| 4, random: eager | 1375 | 5500 | 0.80 | 1.6 % |
| 4, shared prefixes: this crate | 83 | 1375 | 0.67 | 0.40 % |
| 4, shared prefixes: eager | 1542 | 3834 | 0.31 | 0.39 % |
| 8, random: this crate | 83 | 417 | 0.42 | 0.25 % |
| 8, random: eager | 125 | 1042 | 0.20 | 0.10 % |

Removing is quicker, the next doubling takes up to four times as long, and until then
more absent keys test positive. Afterwards both variants are identical.

These runs predate the clean-up that takes time linear in the table (24 December, D16 in
[decisions.md](decisions.md)). It shortens the next doubling of this crate, most of all
with 4-bit slots, so that column is too high. The table has not been measured again.

## Where this crate loses

- **Bloom filter, inserts only.** 34 ns per insert against 159–377 ns, with similar
  hits. It pays with 1.9–3.1 times the memory, four to five times slower misses and no
  removal.
- **Known final size.** A static table took 61 ns per insert against 159–377 ns, and with
  16-bit slots its false-positive rate was 13–22 times lower.
- **Skewed digests.** Per insert 0.6 µs at 4,096 keys, 1.8 µs at 16,384 and 6.3 µs at
  65,536; a removal took 9 µs there. Lookups took 30 to 80 ns up to 131,072 keys. At
  262,144 the offsets no longer suffice, and a hit took 3.6 µs, a miss 6.1 µs (single
  runs for the two larger sizes). Answers stay correct.
- **Misses against the published filter with r=1.** 28 ns against 22 ns.

## Failed runs

**Published filter, r=8:** all 15 runs ended with a failed internal assertion, such as
`t >= 0` in `find_first_empty_slot`, or a segmentation fault. In the run that logs each step, the last
growth before the crash was the seventh, after 406 inserts. The cause was not
investigated, and this machine uses the scalar fallback instead of the x86 code the
filter was written for.

## Not measured

- **Linux and x86-64.** All numbers come from one Apple Silicon machine. The C++
  filter uses its scalar fallback there, not its x86 vector code, so its times say
  little about x86.
- **Aleph Filter and InfiniFilter.** No usable implementation was at hand. Eager
  removal, the copying table, a scalable Bloom filter and a table of known size
  stand in for them.
- **Concurrency and storage engines** (experiments E6 and E8 of the plan).
- **Virtual memory remapping** as used by the published filter on Linux.
- **Cache misses.** macOS needs extra privileges for the counters.
- **Resident memory over time.** Only the peak of the whole process is in the raw
  data, and it includes the prepared keys.

## Reproducing

```bash
python3 scripts/bench.py all
```

writes `results/<source id>/<experiment>/` with every raw number, the machine
description and a `reproduce.sh`, and ends with an error if a run of this crate failed
or missed a key. The source id is the git commit and a hash of the Rust sources and
benchmarks. Then

```bash
python3 scripts/plots.py results/<source id>
```

redraws the figures.
