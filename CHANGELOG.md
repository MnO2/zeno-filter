# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## 0.1.0 – unreleased

First version.

- `ZenoFilter`: insert, query, remove of known digests, growth, clear, statistics and a complete structural check.
- In-place growth in 1, 2, 3, 4 or 8 steps per doubling, with fixed or widening slots.
- Deferred removal of entries that have run out of digest bits, settled before a doubling or before an insert is refused for lack of room.
- Licensed under MIT or Apache-2.0, at your option.
- Minimum supported Rust version 1.85.

The feature `internals` exposes hooks for this crate's own benchmarks. It is exempt from semantic versioning.
