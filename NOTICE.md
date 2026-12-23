# Notice

The design follows *Zeno Filter: To Infinity in Tiny Steps* by Hyuhng Min Kim, Navid Eslami and Niv Dayan, PACMMOD 4(3), article 251, 2026, <https://doi.org/10.1145/3802128>.

The Rust code in this package was written independently. It contains no code from the authors' C++ implementation, <https://github.com/heyminkim/Zeno>, which is BSD-3-Clause. The source repository keeps six unmodified headers of that implementation, with their licence, under `reference/upstream` for comparison. They are not part of the published package.

`harness/upstream-hashes.txt` lists 4096 digests computed with that implementation's hash function, MurmurHash64A by Austin Appleby, which is in the public domain. The benchmark driver contains its own version of that function.

This package is licensed under either of the [MIT licence](LICENSE-MIT) or the [Apache License 2.0](LICENSE-APACHE), at your option. That does not cover `reference/upstream`, which keeps its own licence.
