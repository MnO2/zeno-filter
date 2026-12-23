#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mode=${1:-bootstrap}
case "$mode" in bootstrap|candidate) ;; *) echo "usage: $0 bootstrap|candidate" >&2; exit 2;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rustfmt --edition 2021 --check harness/*.rs harness/adapter.rs.in
rustc -Dwarnings --edition 2021 -O --test harness/contract.rs -o "$tmp/oracle"
"$tmp/oracle"
rustc -Dwarnings --edition 2021 -O harness/trace.rs -o "$tmp/trace"
"$tmp/trace" churn 42 2048 > "$tmp/trace.csv"
cmp harness/golden.csv "$tmp/trace.csv"
rustc -Dwarnings --edition 2021 -O harness/replay.rs -o "$tmp/replay"
"$tmp/replay" < "$tmp/trace.csv" > "$tmp/result"
cmp harness/golden.out "$tmp/result"
python3 scripts/schedule.py > "$tmp/schedule"
cmp harness/schedule.csv "$tmp/schedule"
python3 scripts/audit.py
python3 scripts/lean_vectors.py
if [ "$mode" = bootstrap ]; then
 echo "Bootstrap only. No candidate was tested."
 exit 0
fi
for f in Cargo.toml Cargo.lock src/lib.rs tests/contract.rs; do
 test -s "$f" || { echo "M1 incomplete: missing $f" >&2; exit 2; }
done
cargo fmt --all --check
cargo build --locked --lib --release --target-dir "$tmp/cargo"
rustc --edition 2021 --cfg candidate -O harness/replay.rs --extern zeno_filter="$tmp/cargo/release/libzeno_filter.rlib" -L "dependency=$tmp/cargo/release/deps" -o "$tmp/index"
"$tmp/index" < harness/golden.csv > "$tmp/candidate.out"
cmp harness/golden.out "$tmp/candidate.out"
cargo clippy --locked --all-targets --all-features -- -D warnings
cargo test --locked --all-features
cargo test --locked --release --test contract -- --exact candidate_contract > "$tmp/log" || { cat "$tmp/log"; exit 1; }
cat "$tmp/log"
grep -q '1 passed; 0 failed' "$tmp/log"
cargo test --locked --release --all-features
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps --all-features
echo "Candidate smoke checks passed. Review roadmap gates separately."
