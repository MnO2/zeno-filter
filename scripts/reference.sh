#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
shasum -a 256 -c reference/SHA256SUMS >&2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case "$(uname -m)" in arm64|aarch64) touch "$tmp/immintrin.h";; esac
"${CXX:-c++}" -std=c++20 -O2 -pthread -I"$tmp" -Ireference/upstream/include reference/probe.cpp -o "$tmp/probe"
python3 scripts/run_ref.py "$tmp/probe" > "$tmp/out"
python3 scripts/diff.py "$tmp/out"
python3 scripts/run_ref.py "$tmp/probe" "${1:-16}" "${2:-4}"
