#!/usr/bin/env bash
# Full enumeration from scratch, with the default (non-canonical) graph6
# labelling of nauty 2.9.3 geng. No one-billion-line input file is stored.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra screen.cpp -o "$work/screen"
for n in {1..11}; do
    "${GENG:-geng}" -cq "$n" | "$work/screen" >>"$work/candidates.g6" 2>"$work/count"
    echo "$n $(cat "$work/count")" | tee -a "$work/counts.txt"
done
cmp output/counts.txt "$work/counts.txt"
cmp output/candidates.g6 "$work/candidates.g6"
uv run census.py | tee "$work/census.txt"
cmp output/census.txt "$work/census.txt"
echo "Both stages agree with the stored census."
