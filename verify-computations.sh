#!/bin/sh
# Corroboration only. This script is independent of the Lean verification.
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
compare_report() {
    file=$1
    shift
    uv run "$@" > "$scratch/$file"
    cmp "$scratch/$file" "output/$file.txt"
    printf 'Compared output/%s.txt successfully.\n' "$file"
}
compare_report four layers.py
compare_report atlas check.py
compare_report census census.py
compare_report generation generate.py
compare_report comparison compare.py
compare_report roundtrip layers.py --roundtrip
compare_report transport transport.py
compare_report crosscheck crosscheck.py
"${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra screen.cpp -o "$scratch/screen"
"$scratch/screen" < output/candidates.g6 > "$scratch/again"
cmp "$scratch/again" output/candidates.g6
echo "All eight reports and the stored candidate screen agree."
