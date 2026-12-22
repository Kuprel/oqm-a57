#!/bin/sh
# Reproduce the worked examples, including both independent gluing procedures.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR PYTHONPATH PYTHONOPTIMIZE
work=$(mktemp -d "${TMPDIR:-/tmp}/${A57_WORK_PREFIX:-}a57-examples.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM

# A preinstalled interpreter can also be used with the pinned packages
# listed in boundary_checks.py.
run_example() {
    if [ -n "${A57_PYTHON:-}" ]; then
        "$A57_PYTHON" "$@"
    else
        uv run --no-project --python 3.13 "$@"
    fi
}

echo "Reading the graph inputs directly from Lean"
run_example examples/jepa-witness.py
echo "Checking the four-bit permutation in Lean"
lake env lean examples/Checks.lean
echo "Evaluating the rational count in Lean"
lake env lean --run examples/Calc.lean

echo "Checking all Walsh blocks at orders 2^17 through 2^23"
binary="$work/${A57_BINARY_NAME:-quartic}"
case "${binary#"$work/"}" in
    */*|.|..) echo "Expected a binary file name" >&2; exit 1 ;;
esac
"${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra examples/quartic.cpp -o "$binary"
"$binary"

echo "Comparing the generated Lean certificate with the checked source"
run_example examples/witness.py "$binary"
echo "Checking the parity decoder and internal edges"
run_example examples/large.py
echo "Checking the Hadamard order construction"
run_example examples/hadamard.py
run_example examples/cyclic.py
run_example examples/joint.py
echo "Checking the partial Hadamard matrices and distinct-order estimates"
run_example examples/many.py
echo "Checking determinant coefficients, selected digits and counts by rank"
run_example examples/sizes.py
echo "Checking the binary characteristic polynomial and the walk vectors"
run_example examples/jepa-parity.py
echo 'Checking the three-state bounds'
run_example examples/jepa-triple.py
echo 'Checking the unbounded family'
run_example examples/jepa-spin.py
echo 'Checking spanning permutations and perfect matchings'
run_example examples/jepa-parts.py
echo 'Checking integer shifts at odd orders'
run_example examples/jepa-lift.py
echo 'Checking all powers of two from four through 2^20'
run_example examples/jepa-powers.py
echo 'Checking the two starts with odd part three'
run_example examples/jepa-twelve.py
echo 'Checking the odd part five and both final steps'
run_example examples/jepa-twenty.py
echo "Checking local identities and sampled blocks of the repeated family"
run_example examples/repeated.py
echo "Checking the spectral cost tables and margins"
run_example examples/gap.py

echo "Reconstructing from the order, comparing with the census and testing the examples"
run_example boundary_checks.py "$@"
echo "A57 boundary examples passed."
