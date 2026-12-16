#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build A57
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
for name in Modes.gram Modes.repeated_iff Modes.swap_iff Modes.simple_iff symmetric_classification rank_two count_walks; do
    expected="'A57.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$expected" >/dev/null; then
        echo "Unexpected dependency report for A57.$name" >&2
        exit 1
    fi
done
lake env leanchecker -v A57
echo 'All seven axiom checks and the A57 kernel replay passed.'
