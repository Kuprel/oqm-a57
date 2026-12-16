#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A57.Distance
audit=$(lake env lean Audit.lean) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
count=0
for name in $(awk '/^#print axioms / {print $3}' Audit.lean); do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$expected" >/dev/null; then
        echo "Unexpected dependency report for $name" >&2
        exit 1
    fi
    count=$((count+1))
done
test "$count" -eq 15
replay=$(lake env leanchecker -v A57) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
for name in A57 A57.Distance; do
    printf '%s\n' "$replay" | grep -Fxq "replaying $name"
done
echo "All $count axiom checks and both A57 kernel replays passed."
