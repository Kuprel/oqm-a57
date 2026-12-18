#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A57.Statement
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
test "$count" -eq 178
modules="math.SpectralMixing math.DistanceRegularGraphs math.MixingBasis math.MixingAlphabet
math.MixingPatterns math.MixingSeeds math.MixingFamilies math.MixingLayers
math.MixingLocal math.MixingIntegers math.MixingTables math.MixingPartition
math.MixingRecovery math.MixingLinear math.MixingAverage math.MixingCodes
math.MixingClasses math.MixingDegrees math.MixingLeaves math.MixingTrees
math.MixingMultiplicity math.MixingFour math.MixingPencil math.MixingRational math.MixingCoordinates
math.MixingGram math.MixingRecipe math.MixingInputs math.MixingExecute"
project="A57 A57.Distance A57.Construction A57.Consequences A57.Statement"
replay=$(lake env leanchecker -v $modules A57) ||
    { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
seen=0
for name in $modules $project; do
    printf '%s\n' "$audit" | grep -Fxq "auditing $name"
    seen=$((seen+1))
    printf '%s\n' "$replay" | grep -Fxq "replaying $name"
done
test "$seen" -eq 34
echo "All $count named axiom checks and all $seen module replays passed."
lake env lean --run DependencyAudit.lean
lake env lean --run Demo.lean
echo "A57 verification passed."
