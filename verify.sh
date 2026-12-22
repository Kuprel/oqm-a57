#!/bin/sh
# Verify the boundary construction and earlier papers from the same project.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR
workspace=$(mktemp -d "${TMPDIR:-/tmp}/${A57_WORK_PREFIX:-}a57-verify.XXXXXXXX")
trap 'rm -rf "$workspace"' EXIT
trap 'exit 1' INT TERM

printf 'Lean toolchain  '
cat lean-toolchain
echo "lake build Witness"
lake build Witness
lake env lean --version
printf 'Mathlib commit  '
git -C .lake/packages/mathlib rev-parse HEAD
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d

# Compile the actual statement files explicitly as well as their Lake targets.
for file in A57/Walk.lean A57/Statement.lean A57/Structure.lean A57/Boundary.lean A57/Hankel.lean A57/Signs.lean A57/Gap.lean A57/Sizes.lean A57/Parity.lean A57/Peak.lean A57/Triple.lean A57/Spin.lean A57/Parts.lean A57/Lift.lean A57/Powers.lean A57/Twelve.lean A57/Twenty.lean A57/Growth.lean A57/Sixteen.lean A57/PrimeOrders.lean A57/Equal.lean A57/Questions.lean Witness.lean examples/Paper.lean; do
    echo "lake env lean $file"
    lake env lean "$file"
    echo "$file passed."
done

{ echo A57.lean; echo Witness.lean; find math A57 Witness -name '*.lean' -type f; } | sort > "$workspace/files"
sed 's/\.lean$//; s|/|.|g' "$workspace/files" | sort > "$workspace/expected"
test "$(awk 'END {print NR}' "$workspace/expected")" -eq 582
if grep -En '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|ofReduceBool)([^[:alnum:]_]|$)' $(cat "$workspace/files") examples/Paper.lean; then
    echo "Review unexpected proof-source markers above." >&2
    exit 1
fi
echo "Proof-source scan passed."

echo "lake env lean Audit.lean"
if ! lake env lean Audit.lean > "$workspace/audit"; then
    cat "$workspace/audit" >&2
    exit 1
fi
cat "$workspace/audit"
awk '/^#print axioms / {print $3}' Audit.lean | sort -u > "$workspace/names"
count=$(awk 'END {print NR}' "$workspace/names")
test "$count" -eq 1683
while read -r name; do
    case "$name" in
        A57.TwoLayer.range|A57.TwoLayer.next_mod|A57.TwoLayer.square_odd|A57.TwoLayer.nonsquare|A57.TwoLayer.sign_odd|\
        A57.Witness.JointLift.cost|A57.Witness.JointLift.formula|A57.Sizes.slot_injective|A57.Parity.adj_map|A57.Parity.Model.odd_cast|\
        A57.Spin.step_four|A57.Spin.step_gap|A57.Spin.Counting.sparse|A57.Spin.equal_correction|A57.Spin.hop_twice|A57.Spin.other_index|A57.Spin.hop_ne|A57.Spin.hop_injective|A57.Spin.column_exponent|A57.Spin.Lens.view_zero|A57.Spin.Lens.compose_view|A57.Spin.ord.neg|A57.Spin.ord.sign|A57.Spin.ord.add_high|A57.Spin.ord.pair|A57.Spin.Strip.limit|\
        A57.Equal.settle|A57.Equal.height_spec)
            expected="'$name' depends on axioms: [propext, Quot.sound]" ;;
        A57.Powers.symmetric|A57.TwoLayer.plane|A57.TwoLayer.bend_digits|A57.TwoLayer.bend_abs|A57.TwoLayer.left_value|A57.TwoLayer.right_value|\
        A57.TwoLayer.rev_sym|A57.TwoLayer.Sym.shifted|A57.TwoLayer.possible|\
        A57.Gap.equal_table|A57.Gap.twice_table|A57.Gap.other_table|\
        A57.Equal.exact_rows|A57.Equal.margins|\
        A57.Spin.sign_symm|A57.Spin.pm_sq|A57.Spin.pm_abs|A57.Spin.ord.dvd|A57.Spin.ord.times|A57.Spin.ord.twice|A57.Spin.ord.half|A57.Spin.one_eq|A57.Spin.rad_eq)
            expected="'$name' depends on axioms: [propext]" ;;
        A57.Spin.pm_xor|A57.Spin.changed|A57.Spin.stays|A57.Spin.pm_ne|A57.Spin.pm_not|A57.Parts.match_of_involution)
            expected="'$name' does not depend on any axioms" ;;
        *)
            expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" ;;
    esac
    if ! grep -Fxq "$expected" "$workspace/audit"; then
        echo "Unexpected dependency report for $name" >&2
        exit 1
    fi
done < "$workspace/names"
awk '/^auditing / {print $2}' "$workspace/audit" | sort > "$workspace/audited"
diff -u "$workspace/expected" "$workspace/audited"
echo "All $count named axiom checks and all 582 module scans passed."

check_modules() {
    echo "lake env leanchecker -v math A57 Witness"
    if ! lake env leanchecker -v math A57 Witness > "$workspace/replay"; then
        cat "$workspace/replay" >&2
        exit 1
    fi
    cat "$workspace/replay"
    awk '/^replaying / {print $2}' "$workspace/replay" | sort > "$workspace/replayed"
    diff -u "$workspace/expected" "$workspace/replayed"
    echo "All 582 module replays passed."
}

check_dependencies() {
    echo "lake env lean --run DependencyAudit.lean"
    lake env lean --run DependencyAudit.lean
}

# Both replays read the same completed build. Keep the default memory use
# low and allow concurrent checks on a machine with room for both kernels.
if [ "${A57_PARALLEL_REPLAY:-0}" = 1 ]; then
    check_modules > "$workspace/modules" 2>&1 &
    modules_pid=$!
    status=0
    check_dependencies || status=$?
    wait "$modules_pid" || status=$?
    cat "$workspace/modules"
    test "$status" -eq 0
else
    check_modules
    check_dependencies
fi

for example in Demo.lean research/structure/Demo.lean; do
    echo "lake env lean --run $example"
    lake env lean --run "$example"
done
echo "A57 verification passed."
