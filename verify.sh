#!/bin/sh
# Verify the new manuscript and the two earlier papers from the same project.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR
workspace=$(mktemp -d "${TMPDIR:-/tmp}/a57-verify.XXXXXXXX")
trap 'rm -rf "$workspace"' EXIT
trap 'exit 1' INT TERM

printf 'Lean toolchain  '
cat lean-toolchain
echo "lake build A57.Structure"
lake build A57.Structure
lake env lean --version
printf 'Mathlib commit  '
git -C .lake/packages/mathlib rev-parse HEAD
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d

# Compile the actual statement files explicitly as well as their Lake targets.
for file in A57/Statement.lean A57/Structure.lean; do
    echo "lake env lean $file"
    lake env lean "$file"
    echo "$file passed."
done

{ echo A57.lean; find math A57 -name '*.lean' -type f; } | sort > "$workspace/files"
sed 's/\.lean$//; s|/|.|g' "$workspace/files" | sort > "$workspace/expected"
test "$(awk 'END {print NR}' "$workspace/expected")" -eq 116
if grep -En '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|ofReduceBool)([^[:alnum:]_]|$)' $(cat "$workspace/files"); then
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
test "$count" -eq 299
while read -r name; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! grep -Fxq "$expected" "$workspace/audit"; then
        echo "Unexpected dependency report for $name" >&2
        exit 1
    fi
done < "$workspace/names"
awk '/^auditing / {print $2}' "$workspace/audit" | sort > "$workspace/audited"
diff -u "$workspace/expected" "$workspace/audited"
echo "All $count named axiom checks and all 116 module scans passed."

echo "lake env leanchecker -v math A57"
if ! lake env leanchecker -v math A57 > "$workspace/replay"; then
    cat "$workspace/replay" >&2
    exit 1
fi
cat "$workspace/replay"
awk '/^replaying / {print $2}' "$workspace/replay" | sort > "$workspace/replayed"
diff -u "$workspace/expected" "$workspace/replayed"
echo "All 116 module replays passed."

echo "lake env lean --run DependencyAudit.lean"
lake env lean --run DependencyAudit.lean
for example in Demo.lean research/structure/Demo.lean; do
    echo "lake env lean --run $example"
    lake env lean --run "$example"
done
echo "A57 verification passed."
