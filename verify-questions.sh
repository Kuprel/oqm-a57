#!/bin/sh
# Check the paper's main results without building the technical supplement.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR PYTHONPATH PYTHONOPTIMIZE

"${A57_PYTHON:-python3}" -I examples/jepa-witness.py
"${A57_PYTHON:-python3}" -I examples/jepa-twenty.py
lake build A57.Questions
lake env lean --run DependencyAudit.lean --questions
