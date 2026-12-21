#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE

# Single-threaded execution for all numerical/library runtimes.
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1
export NUMEXPR_NUM_THREADS=1

cd "$(dirname "$0")"

# Python assertions must be enabled.
python3 -c 'assert __debug__'
python3 Verify.py
python3 negative_checks.py

# Use the Lean 4.37.0 toolchain explicitly when available; honor LEAN if set.
if [[ -z "${LEAN:-}" && -x "$HOME/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean" ]]; then
  export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.0/bin:$PATH"
  LEAN="lean"
fi
LEAN="${LEAN:-lean}"
version="$("$LEAN" --version)"
if [[ "$version" != *"Lean (version 4.37.0"* ]]; then
  echo "ERROR: expected Lean 4.37.0, got: $version" >&2
  exit 1
fi
lean_out="$("$LEAN" Bound.lean)"
printf '%s\n' "$lean_out"
expected1="'localCut' depends on axioms: [propext, Classical.choice, Quot.sound]"
expected2="'globalCut' depends on axioms: [propext, Classical.choice, Quot.sound]"
grep -Fxq "$expected1" <<<"$lean_out"
grep -Fxq "$expected2" <<<"$lean_out"
if grep -qi 'sorry' <<<"$lean_out"; then
  echo "ERROR: Lean output mentions sorry" >&2
  exit 1
fi
echo "PASS: replay complete (Python assertions, 12 negative checks, Lean 4.37.0 axioms clean)."
