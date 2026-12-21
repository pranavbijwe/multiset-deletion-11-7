#!/usr/bin/env bash
# Portable replay for 1768 <= M(11,7) <= 1769.
# Requires Python 3 with SymPy, and Lean 4.37.0.
# Set LEAN to the Lean 4.37.0 executable if it is not `lean` on PATH.
set -euo pipefail
unset PYTHONOPTIMIZE

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

PYTHON_BIN="${PYTHON:-python3}"
if ! command -v "$PYTHON_BIN" >/dev/null 2>&1; then
  echo "ERROR: Python 3 not found (set PYTHON=...)." >&2
  exit 1
fi
"$PYTHON_BIN" -c 'import sys, sympy; assert sys.version_info >= (3, 8)' \
  || { echo "ERROR: Python 3.8+ with SymPy is required." >&2; exit 1; }

LEAN_BIN="${LEAN:-lean}"
if ! command -v "$LEAN_BIN" >/dev/null 2>&1; then
  echo "ERROR: Lean 4.37.0 not found (set LEAN=/path/to/lean)." >&2
  exit 1
fi
VERSION_LINE="$("$LEAN_BIN" --version)"
if ! printf '%s\n' "$VERSION_LINE" | grep -q 'Lean (version 4\.37\.0,'; then
  echo "ERROR: Lean 4.37.0 is required; found: $VERSION_LINE" >&2
  exit 1
fi
echo "LEAN_VERSION_OK $VERSION_LINE"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "== Python/SymPy exact audit =="
"$PYTHON_BIN" audit.py > "$TMP/audit.out"
cat "$TMP/audit.out"
grep -q 'ALL PYTHON CHECKS PASSED' "$TMP/audit.out"

echo "== Lean 4.37.0 local lemmas =="
"$LEAN_BIN" Local.lean > "$TMP/local.out" 2>&1
cat "$TMP/local.out"
for name in localBound triple pair16 pair15 row15 normalPair normalSymbol; do
  grep -q "'$name' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$TMP/local.out"
done
if grep -qi 'sorry\|error' "$TMP/local.out"; then
  echo "ERROR: Lean Local.lean output contains sorry or error" >&2
  exit 1
fi

echo "== Lean 4.37.0 global bound =="
"$LEAN_BIN" Global.lean > "$TMP/global.out" 2>&1
cat "$TMP/global.out"
grep -q "'finalBound' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$TMP/global.out"
if grep -qi 'sorry\|error' "$TMP/global.out"; then
  echo "ERROR: Lean Global.lean output contains sorry or error" >&2
  exit 1
fi

echo "ALL_REQUESTED_REPLAYS_PASSED"
