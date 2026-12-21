#!/usr/bin/env bash
# Portable replay for the C3(3^2,1^5)-invariant M(11,7) != 1769 elimination.
# Requires Python 3 (stdlib only) and a C compiler (cc).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "== SHA256SUMS =="
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

CC_BIN="${CC:-cc}"
echo "== compiling mini_drat.c with $CC_BIN -O3 =="
"$CC_BIN" -O3 -std=c99 -o "$TMP/mini_drat" mini_drat.c

echo "== Python raw rebuild + 4,398-profile CNF + DRAT replay + controls =="
python3 verify.py --mini-drat "$TMP/mini_drat"

echo "REPLAY PASS"
