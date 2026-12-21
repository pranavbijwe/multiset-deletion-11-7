#!/usr/bin/env bash
# Full portable replay for the audited automorphism obstructions of M(11,7)=1769.
# Requires Python 3 (standard library only), a C compiler (cc), and Lean 4.37.0.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "== SHA256SUMS =="
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS
fi

LEAN_BIN="${LEAN:-lean}"
if ! command -v "$LEAN_BIN" >/dev/null 2>&1; then
  echo "ERROR: Lean 4.37.0 is required (lean not found; set LEAN=/path/to/lean-4.37.0)." >&2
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

CC_BIN="${CC:-cc}"
echo "== compiling mini_drat.c with $CC_BIN -O3 =="
"$CC_BIN" -O3 -std=c99 -o "$TMP/mini_drat" mini_drat.c

echo "== Lean 4.37.0 formal checks (AutObstructions.lean) =="
"$LEAN_BIN" AutObstructions.lean > "$TMP/lean.out" 2>&1
cat "$TMP/lean.out"
python3 - "$TMP/lean.out" <<'PY'
import re, sys
out = open(sys.argv[1]).read()
if re.search(r"(?i)\b(error|sorry|native_decide)\b", out):
    raise SystemExit("ERROR: Lean output contains error/sorry/native_decide")
if "warning" in out.lower():
    raise SystemExit("ERROR: Lean output contains a warning")
expected = [
    "AutPrimesReferee.exact_dual_identity",
    "AutPrimesReferee.size_1769_forces_x14_ge_26",
    "AutPrimesReferee.c5_5_1e6_size_le_1750",
    "AutPrimesReferee.c2_2_1e9_size_le_1766",
    "AutPrimesReferee.c11_no_fixed_word",
    "AutPrimesReferee.c11_no_1769_code",
    "AutPrimesReferee.c5_5e2_1_exact_fixed_solutions",
    "AutPrimesReferee.c5_5e2_1_no_1769_code",
    "AutPrimesReferee.c5_5_1e6_free_cycle_collides",
    "AutPrimesReferee.c5_5_1e6_counts_and_matching",
    "AutPrimesReferee.c5_5_1e6_end_to_end",
    "AutPrimesReferee.c2_2_1e9_free_cycle_collides",
    "AutPrimesReferee.c2_2_1e9_exact_counts",
    "AutPrimesReferee.c2_2_1e9_blk0_matching_bound",
    "C3_31_Referee.c3_31_size_le_1760",
    "C3_31_Referee.size_1769_forces_x14_ge_26",
    "C3_31_Referee.free_cycle_collides",
    "C3_31_Referee.distinct_7subsets_of_8_intersect_in_6",
    "C3_31_Referee.type14_exact_counts",
    "C3_31_Referee.alpha_budget_le_15",
    "C3_31_Referee.c3_31_no_1769_code",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = {}
for line in out.splitlines():
    line = line.strip()
    m = re.match(r"'([A-Za-z0-9_.]+)' depends on axioms: \[(.*)\]$", line)
    if m:
        seen[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
        continue
    m2 = re.match(r"'([A-Za-z0-9_.]+)' does not depend on any axioms$", line)
    if m2:
        seen[m2.group(1)] = set()
if sorted(seen) != sorted(expected):
    raise SystemExit("ERROR: missing/extra Lean axiom reports: %r" % sorted(seen))
for name, ax in seen.items():
    if not ax <= allowed:
        raise SystemExit("ERROR: nonstandard axioms for %s: %r" % (name, sorted(ax)))
print("LEAN_AXIOMS_OK: 21/21 theorems, standard axioms only, 0 sorry, 0 native_decide, 0 warnings")
PY
python3 - <<'PY'
import re
src = open("AutObstructions.lean").read()
src_nc = re.sub(r"/-.*?-/", "", src, flags=re.S)
src_nc = re.sub(r"--[^\n]*", "", src_nc)
for tok in ("sorry", "native_decide", "axiom"):
    if re.search(r"\b" + tok + r"\b", src_nc):
        raise SystemExit("ERROR: forbidden token %r in AutObstructions.lean" % tok)
print("LEAN_SOURCE_GUARD_OK")
PY

echo "== Python raw rebuild + profiles + CNF rebuild + DRAT replay + controls =="
python3 verify.py --mini-drat "$TMP/mini_drat"

echo "REPLAY PASS"
