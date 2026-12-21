#!/usr/bin/env bash
# Full portable replay for the C3(3^3,1^2)-invariant M(11,7) != 1769 elimination.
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

echo "== Lean 4.37.0 formal checks =="
"$LEAN_BIN" RefereeChecks.lean > "$TMP/lean.out" 2>&1
cat "$TMP/lean.out"
python3 - "$TMP/lean.out" <<'PY'
import re, sys
out = open(sys.argv[1]).read()
if re.search(r"(?i)\b(error|sorry|native_decide)\b", out):
    raise SystemExit("ERROR: Lean output contains error/sorry/native_decide")
expected = ["local_Q_le_35", "local_C0_le_36", "local_C1_le_36",
            "local_L16_le_40", "local_L17_le_25", "c3_H_symmetry_mod3",
            "c3_pair_slack_congruence", "p5_indep_bounds",
            "profiles_25_31_impossible", "global_1769_budget",
            "normalizer_and_orbit_totals"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = {}
for line in out.splitlines():
    line = line.strip()
    m = re.match(r"'RefereeC3Audit\.([A-Za-z0-9_]+)' depends on axioms: \[(.*)\]$", line)
    if m:
        seen[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
        continue
    m2 = re.match(r"'RefereeC3Audit\.([A-Za-z0-9_]+)' does not depend on any axioms$", line)
    if m2:
        seen[m2.group(1)] = set()
if sorted(seen) != sorted(expected):
    raise SystemExit("ERROR: missing/extra Lean axiom reports: %r" % sorted(seen))
for name, ax in seen.items():
    if not ax <= allowed:
        raise SystemExit("ERROR: nonstandard axioms for %s: %r" % (name, sorted(ax)))
print("LEAN_AXIOMS_OK: 11/11 theorems, standard axioms only, 0 sorry, 0 native_decide")
PY
python3 - <<'PY'
import re
src = open("RefereeChecks.lean").read()
src_nc = re.sub(r"/-.*?-/", "", src, flags=re.S)
src_nc = re.sub(r"--[^\n]*", "", src_nc)
for tok in ("sorry", "native_decide", "axiom"):
    if re.search(r"\b" + tok + r"\b", src_nc):
        raise SystemExit("ERROR: forbidden token %r in RefereeChecks.lean" % tok)
print("LEAN_SOURCE_GUARD_OK")
PY

echo "== Python reduction + CNF rebuild + 1,072 mini_drat replay + planted controls =="
python3 verify.py --mini-drat "$TMP/mini_drat"

echo "REPLAY PASS"
