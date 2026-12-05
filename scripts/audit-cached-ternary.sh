#!/usr/bin/env bash
set -euo pipefail

if (( $# != 1 )); then
  echo 'Usage: bash scripts/audit-cached-ternary.sh /path/to/grh-compact' >&2
  exit 2
fi

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
grh=$(cd -- "$1" && pwd)
cd "$root"

upstream="$root/.lake/packages/goldbach"
model="$root/.lake/build/lib/lean/Failing/StandardModel.olean"
finite="$upstream/.lake/build/lib/lean/CompletedFiniteRows.olean"
if [[ ! -s "$model" || ! -s "$finite" ]]; then
  echo 'Run lake build +Failing.StandardModel:olean @goldbach/+CompletedFiniteRows:olean first.' >&2
  exit 1
fi
if [[ ! -s "$grh/.lake/build/lib/lean/Main.olean" ]]; then
  echo 'Restore the pinned compact GRH artifacts first.' >&2
  exit 1
fi

test "$(git -C "$upstream" rev-parse HEAD)" = 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b
test "$(git -C "$grh" rev-parse HEAD:./src)" = b834f80c6399db99d54ce171ba541c4a95a4f90f
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679

lean_path=$(lake env printenv LEAN_PATH)
lean="$(lake env printenv LEAN_SYSROOT)/bin/lean"
output=$(mktemp -d "$root/.lake/cached-ternary.XXXXXXXX")
export LEAN_PATH="$output:$grh/.lake/build/lib/lean:$lean_path"
cd "$output"
cp "$root/FullTernaryIndependence.lean" "$root/FullTernaryAxioms.lean" .

# The GRH cache uses legacy imports. Preserve the upstream theorem body in that mode.
python3 - "$upstream" <<'PY'
from pathlib import Path
import subprocess
import sys

source = subprocess.check_output(
    ["git", "-C", sys.argv[1], "show", "HEAD:CompletedGoldbach.lean"], text=True
)
header = (
    "module\n\n"
    "public import Main\n"
    "public import CompletedFiniteRows\n\n"
    "@[expose] public section\n"
)
if not source.startswith(header):
    raise SystemExit("Unexpected upstream CompletedGoldbach header")
Path("CompletedGoldbach.lean").write_text(
    "import Main\nimport CompletedFiniteRows\n" + source[len(header):]
)
PY

"$lean" -j 2 -DwarningAsError=true -o CompletedGoldbach.olean CompletedGoldbach.lean
"$lean" -j 2 -DwarningAsError=true -o FullTernaryIndependence.olean FullTernaryIndependence.lean
"$lean" -j 2 -DwarningAsError=true FullTernaryAxioms.lean | tee axioms.log

python3 - <<'PY'
from pathlib import Path
import re

expected = {
    "CompletedGoldbach.ternary_goldbach",
    "Failing.FirstOrder.int_ternaryGoldbach",
    "Failing.FirstOrder.ternaryGoldbach_independent",
    "Failing.FirstOrder.ternaryGoldbach_unprovable_both_ways",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(
    r"'([^']+)' depends on axioms: \[([^]]*)\]", Path("axioms.log").read_text()
)
if len(rows) != len(expected) or {name for name, _ in rows} != expected:
    raise SystemExit("The Lean axiom audit did not report every expected theorem")
for name, axioms in rows:
    unexpected = {x.strip() for x in axioms.split(",") if x.strip()} - allowed
    if unexpected:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(unexpected)}")
PY

printf 'Checked Lean artifacts and axiom log are in %s\n' "$output"
