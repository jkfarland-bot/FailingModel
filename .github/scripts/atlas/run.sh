#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../../.." && pwd)
scripts="$root/.github/scripts/atlas"
report="$root/atlas-results"
scratch="${RUNNER_TEMP:-/tmp}/failingmodel-atlas"
gold="$root/.lake/packages/goldbach"
module="Lib/Cohomology/Etale/ContinuityAtlas"
file="CompactGRH/src/$module.lean"
upstream=3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b
flags=(-j 2 -DElab.async=false --tstack=400000 -DautoImplicit=false
  -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -DmaxHeartbeats=4000000)
cd "$root"
mkdir -p "$report" "$scratch"
prefix=$(lean --print-prefix)
lake="$prefix/bin/lake"

# Use a small number of compiler processes while retaining parallelism within a module.
controlled_build() {
  local phase="$1"
  shift
  local controlled="$scratch/sysroot"
  mkdir -p "$controlled/bin" "$scratch/locks"
  for item in "$prefix"/*; do
    if [[ $(basename "$item") != bin ]]; then ln -sfn "$item" "$controlled/"; fi
  done
  for item in "$prefix"/bin/*; do
    if [[ $(basename "$item") != lean ]]; then ln -sfn "$item" "$controlled/bin/"; fi
  done
  cat > "$controlled/bin/lean" <<'COMPILER'
#!/usr/bin/env bash
set -eu
for arg in "$@"; do
  case "$arg" in --version|--githash|--print-prefix) exec "$ATLAS_STOCK_LEAN" "$@" ;; esac
done
mod=
for arg in "$@"; do
  if [[ "$arg" == *.lean ]]; then mod=$(basename "$arg"); break; fi
done
if [[ -z "$mod" ]]; then exec "$ATLAS_STOCK_LEAN" "$@"; fi
exec 7>"$ATLAS_LOCKS/slot0" 8>"$ATLAS_LOCKS/slot1"
if [[ "$mod" == ContinuityAtlas.lean ]]; then
  flock 7
  flock 8
else
  while ! flock -n 7 && ! flock -n 8; do sleep .25; done
fi
case "$mod" in
  ContinuityAtlas.lean|Power10Block*.lean|GoldbachBand*Shard*.lean|Product*Interval.lean|ProfileG*Data.lean|WideSource*.lean|WideProbe*Interval.lean)
    set -- -j 2 -DElab.async=false "$@" ;;
  *) set -- -j 2 "$@" ;;
esac
exec "$ATLAS_STOCK_LEAN" "$@"
COMPILER
  chmod +x "$controlled/bin/lean"
  sudo systemd-run --quiet --wait --pipe --unit="atlas-$phase-${GITHUB_RUN_ID:-local}-${GITHUB_RUN_ATTEMPT:-1}" \
    -p "User=$(id -u)" -p "Group=$(id -g)" -p MemoryMax=13G -p MemorySwapMax=0 \
    --working-directory="$root" --setenv="HOME=$HOME" --setenv="PATH=$PATH" \
    --setenv="LEAN_SYSROOT=$controlled" --setenv=LAKE_OVERRIDE_LEAN=true --setenv=LEAN_NUM_THREADS=4 \
    --setenv="ATLAS_STOCK_LEAN=$prefix/bin/lean" --setenv="ATLAS_LOCKS=$scratch/locks" \
    "$lake" --no-cache --fail-fast build "$@" 2>&1 | tee "$report/$phase.log"
}

measure() {
  local variant="$1" tree="$scratch/$1" status=0 source="${1%-trace}"
  mkdir -p "$tree/$(dirname "$module")"
  if [[ "$source" == original ]]; then
    git -C "$gold" show "$upstream:$file" > "$tree/$module.lean"
  else
    git -C "$gold" apply --check --whitespace=error "$scripts/$source.patch"
    git -C "$gold" apply "$scripts/$source.patch"
    cp "$gold/$file" "$tree/$module.lean"
    git -C "$gold" apply --reverse "$scripts/$source.patch"
  fi
  if [[ "$variant" == *-trace ]]; then
    python3 "$scripts/trace.py" "$tree/$module.lean" "$report/$variant.phases"
  fi
  sha256sum "$tree/$module.lean" >> "$report/source-sha256.txt"
  sudo systemd-run --quiet --wait --pipe --unit="atlas-$variant-${GITHUB_RUN_ID:-local}-${GITHUB_RUN_ATTEMPT:-1}" \
    -p "User=$(id -u)" -p "Group=$(id -g)" -p MemoryMax=13G -p MemorySwapMax=0 -p OOMPolicy=continue \
    --working-directory="$tree" --setenv="HOME=$HOME" --setenv="PATH=$PATH" \
    --setenv="LEAN_PATH=$(cat "$scratch/lean-path")" --setenv=LEAN_NUM_THREADS=1 \
    /bin/bash "$scripts/measure.sh" "$report/$variant" "$prefix/bin/lean" \
    "${flags[@]}" -R "$tree" -o "$module.olean" -i "$module.ilean" "$module.lean" \
    > "$report/$variant.log" 2>&1 || status=$?
  printf '%s\n' "$status" > "$report/$variant.exit"
  cat "$report/$variant.time" "$report/$variant.log" "$report/$variant.cgroup" || true
  if [[ -f "$report/$variant.phases" ]]; then cat "$report/$variant.phases"; fi
  if [[ "$status" == 0 ]]; then test -s "$tree/$module.olean"; fi
}

bench() {
  "$lake" exe cache get Mathlib
  test "$(git -C "$gold" rev-parse HEAD)" = "$upstream"
  test -z "$(git -C "$gold" status --porcelain)"
  for tree in "$root/.lake/build" "$gold/.lake/build"; do
    if [[ -e "$tree" ]]; then
      test -z "$(find "$tree" -type f \( -name '*.olean*' -o -name '*.ilean' \) -print -quit)"
    fi
  done
  {
    git rev-parse HEAD
    git -C "$gold" rev-parse HEAD
    "$prefix/bin/lean" --version
    echo "No compiled FailingModel or Goldbach candidates at intake"
    nproc
    free -h
    sha256sum lean-toolchain lake-manifest.json "$scripts/"*.patch
  } > "$report/intake.txt"
  controlled_build predecessors @goldbach/+Lib.Cohomology.Etale.AcyclicTests:olean @goldbach/+Lib.Cohomology.Etale.Partitions:olean
  "$lake" env printenv LEAN_PATH > "$scratch/lean-path"
  measure budgeted-generic
  measure budgeted-named
  if [[ $(cat "$report/budgeted-generic.exit") != 0 && $(cat "$report/budgeted-named.exit") != 0 ]]; then
    measure type-only
  fi
  python3 - "$report" <<'PY'
import json
import pathlib
import re
import sys
root = pathlib.Path(sys.argv[1])
runs = {}
for case in ("budgeted-generic", "budgeted-named", "type-only"):
    if not (root / f"{case}.exit").exists():
        continue
    time_path = root / f"{case}.time"
    timing = time_path.read_text() if time_path.exists() else ""
    rss = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", timing)
    runs[case] = {"exit": int((root / f"{case}.exit").read_text()),
                  "max_rss_kib": int(rss.group(1)) if rss else None}
# The prior uninstrumented run 47495452200 was killed at this process RSS.
# Use its observed lower bound for the gate. The traced run is diagnostic.
baseline = 14920020
eligible = [(run["max_rss_kib"], case) for case, run in runs.items()
            if case != "type-only" and run["exit"] == 0 and run["max_rss_kib"] is not None
            and run["max_rss_kib"] <= .8 * baseline]
winner = min(eligible)[1] if eligible else ""
result = {"runs": runs, "comparison_baseline_kib": baseline,
          "baseline_run": 47495452200, "complete_baseline": False, "winner": winner or None}
print(json.dumps(result, indent=2))
(root / "benchmark.json").write_text(json.dumps(result, indent=2) + "\n")
(root / "winner.txt").write_text(winner + "\n")
PY
  printf 'winner=%s\n' "$(cat "$report/winner.txt")" >> "$GITHUB_OUTPUT"
}

replay() {
  local variant
  variant=$(cat "$report/winner.txt")
  case "$variant" in budgeted-generic|budgeted-named) ;; *) return 2;; esac
  git -C "$gold" apply --check --whitespace=error "$scripts/$variant.patch"
  git -C "$gold" apply "$scripts/$variant.patch"
  test "$(git -C "$gold" diff --name-only)" = "$file"
  sha256sum "$gold/$file" > "$report/applied-source-sha256.txt"
  # Reuse prerequisites built in this same clean run. The benchmark objects live elsewhere.
  test ! -e "$gold/.lake/build/lib/lean/$module.olean"
  controlled_build clean-solution +FullTernarySolution:olean
  cmp FullTernaryChallenge.lean <(git show 8f78727:FullTernaryChallenge.lean)
  cmp comparator-full-ternary.json <(git show 8f78727:comparator-full-ternary.json)
  local lp challenge_lp exports alias
  lp=$("$lake" env printenv LEAN_PATH)
  challenge_lp=$(python3 - "$lp" "$root" "$gold" <<'PY'
from pathlib import Path
import sys
lp, project, gold = sys.argv[1:]
excluded = [Path(project).resolve() / ".lake/build", Path(gold).resolve()]
print(":".join(part for part in lp.split(":") if not any(
    Path(part).resolve().is_relative_to(path) for path in excluded)))
PY
)
  exports="$scratch/exports"
  alias="AtlasCanonical${GITHUB_RUN_ID:-Local}"
  mkdir -p "$exports/$alias"
  cp FullTernaryChallenge.lean "$exports/$alias/"
  python3 - "$prefix" "$alias" comparator-full-ternary.json "$exports/comparator.json" <<'PY'
import json
from pathlib import Path
import sys
prefix, alias, src, dst = sys.argv[1:]
config = json.loads(Path(src).read_text())
assert config["theorem_names"] == ["PalomarFullTernary.fullTernaryIndependent"]
config["challenge_module"] = f"{alias}.FullTernaryChallenge"
config["external_kernels"] = {"nanoda": [prefix + "/bin/nanoda_bin"]}
Path(dst).write_text(json.dumps(config, indent=2) + "\n")
PY
  local targets=(
    PalomarFullTernary.fullTernaryIndependent
    propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
    Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
    optParam autoParam semiOutParam outParam
  )
  local sandbox=(bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev --bind "$exports" "$exports")
  cd "$exports"
  LEAN_PATH="$exports:$challenge_lp" "${sandbox[@]}" -- "$prefix/bin/lean" --root="$exports" \
    -o "$alias/FullTernaryChallenge.olean" "$alias/FullTernaryChallenge.lean"
  LEAN_PATH="$exports:$challenge_lp" "${sandbox[@]}" -- "$prefix/bin/leanexport" \
    "$alias.FullTernaryChallenge" -- "${targets[@]}" > Challenge.ndjson
  LEAN_PATH="$lp" "${sandbox[@]}" -- "$prefix/bin/leanexport" \
    FullTernarySolution -- "${targets[@]}" > Solution.ndjson
  wc -c Challenge.ndjson Solution.ndjson > "$report/export-bytes.txt"
  sha256sum Challenge.ndjson Solution.ndjson comparator.json > "$report/export-sha256.txt"
  /usr/bin/time -v "$lake" comparator --config comparator.json --challenge-from-export Challenge.ndjson \
    --solution-from-export Solution.ndjson 2>&1 | tee "$report/comparator.log"
  /usr/bin/time -v "${sandbox[@]}" -- "$prefix/bin/con-ron" --jobs=2 --verified Solution.ndjson \
    2>&1 | tee "$report/con-ron.log"
}

case "${1:-}" in
  bench) bench ;;
  replay) replay ;;
  *) echo 'Expected bench or replay' >&2; exit 2 ;;
esac
