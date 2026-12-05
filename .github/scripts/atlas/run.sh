#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../../.." && pwd)
scripts="$root/.github/scripts/atlas"
report="$root/atlas-results"
scratch="${RUNNER_TEMP:-/tmp}/failingmodel-atlas"
exports="$scratch/exports"
archive="$scratch/atlas-exports.tar.zst"
build_archive="$scratch/atlas-source-build.tar.zst"
gold="$root/.lake/packages/goldbach"
module="Lib/Cohomology/Etale/ContinuityAtlas"
file="CompactGRH/src/$module.lean"
upstream=3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b
flags=(-j 2 -DElab.async=false --tstack=400000 -DautoImplicit=false
  -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -DmaxHeartbeats=4000000)
cd "$root"
mkdir -p "$report" "$scratch"
toolchain=$(tr -d '\r\n' < lean-toolchain)
prefix=$(env -u LEAN_SYSROOT elan run "$toolchain" lean --print-prefix)
lake="$prefix/bin/lake"
# leanexport resolves the sysroot again and may launch a bare `lean` subprocess.
export LEAN_SYSROOT="$prefix"
export PATH="$prefix/bin:$PATH"
toolchain_version=$(lean --version)
sandbox=(bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev --bind "$exports" "$exports")
targets=(
  PalomarFullTernary.fullTernaryIndependent
  propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
)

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

intake() {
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
    printf '%s\n' "$toolchain_version"
    echo "No compiled FailingModel or Goldbach candidates at intake"
    nproc
    free -h
    sha256sum lean-toolchain lake-manifest.json "$scripts/"*.patch
  } > "$report/intake.txt"
}

bench() {
  intake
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

apply_variant() {
  local variant="$1"
  case "$variant" in budgeted-generic|budgeted-named) ;; *) return 2;; esac
  git -C "$gold" apply --check --whitespace=error "$scripts/$variant.patch"
  git -C "$gold" apply "$scripts/$variant.patch"
  test "$(git -C "$gold" diff --name-only)" = "$file"
  (cd "$gold" && sha256sum "$file") > "$report/applied-source-sha256.txt"
}

export_challenge() {
  cmp FullTernaryChallenge.lean <(git show 8f78727:FullTernaryChallenge.lean)
  cmp comparator-full-ternary.json <(git show 8f78727:comparator-full-ternary.json)
  local lp challenge_lp alias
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
  # Exercise the pinned exporter from outside the checkout before the long build.
  (
    cd "$exports"
    LEAN_PATH="$exports:$challenge_lp" "${sandbox[@]}" -- lean --root="$exports" \
      -o "$alias/FullTernaryChallenge.olean" "$alias/FullTernaryChallenge.lean" || exit
    LEAN_PATH="$exports:$challenge_lp" "${sandbox[@]}" -- leanexport \
      "$alias.FullTernaryChallenge" -- "${targets[@]}" > Challenge.ndjson || exit
    test -s Challenge.ndjson
  ) 2>&1 | tee "$report/challenge-export.log"
}

export_solution() {
  local lp
  lp=$("$lake" env printenv LEAN_PATH)
  (
    cd "$exports"
    LEAN_PATH="$lp" /usr/bin/time -v "${sandbox[@]}" -- leanexport \
      FullTernarySolution -- "${targets[@]}" > Solution.ndjson || exit
    test -s Solution.ndjson || exit
    wc -c Challenge.ndjson Solution.ndjson | tee "$report/export-bytes.txt"
    git -C "$root" rev-parse HEAD > source-commit.txt
    printf '%s\n' "$toolchain_version" > lean-version.txt
    sha256sum Challenge.ndjson Solution.ndjson comparator.json source-commit.txt lean-version.txt \
      | tee export-sha256.txt "$report/export-sha256.txt"
  ) 2>&1 | tee "$report/solution-export.log"
}

check_exports() (
  local checker="$1"
  cd "$exports"
  sha256sum -c export-sha256.txt
  test "$(cat source-commit.txt)" = "$(git -C "$root" rev-parse HEAD)"
  test "$(cat lean-version.txt)" = "$toolchain_version"
  case "$checker" in
    comparator)
      /usr/bin/time -v "$lake" comparator --config comparator.json --challenge-from-export Challenge.ndjson \
        --solution-from-export Solution.ndjson 2>&1 | tee "$report/comparator.log"
      ;;
    con-ron)
      /usr/bin/time -v "${sandbox[@]}" -- con-ron --jobs=2 --verified Solution.ndjson \
        2>&1 | tee "$report/con-ron.log"
      ;;
  esac
)

clean_export() {
  intake
  apply_variant budgeted-named
  (cd "$scratch" && sha256sum -c atlas-source-build.sha256)
  tar -I zstd -xf "$build_archive" -C "$root"
  cmp "$report/applied-source-sha256.txt" "$scratch/atlas-built-source.sha256"
  test "$(cat "$scratch/atlas-build-commit.txt")" = "$(git rev-parse HEAD)"
  test "$(cat "$scratch/atlas-build-lean.txt")" = "$toolchain_version"
  test -s .lake/build/lib/lean/FullTernarySolution.olean
  export_challenge
  export_solution
  tar -C "$exports" -cf - Challenge.ndjson Solution.ndjson comparator.json source-commit.txt lean-version.txt \
    export-sha256.txt | zstd -q -T2 -o "$archive"
}

clean_build() {
  intake
  apply_variant budgeted-named
  export_challenge
  controlled_build clean-solution +FullTernarySolution:olean
  git rev-parse HEAD > "$scratch/atlas-build-commit.txt"
  printf '%s\n' "$toolchain_version" > "$scratch/atlas-build-lean.txt"
  cp "$report/applied-source-sha256.txt" "$scratch/atlas-built-source.sha256"
  tar -cf - .lake/build/lib/lean .lake/packages/goldbach/.lake/build/lib/lean \
    | zstd -q -T2 -o "$build_archive"
  (cd "$scratch" && sha256sum atlas-source-build.tar.zst) | tee "$scratch/atlas-source-build.sha256"
}

case "${1:-}" in
  bench) bench ;;
  replay)
    apply_variant "$(cat "$report/winner.txt")"
    # Any built prerequisites came from this same workflow attempt.
    test ! -e "$gold/.lake/build/lib/lean/$module.olean"
    export_challenge
    controlled_build clean-solution +FullTernarySolution:olean
    export_solution
    check_exports comparator
    check_exports con-ron
    ;;
  clean-build) clean_build ;;
  clean-export) clean_export ;;
  comparator|con-ron)
    mkdir -p "$exports"
    zstd -dc "$archive" | tar -xf - -C "$exports"
    check_exports "$1"
    ;;
  *) echo 'Expected bench, replay, clean-build, clean-export, comparator, or con-ron' >&2; exit 2 ;;
esac
