#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
report="$root/atlas-kernel-results"
exports="$RUNNER_TEMP/atlas-kernel-input"
source=292990f0fe67f6c318163727fa65c9922bb20fbf
mkdir -p "$report" "$exports"
toolchain=$(tr -d '\r\n' < "$root/lean-toolchain")
prefix=$(env -u LEAN_SYSROOT elan run "$toolchain" lean --print-prefix)
export LEAN_SYSROOT="$prefix"
export PATH="$prefix/bin:$PATH"
tar -I zstd -xf "$RUNNER_TEMP/atlas-exports/atlas-exports.tar.zst" -C "$exports"
cd "$exports"
sha256sum -c export-sha256.txt
printf '%s  %s\n' 369b6d2743593b4eb374bf20068999b69970f60498393461add2a66fc37e35c5 Solution.ndjson \
  | sha256sum -c
printf '%s  %s\n' 12c24f9e6d07d5b64fb553d33b9e387739b37bbbb482312f826eaaafd8f50c8b Challenge.ndjson \
  | sha256sum -c
test "$(cat source-commit.txt)" = "$source"
test "$(cat lean-version.txt)" = "$(lean --version)"
cp export-sha256.txt source-commit.txt lean-version.txt "$report/"
sandbox=(bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev --bind "$exports" "$exports")

case "${1:-}" in
  lean)
    python3 - <<'PY'
import json
from pathlib import Path
source = Path("comparator.json")
config = json.loads(source.read_text())
assert config["theorem_names"] == ["PalomarFullTernary.fullTernaryIndependent"]
assert config["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
config.pop("external_kernels", None)
config.pop("enable_nanoda", None)
Path("comparator-lean.json").write_text(json.dumps(config, indent=2) + "\n")
PY
    cp comparator-lean.json "$report/"
    /usr/bin/time -v lake comparator --config comparator-lean.json \
      --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson \
      2>&1 | tee "$report/comparator-lean.log"
    grep -F 'Lean default kernel accepts the solution' "$report/comparator-lean.log"
    ;;
  con-ron)
    /usr/bin/time -v "${sandbox[@]}" -- con-ron --jobs=4 --progress=1000 --verified Solution.ndjson \
      2>&1 | tee "$report/con-ron.log"
    grep -E 'accepted [0-9]+ declarations' "$report/con-ron.log"
    ;;
  *) exit 2 ;;
esac
