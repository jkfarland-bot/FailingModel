#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
report="$root/atlas-nanoda-results"
implementation="$RUNNER_TEMP/atlas-nanoda-src"
exports="$RUNNER_TEMP/atlas-nanoda-input"
revision=3a2407216ee84a75f9e1aead6803d0578be06ae7
mkdir -p "$report" "$exports"

# Keep the revision bundled with Lean 4.35.0. Change stack allocation and add logging.
git init -q "$implementation"
git -C "$implementation" fetch --depth 1 https://github.com/ammkrn/nanoda_lib.git "$revision"
git -C "$implementation" checkout --detach FETCH_HEAD
test "$(git -C "$implementation" rev-parse HEAD)" = "$revision"
python3 - "$implementation/src" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])

def replace(name, old, new):
    path = root / name
    source = path.read_text()
    assert source.count(old) == 1
    path.write_text(source.replace(old, new))

replace("lib.rs", "pub(crate) const STACK_SIZE: usize = 16_777_216;",
        "pub(crate) const STACK_SIZE: usize = 1_073_741_824;")
replace("main.rs", "    // Check the environment\n",
        '    eprintln!("Parsed {} declarations", export_file.declars.len());\n    // Check the environment\n')
replace("tc.rs", "                                self.check_declar(declar);",
        """                                if idx % 1000 == 0 {
                                    eprintln!("NanoDa starting declaration index {}", idx);
                                }
                                let started = std::time::Instant::now();
                                self.check_declar(declar);
                                if started.elapsed().as_secs() >= 20 {
                                    eprintln!("NanoDa declaration index {} took {:?}", idx, started.elapsed());
                                }""")
PY
git -C "$implementation" diff --exit-code -- . ':(exclude)src/lib.rs' ':(exclude)src/main.rs' ':(exclude)src/tc.rs'
git -C "$implementation" diff -- src/lib.rs src/main.rs src/tc.rs | tee "$report/nanoda-runtime.patch"
printf '%s\n' "$revision" > "$report/nanoda-source-commit.txt"
rustc --version | tee "$report/rustc-version.txt"
cargo build --manifest-path "$implementation/Cargo.toml" --target-dir "$implementation/target" \
  --release --locked --bin nanoda_bin \
  2>&1 | tee "$report/nanoda-build.log"
binary="$implementation/target/release/nanoda_bin"
sha256sum "$binary" > "$report/nanoda-binary.sha256"

tar -I zstd -xf "$RUNNER_TEMP/atlas-exports/atlas-exports.tar.zst" -C "$exports"
cd "$exports"
sha256sum -c export-sha256.txt
printf '%s  %s\n' 369b6d2743593b4eb374bf20068999b69970f60498393461add2a66fc37e35c5 Solution.ndjson \
  | sha256sum -c
printf '%s  %s\n' 12c24f9e6d07d5b64fb553d33b9e387739b37bbbb482312f826eaaafd8f50c8b Challenge.ndjson \
  | sha256sum -c
test "$(cat source-commit.txt)" = 292990f0fe67f6c318163727fa65c9922bb20fbf
cp export-sha256.txt source-commit.txt lean-version.txt "$report/"
python3 - <<'PY'
import json
from pathlib import Path
comparator = json.loads(Path("comparator.json").read_text())
assert comparator["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
config = {
    "use_stdin": False,
    "export_file_path": str(Path("Solution.ndjson").resolve()),
    "permitted_axioms": comparator["permitted_axioms"],
    "unpermitted_axiom_hard_error": False,
    "num_threads": 2,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
}
Path("nanoda.json").write_text(json.dumps(config, indent=2) + "\n")
PY
cp nanoda.json "$report/"
sudo systemd-run --wait --pipe --unit="atlas-nanoda-${GITHUB_RUN_ID:-local}-${GITHUB_RUN_ATTEMPT:-1}" \
  -p "User=$(id -u)" -p "Group=$(id -g)" -p MemoryHigh=11G -p MemoryMax=13G \
  -p MemorySwapMax=12G -p CPUQuota=300% -p OOMPolicy=continue \
  --working-directory="$exports" /usr/bin/time -v bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev -- \
  "$binary" "$exports/nanoda.json" 2>&1 | tee "$report/nanoda.log"
grep -E 'Checked [0-9]+ declarations with no errors' "$report/nanoda.log"
