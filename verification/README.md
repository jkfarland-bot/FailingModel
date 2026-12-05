# Lean verification for FailingModel v1.1.0

These receipts and checksums describe the
[v1.1.0 release snapshot at `9d38884`](https://github.com/jkfarland-bot/FailingModel/tree/9d388846eca87266759b0864b578523f24890107).
Run the checksum check from that snapshot. The eventual-Goldbach Palomar submission
has its own Lean module headers, Lake manifest, and Comparator configuration.

The successful verification ran on Ubuntu under WSL on 2026-12-04. The closed-proof audit
exited successfully at 23:38:39 UTC. This timestamp records the build.

| Input | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.35.0` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Elliot Glazer's ternary Goldbach development | `3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b` |
| Published compact RH and GRH cache source | `1053c8dddfb0a168e8a60ac437d06f665fd012df` |
| Compact RH and GRH `src` tree | `b834f80c6399db99d54ce171ba541c4a95a4f90f` |
| Published cache input key | `7da0596fd9865e4089432b38eb965923ea65a65d8cefd253cf24f3fb4511a026` |

## Recorded checks

1. `lake build Failing` completed successfully. The core audit elaborated `Axioms.lean`
   with warnings treated as errors and printed 25 audited declarations. [Core audit](core-axioms.log)
2. The cache restorer verified the SHA-256 checksums of all 794 downloaded archives and unpacked
   them with stock `leantar`. A fresh Lean import audited the two RH and GRH inputs used in the
   closed Goldbach theorem. [Restore output](compact-grh-cache.log) · [RH and GRH axiom audit](compact-grh-axioms.log) · [Publisher's cache record](https://rh-cache.taucetiproject.org/grh-lean/grh-compact/inputs/7da0596fd9865e4089432b38eb965923ea65a65d8cefd253cf24f3fb4511a026.json)
3. All 732 source modules in the `CompletedFiniteRows` dependency closure built successfully.
   The build used the pinned upstream Lean sources. The local Lake configuration removed extra
   scheduling dependencies from the `FiniteBatch` libraries numbered 023 and above. Profiles,
   binary ranges, and product intervals built in stages, with bounded compiler concurrency and
   synchronous elaboration for selected large certificate files.
4. `scripts/audit-cached-ternary.sh` checked the pinned `CompletedGoldbach` theorem body using
   the cache's legacy import syntax, then compiled `FullTernaryIndependence.lean`. A fresh Lean
   process imported that compiled module and ran `FullTernaryAxioms.lean`. Every reported
   declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
   [Closed-proof audit](closed-ternary-axioms.log)

The direct compact RH and GRH source build exhausted WSL memory. The release's reproduction
instructions document the cache route used for the successful check. The normal CI workflow builds
the core library and runs its audit. [Build instructions](../README.md#build-with-the-published-compact-rh-and-grh-cache) · [Core workflow](../.github/workflows/build.yml)

From the repository root, `sha256sum -c verification/SHA256SUMS` checks the captured logs,
the two closed-proof entry points, and the audited toolchain and Lake configurations.
[Checksum manifest](SHA256SUMS)
