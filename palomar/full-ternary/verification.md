# Full ternary Goldbach independence verification

This submission selects `PalomarFullTernary.fullTernaryIndependent` via
`comparator-full-ternary.json` and uses Lean 4.35.0. The proof dependency is
the fork at `60aab052b4e31651e296b27e8e5360b2df60c920`. Seven profile-tape
formula files in that revision were checked byte for byte against the sources
compiled in the successful local NanoDa replay. The fork also includes the
Atlas proof whose source hash matches the earlier successful clean-source
build. [Profile-tape repair](https://github.com/jkfarland-bot/ternary-goldbach/commit/a835efdfcc862b922f660417da302575b73b000b)
· [Atlas proof used for the clean build](https://github.com/jkfarland-bot/ternary-goldbach/commit/60aab052b4e31651e296b27e8e5360b2df60c920)
· [Earlier clean-source build](https://github.com/jkfarland-bot/FailingModel/actions/runs/47531313534)

The measured local replay used precompiled compact GRH from revision
`1053c8dddfb0a168e8a60ac437d06f665fd012df` of the community GRH repository.
The local Lean build normalized the import and visibility headers in
`CompletedGoldbach`, `FullTernaryIndependence`, and `FullTernarySolution`
to import that cache. The statement and proof bodies were compared against the
published sources. Lean reported `propext`, `Classical.choice`, and
`Quot.sound`. An audit of the recovered export matched the full theorem's
proposition against the clean Palomar Challenge. [Compact GRH source](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh-compact)

| Local measurement | Result |
| --- | --- |
| Stock NanoDa, two workers | Exit 0, 401,715 declarations, zero typechecking errors |
| Checker wall time | 2 h 47 min 49 s |
| Peak checker RSS | 10,310,820 KiB (9.83 GiB) |
| Uncompressed export size | 6,156,340,813 bytes |
| Uncompressed export SHA-256 | `ee74e0dce8836db754c886d43cfe4c2d7804e884e96317c412934b6d7ee0b9c2` |

After typechecking, NanoDa reported `Unable to print axioms`. The replay had
no pretty-printer destination for that listing. The digest and resource
measurements describe the local export with the compact GRH cache. The combined
source pin is ready for a fresh hosted build and replay.
