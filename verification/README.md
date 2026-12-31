# Lean verification for FailingModel

## FailingModel v1.2.0

The audits ran in a Linux cloud container on 2026-12-28. The core-library audits (items 1 and 2)
ran at commit `586767d5b38f58b0b03467246a1c46515569900f`, after the review corrections of the
companion preprint. The full ternary audit (item 3) ran at commit
`18389f9e677ff6d21ed900fa47f1e1fe8e86f012` (the merge of PR 10); since then the `FullTernary*`
files and their dependencies are unchanged, and the core library has changed only in docstrings.

| Input | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| PrimeNumberTheoremAnd (`FailingPNT` only) | `471f10c8164d59ed782680c5cd5d884e632e43c9` |
| Elliot Glazer's ternary Goldbach development (`FullTernary*` only) | `bfc85f92f9b4bb369dd488316342444b3da4a666` |

1. `lake build Failing FailingPNT` completed successfully (18,401 jobs). The core audit
   `Axioms.lean` printed 26 declarations; the `eventualGoldbach_independent` line was added for
   this release. [Core audit](v1.2.0/core-axioms.log)
2. The shadow, parity, prime number theorem, and Ford audits printed 5, 31, 5, and 4 declarations.
   The shadow audit file, the `fake_add_mirror` line of the parity audit and the new theorem
   `parity_barrier_oddOmega` in the prime number theorem audit were added for this release. [Shadow audit](v1.2.0/shadow-axioms.log) · [Parity audit](v1.2.0/parity-axioms.log) · [PNT audit](v1.2.0/pnt-axioms.log) · [Ford audit](v1.2.0/ford-axioms.log)
3. `lake build FullTernarySolution FullTernaryChallenge` completed successfully (20,766 jobs).
   It replayed outputs from the builds of 27 December 2026 (input hashes unchanged). The audit
   printed Glazer's `PalomarTernaryGoldbach.ternary_goldbach`, the three full ternary declarations,
   and the Palomar statement. [Full ternary audit](v1.2.0/full-ternary-axioms.log)
4. The official Palomar preflight workflow (profile `palomar-standard-v1`) passed on the PR 10
   branch on 27 December 2026.

Every audited declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.

From the repository root, `sha256sum -c verification/v1.2.0/SHA256SUMS` checks these logs, the
audit entry points, the Palomar packaging, and the toolchain and Lake configuration.

## After v1.2.0: prime patterns, linear patterns and progressions

These results are not part of the v1.2.0 release. At commit
`2a3e4b341609bd839c352eade202e05d7135da38`, `lake build Failing FailingPNT` completed successfully
(18,413 jobs) and `lake env lean verification/PatternAxioms.lean` printed 30 declarations, each
depending only on `propext`, `Classical.choice`, and `Quot.sound`. The first 11 (twin primes and
admissible shift patterns) were first audited at commit
`79b55dbc78755ba5afbbca298eae655b06e350f9`. The other 19 cover the refutation of inadmissible
patterns in every model of the theory, linear patterns and progressions of primes. The v1.2.0 core
audit `Axioms.lean` is unchanged, so the v1.2.0 checksums still pass. [Pattern audit](pattern-axioms.log)

## After v1.2.0: Ford's boundary line and Lemma S

These results are not part of the v1.2.0 release. `lake build Failing FailingPNT` completed
successfully (18,471 jobs). `lake env lean verification/RecipesAxioms.lean` printed 13
declarations of the counting layer (`Failing/Recipes/Basic.lean`, Mathlib only: density reduction
and the fiber lemma), and `lake env lean verification/RecipesPNTAxioms.lean` printed 25
declarations of Theorem D′ (`FailingPNT/Recipes/`: `n / φ(n) ≪ log log n` from Mertens' third
theorem, the fixed-divisor, regular-divisor and Brun–Titchmarsh pieces, the divisor-pair theorem
with its fail-together corollary, and the two sieve inputs). Each depends only on `propext`,
`Classical.choice`, and `Quot.sound`. The two classical sieve bounds of Theorem D′ are proved from
the Selberg sieve of PrimeNumberTheoremAnd: Brun–Titchmarsh in progressions with constant 19691
(`brunTitchmarshBound`, `Sieve.lean`) and the two-form upper bound with an absolute constant
(`twoFormBound`, `TwoForm.lean`), so `densityZero_succ_of_divisorPair'` and
`failTogether_of_divisorPair'` take no hypotheses. The v1.2.0 audits are unchanged.
[Recipe audit](recipes-axioms.log) · [Theorem D′ audit](recipes-pnt-axioms.log)

## After v1.2.0: Proposition E's divisor step, Bertrand windows, three squares, automorphs, Pell step

These results are not part of the v1.2.0 release. `lake build Failing.Recipes.PropE`, `lake build
Failing.Recipes.Window` `lake build Failing.Recipes.ThreeSquares` and `lake build
Failing.Recipes.Automorph Failing.PellStep` completed successfully, `lake env lean Failing.lean`
elaborated the library root with the new imports, and `lake env lean
verification/RecipesAxioms.lean` printed 58 declarations: the 13 of the counting layer, 26 of
`Failing/Recipes/PropE.lean` (Mathlib only: for `x ≥ 1` no two numbers above `x` have a product
dividing `x² + 1`; the least divisor `tE x` of `x² + 1` above `x` is prime exactly when `x² + 1` has
a prime factor above `x`, and then equals it; its prime values are the primes `p % 4 ≠ 3`, each
taken at most twice, so `tE x` is prime infinitely often while its Goldbach success set and its
Bertrand-window successes have density zero by Lemma M, and `tE x` is not prime for infinitely many
`x`), and 14 of `Failing/Recipes/Window.lean` (if `x` is not prime and no prime lies in `(x, 2x]`,
then `2x` is not a sum of two primes; so density zero for the larger summand in Bertrand windows
gives density zero for Goldbach successes, and failing together in the window gives failing together
for Goldbach; in the primality-free form, window failure at `x` of the larger summands at `x + 1`
gives Goldbach failure at `x + 1`), and 3 of `Failing/Recipes/ThreeSquares.lean` (no `x ≡ 7 (mod 8)`
is a sum of three squares; `4x = a² + b² + c²` forces `a, b, c` even; the least first square of a
three-square representation doubles from `x` to `4x`),
`Failing.Recipes.Automorph.automorph_identity` (a solution of `t² - (B² - 4AC)u² = 4` with `2 ∣ t -
Bu` gives a determinant-one automorph of `Ay² + Byw + Cw²`) and `Failing.Pell.pell_step` (in a
discretely ordered commutative ring, `∃ x y, 0 ≤ y ≤ x ≤ 6c + 6, c < x, x² = 2y² + 1` holds at `0`
and passes from `c` to `c + 1`). Each depends only on `propext`, `Classical.choice`, and
`Quot.sound`, or a subset. [Recipe audit](recipes-axioms.log)

`lake build Failing.Recipes.WindowPD Failing.Recipes.WindowWL` completed successfully and
`verification/RecipesAxioms.lean` now prints 95 declarations, adding 28 of
`Failing/Recipes/WindowPD.lean` (Lemma M_B in counting form; a prime `p` divides a primitive integer
polynomial `G` at no more than `deg G` of the `x < p`; Theorem PD: if `t x`, whenever it is a prime
in `(x, 2x]`, divides `G j x` for some `j < J` with every `G j` primitive of degree at most `D`, then
at most `D · J · π(2X)` of the `x ≤ X` are Bertrand successes, so these have density zero for fixed
`J`, and also for `j < J x` with `J` monotone and `J N = o(log N)`; the least divisor of `x² + 1`
in `(x, 2x]`; 3P: `u v = x` and `u + v ∈ (x, 2x]` force
`u + v = x + 1`; Sophie Germain's identity `x⁴ + 4 = ((x + 1)² + 1)((x − 1)² + 1)`) and 6 of
`Failing/Recipes/WindowWL.lean` (the window lemma WL for `k`-part factorisations with finitely many
shapes: every window value at `x ≥ max(1, 2C)` is `(α · (x / D) + r) / m` with `D ∣ x`,
`D < 2kA`, `1 ≤ α ≤ A`, `|r| ≤ 2kA² + C`; hence at most `A · 2kA · (2(2kA² + C) + 1) · S · π(2X) + 2C`
Bertrand successes up to `X`, and density zero). Each depends only on `propext`, `Classical.choice`,
and `Quot.sound`, or a subset.

## Previous record: FailingModel v1.1.0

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

At the v1.1.0 tag, `sha256sum -c verification/SHA256SUMS` checks the captured logs,
the two closed-proof entry points, and the audited toolchain and Lake configurations.
[Checksum manifest](SHA256SUMS)

v22A, LB-6: `lake build Failing.PellFO Failing.Recipes.DiagonalCount Failing.Recipes.TotalVariance
Failing.Recipes.OneSidedG2 Failing.Recipes.LemmaMLoc` completed successfully.
`verification/PellAxioms.lean` now prints 100 declarations, adding
`Failing.Pell.int_models_pellInduction2` (the Pell instance of two-sided bounded existential
induction is true in `ℤ`), `int_models_ie1Theory2` and `int_models_ie1Theory` (`ℤ` is a model of
both theories), and `models_ie1Theory2_of_ie1Theory` (every model of `ie1Theory`, existential
induction with one-sided bounds, is a model of `ie1Theory2`, two-sided bounded existential
induction: each two-sided bounded existential formula is equivalent in every `Lor`-structure to a
one-sided one; the same for every `Lor`-structure, `models_ie1Theory2_of_ie1Theory_struct`, and as
Mathlib's semantic entailment `ie1Theory ⊨ᵇ ψ` for every axiom `ψ` of `ie1Theory2`,
`ie1Theory_models_ie1Theory2`), the Pell sentence `σ_Pell = ∀c ≥ 0 ∃x ≤ 6c + 6 ∃y ≤ x (c < x ∧ x² =
2y² + 1)` (`pellSentence`: true in `ℤ`, false in the UFD rung, every residue model with `StarR`
residues, every `hybridModel S`, `Mω`, the positive, pattern and linear models), with their helper
lemmas and the definitions of `Failing/PellFO.lean`, `Failing/PellFails.lean`,
`Failing/PellStep.lean` and `Failing/PellTower.lean`. `verification/RecipesAxioms.lean` now prints
143 declarations, adding Corollary D1 of the diagonal reduction
(`Failing/Recipes/DiagonalCount.lean`: if every Bertrand success `x ≥ k0` has `t x ≤ x + k0`, then
at most `k0 · π(X + k0)` of the `x ≤ X` are Bertrand successes; in particular for the window name of
`∃u < y, y ∣ F(x, u)` when `F(-k0, ·)` has a root modulo every `n`), R-4's two-class total-variance
step (`Failing/Recipes/TotalVariance.lean`: `∑ w f² − (∑ w f)² ≥ P(C)(E[f | C] - E f)² + P(Cᶜ)(E[f |
Cᶜ] - E f)²` for weights `w ≥ 0` with `∑ w = 1`), SK-E3's Proposition G2 as two separate bounds
(`Failing/Recipes/OneSidedG2.lean`: for the least `y ∈ [1, x]` with `2x - y ∈ S`, both the Goldbach
successes and the Bertrand successes of `2x - t` up to `X` number at most `∑_{w ∈ S prime, w < 2X}
⌈(w⁺ - w)/2⌉` plus the `x` with `S ∩ [x, 2x) = ∅`), R-3's Lemma M_loc
(`Failing/Recipes/LemmaMLoc.lean`: if on each block `t` is at most `M n`-to-one with values `≤ L n`
and `∑ M n · π(L n)` over the blocks meeting `[0, N)` is `o(N)`, the Goldbach success set of `t` has
density zero), and the definitions and helper lemmas of the v22A recipe files not listed before.
Each depends only on `propext`, `Classical.choice`, and `Quot.sound`, or a subset. [Pell
audit](pell-axioms.log) · [Recipe audit](recipes-axioms.log)
