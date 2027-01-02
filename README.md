# FailingModel

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24802868.svg)](https://doi.org/10.5281/zenodo.24802868)

Cite Joseph S. Farland, *FailingModel*, Zenodo. The software concept DOI is
[10.5281/zenodo.24802868](https://doi.org/10.5281/zenodo.24802868). The version DOI for software
v1.0 is [10.5281/zenodo.24802869](https://doi.org/10.5281/zenodo.24802869).

[v1.2.0 release notes](RELEASE_NOTES.md) · [Lean verification record](verification/README.md)

Registered on Palomar:

- [PALOMAR-2026-12-05-000023](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000023&version=1):
  independence of eventual binary and eventual ternary Goldbach over open induction.
- [PALOMAR-2027-01-02-000032](https://palomar-registry.org/entry?id=PALOMAR-2027-01-02-000032&version=1):
  independence of full ternary Goldbach ([details](#full-ternary-goldbach-independence-palomar-entry)).

Lean 4 / Mathlib formalization of two models of open induction (IOpen) with cofinal primes in
which Goldbach's conjecture fails: in each, no element `2x₀ + 2k` (`k ∈ ℤ`, `x₀` infinite) is a
sum of two primes.

- **UFD rung** (`Failing.iopen_failing_model`, `Failing.Shep.ufd_model_IOpen`): a discretely
  ordered subring `M = R_τ` of `ℚ[x₀, x₁, …]` that is a model of IOpen, whose primes are cofinal,
  and in which two primes summing to an integer polynomial are both standard or opposite.
- **PID rung** (`Failing.Pid.pid_failing_model`, `Failing.Shep.pid_model_IOpen`): the same with
  `M` a principal ideal domain, built over a Bézout tower `D` instead of a polynomial ring.

The development also constructs a PID model of eventual Goldbach using a second family of residues
on the Bézout tower. Eventual Goldbach is the first-order sentence asserting a threshold above which
every even element sums to two positive primes. It is independent of IOpen with the Bézout,
prime-divisor, and prime-cofinality axioms. In the positive PID, every positive infinite even
element admits arbitrarily many disjoint prime pairs. The failing PID has cofinal counterexamples
of both parities for each fixed bound on how often any individual nonstandard prime can appear,
even in sums of arbitrary finite length.

Full ternary Goldbach asserts that every odd element greater than 5 is a sum of three positive
primes. It is independent of the same theory. The failing PID provides the countermodel, and the
standard integers satisfy it by Helfgott's theorem. In this repository the Lean statement
`Failing.FirstOrder.ternaryGoldbach_independent_of_nat` takes the natural-number theorem as an
explicit hypothesis, so the core library depends on Mathlib alone. The separate
`FullTernaryIndependence` library discharges that hypothesis with Elliot Glazer's registered Lean
proof of ternary Goldbach (see below).

The companion preprint has a separate [concept DOI](https://doi.org/10.5281/zenodo.24802899).
Version 3.0 has three parts: Part I is the independence paper; Part II covers the shadow
obstruction and the parity barrier; Part III settles a case of the asymptotic sieve that Ford left open
([companion results](#companion-results)). The archived v1.0 is J. S. Farland, *Open induction
with cofinal primes does not decide Goldbach: two models, formalized in Lean* (Zenodo, 2026).
[Preprint v1.0](https://doi.org/10.5281/zenodo.24802900)

## Core build and CI

`lake build` builds the `Failing` library. The normal CI workflow also runs
`lake env lean Axioms.lean` for the core declarations and
`lake env lean verification/PatternAxioms.lean` for the prime-pattern, linear-pattern and
progression results, `lake env lean verification/FordBoundaryAxioms.lean` for Ford's boundary
line, `lake env lean verification/HybridAxioms.lean` for the hybrid models, and
`lake env lean verification/RecipesAxioms.lean` for the recipe counting layer, and
`lake env lean verification/RecipesPNTAxioms.lean` for Theorem D′ on divisor-pair recipes.
[Core workflow](.github/workflows/build.yml)

## Full ternary Goldbach independence (Palomar entry)

`Failing.FirstOrder.ternaryGoldbach_independent` proves, with no hypotheses, that the theory
entails neither full ternary Goldbach nor its negation. The holding direction applies
`PalomarTernaryGoldbach.ternary_goldbach`, Elliot Glazer's Lean proof of ternary Goldbach,
registered on Palomar as PALOMAR-2026-12-19-000074. The dependency `GoldbachERH` is pinned to
that registered commit (`bfc85f92`), which uses the same Lean 4.36.0 and Mathlib commit as this
repository. `FullTernaryIndependence` and `FullTernarySolution` import it; `FullTernaryChallenge`
restates the theorem with Mathlib alone for the registry's comparator. The core `Failing` library still imports
Mathlib alone.

This entry is registered as
[PALOMAR-2027-01-02-000032](https://palomar-registry.org/entry?id=PALOMAR-2027-01-02-000032&version=1),
version 1, at commit `18389f9e`, which release v1.2.0 contains.

- `FullTernaryIndependence.lean`: the unconditional theorem and its sound-calculus corollary.
- `FullTernaryChallenge.lean`, `FullTernarySolution.lean`, `comparator-full-ternary.json`,
  `palomar/full-ternary/formalization.yaml`: the Palomar packaging
  (`PalomarFullTernary.fullTernaryIndependent`).
- `FullTernaryAxioms.lean`: prints the axioms.

Build: `lake exe cache get`, then `lake build FullTernarySolution FullTernaryChallenge`, then
`lake env lean FullTernaryAxioms.lean`.

Release v1.1.0 built the same theorem on an earlier, much larger version of Glazer's proof (with
the compact RH and GRH library). That snapshot and its verification receipts remain available.
[v1.1.0 snapshot](https://github.com/jkfarland-bot/FailingModel/tree/9d388846eca87266759b0864b578523f24890107) · [Verification record](verification/README.md) · [Upstream ternary Goldbach formalization](https://github.com/elliotglazer/ternary-goldbach)

The logged core audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
[Core audit](verification/core-axioms.log)

## Main results

| Result | Declaration |
|---|---|
| UFD rung: `M = R_τ` discretely ordered, integer part of a real closed `K`, cofinal primes, `2x₀ + 2k` not a sum of two primes | `Failing.iopen_failing_model` |
| UFD rung: two primes summing to an element of `ℤ[x⃗]` are standard or opposite | `Failing.M_no_sum` |
| UFD rung: classification of the primes of `M` | `Failing.prime_classify` |
| PID rung: `M` a PID, discretely ordered, integer part of a real closed `K`, cofinal primes, `2ω + 2k` not a sum of two primes | `Failing.Pid.pid_failing_model` |
| PID rung: two primes summing to an element of `D_Z` are standard or opposite | `Failing.Pid.no_sum` |
| Open induction for a discretely ordered integer part inside `ℝ*` | `Failing.Shep.open_induction` |
| The IOpen scheme in first-order syntax (`Language.ring ⊕ Language.order`, every quantifier-free formula, any parameters) | `Failing.Shep.iopen_syntactic` |
| The two failing models satisfy IOpen | `Failing.Shep.ufd_model_IOpen`, `Failing.Shep.pid_model_IOpen` |
| Cofinal even and odd failures for any fixed bound on positive prime summands | `Failing.Pid.cofinal_no_bounded_prime_sums` |
| The latest fresh denominator prime divides that summand's multiplicity | `Failing.Pid.fresh_prime_dvd_multiplicity` |
| Integral-form sums with nonstandard multiplicity at most two have only standard summands | `Failing.Pid.stdPrime_of_prime_sum_of_multiplicity_le_two` |
| Cofinal even and odd failures for each fixed bound on nonstandard multiplicity | `Failing.Pid.cofinal_no_prime_sums_of_bounded_multiplicity` |
| The failing PID satisfies the first-order theory | `Failing.FirstOrder.pid_model_T` |
| Ordinary Goldbach is unprovable in any sound calculus | `Failing.FirstOrder.goldbach_unprovable` |
| Ternary Goldbach is unprovable in any sound calculus | `Failing.FirstOrder.ternaryGoldbach_unprovable` |
| The positive PID satisfies the same theory and eventual Goldbach | `Failing.FirstOrder.positive_model_T`, `Failing.FirstOrder.positive_eventualGoldbach` |
| Every positive infinite even element in the positive PID is a sum of two positive primes | `Failing.FirstOrder.positive_infinite_even_sum` |
| Such an element admits any fixed finite number of pairwise disjoint prime pairs | `Failing.FirstOrder.positive_infinite_even_disjoint_pairs` |
| Two-sided independence of eventual existence of `k` disjoint pairs for each `k > 0` | `Failing.FirstOrder.eventualDisjointPrimePairs_independent` |
| Two-sided independence of eventual Goldbach | `Failing.FirstOrder.eventualGoldbach_independent`, `Failing.FirstOrder.eventualGoldbach_unprovable` |
| Two-sided independence of eventual ternary Goldbach | `Failing.FirstOrder.eventualTernaryGoldbach_independent` |
| The standard integers model the theory and realize ternary Goldbach exactly when the natural-number statement holds | `Failing.FirstOrder.int_model_T`, `Failing.FirstOrder.int_realize_ternaryGoldbach_iff` |
| Two-sided independence of full ternary Goldbach, given the natural-number theorem | `Failing.FirstOrder.ternaryGoldbach_independent_of_nat` |
| Two-sided independence of full ternary Goldbach, unconditional (uses PALOMAR-2026-12-19-000074) | `Failing.FirstOrder.ternaryGoldbach_independent` |
| Twin primes: the failing PID has no twin pair above `ω`, and a residue model on the same tower is a PID model of the theory with cofinal twin primes | `Failing.FirstOrder.pid_not_twinPrimes`, `Failing.FirstOrder.exists_twin_model` |
| Two-sided independence of cofinal twin primes | `Failing.FirstOrder.twinPrimes_independent`, `Failing.FirstOrder.twinPrimes_unprovable` |
| Two-sided independence of every admissible prime pattern with two distinct shifts; corollaries for prime pairs at each even gap `2k ≥ 2`, prime triplets `(0, 2, 6)` and prime quadruplets `(0, 2, 6, 8)` | `Failing.FirstOrder.primePattern_independent`, `Failing.FirstOrder.gapPairs_independent`, `Failing.FirstOrder.primeTriplets_independent`, `Failing.FirstOrder.primeQuadruplets_independent` |
| Every model of the theory refutes every inadmissible prime pattern, shift patterns and linear forms `a x + c` alike (division with remainder from one open-induction instance, proved inside an arbitrary first-order model) | `Failing.FirstOrder.primePattern_refuted`, `Failing.FirstOrder.linearPattern_refuted`, `Failing.FirstOrder.models_of_rings` |
| The dichotomy for shift patterns: the theory proves a cofinal pattern exactly when all its shifts are equal, refutes it exactly when it is inadmissible, and leaves every other pattern independent | `Failing.FirstOrder.primePattern_provable_iff`, `Failing.FirstOrder.primePattern_refutable_iff`, `Failing.FirstOrder.primePattern_settled_iff` |
| Linear patterns (Dickson's conjecture over the theory): the theory refutes a cofinal pattern of forms `a x + c` exactly when it is inadmissible, and with two distinct forms decides it only then; Sophie Germain primes and Cunningham chains of each length `k ≥ 2` are independent | `Failing.FirstOrder.linearPattern_refutable_iff`, `Failing.FirstOrder.linearPattern_settled_iff`, `Failing.FirstOrder.sophieGermain_independent`, `Failing.FirstOrder.cunninghamChain_independent` |
| Progressions of primes: the failing PID has no three-term progression of primes above `ω`; the theory proves cofinal `k`-term progressions exactly for `k ≤ 2` and refutes none | `Failing.FirstOrder.pid_no_threeAP`, `Failing.FirstOrder.primeAP_provable_iff`, `Failing.FirstOrder.primeAP_not_refutable`, `Failing.FirstOrder.primeAP_independent` |
| Hybrid models: for every set `S` of hyperreals, a PID model of the theory in which no positive non-integer element of `S ∩ ℤ[ω]` is a sum of two primes (of any signs), every other positive infinite even element is a sum of two positive primes, and a positive infinite even element `x` with no `x / q` (`q` an odd prime) in `S` is `p + q r` with `p, q, r` positive primes | `Failing.FirstOrder.hybridModel_T`, `Failing.FirstOrder.hybridModel_no_sum`, `Failing.FirstOrder.hybridModel_goldbach`, `Failing.FirstOrder.hybridModel_chen` |
| Eventual Chen ("above some threshold every even element is `p + q` or `p + q r`") does not give eventual Goldbach: in the model for `S = {2 ω^d : d ≥ 1}` the first holds and the second fails | `Failing.FirstOrder.chen_not_entails_eventualGoldbach`, `Failing.FirstOrder.pow_eventualChen`, `Failing.FirstOrder.pow_not_eventualGoldbach` |
| Eventual Goldbach does not give Goldbach: in the model for `S = {2 ω}`, Goldbach fails at `2 ω` and holds at every other positive infinite even element | `Failing.FirstOrder.eventualGoldbach_not_entails_goldbach`, `Failing.FirstOrder.one_goldbach`, `Failing.FirstOrder.one_not_goldbach` |
| The hybrid models also satisfy Bertrand's postulate (when `2 y` and `2 y + 2` are never both in `S`), Dirichlet's theorem for every class `b` mod `m` with `gcd(b, m) = 1`, and the prime `k`-tuples conjecture for every admissible pattern | `Failing.FirstOrder.hybridModel_bertrand`, `Failing.FirstOrder.hybridModel_dirichlet`, `Failing.FirstOrder.hybridModel_patterns`, `Failing.FirstOrder.hybridModel_T_prime` |
| Adding Bertrand, Dirichlet and prime `k`-tuples to the theory changes neither result: with eventual Chen it does not prove eventual Goldbach, and with eventual Goldbach it does not prove Goldbach. If Chen's theorem holds in `ℕ` above `c`, the same holds with Chen's threshold `c`; if Goldbach holds in `ℕ`, "Goldbach has at most one exception" does not give Goldbach | `Failing.FirstOrder.prime_chen_not_entails_eventualGoldbach`, `Failing.FirstOrder.prime_eventualGoldbach_not_entails_goldbach`, `Failing.FirstOrder.prime_chenFrom_not_entails_eventualGoldbach`, `Failing.FirstOrder.atMostOne_not_entails_goldbach` |
| The hybrid models satisfy Dickson's conjecture for every admissible system of linear forms `a x + c` with `a ≥ 1` (so also `k`-tuples in a fixed residue class, Sophie Germain primes and Cunningham chains), and eventual ternary Goldbach; with ternary Goldbach in `ℕ` (Helfgott) they satisfy the full ternary sentence | `Failing.FirstOrder.hybridModel_dickson`, `Failing.FirstOrder.hybridModel_eventualTernary`, `Failing.FirstOrder.hybridModel_ternary` |
| Adding Dickson's conjecture and ternary Goldbach changes neither result: with eventual Chen and eventual ternary Goldbach the theory does not prove eventual Goldbach, and with eventual Goldbach it does not prove Goldbach; the same with Chen's threshold and full ternary Goldbach given both in `ℕ`, and with "at most one exception" given Goldbach in `ℕ` | `Failing.FirstOrder.dickson_not_entails_eventualGoldbach`, `Failing.FirstOrder.dickson_std_not_entails_eventualGoldbach`, `Failing.FirstOrder.dickson_eventualGoldbach_not_entails_goldbach`, `Failing.FirstOrder.dickson_atMostOne_not_entails_goldbach` |
| Lacunary exceptions: the scheme "if `x < y` are Goldbach exceptions then `k x < y`" (every `k`) gives eventual Goldbach in `ℤ`, but if Goldbach holds in `ℕ` it does not over the theory, even with Dickson, ternary Goldbach and Chen | `Failing.FirstOrder.int_lacunary_eventualGoldbach`, `Failing.FirstOrder.lacunary_not_entails_eventualGoldbach` |

## Companion results

These results are in the core library and are described in Parts II and III of the preprint.
The prime number theorem steps are in the `FailingPNT` library, which also requires
PrimeNumberTheoremAnd. [Verification record](verification/README.md)

| Result | Declaration |
|---|---|
| In a nonstandard split ring (a discretely ordered ring with a ring map `ε : M → ℤ` such that `x - ε x` is divisible by every nonzero integer), arbitrarily large positive even elements are not sums of two positive primes | `Failing.Shadow.goldbach_fails_cofinally` |
| Split rings have no Dirichlet theorem: in a nonstandard split ring every infinite positive prime is `±1` modulo every nonzero integer, so no infinite prime is `2` modulo `5` (the step of Carl's Lemma 7, arXiv:1605.09222) | `Failing.Shadow.prime_congr_pm_one`, `Failing.Shadow.primes_two_mod_five_bounded` |
| Type I sieve data cannot decide the primes: an explicit consistent weight with no mass on the target caps every lower-bound theorem | `Failing.Parity.TypeIInput.barrier`, `Failing.Parity.no_data_decider` |
| Selberg's parity barrier with the prime number theorem for Liouville's function discharged: the data certify the total mass but no positive count of integers with an odd number of prime factors, in particular of primes | `Failing.Parity.parity_barrier_oddOmega`, `Failing.Parity.parity_barrier`, `Failing.Parity.liouvillePNT` |
| The barrier for Goldbach pairs and Chen-type targets, conditional on stated hypotheses about Liouville's function (in progressions, and on shifted primes; the second is open) | `Failing.Parity.goldbach_parity_2dim`, `Failing.Parity.goldbach_parity_G2` |
| Ford's open case: level `ν` and Hooley's condition at level `α` with `α + ν > 1` give `∑ (a n - 1) Λ_k(n) = O(x (log x)^(k-2))` for every `k ≥ 1` | `Failing.Ford.ford_positive` |
| The same with the prime number theorem: `∑ a n Λ(n) ~ x` | `Failing.Ford.ford_positive_k1` |
| Ford's boundary line `α + ν = 1` at `k = 1`: level `ν` and Hooley's condition at level `1 - ν` give `∑ (a n - 1) Λ(n) = o(x)`, hence `∑ a n Λ(n) ~ x`; two classical inputs are hypotheses (the Dress–Iwaniec–Tenenbaum bound and the density of integers with a divisor in `(y, Zy]`) | `Failing.Ford.ford_boundary_k1`, `Failing.Ford.ford_boundary_k1_pnt` |
| Lemma S, the algebraic core of Ford's counterexamples for `α + ν < 1`: conjugation-closed sets of roots of unity with the required power-series coefficients exist for every admissible pair of levels | `Failing.Ford.Sharp.lemmaS_params`, `Failing.Ford.Sharp.lemmaS` |
| Recipes for Goldbach pairs (the counting layer of the IE₁ recipe criterion): a finite list of recipes `t : ℕ → ℕ` whose success sets `{x : t x and 2x - t x prime}` have density zero fails together at infinitely many `x`; a recipe, or its mirror `2x - t x`, that takes each value boundedly often (off a density-zero set) has a density-zero success set (Lemma M), which covers injective and eventually increasing recipes and recipes with steps `0` or `1` | `Failing.Recipes.failTogether_of_densityZero`, `Failing.Recipes.densityZero_of_fiber`, `Failing.Recipes.densityZero_succ_of_injOn`, `Failing.Recipes.densityZero_succ_of_unit_steps` |
| Theorem D′, divisor-pair recipes: if at every success `t x = (a e + b d + c) / m` for one of finitely many shapes `(a, b, c, m, j)` and some factorisation `x + j = d e` with `d ≤ e`, chosen by any rule, then `Succ t` has density zero, and finitely many such recipes fail together infinitely often. Unconditional: Mertens' theorems and the Selberg sieve come from PrimeNumberTheoremAnd, and the two classical sieve bounds are proved here from that sieve (Brun–Titchmarsh in progressions with constant 19691, and a two-form upper bound `#{n < Y : a₁n+b₁, a₂n+b₂ prime} ≤ C (E/φ(E))² Y / log² Y` with an absolute constant, as in Halberstam–Richert Thm 5.7) | `Failing.Recipes.densityZero_succ_of_divisorPair'`, `Failing.Recipes.failTogether_of_divisorPair'`, `Failing.Recipes.brunTitchmarsh`, `Failing.Recipes.twoFormSieve` |
| Proposition E, divisor step: for `x ≥ 1` no product of two numbers above `x` (two primes, equal or not) divides `x² + 1`; the least divisor `tE x` of `x² + 1` above `x` is at most `x² + 1`, and it is prime if and only if `x² + 1` has a prime factor above `x`, which is then unique, simple, and equal to `tE x`; the prime values of `tE` are the primes `p % 4 ≠ 3`, each taken at most twice, so `tE x` is prime for infinitely many `x` while the Goldbach success set `Succ tE` and the Bertrand-window successes of `tE` have density zero (Lemma M), and `tE x` is not prime for infinitely many `x` | `Failing.Recipes.PropE.not_exists_two_primes_gt`, `Failing.Recipes.PropE.tE_prime_iff`, `Failing.Recipes.PropE.tE_eq_of_prime`, `Failing.Recipes.PropE.tE_not_prime_iff`, `Failing.Recipes.PropE.infinite_setOf_tE_prime`, `Failing.Recipes.PropE.densityZero_succ_tE`, `Failing.Recipes.PropE.densityZero_succB_tE`, `Failing.Recipes.PropE.infinite_setOf_tE_not_prime` |
| Order of the failure conditions: if `x` is not prime and no prime lies in `(x, 2x]`, then `2x` is not a sum of two primes; a Goldbach recipe's larger summand `max (t x) (2x - t x)` is a Bertrand recipe, and density zero (or failing together) in Bertrand windows passes to Goldbach successes; with no primality condition, failing together in `(x, 2x]` of the larger summands at `x + 1` gives failing together for Goldbach | `Failing.Recipes.no_goldbach_pair_of_no_window_prime`, `Failing.Recipes.densityZero_succ_of_succB`, `Failing.Recipes.failTogether_of_window`, `Failing.Recipes.failTogether_of_window_succ` |
| Bertrand windows, prime divisors and shapes: if `t x`, whenever it is a prime in `(x, 2x]`, divides `G j x` for some `j < J` with every `G j` a primitive integer polynomial of degree at most `D`, then at most `D · J · π(2X)` of the `x ≤ X` are Bertrand successes (Theorem PD); a recipe whose window values are `(Σ aᵢ dᵢ + c) / m` over `k`-part factorisations `x = d₁ ⋯ d_k`, for finitely many shapes, has window values `(α · (x / D) + r) / m` with `D ∣ x` and `D`, `α`, `r` bounded (window lemma WL), so at most `O(π(2X)) + O(1)` Bertrand successes up to `X`; `u v = x` and `u + v ∈ (x, 2x]` force `u + v = x + 1` (3P) | `Failing.Recipes.cnt_succB_le_of_polys`, `Failing.Recipes.densityZero_succB_of_polys`, `Failing.Recipes.window_lemma`, `Failing.Recipes.cnt_succB_le_window`, `Failing.Recipes.threeP` |
| Three squares, 4-adic reduction: no `x ≡ 7 (mod 8)` is a sum of three squares; `4x = a² + b² + c²` forces `a, b, c` even; the least `y` with `x = y² + u² + w²` satisfies `y4 (4x) = 2 · y4 x` | `Failing.Recipes.ThreeSquares.not_sum_three_sq_of_mod_eight`, `Failing.Recipes.ThreeSquares.even_of_four_mul_eq_sum_three_sq`, `Failing.Recipes.ThreeSquares.y4_four_mul` |
| Automorphs of binary quadratic forms: a solution of `t² - (B² - 4AC)u² = 4` with `2 ∣ t - Bu` gives a determinant-one matrix preserving `Ay² + Byw + Cw²`; Pell step: in a discretely ordered commutative ring, `∃ x y, 0 ≤ y ≤ x ≤ 6c + 6, c < x, x² = 2y² + 1` holds at `0` and passes from `c` to `c + 1` (an existential induction instance) | `Failing.Recipes.Automorph.automorph_identity`, `Failing.Pell.pell_step` |
| Pell solutions in the Bézout tower `D` are rational (induction along `G n`: polynomial step, Bézout step via `A[1/a] ∩ A[1/b] = A`); hence the `E₁`-induction instance `I_Pell` fails in every residue model with `StarR` residues (`hybridModel S` for every `S`, `Mω`, positive, pattern, linear models), and none of them is a model of existential induction `I∃₁` (`ie1Theory`, one-sided bounds; for `IE₁` see the next row) | `Failing.Pell.pell_D_rational`, `Failing.Pell.hybridModel_IPell_fails`, `Failing.Pell.hybridModel_not_models_ie1`, `Failing.Pell.Mω_not_models_ie1` |
| Honest `IE₁` and `ℤ`: `ie1Theory2` uses two-sided bounded existential induction; the same library models are not models of it; every model of the one-sided `ie1Theory` is a model of `ie1Theory2`; `ℤ` is a model of both, and the Pell sentence `∀c ≥ 0 ∃x ≤ 6c + 6 ∃y ≤ x (c < x ∧ x² = 2y² + 1)` is true in `ℤ` and false in every library model; under `Star τ` every irreducible of `R_τ` is prime | `Failing.Pell.hybridModel_not_models_ie1'`, `Failing.Pell.models_ie1Theory2_of_ie1Theory`, `Failing.Pell.int_models_ie1Theory2`, `Failing.Pell.hybridModel_not_models_pellSentence`, `Failing.irreducible_prime` |
| Recipe counts: if every Bertrand success `x ≥ k0` has `t x ≤ x + k0`, at most `k0 · π(X + k0)` of the `x ≤ X` are Bertrand successes (Corollary D1, with Lemma D `x + k ∣ F(x, u) - F(-k, u)`); for the least `y ∈ [1, x]` with `2x - y ∈ S`, the Goldbach and the Bertrand successes are each bounded by a gap sum over primes of `S` (Proposition G2); a recipe at most `M n`-to-one with values `≤ L n` on blocks has density-zero Goldbach successes when `∑ M n · π(L n) = o(N)` (Lemma M_loc) | `Failing.Recipes.cnt_succB_le_diagonal`, `Failing.Recipes.card_succ_le_g2`, `Failing.Recipes.densityZero_succ_of_blocks`, `Failing.Recipes.lemmaD_filter` |

## Layout

| Directory | Contents |
|---|---|
| `Failing/Skel/` | The skeleton (Wilkie-style chain): a real closed field `K = ⋃ R_n` inside the hyperreals `ℝ* = ℝ^ℕ/U`, with `ℚ[x⃗] ↪ K`, finite elements rational, every element of `K` at finite distance from `ℚ[x⃗]` |
| `Failing/Model.lean`, `Construct.lean`, `Fresh.lean`, `NoSum.lean`, `Order.lean` | The UFD rung: `R_τ`, the residues `τ` by freezing, fresh primes (Schur's theorem), the no-sum step, the order layer |
| `Failing/Pid/` | The PID rung: the Bézout tower (Nagata's criterion, one Bézout step, the `ℤ`-form), Lemma R for a general skeleton (`M` is a PID), ℓ-adic points (Jacobson rings, Hensel), freezing, the no-sum step |
| `Failing/Shep/` | The direction of Shepherdson's criterion that is used: intermediate values in `ℝ*`, open induction for an integer part, the link to Mathlib's first-order syntax |
| `Failing/FirstOrder.lean`, `Eventual.lean`, `Positive.lean` | First-order axioms and Goldbach sentences, the negative consequences, the positive model, and independence |
| `Failing/Pattern.lean`, `Failing/Pid/PatternLift.lean`, `Failing/Pid/PatternResidues.lean` | Prime-pattern sentences (twin primes and admissible tuples), the pattern residue model on the same tower, and two-sided independence |
| `Failing/Hybrid.lean`, `Failing/HybridMore.lean`, `Failing/HybridDickson.lean`, `Failing/Pid/HybridLift.lean`, `Failing/Pid/HybridFreeze.lean`, `Failing/Pid/HybridSum.lean` | Hybrid models: every prime is frozen except chosen splitting pairs, so Goldbach fails exactly on a chosen set; typed stages add Dirichlet's theorem and linear prime patterns (Dickson's conjecture), and Bertrand's postulate and ternary Goldbach hold; the Chen, single-exception and lacunary-exception corollaries |
| `Failing/ModelsT.lean`, `Linear.lean`, `Progression.lean` | Reasoning inside an arbitrary model of the theory, linear prime patterns and their dichotomy, progressions of primes |
| `Failing/MultipleRepresentations.lean`, `StandardModel.lean` | First-order disjoint-pair sentences, the integer model and the bridge to natural-number ternary Goldbach |
| `Failing/Shadow.lean`, `Failing/Parity/`, `Failing/Ford/` | The companion results: split rings, the parity barrier, and Ford's question |
| `Failing/Recipes/` | Recipes for Goldbach pairs: success sets, density reduction, the fiber lemma, Proposition E's divisor step, Bertrand windows, and three squares |
| `FailingPNT/` | The prime number theorem inputs, discharged with PrimeNumberTheoremAnd; `FailingPNT/Recipes/` has Theorem D′ (divisor-pair recipes), `n / φ(n) ≪ log log n` from Mertens' third theorem, and Selberg-sieve proofs of Brun–Titchmarsh in progressions and the two-form bound |
| `FullTernary*.lean` | Full ternary independence from Glazer's registered proof and the Palomar packaging |
| `riesz/` | A separate Lake project (Lean v4.38.0-rc2, Mathlib `e7d43ba`, its own CI workflow `riesz.yml`): Riesz-mean sign laws for the alternating Goldbach sum `Σ (-1)^(N/2+1) r_θ(N) (X - N)^k`, the Laplace identity, Theorem C and the equivalence GRH(χ₋₄) ⟺ `G_k(X) > 0` for every `X > 6` (`k ≥ 3`) from named inputs, the twisted factorisations for χ₋₄, χ₋₃ and χ₁₂, and Theorem TW12 (GRH(χ₁₂) ⟺ constant sign of the χ₁₂ twist) from named inputs. See [riesz/README.md](riesz/README.md) |

Mathlib has no real closures or Puiseux series, so the real closed fields are built inside the
hyperreals (`Mathlib.Analysis.Real.Hyperreal`), where real closedness and the intermediate value
theorem hold coordinatewise.

## Scope

- Lean proves the two failing constructions and the positive PID construction, together with
  the first-order results above. The soundness corollaries take an arbitrary proof relation and
  its soundness theorem as inputs.
- The [eventual Goldbach proof](notes/eventual-goldbach.md) gives both model constructions on paper
  and records the earlier results attributed to Smith and Macintyre–Marker. The [prime-pattern
  proof](notes/cofinal-prime-patterns.md) prescribes the exact cofinal tuple and gap spectra of
  countable open-induction PIDs with cofinal bounded-sum failures. It gives continuum many complete
  theories distinguished by their cofinal even-gap sentences. Lean proves the two-sided independence of each
  admissible pattern with at least two distinct shifts (`Failing/Pattern.lean`), by a simpler
  holding model without bounded-sum failures. Lean also proves the refutation of inadmissible
  patterns in every model of the theory, and extends the dichotomy to linear forms and to
  progressions of primes ([linear-pattern note](notes/linear-prime-patterns.md)). The exact
  spectra and the continuum of completions remain on paper. One case is open: a single form
  `a x + c` with `a ≥ 3` and `gcd(a, c) = 1` (Dirichlet's theorem over the theory), which Lean
  shows the theory does not refute. Macintyre and Marker have models of open induction alone whose
  infinite primes all lie in one class modulo 4; the note records what a countermodel of the full
  theory needs.
- The [hybrid-model note](notes/hybrid-models.md) climbs above the theory. Lean proves that split
  rings cannot satisfy Dirichlet's theorem, and that the theory with eventual Chen does not prove
  eventual Goldbach, nor the theory with eventual Goldbach prove Goldbach, and that both stay true
  after adding Bertrand's postulate, Dirichlet's theorem, Dickson's conjecture for linear forms
  and ternary Goldbach. Exceptions that are lacunary at every ratio, which in `ℤ` force eventual
  Goldbach, do not force it over the theory.
- The [ternary model proof](notes/ternary-with-binary-failures.md) constructs a countable
  open-induction PID satisfying full ternary Goldbach with cofinal binary failures and prescribed
  exact cofinal prime patterns. It shows on paper that eventual binary Goldbach remains
  independent when full ternary Goldbach is added to the theory. The fixed-`k` extension prescribes
  cofinal minimum prime-sum lengths `k` and `k + 1` by parity for every `k ≥ 3`.
- The standard-model bridge takes the natural-number theorem as an explicit input. The
  `FullTernary*` libraries supply it from Glazer's registered proof. The eventual
  ternary independence theorem uses the two local PID models.
- For the UFD rung, Lean classifies the primes of `M` but does not prove that `M` is a UFD
  (existence of factorizations). The PID rung's `M` is proved to be a PID, so it is a UFD.

## References

- J. S. Farland, *Open induction with cofinal primes does not decide Goldbach: two models,
  formalized in Lean* (preprint v1.0, Zenodo, 2026). [Preprint v1.0](https://doi.org/10.5281/zenodo.24802900)
- J. S. Farland, *Eventual binary and full ternary Goldbach over open induction with cofinal
  primes: independence formalized in Lean*, with companion Parts II and III (preprint v3.0,
  Zenodo, 2026). [All versions](https://doi.org/10.5281/zenodo.24802899)

- J. C. Shepherdson, *A non-standard model for a free variable fragment of number theory*, Bull.
  Acad. Polon. Sci. 12 (1964), 79–86.
- A. Macintyre and D. Marker, *Primes and their residue rings in models of open induction*, Ann.
  Pure Appl. Logic 43 (1989), 57–77.
- Stuart T. Smith, *Building Discretely Ordered Bezout Domains and GCD Domains*, J. Algebra 159
  (1993), 191–239. [DOI](https://doi.org/10.1006/jabr.1993.1154)

## Authorship, AI assistance and licence

Joseph S. Farland directed the companion release and developed its constructions and Lean code
with Claude (Anthropic). The v1.1.0 follow-up proofs and Lean changes were developed with OpenAI
Codex. The v1.2.0 update (Glazer's registered proof, the module system, the Palomar entry) and the later
prime-pattern, linear-pattern and progression results were developed with Claude. No external human reviewer has checked the mathematics or the
formalization.
Lean checks the formalized proofs in its kernel. The code is released under the Apache License 2.0
(`LICENSE`).
