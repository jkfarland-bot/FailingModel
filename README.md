# FailingModel

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24802868.svg)](https://doi.org/10.5281/zenodo.24802868)

Cite Joseph S. Farland, *FailingModel*, Zenodo. The software concept DOI is
[10.5281/zenodo.24802868](https://doi.org/10.5281/zenodo.24802868). The version DOI for software
v1.0 is [10.5281/zenodo.24802869](https://doi.org/10.5281/zenodo.24802869).

[v1.1.0 release notes](RELEASE_NOTES.md) · [Lean verification record](verification/README.md)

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
primes. It is independent of the same theory. The failing PID provides the countermodel, and
Elliot Glazer's closed Lean proof supplies the standard integer model.

The companion preprint has a separate [concept DOI](https://doi.org/10.5281/zenodo.24802899).
The archived v1.0 is J. S. Farland, *Open induction with cofinal primes does not decide
Goldbach: two models, formalized in Lean* (Zenodo, 2026). [Preprint v1.0](https://doi.org/10.5281/zenodo.24802900)

## Core build and CI

`lake build` builds the `Failing` library. The normal CI workflow also runs
`lake env lean Axioms.lean` for the core declarations. [Core workflow](.github/workflows/build.yml)

## Palomar submission for eventual Goldbach

[Challenge.lean](Challenge.lean) states the ordered-ring theory and the eventual binary and
ternary sentences using Mathlib's first-order language. Each independence theorem says that the theory
entails neither the sentence nor its negation. [Solution.lean](Solution.lean) proves the two
statements via the failing and positive PID models. The selected
[Comparator configuration](comparator-eventual.json) names these two theorems, and the
[formalization metadata](formalization.yaml) records their scope and provenance.

The [eventual submission snapshot](https://github.com/jkfarland-bot/FailingModel/tree/689b5bb4c302af77016100476740bce3077607bd)
uses the pinned Mathlib closure.

On Linux or WSL, with `bubblewrap` available, build the Solution and run Comparator with:

```sh
lake exe cache get
lake build Solution
lake comparator --config comparator-eventual.json
```

## Palomar submission for full ternary Goldbach

[FullTernaryChallenge.lean](FullTernaryChallenge.lean) states two-sided semantic
independence for the sentence that every odd element greater than five is a sum of
three positive primes. The Challenge imports Mathlib's first-order model theory.
[FullTernarySolution.lean](FullTernarySolution.lean) draws on the failing principal
ideal domain and the standard integers, using the closed upstream proof for the
standard integer model.

The selected [Comparator configuration](comparator-full-ternary.json) names
`PalomarFullTernary.fullTernaryIndependent`. Use
[`palomar/full-ternary/formalization.yaml`](palomar/full-ternary/formalization.yaml)
as the formalization metadata path for this entry. The default Lake build continues
to select the core library.

Run the full proof comparison on Linux with `bubblewrap`. The build uses the
ordinary Mathlib cache and then builds the pinned Goldbach and compact RH and GRH
Lean sources. The [verification notes](palomar/full-ternary/verification.md)
record the pinned certificate repair and the local independent kernel verdict.

```sh
lake exe cache get Mathlib
lake comparator --config comparator-full-ternary.json
```

The upstream clean-source rehearsal measured peak build memory of 62.45 GiB and
exported about 6 GB of proof data. Its run ended during kernel replay.
[Upstream rehearsal report](https://github.com/elliotglazer/ternary-goldbach/blob/7effd3eb211cae9ad064daa1ce4cdd6d5db11ba9/research/2026-11-26/palomar/README.md)

## Closed ternary Goldbach build

The historical verification receipts in this section apply to the
[release snapshot at `9d38884`](https://github.com/jkfarland-bot/FailingModel/tree/9d388846eca87266759b0864b578523f24890107),
including its Goldbach dependency and `FullTernaryIndependence` Lake target.

That release pins Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
to match the source of Glazer's `CompletedGoldbach.ternary_goldbach` at
`3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b`. The `FullTernaryIndependence` target
uses that declaration in the integer-model argument and exports `int_ternaryGoldbach`,
`ternaryGoldbach_independent`, and `ternaryGoldbach_unprovable_both_ways` in
`Failing.FirstOrder`. The upstream theorem and the three declarations are audited by
`FullTernaryAxioms.lean`. [Pinned upstream source and manifest](https://github.com/elliotglazer/ternary-goldbach/tree/3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b)

The following commands select the direct source build, which includes the upstream analytic and
finite verification sources and the compact proofs of RH and GRH. The upstream build report
records its resource requirements. The successful local verification used the cache route below
after the direct compact RH and GRH source build exhausted WSL memory. [Upstream build report](https://github.com/elliotglazer/ternary-goldbach/blob/7effd3eb211cae9ad064daa1ce4cdd6d5db11ba9/research/2026-11-26/palomar/README.md)

```
lake exe cache get
lake build FullTernaryIndependence
lake env lean FullTernaryAxioms.lean
```

### Build with the published compact RH and GRH cache

On Linux or WSL, the published compact RH and GRH cache matches the Lean and Mathlib pins.
The cache restorer uses Python 3.11 or newer and verifies all 794 archives against the publisher's
manifest before extraction. The following commands build Glazer's analytic and finite Goldbach
sources locally and check the upstream theorem and the three FailingModel declarations in a
fresh Lean environment. See the verification record for the scheduling used on the local WSL
host. [Verification record](verification/README.md) · [Pinned compact source](https://github.com/leanprover-community/riemann-hypothesis/tree/1053c8dddfb0a168e8a60ac437d06f665fd012df/grh-compact) · [Cache record](https://rh-cache.taucetiproject.org/grh-lean/grh-compact/inputs/7da0596fd9865e4089432b38eb965923ea65a65d8cefd253cf24f3fb4511a026.json)

```bash
lake exe cache get Mathlib
lake build +Failing.StandardModel:olean
lake build @goldbach/+CompletedFiniteRows:olean

packages="$PWD/.lake/packages"
grh_repo=$(mktemp -d)
git -C "$grh_repo" init -q
git -C "$grh_repo" fetch --depth 1 https://github.com/leanprover-community/riemann-hypothesis.git \
  1053c8dddfb0a168e8a60ac437d06f665fd012df
git -C "$grh_repo" checkout --detach FETCH_HEAD
grh="$grh_repo/grh-compact"
mkdir -p "$grh/.lake"
ln -s "$packages" "$grh/.lake/packages"
(
  cd "$grh"
  # Use the current artifact URL with the historical cache restorer.
  python3 -I - --jobs 2 <<'PY'
import runpy

restore = runpy.run_path("scripts/ci-cache-get.py")["main"]
restore.__globals__["SCOPE"] = "leanprover-community/riemann-hypothesis-grh-lean/grh-compact"
raise SystemExit(restore())
PY
)
bash scripts/audit-cached-ternary.sh "$grh"
```

The logged core and closed-proof audits report only `propext`, `Classical.choice`, and
`Quot.sound`. [Core audit](verification/core-axioms.log) · [Closed-proof audit](verification/closed-ternary-axioms.log)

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
| Two-sided independence of full ternary Goldbach | `Failing.FirstOrder.ternaryGoldbach_independent` |

## Layout

| Directory | Contents |
|---|---|
| `Failing/Skel/` | The skeleton (Wilkie-style chain): a real closed field `K = ⋃ R_n` inside the hyperreals `ℝ* = ℝ^ℕ/U`, with `ℚ[x⃗] ↪ K`, finite elements rational, every element of `K` at finite distance from `ℚ[x⃗]` |
| `Failing/Model.lean`, `Construct.lean`, `Fresh.lean`, `NoSum.lean`, `Order.lean` | The UFD rung: `R_τ`, the residues `τ` by freezing, fresh primes (Schur's theorem), the no-sum step, the order layer |
| `Failing/Pid/` | The PID rung: the Bézout tower (Nagata's criterion, one Bézout step, the `ℤ`-form), Lemma R for a general skeleton (`M` is a PID), ℓ-adic points (Jacobson rings, Hensel), freezing, the no-sum step |
| `Failing/Shep/` | The direction of Shepherdson's criterion that is used: intermediate values in `ℝ*`, open induction for an integer part, the link to Mathlib's first-order syntax |
| `Failing/FirstOrder.lean`, `Eventual.lean`, `Positive.lean` | First-order axioms and Goldbach sentences, the negative consequences, the positive model, and independence |
| `Failing/MultipleRepresentations.lean`, `StandardModel.lean` | First-order disjoint-pair sentences, the integer model and the bridge to natural-number ternary Goldbach |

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
  theories distinguished by their cofinal even-gap sentences.
- The [ternary model proof](notes/ternary-with-binary-failures.md) constructs a countable
  open-induction PID satisfying full ternary Goldbach with cofinal binary failures and prescribed
  exact cofinal prime patterns. It shows on paper that eventual binary Goldbach remains
  independent when full ternary Goldbach is added to the theory. The fixed-`k` extension prescribes
  cofinal minimum prime-sum lengths `k` and `k + 1` by parity for every `k ≥ 3`.
- The standard-model bridge takes the natural-number theorem as an explicit input. The
  `FullTernaryIndependence` target supplies it from the pinned upstream proof. The eventual
  ternary independence theorem uses the two local PID models.
- For the UFD rung, Lean classifies the primes of `M` but does not prove that `M` is a UFD
  (existence of factorizations). The PID rung's `M` is proved to be a PID, so it is a UFD.

## References

- J. S. Farland, *Open induction with cofinal primes does not decide Goldbach: two models,
  formalized in Lean* (preprint v1.0, Zenodo, 2026). [Preprint v1.0](https://doi.org/10.5281/zenodo.24802900)

- J. C. Shepherdson, *A non-standard model for a free variable fragment of number theory*, Bull.
  Acad. Polon. Sci. 12 (1964), 79–86.
- A. Macintyre and D. Marker, *Primes and their residue rings in models of open induction*, Ann.
  Pure Appl. Logic 43 (1989), 57–77.
- Stuart T. Smith, *Building Discretely Ordered Bezout Domains and GCD Domains*, J. Algebra 159
  (1993), 191–239. [DOI](https://doi.org/10.1006/jabr.1993.1154)

## Authorship, AI assistance and licence

Joseph S. Farland directed the companion release and developed its constructions and Lean code
with Claude (Anthropic). The follow-up proofs and Lean changes were developed with OpenAI Codex.
Lean checks the formalized proofs in its kernel. The code is released under the Apache License 2.0
(`LICENSE`).
