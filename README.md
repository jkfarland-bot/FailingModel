# FailingModel

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24802868.svg)](https://doi.org/10.5281/zenodo.24802868)

Cite as: Joseph S. Farland, *FailingModel*, Zenodo, doi:10.5281/zenodo.24802868 (all versions); v1.0: doi:10.5281/zenodo.24802869.

Lean 4 / Mathlib formalization of two models of open induction (IOpen) with cofinal primes in
which Goldbach's conjecture fails: in each, no element `2x₀ + 2k` (`k ∈ ℤ`, `x₀` infinite) is a
sum of two primes.

- **UFD rung** (`Failing.iopen_failing_model`, `Failing.Shep.ufd_model_IOpen`): a discretely
  ordered subring `M = R_τ` of `ℚ[x₀, x₁, …]` that is a model of IOpen, whose primes are cofinal,
  and in which two primes summing to an integer polynomial are both standard or opposite.
- **PID rung** (`Failing.Pid.pid_failing_model`, `Failing.Shep.pid_model_IOpen`): the same with
  `M` a principal ideal domain, built over a Bézout tower `D` instead of a polynomial ring.

Combined with the holding direction (Smith 1993, Theorem 12.1(f) and the note after it; Macintyre
and Marker 1989, Theorem 9.1), this shows that IOpen + PID + cofinal primes, and IOpen + UFD +
cofinal primes, neither prove nor refute "every nonstandard even element is a sum of two primes".
The holding direction is cited, not formalized. Failure of Goldbach with bounded primes is easy
(Smith 1993, Corollary 11.4), so the content here is that the primes are cofinal.

Companion paper: J. S. Farland, *Open induction with cofinal primes does not decide Goldbach: two
models, formalized in Lean* (preprint, Zenodo, 2026, all versions
[doi:10.5281/zenodo.24802899](https://doi.org/10.5281/zenodo.24802899); v1.0:
[doi:10.5281/zenodo.24802900](https://doi.org/10.5281/zenodo.24802900)).

Toolchain: `leanprover/lean4:v4.37.0-rc2`, Mathlib pinned in `lake-manifest.json`
(commit `065b579eb34c`).

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

About 8,700 lines. No `sorry`, no `native_decide`, no `axiom` declarations. Every result depends only
on `propext`, `Classical.choice` and `Quot.sound` (`Axioms.lean` prints them).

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
| Both models satisfy IOpen | `Failing.Shep.ufd_model_IOpen`, `Failing.Shep.pid_model_IOpen` |

## Layout

| Directory | Contents |
|---|---|
| `Failing/Skel/` | The skeleton (Wilkie-style chain): a real closed field `K = ⋃ R_n` inside the hyperreals `ℝ* = ℝ^ℕ/U`, with `ℚ[x⃗] ↪ K`, finite elements rational, every element of `K` at finite distance from `ℚ[x⃗]` |
| `Failing/Model.lean`, `Construct.lean`, `Fresh.lean`, `NoSum.lean`, `Order.lean` | The UFD rung: `R_τ`, the residues `τ` by freezing, fresh primes (Schur's theorem), the no-sum step, the order layer |
| `Failing/Pid/` | The PID rung: the Bézout tower (Nagata's criterion, one Bézout step, the `ℤ`-form), Lemma R for a general skeleton (`M` is a PID), ℓ-adic points (Jacobson rings, Hensel), freezing, the no-sum step |
| `Failing/Shep/` | The direction of Shepherdson's criterion that is used: intermediate values in `ℝ*`, open induction for an integer part, the link to Mathlib's first-order syntax |

Mathlib has no real closures or Puiseux series, so the real closed fields are built inside the
hyperreals (`Mathlib.Analysis.Real.Hyperreal`), where real closedness and the intermediate value
theorem hold coordinatewise.

## Scope

- Proved in Lean: both models, all their stated properties, and that each satisfies the IOpen
  scheme (Shepherdson's criterion, in the direction "an integer part of a real closed field
  `K ⊆ ℝ*` satisfies IOpen").
- Cited: the holding direction (Smith 1993; Macintyre and Marker 1989), and the converse direction
  of Shepherdson's criterion (not needed).
- For the UFD rung, Lean classifies the primes of `M` but does not prove that `M` is a UFD
  (existence of factorizations). The PID rung's `M` is proved to be a PID, so it is a UFD.

## References

- The companion paper: J. S. Farland, *Open induction with cofinal primes does not decide Goldbach:
  two models, formalized in Lean* (preprint, Zenodo, 2026),
  [doi:10.5281/zenodo.24802899](https://doi.org/10.5281/zenodo.24802899).

- J. C. Shepherdson, *A non-standard model for a free variable fragment of number theory*, Bull.
  Acad. Polon. Sci. 12 (1964), 79–86.
- A. Macintyre and D. Marker, *Primes and their residue rings in models of open induction*, Ann.
  Pure Appl. Logic 43 (1989), 57–77.
- J. T. Smith, *Building discretely ordered Bezout domains and GCD domains*, J. Algebra 159 (1993),
  191–239.

## Authorship, AI assistance and licence

The project, its scope and its direction are by Joseph S. Farland. The constructions were developed
and the Lean code was drafted and repaired by Claude (Anthropic), an AI model, under the author's
direction; every proof is checked by the Lean kernel. No external human reviewer has checked the
mathematics or the formalization. The code is released under the Apache License 2.0 (`LICENSE`).
