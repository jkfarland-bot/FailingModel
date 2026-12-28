# Ford's boundary line and the counterexamples (28–29 Dec 2026)

Part III of the v3.0 preprint states three results on Ford's asymptotic sieve with level `ν`
(condition `R(ν)`) and Hooley's condition at level `α` (condition `H(α)`):
Theorem A (`α + ν > 1`, already in Lean as `Failing.Ford.ford_positive`), Theorem B (the line
`α + ν = 1`) and Theorem C (counterexamples for `α + ν < 1`). This note records what is now in Lean
and the outcome of a search for a sequence that meets both hypotheses unconditionally.

Grades: PROVED (Lean, standard axioms), KNOWN (cited), DESK (on paper only).

## 1. Theorem B at `k = 1` (PROVED, on two classical inputs)

Files: `Failing/Ford/Boundary/Identity.lean`, `TypeIVar.lean`, `Assembly.lean`.

- `vonMangoldt_eq_LamV_sub`: `Λ = Λ_V(ν) − Λ_T(ν)`, where
  `Λ_V(θ)(n) = Σ_{d|n} μ(d) max(θ log n − log d, 0)` and `Λ_T` is the complementary tail.
- `LamT_of_squarefree`: on squarefree `n`, `Λ_T(θ)(n) = μ(n) Λ_V(1 − θ)(n)` (divisor reflection).
- `boundary_pointwise`: `cΛ = c Λ_V(ν) − (μc) Λ_V(1 − ν) − [n not squarefree] c (Λ_V(ν) − Λ)`.
- `typeIVar_bound`, `typeIVar_tendsto_of_levelW`: Type I sums at the variable level `n^θ` are
  `o(x)` as soon as `Σ_{d ≤ t^θ} |Σ_{n ≤ t, d|n} g(n)| = o(t / log t)` (`LevelW g θ`). The proof is
  Abel summation in `n` (weights increase by at most `θ/t`, with at most one extra modulus) and a
  Cesàro average.
- `ford_boundary_k1_weak_of_residual` and `ford_boundary_k1_of_residual`: if `|c| ≤ 1`,
  `0 < ν < 1`, `R(ν)` holds for `c` and `H(1 − ν)` holds for `c` (or only their `o(x / log x)`
  forms), and the residual `NonSqfResidual ν` holds, then `Σ_{n ≤ x} c(n) Λ(n) = o(x)`.

**Observation (PROVED).** At `k = 1` the line needs only an `o(x / log x)` saving in both level
sums, not Ford's `x / log^B x` for every `B`. This sets the bar for the search in Section 3.

`NonSqfResidual θ` says `Σ_{n ≤ x, n not squarefree} |Λ_V(θ)(n)| = o(x)`. It does not involve `c`.
Its proof (Lemma N of Part III) needs two published inputs, stated as named hypotheses:
Dress–Iwaniec–Tenenbaum (1983), `Σ_{d1, d2 ≤ y} μ(d1)μ(d2)/[d1, d2] = O(1)`, and the
divisor-window theorem (Tenenbaum 1984; Ford, Annals 2008): the integers with a divisor in
`(y, Zy]` have density tending to 0 as `y → ∞` for fixed `Z`. Status: see Section 4.

## 2. Lemma S, the algebraic core of Theorem C (PROVED)

File: `Failing/Ford/Sharp/LemmaS.lean`. The counterexamples for `α + ν < 1` come from a set `G`
of `n`-th roots of unity that is closed under conjugation and has nonzero sum. The lemma computes
the power series `e^{±F}`, `F = −Σ_{d ≥ 1} (Σ_{ζ ∈ G} ζ^d) X^d / d`. In Lean `e^F` is Mathlib's
`(PowerSeries.exp ℂ).subst F`, identified with `∏_{ζ∈G}(1 − ζX)` through the ODE `E' = F'E`.

- `exp_FS`, `exp_neg_FS`: `e^F = ∏_{ζ∈G}(1 − ζX)` and `e^{−F}` is its inverse.
- `prod_Rt_poly`: `∏_{ζ^n = 1}(1 − ζX) = 1 − X^n`.
- `lemmaS`: realness of the coefficients, (i) `[X^m] e^F = 0` for `m > |G|`, (ii) `[X^m] e^{−F}`
  agrees with the product over the complementary roots for `m < n` and vanishes for
  `n − |G| < m < n`, (iii) the convolution coefficients `c_N` vanish off `{|G| − 1, |G|}`, with
  `c_{|G|} = −c_{|G|−1} ≠ 0`.
- `exists_good_set` (`n ≥ 5`, `2 ≤ a ≤ n − 2`): a good set of size `a` exists. For odd `a` take
  `{1}` and conjugate pairs; for even `a ≤ n − 3` take pairs, using
  `ω^j(ω − 1) Σ_{k=1}^{j}(ω^k + ω^{−k}) = (ω^j − 1)(ω^{j+1} + 1)`; for `a = n − 2` remove
  `{ω, ω^{−1}}`.
- `lemmaS_params`: the parameter form used in Theorem C (`M ≥ 4`, `ν' + α' ≤ M − 3`).

The analytic half of Theorem C (turning `G` into a sequence with `R(ν)` and `H(α)` but the wrong
prime count) stays DESK in Part III.

## 3. Is there a sequence that meets both hypotheses unconditionally? (DESK, negative)

Goal: a sequence `0 ≤ a(n) ≤ 2`, mean 1, for which `R(ν)` and `H(α)` with `α + ν ≥ 1` can be
proved today, while `Σ a(n) Λ(n) ~ x` is not already known. Such a sequence would give a new
theorem about primes through Theorems A and B. I found no candidate. The classes checked:

| Class | What is known | Verdict |
|---|---|---|
| `a ≡ 1` | `R` and `H` for all `ν, α < 1` (classical) | gives only the PNT |
| characters, `1 + Re χ(n)` | Pólya–Vinogradov / Burgess for `R`; `H` needs `μχ` sums (Siegel–Walfisz) | gives PNT in progressions, known |
| linear phases `1 + cos(2πβn)` | `R` trivial for `ν < 1`; `H` needs Vinogradov's bound for `μ(n)e(βn)` | gives Vinogradov's theorem, known |
| Thue–Morse, digit and automatic sequences | level 1 for Thue–Morse (Spiegelhofer, arXiv 1803.01689); primes handled directly by Mauduit–Rivat (2010), Müllner (2017) | the prime statement is already proved, by the same Type I/II input |
| `1 + μ` twisted by a nilsequence or horocycle flow | Möbius disjointness known qualitatively (Green–Tao; Bourgain–Sarnak–Ziegler criterion) | the savings are `o(1)` without a rate, far below `o(x / log x)` |
| short-interval indicators | Ford's framework needs dense sequences of mean 1 | cannot encode one short interval |

Why the search fails, in one line: in Ford's framework one of `R` and `H` always carries the
parity-breaking input. Every method that proves it unconditionally (zero-density estimates,
Vaughan-type Type I/II decompositions, Fourier analysis on digits) proves the prime statement
directly. Methods that use only multiplicativity of `μ` give savings that are too weak:
Halász gives about `x log log x / log x` for `μ` itself; Matomäki–Radziwiłł II (arXiv 2007.04290,
Theorem 1.7) give power savings only in the size of the exceptional set, with the short sums
themselves only `o(h)` at rate `log log h / log h`; Bourgain–Sarnak–Ziegler and Tao give no rate.
The `k = 1` bar of Section 1, `o(x / log x)` in both level sums, sits above all of these.

So Theorems A and B stay structural results about the sieve, not a source of new prime theorems
with current inputs. A new example would need a sequence whose `μ`-twisted divisor sums can be
bounded by some argument other than the ones that already count its primes.

## 4. Status of the Lean work

- PROVED: Section 1 in full on the two named inputs, and Section 2 in full. Audit:
  `verification/FordBoundaryAxioms.lean` (22 declarations, standard axioms only).
- `nonSqfResidual_of_inputs : DITBounded → DivisorWindow → 0 < θ → θ < 1 → NonSqfResidual θ`
  (`Failing/Ford/Boundary/Residual/`). Route:
  - `Pointwise.lean`: for non-squarefree `n`, `|Λ_V(θ)(n)| ≤ Λ(n) + |V(rad n, L)|` at either
    admissible level `L`; with `rad n = p k`, `p ∤ k`, Abel summation gives
    `|V(pk, L)| ≤ Σ_t w(t) |M_t(k)|`, `M_t(k) = Σ_{f | k, f ≤ t} μ(f)`, and the weights `w` sum to
    at most `log p`, supported where `t < e^L < p (t + 1)`.
  - `MeanSquare.lean`: `Σ_{K1 < k ≤ K2} M_t(k)^2 ≤ C₀ (K2 − K1) + t^2` from `DITBounded`.
  - `Decomp.lean`: `n = s m` with `s > 1` squarefull, `m` squarefree, `(s, m) = 1`;
    `rad(s)^2 ≤ s`; `Σ_{s squarefull} s^{−9/16} < ∞` via `s = c^2 a^3`; `φ(P) ≤ ηP` for some `P`.
  - `Block.lean`, `PerPart.lean`: with `L_s(m) = min(θ log sm, log(rad(s) m) − θ log sm)`, the sum
    `G_s(M)` over admissible `m ≤ M` satisfies `G_s(M) ≤ M √K_s` and `G_s(M) = o(M)`; the second
    uses Cauchy–Schwarz on a low block `m ≤ δM` and on the `m` where `r'm` is coprime to `P` or
    has a divisor in `(y, Zy]` (`DivisorWindow`, after `m ↦ r'm`); for all other `m` the window
    forces `M_t(r'm) = 0`.
  - `Final.lean`: `Σ_{n ≤ x, μ(n) = 0} g(n) ≤ Σ_s G_s(⌊x/s⌋)` for the excess
    `g = max(|Λ_V| − Λ, 0)`; `K_s ≤ 32 (C₀ + 1) s^{3/4}`; finitely many `s` by the per-part limit,
    the tail by `S₀^{−1/16}`.
- `ford_boundary_k1_pnt` (FailingPNT): `∑_{n ≤ x} a(n) Λ(n) ~ x` on the line.
- Not formalized: the two inputs themselves (Dress–Iwaniec–Tenenbaum 1983; the divisor-window
  density), Theorem B for `k ≥ 2`, and the analytic half of Theorem C.
