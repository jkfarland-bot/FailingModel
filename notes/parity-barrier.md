# PBI run, LEAN seat: a machine-checked parity barrier (11 Dec 2026)

Files: `Failing/Parity/Barrier.lean` (round 1) and `Failing/Parity/Extensions.lean` (round 2: sanity lemmas, completely multiplicative twists, G1 fake, unconditional class-blind barrier, `parity_barrier_headline`). Axioms: `verification/ParityAxioms.lean` -> `verification/parity-axioms.log` (30 declarations, standard axioms only).
Round-2 corrections: `selberg_parity_unconditional` (eps = 1) is vacuous (zero weight already consistent); a fixed eps gives total remainder ~ eps X log D, so a standard o(X/log X) remainder needs eps = o(1/log^2 X), i.e. PNT with classical error term; PNT for lambda is not in Mathlib and stays a hypothesis.

Grades used below: PROVED (Lean), KNOWN (cited from the literature), CONJ (conjectural input), DESK (reasoning on paper, not in Lean).

## 1. Prior art (searched about 30 min, 11 Dec 2026)
- **Mathlib** has `Mathlib/NumberTheory/SelbergSieve.lean` (A. Mellendijk). It contains the `BoundingSieve` / `SelbergSieve` structures, `multSum`, `rem`, `siftedSum`, `errSum`, and a proof that Λ² sieves are upper-bound sieves. Mathlib also has `ArithmeticFunction.liouville` (T. Browning, 2026). Mellendijk's selbergSieve repo / PrimeNumberTheoremAnd contain the Selberg upper-bound sieve and partial work towards the fundamental lemma. The Lean Zulip thread "Formalizing Selberg Sieve Weights & Errors" says the fundamental lemma is not yet formalized (it needs Mertens 3) and never mentions parity. KNOWN.
- **Parity problem / Selberg's example / sieve limits:** I found no formalization in Lean, Isabelle, Coq or Mizar (searched the web, Zulip archives and reservoir). The closest hit is a dev.to post ("Sophie Germain primes barrier", Lean 4). It explicitly says it is *not* a formalization of the Selberg parity barrier; it only gives finite feature-insufficiency witnesses.
- **Mathematics being formalized:** Selberg's parity example (Selberg, *Lectures on sieves*, Collected Papers II); Bombieri's asymptotic sieve (1976); Friedlander–Iwaniec, *Opera de Cribro* ch. 16 (parity) and their asymptotic sieve for primes (arXiv math/9811186); Tao's blog exposition (2007). The abstract "fake weight with the same type I data" shape is folklore. The formal objects here are new as Lean artifacts, and I believe the G2 formulation (Chen-type set-up with a mirror) has not been written down as a theorem before. Novelty claim: formalization only. The mathematics is KNOWN.

## 2. The formal statements

### 2.1 What a "sieve proof using type I data" is (definitions)
- `apSum S a (q, r)` is the class sum `Σ_{n∈S, n≡r mod q} a n`. With `r = 0` it is the divisor sum, i.e. Mathlib's `multSum` (`multSum_eq_apSum`, PROVED).
- `TypeIInput` collects everything such an argument may know: the support `S`; an upper envelope `U` (upper-bound information, e.g. `a ≤ 2·1_P`); a finite set `Q` of (modulus, residue) pairs (the level); main terms `M`; and an acceptance region `Adm` for the remainder vector. A field `adm_local` forces `Adm` to look only at the coordinates in `Q`. The two standard choices of `Adm` are provided: `pointwise` (|rem_i| ≤ R_i, the Siegel–Walfisz / `BoundingSieve` shape) and `l1` (Σ|rem_i| ≤ E, the Bombieri–Vinogradov / `errSum` shape).
- `Consistent a`: `0 ≤ a ≤ U`, `a` is supported on `S`, and the remainders of `a` lie in `Adm`.
- `LowerBound T c`: every consistent weight `a` has `T a ≥ c`. This is the logical form of every lower-bound sieve theorem (Rosser–Iwaniec, Λ²-lower, the fundamental lemma, Chen's weighted sieve with type I input). Such a theorem holds for *every* sequence satisfying the axioms, not just the one of interest.

### 2.2 Theorems (all PROVED in Lean)
| Lean name | Plain statement |
|---|---|
| `TypeIInput.barrier` | If a consistent fake has target 0, every sieve lower bound for that target is `≤ 0`. |
| `no_data_decider` | Exact form: if two weights have identical class sums on `Q`, one with positive target and one with target 0, then no predicate `F` of the data can test target positivity correctly on both. |
| `selberg_identity` | `Σ_{n≤X, d∣n} λ(n) = λ(d)·L(⌊X/d⌋)`. Unconditional and exact. |
| `twist_barrier_pointwise`, `_l1` | Generic parity fake. Take a true weight `a ≥ 0` and a twist `|σ| ≤ 1` with `σ = -1` on the good set. If the tolerance covers the true remainder plus the σ-twisted class sums, then the true weight `a` and the fake `a(1+σ)` are both consistent, the fake has target 0, and every lower bound is `≤ 0`. |
| `twist_world_pointwise`, `fake_add_mirror`, `target_mirror` | Adds the mirror `a(1-σ)`, which is consistent with the same input and has target `2·T(a)`. Fake plus mirror equals `2a`. |
| `selberg_parity`, `selberg_parity_primes` | **Selberg's parity barrier.** Assume `PNTLiouville ε y₀`, i.e. `|L(y)| ≤ εy` for `y ≥ y₀`. Then at every level `D` with `D·y₀ ≤ X` (so level `X^{1-o(1)}`), with divisor data to tolerance `εX/d` and envelope 2: the weights `1_{[1,X]}` and `1+λ` are both consistent, `1+λ` vanishes on every `n` with Ω(n) odd (so on all primes), and every sieve lower bound for the prime mass (or any Ω-odd target) is `≤ 0`. `target_ind_primes`: the true weight has mass `π(X)`, so the barrier is not vacuous. |
| `selberg_parity_mirror` | Same with `1-λ`, which kills every `n` with Ω(n) even, e.g. all semiprimes. So type I data cannot separate P₁ from P₂ (the Chen limit). |
| `selberg_parity_unconditional` | The case `ε = 1` with no cited input (`abs_L_le`). It is weak (100% tolerance) but has no hypothesis. |
| `boundingSieve_parity` | **The same barrier stated in Mathlib's own `BoundingSieve` language.** Take `X ≤ z²`, `prodPrimes = z#`, `ν(d) = 1/d`, `totalMass = X`, weights `≤ 2`, and `|rem d| ≤ 1 + εX/d` for `d ∣ z#` with `d ≤ D`. Then any theorem "siftedSum ≥ c" for all such sieves has `c ≤ 2`. The 2 is the weight that `1 + λ` puts on the sifted element `n = 1`, and it puts weight 0 on every prime in `(z, X]`. Lowering the weight at `n = 1` to 1 gives `c ≤ 1` (on paper; not formalized). This uses `selbergFakeSieve` (the fake as a genuine `BoundingSieve`) and `prime_of_coprime_primorial`. |
| `goldbach_parity_2dim`, `_l1` | **Goldbach via the 2-dimensional sieve on `n(N−n)`.** Input: class sums of the weight on `[1,N−1]` for any finite set of (q, r). This includes the data `d ∣ n` and `d ∣ N−n`, and both at once via CRT. If the tolerance covers the true remainder plus `Σ_{n≡r (q)} λ(n)`, then `1+λ(n)` has **zero Goldbach pairs** and every lower bound for `#{n : n, N−n prime}` is `≤ 0`. |
| `goldbach_parity_G2`, `target_ind_G2` | **The project's gate G2 as a theorem.** The objects are the primes `p < N` (so the input knows exactly that each object is prime, and the envelope is `2·1_P`). Data: class sums mod q, including `q ∣ N−p`. The worlds are `ν = 1_P`, `ν⁻ = 1_P(1+λ(N−p))` and `ν⁺ = 1_P(1−λ(N−p))`. If the tolerance covers the true remainder plus `Σ_{p≡r (q)} λ(N−p)`, all three are consistent, `ν⁻` has Goldbach count 0, `ν⁺` has twice the true count, and every lower bound is `≤ 0`. |
| `typeII_exposes` | **Limit of the barrier.** `Σ_{m∈A,n∈B} λ(m)λ(n)(1+λ(mn)) = (Σ_Aλ)(Σ_Bλ) + |A||B|`. A single bilinear (type II) form with coefficients `λ1_A`, `λ1_B` separates the fake `1+λ` from `1`. |

### 2.3 Axioms
Every declaration listed in `Axioms.lean` reports `[propext, Classical.choice, Quot.sound]`; see `axioms.log`. There is no `sorry` and no `native_decide`.

## 3. Proved vs assumed
- **PROVED (Lean):** all logic, every exact identity (Selberg's identity; data of the fake = data of the true weight + twisted sums; fake + mirror = 2·true), vanishing of the fake's target, nonnegativity and the envelopes, consistency of all worlds given the hypotheses, the Mathlib `BoundingSieve` packaging, and the type II identity.
- **KNOWN, entered as a hypothesis:** `PNTLiouville ε y₀`, i.e. `L(y) = o(y)`. This is equivalent to PNT (Landau) and true for every ε > 0 with suitable y₀. A future import of PrimeNumberTheoremAnd could discharge it. For `goldbach_parity_2dim`, the needed bound is λ in arithmetic progressions: Siegel–Walfisz per modulus, Bombieri–Vinogradov on average to level `N^{1/2-ε}` (KNOWN, the same proof as for μ). It is passed as `hR` / `hE`.
- **CONJ, entered as a hypothesis:** for `goldbach_parity_G2`, cancellation of `Σ_{p<N, p≡r (q)} λ(N−p)`, i.e. Liouville on shifted primes in progressions. This is open even for q = 1 (Chowla / "λ(N−p)" type). Numerical support (`g2check.py`, N = 10⁶, 10⁶+2, 2·10⁶): `|Σ_p λ(N−p)|/π(N)` = 0.003, 0.010, 0.002. The worst class sum relative to `π(N)/φ(q)` is about 0.02 for q ≤ 10 and about 0.1 for q ≤ 100, consistent with square-root cancellation. DESK/numerical only.
- So the **prime** barrier (Selberg) is a theorem modulo PNT, at level `X^{1-o(1)}`. The **Goldbach** barrier is a theorem modulo BV-for-λ in the 2-dimensional set-up (KNOWN, level about `N^{1/2}`). In the Chen-type G2 set-up, where it already knows `p` is prime, it is a theorem modulo a conjecture. This matches the literature: parity for binary problems is "heuristic" exactly because of that input.

## 4. Why this captures "fakes defeat every sieve proof", and the limits
- **Why.** A sieve lower-bound theorem is a statement quantified over all weights satisfying the type I axioms. `LowerBound` is exactly that, with the axioms parametrized by level `Q`, tolerances, and upper-bound envelope. Our theorems exhibit, inside every such class (given the cited input), a nonnegative fake that respects the envelope and has target 0. So the best possible conclusion is `c ≤ 0`, whatever the sieve weights, combinatorics or optimization. `no_data_decider` gives the purely informational version.
- **What it does NOT cover (DESK):**
  - (i) Type II / bilinear information. `typeII_exposes` shows the fake is detected by one bilinear form. This is how Friedlander–Iwaniec, Heath-Brown and every parity-breaking argument escape, so the theorem is a barrier for type I methods only.
  - (ii) Inputs beyond class sums. Examples: correlations of the weight with λ itself or with other multiplicative functions, information about the sifted set at the specific N, or Chen's switching principle when it is fed bilinear bounds.
  - (iii) "Approximate" upper-bound information of the form `a ≤ (1+δ)·1_P`. Our envelope is `2·1_P`. A sieve that knows `a ≤ 1_P` exactly is already told the answer's support, and the fake (value 2) violates that. This is the standard caveat: a sieve's upper-bound information is always a factor ≥ 2 away for parity reasons, but we did not formalize that meta-claim.
  - (iv) The G2 hypothesis is conjectural. The 2-dimensional Goldbach barrier depends on Bombieri–Vinogradov-level inputs, which we take as hypotheses rather than prove.
- **Gate battery link.** G2 is now a Lean theorem conditional on the CONJ input (`goldbach_parity_G2`). G1 / G5 (class fakes) fit the same `twist_barrier` template with σ a character-type sign. Only the cited input differs.

## 5. Next steps
1. Import PrimeNumberTheoremAnd (or wait for PNT in Mathlib) to discharge `PNTLiouville`, making `selberg_parity` unconditional at level X^{1-o(1)}.
2. Instantiate `twist_barrier` with σ = the G1 sign λ·χ₃ (mod-3 fake). This is an exact, unconditional instance for divisor data, since a completely multiplicative function with bounded partial sums gives errors O(log X) via `selberg_identity`.
3. Formalize the converse direction as a "type II escape" lemma. Statement: if an acceptance region also contains one bilinear constraint, the λ-fake is inconsistent. This is the formal boundary between parity-bound and parity-breaking inputs, and it links to the inverse-theorem seat (U05).
4. Upstream candidates for Mathlib: `selberg_identity`, `sum_dvd_Icc`, `nuInv`, `prime_of_coprime_primorial`.
