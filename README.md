# A model of open induction with cofinal primes where Goldbach fails

Draft write-up, 3 Dec 2026, for a Lean-backed version. Sources: constraint_run/r6/b4_logic.md §2 (B4), cold read r7/critic_c5.md (C5), PID rung r8/b5_ladder.md §2 (B5), cold read r8/critic_c6.md (C6), prior art constraint_run/prior_art_2026-12-03.md §§5–6. C5's repairs 1–3 are folded in below.

## 1. Statement

**Theorem 1 (UFD rung).** There is a discretely ordered ring M such that
1. M is a model of open induction (IOpen);
2. M is a unique factorisation domain (so normal and GCD);
3. the primes of M are cofinal;
4. if A, B are primes of M and A + B lies in Z[x_0, x_1, ...] ⊂ M, then either A and B are both standard or B = −A.

In particular, no 2x_0 + 2k (k ∈ Z) is a sum of two primes of M, although 2x_0 is a nonstandard even element. M also has no two nonstandard primes at a nonzero standard distance.

**Theorem 2 (PID rung, B5 Thm 2, cold-read C6).** The same, with M a principal ideal domain and Z[x⃗] replaced by a Z-form D_Z of the skeleton.

**Corollary (independence).** Each of IOpen + UFD + cofinal primes and IOpen + PID + cofinal primes neither proves nor refutes "every nonstandard even element is a sum of two primes".
- The holding half is Smith 1993 (J. Algebra 159), Theorem 12.1(f) and the note after it: an open induction domain that is factorial, and a PID in the Bézout case, in which every infinite even is a sum of two positive primes. The UFD case is also covered by Macintyre–Marker 1989 Thm 9.1 for normal models.
- The failing half is Theorems 1 and 2. It was not found in Macintyre–Marker, Smith, den Besten 2014, Glivická–Sgallová–Šaroch 2023 or the other literature searched on 3 Dec 2026.
- Failure with bounded primes is trivial (Smith Cor 11.4; Shepherdson 1964), so the content is "cofinal primes".

## 2. Construction (UFD rung)

**Skeleton (Lemma A).** In the real closed field K of Puiseux series in 1/x_0 over R, there are x_1, x_2, ..., algebraically independent with x_0 over Q, such that P = Q[x_0, x_1, ...] satisfies
- (a) P ∩ Fin = Q, and
- (b) every element of the real closure of Frac P is at finite distance from P.

The proof is the Wilkie-style chain x_{n+1} = a + δ, with δ real and transcendental over the residue field. It was cold-read in C5 §2.

**Residues (Lemma B).** For τ = (τ_ℓ), with τ_ℓ ∈ Z_ℓ^N, put R_τ = { f ∈ P : f(τ_ℓ) ∈ Z_ℓ for all ℓ }. For every τ, R_τ is a discretely ordered ring and an integer part of RC(Frac P), so it is a model of IOpen by Shepherdson's criterion.

**Arithmetic (Lemma C).** Assume (*): every nonzero h ∈ Z[x⃗] has h(τ_ℓ) ≠ 0 for all ℓ, and h(τ_ℓ) is an ℓ-adic unit for all but finitely many ℓ. Put c(f) = Π ℓ^{v_ℓ(f(τ_ℓ))}, a positive rational, and an integer exactly when f ∈ R_τ. Then:
- R_τ is a UFD;
- its primes are ±p and ±π_g = ±g/c(g), for g primitive irreducible in Z[x⃗];
- π_{x_0^k − 2} > x_0^{k−1}, so the primes are cofinal.

**Freezing (Theorem 1.4).** Decide the primes ℓ one at a time.
- *Filler step.* At the least undecided q, pick τ_q mod q off the zero sets of the frozen polynomials. This is possible because their total degree is < q.
- *Fresh step.* For the next primitive irreducible t, pick a fresh odd prime ℓ larger than all decided primes and a point mod ℓ with t ≡ 0 and no earlier frozen u ≡ 0. A generic rational line and Schur's theorem give such ℓ. Lift to Z_ℓ with coordinates algebraically independent over Q, then freeze t, which means no later prime divides t(τ).
- The h-clauses of B4 are dropped, as C5 §4.4 shows they are redundant.

**No sum.** Let t be the later-frozen of the non-constant primes involved, with fresh prime ℓ. Then π_t has a coefficient with ℓ in the denominator. Every earlier π_u, every standard p, and 2 (ℓ odd) are ℓ-integral, so A + B ∉ Z[x⃗] unless B = −A.

## 3. What Lean checks (3 Dec 2026)

Lean 4 (v4.37.0-rc2) + Mathlib master; project at the repository root (3,323 lines, no `sorry`, no axioms beyond Lean's standard three). Build: `lake exe cache get && lake build`.

**Main theorem** `Failing.iopen_failing_model` (Failing/Order.lean): there is a real closed ordered field K ⊇ ι(ℚ[x⃗]) and residues τ such that M = R_τ
- satisfies (*);
- is discretely ordered: no m ∈ M has 0 < m < 1;
- is an integer part of K: every a ∈ K has m ∈ M with m ≤ a < m + 1. By Shepherdson's criterion this is M ⊨ IOpen. The criterion is cited, not formalised;
- has cofinal primes: every m ∈ M lies below some prime of M;
- for every k ∈ ℤ, 2x₀ + 2k is above every standard integer and is not a sum of two primes of M.

Also checked along the way:
- `prime_classify`: every prime of M is ±p or ±u, with u a unit-valued irreducible of ℚ[x⃗];
- `std_prime` and `unitVal_prime`: these are all prime;
- `M_no_sum`: if A + B ∈ ℤ[x⃗] for primes A, B, then both are standard or B = −A. This also rules out nonstandard primes at a nonzero standard distance.

**`#print axioms`** (updated 3 Dec): both `Failing.failing_model` and `Failing.iopen_failing_model` depend only on Lean's standard three (propext, Classical.choice, Quot.sound). **No named axioms remain.** Shepherdson's criterion is still cited, not formalised (see above).

Former axioms, now theorems:
- `padic_indep` (Construct.lean): ℚ_ℓ contains a countable family algebraically independent over ℚ. Proof: ℚ_ℓ has cardinality ≥ 𝔠, so a transcendence basis over ℚ cannot be countable; take ℕ of its elements and scale each into ℤ_ℓ by a power of ℓ.
- `fresh_point` (Fresh.lean): for T ∈ ℤ[x⃗] irreducible over ℚ and g not divisible by T, there are arbitrarily large primes ℓ and integer points a with ℓ ∣ T(a), ℓ ∤ g(a). Proof: Gauss's lemma and elimination give U·T + V·g = D ≠ 0 free of one variable; specialise the others; Schur's theorem (proved here) gives the primes.
- `skeleton`, B4 Lemma A (Failing/Skel/, ~1,340 lines). Mathlib has no real closures or Puiseux series, so K is built inside the hyperreals ℝ* = ℝ^ℕ/U:
  - ℝ* is real closed coordinatewise (Hyper.lean); K = ⋃ R_n, where R_n is the algebraic closure in ℝ* of ℚ(x₀..x_n), so K is real closed and algebraic over Frac(ι P).
  - x₀ = ω. At stage n = ⟨m, k⟩ the target a is the k-th element of R_m (each R_n is countable). If a is at infinite distance from A_n = ℚ[x₀..x_n], set x_{n+1} = a + δ; otherwise x_{n+1} = δ·ω. Here δ ∈ (0,1) is a real avoiding the roots of all nonzero real polynomials with coefficients in the residue set {st(y) : y ∈ R_n finite}, which is countable.
  - Residue lemma (Basic.lean): |Σ c_k δ^k| ≥ ε·max|c_k| for c_k ∈ R_n. With the Taylor expansion P(a + δb) = Σ (taylor a P)_k b^k δ^k (Step.lean), this gives Lemma A's valuation step: every nonconstant P ∈ A_n[t] is infinite at x_{n+1}, so A_{n+1} ∩ Fin = ℚ and x_{n+1} is transcendental. The δ·ω branch is a small simplification of B4: it needs no distance condition, because the top coefficient is already infinite.
  - "Bounded by a power of x₀": every nonzero element of every R_n is tame (ω^{-k} ≤ |y| ≤ ω^k). Tameness passes from R_n to R_n(x_{n+1}) by the same comparison, and to algebraic closures by Cauchy's root bound (Roots.lean).
  - The Skeleton field `algebraic` is now stated as "every a ∈ K is a root of a nonzero polynomial with coefficients in the subfield generated by ι(P)", i.e. K is algebraic over Frac(ι P). This is the form Shepherdson's criterion uses.

Everything else is proved in Lean: R_τ, (*), the freezing schedule (enumeration of irreducibles, fresh primes, Schwartz–Zippel fillers), the prime classification, the no-sum step, the integer-part property (with a CRT-free prime-by-prime shift), discreteness, and cofinality (via the prime X₁ − X₀^N, using a shear automorphism).

Not yet in Lean:
- that M is a UFD (existence of factorisations; only the primes are classified);
- the PID rung (B5 Thm 2);
- Shepherdson's criterion itself.
