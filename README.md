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

Lean 4 (v4.37.0-rc2) + Mathlib master; project at the repository root (1,996 lines, no `sorry`). Build: `lake exe cache get && lake build`.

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

**`#print axioms`** (updated 3 Dec, after proving the two lemma axioms): Lean's standard three (propext, Classical.choice, Quot.sound) plus one named axiom.
- `Failing.failing_model` (the ring R_τ, (*), freezing schedule, Goldbach failure) uses **no** named axioms.
- `Failing.iopen_failing_model` (adds the ordering, integer part, cofinal primes) uses only `skeleton`.

| Axiom | Content | Source |
|---|---|---|
| `skeleton` | B4 Lemma A: a real closed K ⊇ ℚ[x⃗], algebraic over it, with (a) finite elements of ℚ[x⃗] rational, (b) every element of K at finite distance from ℚ[x⃗], x₀ infinite, every element bounded by a power of x₀ | Wilkie-style chain in Puiseux series; cold-read C5 §2 |

Former axioms, now theorems:
- `padic_indep` (Construct.lean): ℚ_ℓ contains a countable family algebraically independent over ℚ. Proof: ℚ_ℓ has cardinality ≥ 𝔠, so a transcendence basis over ℚ cannot be countable; take ℕ of its elements and scale each into ℤ_ℓ by a power of ℓ (scaling variables by nonzero constants preserves independence).
- `fresh_point` (Fresh.lean): for T ∈ ℤ[x⃗] irreducible over ℚ and g not divisible by T, there are arbitrarily large primes ℓ and integer points a with ℓ ∣ T(a), ℓ ∤ g(a). Proof: isolate a variable x_j of T; by Gauss's lemma T stays irreducible over Frac(ℚ[other vars]) and does not divide g there, so U·T + V·g = D with D ≠ 0 free of x_j. Pick an integer point s with D(s) and the leading coefficient nonzero (via a polynomial-identity argument), so F(y) = T(s, y) is a nonconstant integer polynomial. Schur's theorem (proved here: F(a₀·B!·k)/a₀ ≡ 1 mod B!) gives primes ℓ beyond any bound dividing some F(k); once ℓ exceeds |N·D(s)|, ℓ cannot also divide g(s, k).

Everything else is proved in Lean: R_τ, (*), the freezing schedule (enumeration of irreducibles, fresh primes, Schwartz–Zippel fillers), the prime classification, the no-sum step, the integer-part property (with a CRT-free prime-by-prime shift), discreteness, and cofinality (via the prime X₁ − X₀^N, using a shear automorphism).

Not yet in Lean:
- that M is a UFD (existence of factorisations; only the primes are classified);
- the PID rung (B5 Thm 2);
- a proof of `skeleton` (the real closed field input), and Shepherdson's criterion itself.
