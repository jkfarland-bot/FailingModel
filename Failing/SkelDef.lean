module

public import Failing.NoSum

@[expose] public section

/-!
# The skeleton data of B4 Lemma A

A real closed ordered field `K ⊇ ι(ℚ[x⃗])`, algebraic over the fraction field of `ι(ℚ[x⃗])`, in which
(a) the finite elements of `ι(P)` are rational, (b) every element is at finite distance from `ι(P)`,
`x₀` is infinite, and every element of `P` is bounded by a power of `x₀`.
-/

open MvPolynomial

namespace Failing

/-- Semantic real closedness of an ordered field. -/
structure RealClosedData (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop where
  sqrt : ∀ x : K, 0 ≤ x → ∃ y, y * y = x
  odd_root : ∀ p : Polynomial K, Odd p.natDegree → ∃ x, p.eval x = 0

/-- The skeleton data of B4 Lemma A. -/
structure Skeleton (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ι : P →+* K) :
    Prop where
  inj : Function.Injective ι
  rc : RealClosedData K
  /-- `K` is algebraic over the fraction field of `ι(P)`. -/
  algebraic : ∀ a : K, ∃ p : Polynomial K, p ≠ 0 ∧ p.eval a = 0 ∧
    ∀ i, p.coeff i ∈ Subfield.closure (Set.range ι)
  fin_rat : ∀ f : P, (∃ n : ℕ, |ι f| ≤ n) → ∃ q : ℚ, f = C q
  dense : ∀ a : K, ∃ f : P, ∃ n : ℕ, |a - ι f| ≤ n
  x0_inf : ∀ n : ℕ, (n : K) < ι (X 0)
  bound : ∀ f : P, ∃ k : ℕ, |ι f| ≤ ι (X 0) ^ k

end Failing
