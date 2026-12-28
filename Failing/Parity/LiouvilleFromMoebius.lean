module

public import Mathlib
public import Failing.Parity.Extensions

@[expose] public section

/-!
# PNT for the Liouville function from PNT for the Möbius function

Landau's elementary step `∑_{n ≤ y} μ(n) = o(y) ⟹ ∑_{n ≤ y} λ(n) = o(y)`, through the identity
`λ = μ ∗ 1_□`, where `1_□` is the indicator of the nonzero squares:

  `L(y) = ∑_{k ≤ √y} M(⌊y / k²⌋)`.

This file imports Mathlib only. The Möbius input `MoebiusPNT` is discharged in the separate
library `FailingPNT` from `mu_pnt` of the PrimeNumberTheoremAnd project.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.Omega

namespace Failing.Parity

noncomputable section

/-! ## 1. The square indicator `λ ∗ ζ` -/

/-- `λ ∗ ζ`, which is the indicator of the nonzero squares (`sqInd_apply`). -/
def sqInd : ArithmeticFunction ℤ := liouville * (ζ : ArithmeticFunction ℤ)

theorem isMultiplicative_sqInd : sqInd.IsMultiplicative :=
  isMultiplicative_liouville.mul isMultiplicative_zeta.natCast

theorem sum_neg_one_pow_range (k : ℕ) :
    ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ i) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have h' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using h
      simp [h, h', h.neg_one_pow, pow_succ]
    · have h' : Even (k + 1) := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using h
      have hne : ¬ Even k := Nat.not_even_iff_odd.mpr h
      simp [hne, h', h.neg_one_pow, pow_succ]

theorem sqInd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sqInd (p ^ k) = if Even k then 1 else 0 := by
  rw [sqInd, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, ← sum_neg_one_pow_range k]
  refine sum_congr rfl fun i _ => ?_
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

/-- `λ ∗ ζ` is the indicator of the nonzero squares. -/
theorem sqInd_apply {n : ℕ} (hn : n ≠ 0) : sqInd n = if IsSquare n then 1 else 0 := by
  rw [isMultiplicative_sqInd.multiplicative_factorization sqInd hn, Finsupp.prod]
  rw [prod_congr rfl fun p hp => sqInd_prime_pow
    (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) (n.factorization p)]
  rw [prod_boole]
  congr 1
  apply propext
  rw [Nat.isSquare_iff_even_factorization]
  constructor
  · intro h p hp
    by_cases hs : p ∈ n.factorization.support
    · exact h p hs
    · rw [Finsupp.notMem_support_iff.mp hs]; exact Even.zero
  · intro h p hs
    exact h p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hs))

theorem abs_sqInd_le (n : ℕ) : |(sqInd n : ℝ)| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [sqInd_apply hn]; split_ifs <;> simp

theorem sqInd_eq_zero {n : ℕ} (h : ¬ IsSquare n) : sqInd n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [sqInd_apply hn]; simp [h]

/-- `μ ∗ (λ ∗ ζ) = λ`. -/
theorem sqInd_mul_moebius : sqInd * (μ : ArithmeticFunction ℤ) = liouville := by
  rw [sqInd, mul_assoc]
  have := (coe_zeta_mul_coe_moebius : ((ζ : ArithmeticFunction ℤ) * (μ : ArithmeticFunction ℤ)) = 1)
  simp only [intCoe_int] at this
  rw [this, mul_one]

/-! ## 2. The Mertens function and the identity `L(y) = ∑_{k ≤ √y} M(⌊y/k²⌋)` -/

/-- Mertens' function `M(y) = ∑_{1 ≤ m ≤ y} μ(m)`. -/
def Mert (y : ℕ) : ℝ := ∑ m ∈ Icc 1 y, ((μ m : ℤ) : ℝ)

theorem abs_Mert_le (y : ℕ) : |Mert y| ≤ y := by
  unfold Mert
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Icc 1 y, |((μ m : ℤ) : ℝ)| ≤ ∑ _m ∈ Icc 1 y, (1 : ℝ) :=
        sum_le_sum fun m _ => by
          have := abs_moebius_le_one (n := m)
          exact_mod_cast this
    _ = y := by simp

theorem L_eq_sum_sqInd (y : ℕ) : L y = ∑ n ∈ Ioc 0 y, (sqInd n : ℝ) * Mert (y / n) := by
  have hI : ∀ z : ℕ, Icc 1 z = Ioc 0 z := fun z => by ext; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  have key := sum_Ioc_mul_eq_sum_sum sqInd (μ : ArithmeticFunction ℤ) y
  rw [sqInd_mul_moebius] at key
  unfold L Mert lam
  rw [hI]
  have := congrArg (fun z : ℤ => (z : ℝ)) key
  simp only [Int.cast_sum, Int.cast_mul] at this
  rw [this]
  refine sum_congr rfl fun n _ => ?_
  rw [hI]

/-! ## 3. Landau's step -/

/-- PNT for `μ` in effective form: `|M(y)| ≤ ε y` for `y ≥ y₀`. -/
def PNTMoebius (ε : ℝ) (y₀ : ℕ) : Prop := ∀ y : ℕ, y₀ ≤ y → |Mert y| ≤ ε * y

/-- The prime number theorem for the Möbius function: `M(y) = o(y)`. -/
def MoebiusPNT : Prop := ∀ ε > 0, ∃ y₀ : ℕ, PNTMoebius ε y₀

theorem squares_Ioc (y : ℕ) :
    (Ioc 0 y).filter IsSquare = (Ioc 0 (Nat.sqrt y)).image (fun k => k * k) := by
  ext n
  simp only [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨h0, hy⟩, ⟨k, rfl⟩⟩
    refine ⟨k, ⟨Nat.pos_of_ne_zero ?_, Nat.le_sqrt.mpr hy⟩, rfl⟩
    rintro rfl; simp at h0
  · rintro ⟨k, ⟨hk, hks⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hk hk, Nat.le_sqrt.mp hks⟩, ⟨k, rfl⟩⟩

/-- Quantitative Landau step: `|L(y)| ≤ 2 ε y + y₀ √y`. -/
theorem abs_L_le_of_PNTMoebius {ε : ℝ} (hε : 0 ≤ ε) {y₀ : ℕ} (h : PNTMoebius ε y₀) (y : ℕ) :
    |L y| ≤ 2 * ε * y + y₀ * Nat.sqrt y := by
  -- each term: `|M(z)| ≤ ε z + y₀`
  have hM : ∀ z : ℕ, |Mert z| ≤ ε * z + y₀ := by
    intro z
    by_cases hz : y₀ ≤ z
    · have := h z hz; have : (0 : ℝ) ≤ y₀ := Nat.cast_nonneg _; linarith
    · have := abs_Mert_le z
      have : (z : ℝ) ≤ y₀ := by exact_mod_cast (not_le.mp hz).le
      have : 0 ≤ ε * z := mul_nonneg hε (Nat.cast_nonneg _)
      linarith
  rw [L_eq_sum_sqInd]
  calc |∑ n ∈ Ioc 0 y, (sqInd n : ℝ) * Mert (y / n)|
      ≤ ∑ n ∈ Ioc 0 y, |(sqInd n : ℝ) * Mert (y / n)| := abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ (Ioc 0 y).filter IsSquare, |(sqInd n : ℝ) * Mert (y / n)| := by
        rw [sum_filter]; refine sum_congr rfl fun n _ => ?_
        split_ifs with hs
        · rfl
        · simp [sqInd_eq_zero hs]
    _ ≤ ∑ n ∈ (Ioc 0 y).filter IsSquare, (ε * ((y / n : ℕ) : ℝ) + y₀) := by
        refine sum_le_sum fun n _ => ?_
        rw [abs_mul]
        calc |(sqInd n : ℝ)| * |Mert (y / n)| ≤ 1 * |Mert (y / n)| :=
              mul_le_mul_of_nonneg_right (abs_sqInd_le n) (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hM _
    _ = ∑ k ∈ Ioc 0 (Nat.sqrt y), (ε * ((y / (k * k) : ℕ) : ℝ) + y₀) := by
        rw [squares_Ioc, sum_image]
        intro a _ b _ hab
        exact Nat.mul_self_inj.mp hab
    _ ≤ ∑ k ∈ Ioc 0 (Nat.sqrt y), (ε * y * ((k : ℝ) ^ 2)⁻¹ + y₀) := by
        refine sum_le_sum fun k hk => ?_
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Ioc.mp hk).1
        have : ((y / (k * k) : ℕ) : ℝ) ≤ (y : ℝ) / ((k : ℝ) * k) := by
          have := Nat.cast_div_le (α := ℝ) (m := y) (n := k * k); simpa using this
        have : ε * ((y / (k * k) : ℕ) : ℝ) ≤ ε * ((y : ℝ) / ((k : ℝ) * k)) :=
          mul_le_mul_of_nonneg_left this hε
        have e1 : (y : ℝ) / ((k : ℝ) * k) = y * ((k : ℝ) ^ 2)⁻¹ := by rw [sq, div_eq_mul_inv]
        rw [e1] at this
        linarith
    _ = ε * y * ∑ k ∈ Ioo 0 (Nat.sqrt y + 1), ((k : ℝ) ^ 2)⁻¹ + y₀ * Nat.sqrt y := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have : Ioc 0 (Nat.sqrt y) = Ioo 0 (Nat.sqrt y + 1) := by
          ext; simp [Nat.lt_succ_iff_lt_or_eq, Nat.lt_add_one_iff]
        rw [this, Nat.sub_zero]; ring
    _ ≤ ε * y * 2 + y₀ * Nat.sqrt y := by
        have h2 := sum_Ioo_inv_sq_le (α := ℝ) 0 (Nat.sqrt y + 1)
        norm_num at h2
        have : 0 ≤ ε * y := mul_nonneg hε (Nat.cast_nonneg _)
        nlinarith
    _ = 2 * ε * y + y₀ * Nat.sqrt y := by ring

/-- **Landau.** PNT for `μ` implies PNT for `λ`. -/
theorem liouvillePNT_of_moebiusPNT (h : MoebiusPNT) : LiouvillePNT := by
  intro ε hε
  obtain ⟨y₀, hy₀⟩ := h (ε / 4) (by positivity)
  -- `T ≥ 2 y₀ / ε`; for `y ≥ T²` we have `√y ≥ T`
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * y₀ / ε)
  refine ⟨T * T, fun y hy => ?_⟩
  have hb := abs_L_le_of_PNTMoebius (by positivity) hy₀ y
  have hs : T ≤ Nat.sqrt y := Nat.le_sqrt.mpr hy
  have hsq : (Nat.sqrt y : ℝ) * Nat.sqrt y ≤ y := by exact_mod_cast Nat.sqrt_le y
  have hTs : 2 * y₀ / ε ≤ Nat.sqrt y := hT.trans (by exact_mod_cast hs)
  have h1 : (y₀ : ℝ) * Nat.sqrt y ≤ ε / 2 * y := by
    have h2y : 2 * (y₀ : ℝ) ≤ ε * Nat.sqrt y := by
      rw [div_le_iff₀ hε] at hTs; linarith
    have hs0 : (0 : ℝ) ≤ Nat.sqrt y := Nat.cast_nonneg _
    nlinarith
  linarith

end

end Failing.Parity
