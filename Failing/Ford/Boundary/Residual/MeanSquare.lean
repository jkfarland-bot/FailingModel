module

public import Failing.Ford.Boundary.Residual.Pointwise

@[expose] public section

/-!
# Lemma N: the two named inputs, and the mean square of `M_t`

* `DITBounded` (Dress–Iwaniec–Tenenbaum, J. reine angew. Math. 340 (1983)):
  `Σ_{d₁, d₂ ≤ y} μ(d₁) μ(d₂) / [d₁, d₂]` is bounded above uniformly in `y`.
* `DivisorWindow` (Tenenbaum 1984; Ford, Ann. of Math. 168 (2008), Theorem 1): for fixed `Z ≥ 2`
  the integers `n ≤ N` with a divisor in `(y, Zy]` have density `→ 0` as `y → ∞`, uniformly in
  `N ≥ (Zy)²`.

From `DITBounded`, `Σ_{K₁ < k ≤ K₂} M_t(k)² ≤ C₀ (K₂ - K₁) + t²`.
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- **Dress–Iwaniec–Tenenbaum (1983).** -/
def DITBounded : Prop :=
  ∃ C0 : ℝ, ∀ y : ℕ,
    ∑ d1 ∈ Ioc 0 y, ∑ d2 ∈ Ioc 0 y, (μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ) ≤ C0

/-- **Divisors in a window** (Tenenbaum 1984; Ford 2008). -/
def DivisorWindow : Prop :=
  ∀ Z : ℕ, 2 ≤ Z → ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ y N : ℕ, Y ≤ y → (Z * y) ^ 2 ≤ N →
    (#((Ioc 0 N).filter (fun n => ∃ d ∈ n.divisors, y < d ∧ d ≤ Z * y)) : ℝ) ≤ ε * N

theorem sum_dvd_Ioc (l K : ℕ) :
    ∑ k ∈ Ioc 0 K, (if l ∣ k then (1 : ℝ) else 0) = ((K / l : ℕ) : ℝ) := by
  rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

theorem sum_dvd_Ioc' (l : ℕ) {K1 K2 : ℕ} (hK : K1 ≤ K2) :
    ∑ k ∈ Ioc K1 K2, (if l ∣ k then (1 : ℝ) else 0) = ((K2 / l : ℕ) : ℝ) - ((K1 / l : ℕ) : ℝ) := by
  rw [← sum_dvd_Ioc, ← sum_dvd_Ioc, ← sum_Ioc_consecutive _ (Nat.zero_le K1) hK]; ring

theorem div_cast_bounds (K l : ℕ) (hl : 0 < l) :
    (K : ℝ) / l - 1 < ((K / l : ℕ) : ℝ) ∧ ((K / l : ℕ) : ℝ) ≤ (K : ℝ) / l := by
  have h := Nat.floor_div_eq_div (K := ℝ) K l
  rw [← h]
  exact ⟨Nat.sub_one_lt_floor _, Nat.floor_le (by positivity)⟩

/-- **Mean square of `M_t`** from `DITBounded`. -/
theorem Mpart_sq_sum_le {C0 : ℝ}
    (hC : ∀ y : ℕ, ∑ d1 ∈ Ioc 0 y, ∑ d2 ∈ Ioc 0 y, (μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ) ≤ C0)
    (t : ℕ) {K1 K2 : ℕ} (hK : K1 ≤ K2) :
    ∑ k ∈ Ioc K1 K2, Mpart t k ^ 2 ≤ C0 * ((K2 : ℝ) - K1) + (t : ℝ) ^ 2 := by
  have hsq : ∀ k, Mpart t k ^ 2 = ∑ d1 ∈ Ioc 0 t, ∑ d2 ∈ Ioc 0 t,
      (μ d1 * μ d2 : ℝ) * (if Nat.lcm d1 d2 ∣ k then 1 else 0) := by
    intro k
    unfold Mpart
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun d1 _ => sum_congr rfl fun d2 _ => ?_
    by_cases h1 : d1 ∣ k <;> by_cases h2 : d2 ∣ k <;> simp [h1, h2, Nat.lcm_dvd_iff]
  simp_rw [hsq]
  rw [sum_comm]
  simp_rw [sum_comm (s := Ioc K1 K2) (t := Ioc 0 t), ← mul_sum, sum_dvd_Ioc' _ hK]
  have hKr : (0 : ℝ) ≤ (K2 : ℝ) - K1 := by
    have : (K1 : ℝ) ≤ K2 := by exact_mod_cast hK
    linarith
  have hterm : ∀ d1 ∈ Ioc 0 t, ∀ d2 ∈ Ioc 0 t,
      (μ d1 * μ d2 : ℝ) * (((K2 / Nat.lcm d1 d2 : ℕ) : ℝ) - ((K1 / Nat.lcm d1 d2 : ℕ) : ℝ)) ≤
        ((K2 : ℝ) - K1) * ((μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ)) + 1 := by
    intro d1 hd1 d2 hd2
    have hl : 0 < Nat.lcm d1 d2 :=
      Nat.lcm_pos (mem_Ioc.1 hd1).1 (mem_Ioc.1 hd2).1
    have hlr : (0 : ℝ) < (Nat.lcm d1 d2 : ℕ) := by exact_mod_cast hl
    obtain ⟨a1, a2⟩ := div_cast_bounds K2 _ hl
    obtain ⟨b1, b2⟩ := div_cast_bounds K1 _ hl
    set e := ((K2 / Nat.lcm d1 d2 : ℕ) : ℝ) - ((K1 / Nat.lcm d1 d2 : ℕ) : ℝ) -
      ((K2 : ℝ) - K1) / (Nat.lcm d1 d2 : ℕ) with he
    have hdiv : ((K2 : ℝ) - K1) / (Nat.lcm d1 d2 : ℕ) =
        (K2 : ℝ) / (Nat.lcm d1 d2 : ℕ) - (K1 : ℝ) / (Nat.lcm d1 d2 : ℕ) := sub_div _ _ _
    have he1 : |e| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hmu : |(μ d1 * μ d2 : ℝ)| ≤ 1 := by
      rw [abs_mul]
      calc |(μ d1 : ℝ)| * |(μ d2 : ℝ)| ≤ 1 * 1 :=
            mul_le_mul (abs_moebius_le d1) (abs_moebius_le d2) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsplit : (μ d1 * μ d2 : ℝ) * (((K2 / Nat.lcm d1 d2 : ℕ) : ℝ) -
        ((K1 / Nat.lcm d1 d2 : ℕ) : ℝ)) = ((K2 : ℝ) - K1) * ((μ d1 * μ d2 : ℝ) /
        (Nat.lcm d1 d2 : ℕ)) + (μ d1 * μ d2 : ℝ) * e := by
      rw [he]; field_simp; ring
    rw [hsplit]
    have : (μ d1 * μ d2 : ℝ) * e ≤ 1 := by
      calc (μ d1 * μ d2 : ℝ) * e ≤ |(μ d1 * μ d2 : ℝ) * e| := le_abs_self _
        _ = |(μ d1 * μ d2 : ℝ)| * |e| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hmu he1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith
  calc ∑ d1 ∈ Ioc 0 t, ∑ d2 ∈ Ioc 0 t, (μ d1 * μ d2 : ℝ) *
        (((K2 / Nat.lcm d1 d2 : ℕ) : ℝ) - ((K1 / Nat.lcm d1 d2 : ℕ) : ℝ))
      ≤ ∑ d1 ∈ Ioc 0 t, ∑ d2 ∈ Ioc 0 t,
          (((K2 : ℝ) - K1) * ((μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ)) + 1) :=
        sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => hterm d1 hd1 d2 hd2
    _ = ((K2 : ℝ) - K1) * ∑ d1 ∈ Ioc 0 t, ∑ d2 ∈ Ioc 0 t, (μ d1 * μ d2 : ℝ) /
          (Nat.lcm d1 d2 : ℕ) + (t : ℝ) ^ 2 := by
        simp only [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, mul_sum,
          Nat.sub_zero]
        ring
    _ ≤ ((K2 : ℝ) - K1) * C0 + (t : ℝ) ^ 2 := by gcongr; exact hC t
    _ = C0 * ((K2 : ℝ) - K1) + (t : ℝ) ^ 2 := by ring

end

end Failing.Ford
