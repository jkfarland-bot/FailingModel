/-
# TW (i), Möbius form: `T_M(s) = Σ_{e | M} μ(e) χ₋₄(e) / (2 cosh(e s))`
-/
import RieszSignLaws.TW
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace RieszSignLaws

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  rw [Nat.mul_mod]
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize m % 4 = a at *
  generalize n % 4 = b at *
  interval_cases a <;> interval_cases b <;> simp

lemma sum_divisors_moebius (n : ℕ) : ∑ e ∈ n.divisors, (μ e : ℤ) = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

lemma tM_eq_sum (M : ℕ) (hM : M ≠ 0) (d : ℕ) :
    (tM M d : ℝ) = ∑ e ∈ M.divisors, if e ∣ d then (μ e : ℝ) * chi4 d else 0 := by
  rw [← sum_filter, ← sum_mul]
  have hfil : M.divisors.filter (· ∣ d) = (Nat.gcd d M).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h2, h1⟩, Nat.gcd_ne_zero_right hM⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h2, hM⟩, h1⟩
  rw [hfil]
  have := sum_divisors_moebius (Nat.gcd d M)
  have hc : ((∑ e ∈ (Nat.gcd d M).divisors, (μ e : ℝ))) =
      ((∑ e ∈ (Nat.gcd d M).divisors, (μ e : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hc, this, tM]
  by_cases h : Nat.Coprime d M
  · simp [h]
  · simp [h]

lemma abs_tM_le (M d : ℕ) : |(tM M d : ℝ)| ≤ 1 := by
  unfold tM; split_ifs
  · exact abs_chi4_le d
  · simp

lemma summable_exp_neg_nat {s : ℝ} (hs : 0 < s) : Summable fun d : ℕ => Real.exp (-(s * d)) := by
  simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 hs)

lemma TM_one_eq_sum (u : ℝ) : TM 1 u = ∑' j, (chi4 j : ℝ) * Real.exp (-(u * j)) := by
  unfold TM tM; congr 1; funext j; simp

/-- **TW (i), Möbius form.** For `M ≥ 1` and `s > 0`,
`T_M(s) = Σ_{e | M} μ(e) χ₋₄(e) / (2 cosh(e s))`. -/
theorem TM_mobius (M : ℕ) (hM : M ≠ 0) {s : ℝ} (hs : 0 < s) :
    TM M s = ∑ e ∈ M.divisors, (μ e : ℝ) * chi4 e / (2 * Real.cosh (e * s)) := by
  set g : ℕ → ℕ → ℝ := fun e d =>
    if e ∣ d then (μ e : ℝ) * chi4 d * Real.exp (-(s * d)) else 0 with hg
  have hT : TM M s = ∑' d, ∑ e ∈ M.divisors, g e d := by
    unfold TM
    congr 1; funext d
    rw [tM_eq_sum M hM d, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    simp only [hg]; split_ifs <;> simp
  have hsum : ∀ e ∈ M.divisors, Summable (g e) := by
    intro e _
    refine Summable.of_norm_bounded (summable_exp_neg_nat hs) fun d => ?_
    simp only [hg]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 := abs_chi4_le d
      have h3 := Real.exp_pos (-(s * d))
      calc |(μ e : ℝ)| * |(chi4 d : ℝ)| * Real.exp (-(s * d)) ≤ 1 * 1 * Real.exp (-(s * d)) := by
            gcongr
        _ = _ := by ring
    · simpa using (Real.exp_pos _).le
  rw [hT, Summable.tsum_finsetSum hsum]
  refine sum_congr rfl fun e he => ?_
  have hepos : 0 < e := Nat.pos_of_mem_divisors he
  have hinj : Function.Injective (fun j : ℕ => e * j) := fun a b h => by
    simpa [hepos.ne'] using h
  have hsupp : Function.support (g e) ⊆ Set.range (fun j : ℕ => e * j) := by
    intro d hd
    simp only [Function.mem_support, hg] at hd
    split_ifs at hd with h
    · obtain ⟨j, rfl⟩ := h; exact ⟨j, rfl⟩
    · exact absurd rfl hd
  rw [← hinj.tsum_eq hsupp]
  have hes : 0 < (e : ℝ) * s := by positivity
  rw [div_eq_mul_one_div, ← TM_one_cosh hes, TM_one_eq_sum, ← tsum_mul_left]
  congr 1; funext j
  simp only [hg, dvd_mul_right, ite_true, chi4_mul]
  push_cast
  ring_nf

end RieszSignLaws
