module

public import PrimeNumberTheoremAnd.Consequences
public import Failing.Ford.Theorem

@[expose] public section

/-!
# Ford's open case at `k = 1`, in Ford's own form

Combining `ford_positive` (Mathlib only) with the prime number theorem `WeakPNT` of the
PrimeNumberTheoremAnd project: if `0 ≤ a_n ≤ 2` (i.e. `|a_n - 1| ≤ 1`) satisfies `R(ν)` and `H(α)`
(for `c_n = a_n - 1`) with `α + ν > 1`, then `∑_{n ≤ x} a_n Λ(n) ~ x`.
-/

open Finset Filter Topology

namespace Failing.Ford

theorem sum_Ioc_vonMangoldt_eq (x : ℕ) :
    ∑ n ∈ Ioc 0 x, ArithmeticFunction.vonMangoldt n =
      cumsum (fun n => ArithmeticFunction.vonMangoldt n) (x + 1) := by
  unfold cumsum
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos x)]
  have : Finset.Ico (0 + 1) (x + 1) = Ioc 0 x := by ext; simp; omega
  simp [this]

theorem psi_div_tendsto :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, ArithmeticFunction.vonMangoldt n) / x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℕ => cumsum (fun n => ArithmeticFunction.vonMangoldt n) (x + 1) /
      ((x + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
    WeakPNT.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun x : ℕ => ((x + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℕ => 1 + 1 / (x : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    push_cast; field_simp
  have := h1.mul h2
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx' : ((x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sum_Ioc_vonMangoldt_eq]
  field_simp

/-- **Ford's open case, `k = 1`.** -/
theorem ford_positive_k1 (a : ℕ → ℝ) (ha : ∀ n, |a n - 1| ≤ 1) (ν α : ℝ) (hν : ν ≤ 1)
    (hα : α ≤ 1) (hαν : 1 < α + ν) (hR : LevelR (fun n => a n - 1) ν)
    (hH : HooleyH (fun n => a n - 1) α) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, a n * ArithmeticFunction.vonMangoldt n) / x)
      atTop (𝓝 1) := by
  obtain ⟨C, x0, hb⟩ := ford_positive (fun n => a n - 1) ha ν α hν hα hαν hR hH 1 le_rfl
  have hrem : Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, (a n - 1) * ArithmeticFunction.vonMangoldt n) / x)
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℕ => |C| / (1 + Real.log x)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℕ => 1 + Real.log x) atTop atTop :=
        tendsto_atTop_add_const_left _ 1
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact this.const_div_atTop _
    refine squeeze_zero_norm' ?_ hlog
    filter_upwards [eventually_ge_atTop (max x0 1)] with x hx
    have hx1 : 1 ≤ x := le_of_max_le_right hx
    have hxr : (0 : ℝ) < x := by exact_mod_cast hx1
    have hL : 0 < 1 + Real.log x := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast hx1)]
    have h := hb x (le_of_max_le_left hx)
    simp only [LK_one] at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxr, div_le_iff₀ hxr]
    have e : C * x * (1 + Real.log x) ^ 1 / (1 + Real.log x) ^ 2 = C / (1 + Real.log x) * x := by
      field_simp
    calc _ ≤ C * x * (1 + Real.log x) ^ 1 / (1 + Real.log x) ^ 2 := h
      _ = C / (1 + Real.log x) * x := e
      _ ≤ |C| / (1 + Real.log x) * x := by gcongr; exact le_abs_self C
  have := psi_div_tendsto.add hrem
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun x => ?_)
  simp only
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => by ring

end Failing.Ford
