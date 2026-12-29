module

public import Failing.Ford.Boundary.TypeIVar

@[expose] public section

/-!
# Theorem B at `k = 1`, given the non-squarefree residual

With `c = a - 1`, `|c| ≤ 1`, `0 < ν < 1`, `R(ν)` for `c` and Hooley's `H(1 - ν)` for `c`, the two
Type I sums of `boundary_pointwise` are `o(x)` (`typeIVar_tendsto` at the levels `ν` and `1 - ν`).
What remains is `∑_{n ≤ x, n not squarefree} |Λ_{n^ν}(n)|`, plus the prime powers `p^a`, `a ≥ 2`,
which carry `O(√x log² x)` of von Mangoldt mass. This file proves the theorem with the residual as a
hypothesis; `Failing.Ford.Boundary.Residual` proves the residual from the two named inputs.
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

theorem natLog_two_le (x : ℕ) : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have h := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
  have h' : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ x := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  push_cast at hl
  rw [Real.log_pow] at hl
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  nlinarith [Real.log_natCast_nonneg x, (Nat.cast_nonneg (Nat.log 2 x) : (0 : ℝ) ≤ _)]

/-- The prime powers `p^a`, `a ≥ 2`, carry `o(x)` of von Mangoldt mass. -/
theorem nonsqf_vonMangoldt_tendsto :
    Tendsto (fun x : ℕ => (∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), Λ n) / x)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_nat (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun x => div_nonneg
    (sum_nonneg fun n _ => vonMangoldt_nonneg) (Nat.cast_nonneg x)) ?_ hlim
  have hev := eventually_nat (eventually_logpow_le 2 (show (0 : ℝ) < 1 / 4 by norm_num) 3)
  filter_upwards [hev, eventually_ge_atTop 1] with x hx hx1
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx1
  have hb := nonsqf_mass_le 1 le_rfl x
  simp only [LK_one, Ico_self, sum_empty, zero_mul, zero_add, pow_one] at hb
  have hlx : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hsq : (Nat.sqrt x : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' x
  have hnl := natLog_two_le x
  rw [div_le_iff₀ hxr]
  have hx14 : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) ^ (-(1 / 4 : ℝ)) * x := by
    rw [← Real.rpow_add hxr, ← Real.rpow_add_one hxr.ne']; norm_num
  calc ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), Λ n
      ≤ Real.log x * ((Nat.sqrt x : ℝ) * (Nat.log 2 x + 1)) := hb
    _ ≤ (3 * (1 + Real.log x) ^ 2) * (x : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log x * (Nat.log 2 x + 1) ≤ 3 * (1 + Real.log x) ^ 2 := by nlinarith
        calc Real.log x * ((Nat.sqrt x : ℝ) * (Nat.log 2 x + 1))
            = (Real.log x * (Nat.log 2 x + 1)) * Nat.sqrt x := by ring
          _ ≤ (3 * (1 + Real.log x) ^ 2) * (x : ℝ) ^ (1 / 2 : ℝ) := by
              gcongr
    _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    _ = (x : ℝ) ^ (-(1 / 4 : ℝ)) * x := hx14

/-- The non-squarefree residual at level `θ`: `∑_{n ≤ x, μ(n) = 0} |Λ_{n^θ}(n)| = o(x)`. -/
def NonSqfResidual (θ : ℝ) : Prop :=
  Tendsto (fun x : ℕ => (∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), |LamV θ n|) / x)
    atTop (𝓝 0)

/-- **Theorem B at `k = 1`, given the residual**, under the weak forms of `R(ν)` and `H(1 - ν)`:
both level sums need only be `o(x / log x)`. -/
theorem ford_boundary_k1_weak_of_residual (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (ν : ℝ) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hR : LevelW c ν) (hH : LevelW (gmu c) (1 - ν)) (hN : NonSqfResidual ν) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, c n * Λ n) / x) atTop (𝓝 0) := by
  have hA := typeIVar_tendsto_of_levelW c hc ν hν0 hν1.le hR
  have hB := typeIVar_tendsto_of_levelW (gmu c) (abs_gmu_le c hc) (1 - ν) (by linarith)
    (by linarith) hH
  set E : ℕ → ℝ := fun n => if Squarefree n then 0 else c n * (LamV ν n - Λ n)
  have hE : Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, E n) / x) atTop (𝓝 0) := by
    have hsum := hN.add nonsqf_vonMangoldt_tendsto
    rw [add_zero] at hsum
    refine squeeze_zero_norm' (Eventually.of_forall fun x => ?_) hsum
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg x)
    rw [← sum_add_distrib]
    have hEf : ∑ n ∈ Ioc 0 x, E n = ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n),
        c n * (LamV ν n - Λ n) := by
      rw [sum_filter]; refine sum_congr rfl fun n _ => ?_
      simp only [E]; split_ifs <;> simp_all
    rw [hEf]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hc n)).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg vonMangoldt_nonneg]
  have hall := (hA.sub hB).sub hE
  rw [sub_zero, sub_zero] at hall
  refine hall.congr fun x => ?_
  rw [← sub_div, ← sub_div, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [boundary_pointwise c ν n]

/-- **Theorem B at `k = 1`, given the residual.** -/
theorem ford_boundary_k1_of_residual (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (ν : ℝ) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hR : LevelR c ν) (hH : HooleyH c (1 - ν)) (hN : NonSqfResidual ν) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, c n * Λ n) / x) atTop (𝓝 0) :=
  ford_boundary_k1_weak_of_residual c hc ν hν0 hν1 (levelW_of_levelR c ν hR)
    (levelW_of_levelR (gmu c) (1 - ν) hH) hN

end

end Failing.Ford
