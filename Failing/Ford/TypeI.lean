module

public import Failing.Ford.NonSqf

@[expose] public section

/-!
# Type I sums by partial summation

For a sequence `|f| ≤ 1`, the Type I part `∑_{d ≤ D} μ(d) ∑_{n ≤ x, d | n} f(n) log^k(n/d)` is bounded
by the divisor-sum discrepancies `F_d(t) = ∑_{n ≤ t, d | n} f(n)`:

  `≤ (log x)^k ∑_{d ≤ D} |F_d(x)| + k (log x)^{k-1} ∑_{t ≤ x} (∑_{d ≤ D} |F_d(t)|) / t`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- Abel summation `∑_{n ≤ x} g(n) W(n) = G(x) W(x) - ∑_{1 ≤ t < x} G(t) (W(t+1) - W(t))`. -/
theorem abel_sum (g W : ℕ → ℝ) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, g n * W n = (∑ n ∈ Ioc 0 x, g n) * W x -
      ∑ t ∈ Ico 1 x, (∑ n ∈ Ioc 0 t, g n) * (W (t + 1) - W t) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, sum_Ioc_succ_top (Nat.zero_le _)]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    rw [sum_Ico_succ_top hx]
    ring

/-- The weight `W_d(t) = log^k(t/d)` for `t ≥ d`, `0` below. -/
def Wt (k d t : ℕ) : ℝ := if d ≤ t then Real.log ((t : ℝ) / d) ^ k else 0

theorem Wt_le (k d t : ℕ) (hd : 1 ≤ d) : |Wt k d t| ≤ Real.log t ^ k := by
  unfold Wt
  split_ifs with h
  · have ht : (1 : ℝ) ≤ t := by exact_mod_cast hd.trans h
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdt : (d : ℝ) ≤ t := by exact_mod_cast h
    have h1 : (1 : ℝ) ≤ (t : ℝ) / d := by rw [le_div_iff₀ (by linarith)]; linarith
    have h0 : 0 ≤ Real.log ((t : ℝ) / d) := Real.log_nonneg h1
    rw [abs_of_nonneg (pow_nonneg h0 _)]
    apply pow_le_pow_left₀ h0
    exact Real.log_le_log (by linarith) (div_le_self (by linarith) hd')
  · simp only [abs_zero]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rcases Nat.eq_zero_or_pos k with rfl | hk <;> simp [*]
    · exact pow_nonneg (Real.log_nonneg (by exact_mod_cast ht)) _

theorem Wt_incr (k d t x : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : 1 ≤ t) (htx : t + 1 ≤ x) :
    0 ≤ Wt k d (t + 1) - Wt k d t ∧
      Wt k d (t + 1) - Wt k d t ≤ k * Real.log x ^ (k - 1) / t := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx' : (t : ℝ) + 1 ≤ x := by exact_mod_cast htx
  have hrhs : 0 ≤ (k : ℝ) * Real.log x ^ (k - 1) / t :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_nonneg (by linarith)) _))
      (by linarith)
  unfold Wt
  by_cases h1 : d ≤ t
  · have h2 : d ≤ t + 1 := by omega
    rw [if_pos h2, if_pos h1]
    have hdt : (d : ℝ) ≤ t := by exact_mod_cast h1
    have hv : 0 ≤ Real.log ((t : ℝ) / d) := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have huv : Real.log ((t : ℝ) / d) ≤ Real.log (((t + 1 : ℕ) : ℝ) / d) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by linarith); push_cast; linarith
    refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hv huv _), ?_⟩
    refine (pow_sub_pow_le_mul _ _ hv huv k).trans ?_
    have hdiff : Real.log (((t + 1 : ℕ) : ℝ) / d) - Real.log ((t : ℝ) / d) ≤ 1 / t := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have : ((t + 1 : ℕ) : ℝ) / d / ((t : ℝ) / d) = 1 + 1 / t := by
        push_cast; field_simp
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / t by positivity)
      linarith
    have hlog : Real.log (((t + 1 : ℕ) : ℝ) / d) ≤ Real.log x := by
      apply Real.log_le_log (by positivity)
      calc ((t + 1 : ℕ) : ℝ) / d ≤ ((t + 1 : ℕ) : ℝ) := div_le_self (by positivity) hd'
        _ ≤ x := by push_cast; linarith
    have hpow : Real.log (((t + 1 : ℕ) : ℝ) / d) ^ (k - 1) ≤ Real.log x ^ (k - 1) :=
      pow_le_pow_left₀ (hv.trans huv) hlog _
    calc (k : ℝ) * Real.log (((t + 1 : ℕ) : ℝ) / d) ^ (k - 1) *
          (Real.log (((t + 1 : ℕ) : ℝ) / d) - Real.log ((t : ℝ) / d))
        ≤ (k : ℝ) * Real.log x ^ (k - 1) * (1 / t) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hdiff
            (sub_nonneg.mpr huv) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_nonneg (by linarith)) _))
      _ = _ := by ring
  · rw [if_neg h1]
    by_cases h2 : d ≤ t + 1
    · have hdt : d = t + 1 := by omega
      rw [if_pos h2, hdt]
      have : ((t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) = 1 := div_self (by positivity)
      rw [this, Real.log_one, zero_pow (by omega), sub_zero]
      exact ⟨le_rfl, hrhs⟩
    · rw [if_neg h2, sub_zero]; exact ⟨le_rfl, hrhs⟩

/-- Partial summation bound for one modulus `d`. -/
theorem typeI_one (f : ℕ → ℝ) (k d x : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    |∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n * Real.log ((n : ℝ) / d) ^ k| ≤
      Real.log x ^ k * |∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n| +
        k * Real.log x ^ (k - 1) *
          ∑ t ∈ Ioc 0 x, |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n| / t := by
  set g : ℕ → ℝ := fun n => if d ∣ n then f n else 0
  have hG : ∀ t, ∑ n ∈ Ioc 0 t, g n = ∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n := by
    intro t; rw [sum_filter]
  have hS : ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n * Real.log ((n : ℝ) / d) ^ k =
      ∑ n ∈ Ioc 0 x, g n * Wt k d n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    simp only [g, Wt]
    by_cases h1 : d ∣ n
    · rw [if_pos h1, if_pos h1, if_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 h1)]
    · rw [if_neg h1, if_neg h1, zero_mul]
  rw [hS, abel_sum, hG]
  have hx : 0 ≤ Real.log x ^ (k - 1) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rcases Nat.eq_zero_or_pos (k - 1) with h | h
      · rw [h]; norm_num
      · simp [zero_pow h.ne']
    · exact pow_nonneg (Real.log_nonneg (by exact_mod_cast hx)) _
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Wt_le k d x hd) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    calc ∑ t ∈ Ico 1 x, |(∑ n ∈ Ioc 0 t, g n) * (Wt k d (t + 1) - Wt k d t)|
        ≤ ∑ t ∈ Ico 1 x, (k * Real.log x ^ (k - 1)) *
            (|∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n| / t) := by
          refine sum_le_sum fun t ht => ?_
          have ht1 := (mem_Ico.mp ht).1
          have htx := (mem_Ico.mp ht).2
          obtain ⟨h0, h1⟩ := Wt_incr k d t x hk hd ht1 htx
          rw [abs_mul, abs_of_nonneg h0, hG, mul_comm]
          calc (Wt k d (t + 1) - Wt k d t) * |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n|
              ≤ (k * Real.log x ^ (k - 1) / t) * |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = _ := by ring
      _ ≤ ∑ t ∈ Ioc 0 x, (k * Real.log x ^ (k - 1)) *
            (|∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n| / t) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro t ht; simp only [mem_Ico, mem_Ioc] at ht ⊢; omega
          · intro t _ _
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hx) (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

/-- **Type I bound.** -/
theorem typeI_bound (f : ℕ → ℝ) (k x D : ℕ) (hk : 1 ≤ k) :
    |∑ d ∈ Ioc 0 D, (μ d : ℝ) *
        ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n * Real.log ((n : ℝ) / d) ^ k| ≤
      Real.log x ^ k * ∑ d ∈ Ioc 0 D, |∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n| +
        k * Real.log x ^ (k - 1) *
          ∑ t ∈ Ioc 0 x, (∑ d ∈ Ioc 0 D, |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n|) / t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Ioc 0 D, |(μ d : ℝ) *
        ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n * Real.log ((n : ℝ) / d) ^ k|
      ≤ ∑ d ∈ Ioc 0 D, (Real.log x ^ k * |∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n| +
        k * Real.log x ^ (k - 1) *
          ∑ t ∈ Ioc 0 x, |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), f n| / t) := by
        refine sum_le_sum fun d hd => ?_
        rw [abs_mul]
        have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        calc |(μ d : ℝ)| * |∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n * Real.log ((n : ℝ) / d) ^ k|
            ≤ 1 * |∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), f n * Real.log ((n : ℝ) / d) ^ k| :=
              mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact typeI_one f k d x hk (mem_Ioc.mp hd).1
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
        congr 2
        refine sum_congr rfl fun t _ => ?_
        rw [sum_div]

end

end Failing.Ford
