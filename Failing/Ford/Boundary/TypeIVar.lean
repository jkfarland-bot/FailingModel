module

public import Failing.Ford.Boundary.Identity

@[expose] public section

/-!
# Type I sums at a variable level

If `|g| ≤ 1` has level of distribution `θ ∈ (0, 1]` in the sense of `LevelR g θ`, then
`∑_{n ≤ x} g(n) Λ_{n^θ}(n) = o(x)`. The cutoff `d ≤ n^θ` moves with `n`, but the weight
`max(θ log n - log d, 0)` vanishes at the cutoff, so Abel summation in `n` costs only the divisor
sums `∑_{n ≤ t, d ∣ n} g(n)` with `d < (t + 1)^θ ≤ t^θ + 1`: the range of `R(θ)` at height `t` and one
more modulus.
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- The weight `W_d(t) = max(θ log t - log d, 0)`. -/
def Wv (θ : ℝ) (d t : ℕ) : ℝ := max (θ * Real.log t - Real.log d) 0

theorem Wv_nonneg (θ : ℝ) (d t : ℕ) : 0 ≤ Wv θ d t := le_max_right _ _

theorem Wv_le (θ : ℝ) {d : ℕ} (hd : 1 ≤ d) (hθ : 0 ≤ θ) (t : ℕ) : Wv θ d t ≤ θ * Real.log t := by
  have h1 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have h2 : 0 ≤ θ * Real.log t := mul_nonneg hθ (Real.log_natCast_nonneg t)
  exact max_le (by linarith) h2

theorem le_floor_of_Wv_ne_zero (θ : ℝ) {d t : ℕ} (hd : 1 ≤ d) (h : Wv θ d t ≠ 0) :
    d ≤ ⌊(t : ℝ) ^ θ⌋₊ := by
  unfold Wv at h
  have hpos : 0 < θ * Real.log t - Real.log d := by
    by_contra hc; push Not at hc; exact h (max_eq_right hc)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp at hpos; linarith [Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)]
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  apply Nat.le_floor
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.log_le_log_iff hd' (Real.rpow_pos_of_pos ht' θ), Real.log_rpow ht']
  linarith

theorem Wv_mono (θ : ℝ) (hθ : 0 ≤ θ) (d : ℕ) {s t : ℕ} (hst : s ≤ t) : Wv θ d s ≤ Wv θ d t := by
  unfold Wv
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : θ * Real.log ((0 : ℕ) : ℝ) = 0 := by simp
    rw [this]
    exact max_le_max (by linarith [mul_nonneg hθ (Real.log_natCast_nonneg t)]) le_rfl
  have h : Real.log s ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hst)
  exact max_le_max (by nlinarith) le_rfl

theorem Wv_incr_le (θ : ℝ) (hθ : 0 ≤ θ) (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    Wv θ d (t + 1) - Wv θ d t ≤ θ / t := by
  unfold Wv
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : Real.log ((t + 1 : ℕ) : ℝ) - Real.log t ≤ 1 / t := by
    rw [← Real.log_div (by positivity) ht'.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((t + 1 : ℕ) : ℝ) / t by positivity)
    have e : ((t + 1 : ℕ) : ℝ) / t - 1 = 1 / t := by push_cast; field_simp; ring
    linarith
  have key : max (θ * Real.log ((t + 1 : ℕ) : ℝ) - Real.log d) 0 -
      max (θ * Real.log t - Real.log d) 0 ≤
      (θ * Real.log ((t + 1 : ℕ) : ℝ) - Real.log d) - (θ * Real.log t - Real.log d) := by
    have hmono : θ * Real.log t - Real.log d ≤ θ * Real.log ((t + 1 : ℕ) : ℝ) - Real.log d := by
      have : Real.log t ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
        Real.log_le_log ht' (by push_cast; linarith)
      nlinarith
    rcases le_total (θ * Real.log t - Real.log d) 0 with h | h
    · rw [max_eq_right h]
      rcases le_total (θ * Real.log ((t + 1 : ℕ) : ℝ) - Real.log d) 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
    · rw [max_eq_left h, max_eq_left (h.trans hmono)]
  calc _ ≤ (θ * Real.log ((t + 1 : ℕ) : ℝ) - Real.log d) - (θ * Real.log t - Real.log d) := key
    _ = θ * (Real.log ((t + 1 : ℕ) : ℝ) - Real.log t) := by ring
    _ ≤ θ * (1 / t) := mul_le_mul_of_nonneg_left hlog hθ
    _ = θ / t := by ring

theorem floor_succ_rpow_le (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t : ℕ) :
    ⌊((t + 1 : ℕ) : ℝ) ^ θ⌋₊ ≤ ⌊(t : ℝ) ^ θ⌋₊ + 1 := by
  have h : ((t + 1 : ℕ) : ℝ) ^ θ ≤ (t : ℝ) ^ θ + 1 := by
    have := Real.rpow_add_le_add_rpow (Nat.cast_nonneg t) zero_le_one hθ0 hθ1
    rw [Real.one_rpow] at this; push_cast; exact this
  calc ⌊((t + 1 : ℕ) : ℝ) ^ θ⌋₊ ≤ ⌊(t : ℝ) ^ θ + 1⌋₊ := Nat.floor_le_floor h
    _ = ⌊(t : ℝ) ^ θ⌋₊ + 1 := Nat.floor_add_one (by positivity)

theorem le_floor_succ_of_incr_ne_zero (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d t : ℕ} (hd : 1 ≤ d)
    (h : Wv θ d (t + 1) - Wv θ d t ≠ 0) : d ≤ ⌊(t : ℝ) ^ θ⌋₊ + 1 := by
  have h1 : Wv θ d (t + 1) ≠ 0 := by
    intro h0
    have := Wv_mono θ hθ0 d (Nat.le_succ t)
    have := Wv_nonneg θ d t
    exact h (by linarith)
  exact (le_floor_of_Wv_ne_zero θ hd h1).trans (floor_succ_rpow_le θ hθ0 hθ1 t)

theorem sum_ite_le_sum_Ioc (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) (x N : ℕ) :
    ∑ d ∈ Ioc 0 x, (if d ≤ N then F d else 0) ≤ ∑ d ∈ Ioc 0 N, F d := by
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => hF d
  intro d hd
  simp only [mem_filter, mem_Ioc] at hd ⊢
  exact ⟨hd.1.1, hd.2⟩

/-- Swapping the divisor sum. -/
theorem sum_LamV_eq (g : ℕ → ℝ) (θ : ℝ) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, g n * LamV θ n =
      ∑ d ∈ Ioc 0 x, (μ d : ℝ) * ∑ n ∈ Ioc 0 x, (if d ∣ n then g n else 0) * Wv θ d n := by
  unfold LamV
  have h1 : ∀ n ∈ Ioc 0 x, g n * ∑ d ∈ n.divisors, (μ d : ℝ) * max (θ * Real.log n - Real.log d) 0 =
      ∑ d ∈ Ioc 0 x, if d ∣ n then (μ d : ℝ) * (g n * Wv θ d n) else 0 := by
    intro n hn
    rw [mul_sum, ← sum_filter]
    have hs : (Ioc 0 x).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hn ⊢
      constructor
      · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn.1, (Nat.le_of_dvd hn.1 hd).trans hn.2⟩, hd⟩
    rw [hs]
    refine sum_congr rfl fun d _ => ?_
    unfold Wv; ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

theorem inner_abel (g : ℕ → ℝ) (θ : ℝ) (d x : ℕ) :
    ∑ n ∈ Ioc 0 x, (if d ∣ n then g n else 0) * Wv θ d n =
      Hs g d x * Wv θ d x - ∑ t ∈ Ico 1 x, Hs g d t * (Wv θ d (t + 1) - Wv θ d t) := by
  have hH : ∀ t, ∑ n ∈ Ioc 0 t, (if d ∣ n then g n else 0) = Hs g d t := by
    intro t; unfold Hs; rw [sum_filter]
  rw [abel_sum, hH]
  simp only [hH]

/-- **Type I bound at a variable level.** -/
theorem typeIVar_bound (g : ℕ → ℝ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : ℕ) :
    |∑ n ∈ Ioc 0 x, g n * LamV θ n| ≤
      θ * Real.log x * ∑ d ∈ Ioc 0 ⌊(x : ℝ) ^ θ⌋₊, |Hs g d x| +
        ∑ t ∈ Ico 1 x, θ / t * ∑ d ∈ Ioc 0 (⌊(t : ℝ) ^ θ⌋₊ + 1), |Hs g d t| := by
  rw [sum_LamV_eq]
  have hmu : ∀ d : ℕ, |(μ d : ℝ)| ≤ 1 := fun d => by
    have := abs_moebius_le_one (n := d); exact_mod_cast this
  have hlx : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  -- per-`d` bound
  have hd : ∀ d ∈ Ioc 0 x, |(μ d : ℝ) * ∑ n ∈ Ioc 0 x, (if d ∣ n then g n else 0) * Wv θ d n| ≤
      (if d ≤ ⌊(x : ℝ) ^ θ⌋₊ then θ * Real.log x * |Hs g d x| else 0) +
        ∑ t ∈ Ico 1 x, (if d ≤ ⌊(t : ℝ) ^ θ⌋₊ + 1 then θ / t * |Hs g d t| else 0) := by
    intro d hdm
    have hd1 : 1 ≤ d := (mem_Ioc.mp hdm).1
    rw [abs_mul, inner_abel]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hmu d)).trans ?_
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Wv_nonneg θ d x)]
      split_ifs with h
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Wv_le θ hd1 hθ0 x) (abs_nonneg _)
      · have h0 : Wv θ d x = 0 := by
          by_contra hc; exact h (le_floor_of_Wv_ne_zero θ hd1 hc)
        rw [h0, mul_zero]
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
      have ht1 : 1 ≤ t := (mem_Ico.mp ht).1
      have hinc0 : 0 ≤ Wv θ d (t + 1) - Wv θ d t := by
        linarith [Wv_mono θ hθ0 d (Nat.le_succ t)]
      rw [abs_mul, abs_of_nonneg hinc0]
      split_ifs with h
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Wv_incr_le θ hθ0 d ht1) (abs_nonneg _)
      · have h0 : Wv θ d (t + 1) - Wv θ d t = 0 := by
          by_contra hc; exact h (le_floor_succ_of_incr_ne_zero θ hθ0 hθ1 hd1 hc)
        rw [h0, mul_zero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hd).trans ?_)
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [mul_sum]
    exact sum_ite_le_sum_Ioc (fun d => θ * Real.log x * |Hs g d x|)
      (fun d => mul_nonneg (mul_nonneg hθ0 hlx) (abs_nonneg _)) x _
  · rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [mul_sum]
    exact sum_ite_le_sum_Ioc (fun d => θ / t * |Hs g d t|)
      (fun d => mul_nonneg (div_nonneg hθ0 (Nat.cast_nonneg t)) (abs_nonneg _)) x _

theorem tendsto_const_div_log_nat (C : ℝ) :
    Tendsto (fun t : ℕ => C / Real.log t) atTop (𝓝 0) :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop C

theorem tendsto_rpow_neg_nat {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ (-θ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop

/-- The weak level condition `∑_{d ≤ t^θ} |∑_{n ≤ t, d ∣ n} g(n)| = o(t / log t)`. This is all that the
`k = 1` argument uses; `LevelR g θ` gives it with room to spare. -/
def LevelW (g : ℕ → ℝ) (θ : ℝ) : Prop :=
  Tendsto (fun t : ℕ => Real.log t / t * ∑ d ∈ Ioc 0 ⌊(t : ℝ) ^ θ⌋₊, |Hs g d t|) atTop (𝓝 0)

theorem levelW_of_levelR (g : ℕ → ℝ) (θ : ℝ) (hL : LevelR g θ) : LevelW g θ := by
  obtain ⟨C, t0, h⟩ := hL 2
  refine squeeze_zero' (Eventually.of_forall fun t => mul_nonneg
    (div_nonneg (Real.log_natCast_nonneg t) (Nat.cast_nonneg t))
    (sum_nonneg fun _ _ => abs_nonneg _)) ?_ (tendsto_const_div_log_nat C)
  filter_upwards [eventually_ge_atTop (max t0 2)] with t ht
  have ht0 : t0 ≤ t := le_of_max_le_left ht
  have ht2 : 2 ≤ t := le_of_max_le_right ht
  have htr : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlog : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  calc Real.log t / t * ∑ d ∈ Ioc 0 ⌊(t : ℝ) ^ θ⌋₊, |Hs g d t|
      ≤ Real.log t / t * (C * t / Real.log t ^ 2) := by
        gcongr; exact h t ht0
    _ = C / Real.log t := by field_simp

/-- **Type I sums at a variable level are `o(x)`**, under the weak level condition. -/
theorem typeIVar_tendsto_of_levelW (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hL : LevelW g θ) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, g n * LamV θ n) / x) atTop (𝓝 0) := by
  set S : ℕ → ℝ := fun t => ∑ d ∈ Ioc 0 ⌊(t : ℝ) ^ θ⌋₊, |Hs g d t| with hS
  set w : ℕ → ℝ := fun t => Real.log t / t * S t with hw
  have hw0 : Tendsto w atTop (𝓝 0) := hL
  set u : ℕ → ℝ := fun t => θ / t * ∑ d ∈ Ioc 0 (⌊(t : ℝ) ^ θ⌋₊ + 1), |Hs g d t| with hu
  have hu0 : ∀ t, 0 ≤ u t := fun t =>
    mul_nonneg (div_nonneg hθ0.le (Nat.cast_nonneg t)) (sum_nonneg fun _ _ => abs_nonneg _)
  have hut : Tendsto u atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℕ => θ * w t + θ * (t : ℝ) ^ (-θ)) atTop (𝓝 0) := by
      have := (hw0.const_mul θ).add ((tendsto_rpow_neg_nat hθ0).const_mul θ)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall hu0) ?_ hlim
    filter_upwards [eventually_ge_atTop 3] with t ht
    have htr : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hlog1 : 1 ≤ Real.log t := by
      rw [Real.le_log_iff_exp_le htr]
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    set N := ⌊(t : ℝ) ^ θ⌋₊
    have hsplit : ∑ d ∈ Ioc 0 (N + 1), |Hs g d t| = S t + |Hs g (N + 1) t| :=
      sum_Ioc_succ_top (Nat.zero_le _) _
    have hlast : |Hs g (N + 1) t| ≤ (t : ℝ) * (t : ℝ) ^ (-θ) := by
      refine (abs_Hs_le g hg (N + 1) t).trans ?_
      have hN : (t : ℝ) ^ θ < (N + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one _
      have hpos : (0 : ℝ) < (t : ℝ) ^ θ := Real.rpow_pos_of_pos htr θ
      calc ((t / (N + 1) : ℕ) : ℝ) ≤ (t : ℝ) / (N + 1 : ℕ) := Nat.cast_div_le
        _ ≤ (t : ℝ) / (t : ℝ) ^ θ := div_le_div_of_nonneg_left htr.le hpos hN.le
        _ = (t : ℝ) * (t : ℝ) ^ (-θ) := by rw [Real.rpow_neg htr.le, div_eq_mul_inv]
    have hS0 : 0 ≤ S t := sum_nonneg fun _ _ => abs_nonneg _
    have hSw : S t / t ≤ w t := by
      simp only [hw]
      rw [div_mul_eq_mul_div, le_div_iff₀ htr, div_mul_cancel₀ _ htr.ne']
      nlinarith
    show θ / t * ∑ d ∈ Ioc 0 (N + 1), |Hs g d t| ≤ _
    rw [hsplit]
    calc θ / t * (S t + |Hs g (N + 1) t|) ≤ θ / t * (S t + (t : ℝ) * (t : ℝ) ^ (-θ)) := by
          gcongr
      _ = θ * (S t / t) + θ * (t : ℝ) ^ (-θ) := by field_simp
      _ ≤ θ * w t + θ * (t : ℝ) ^ (-θ) := by gcongr
  have hces := hut.cesaro
  have hlim := (hw0.const_mul θ).add hces
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hb := typeIVar_bound g θ hθ0.le hθ1 x
  have hsub : ∑ t ∈ Ico 1 x, u t ≤ ∑ t ∈ range x, u t := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hu0 t
    intro t ht; simp only [mem_Ico, mem_range] at ht ⊢; exact ht.2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hxr, div_le_iff₀ hxr]
  calc |∑ n ∈ Ioc 0 x, g n * LamV θ n| ≤ θ * Real.log x * S x + ∑ t ∈ Ico 1 x, u t := hb
    _ ≤ θ * Real.log x * S x + ∑ t ∈ range x, u t := by gcongr
    _ = (θ * w x + (x : ℝ)⁻¹ * ∑ t ∈ range x, u t) * x := by
        simp only [hw]; field_simp

/-- **Type I sums at a variable level are `o(x)`** under `R(θ)`. -/
theorem typeIVar_tendsto (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hL : LevelR g θ) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, g n * LamV θ n) / x) atTop (𝓝 0) :=
  typeIVar_tendsto_of_levelW g hg θ hθ0 hθ1 (levelW_of_levelR g θ hL)

end

end Failing.Ford
