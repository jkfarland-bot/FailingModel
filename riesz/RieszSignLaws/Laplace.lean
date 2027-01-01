/-
# The Laplace identity (L) (note s.2)

For a real sequence `a` (think `a_p = χ(p) log p` on primes, `0` elsewhere) put
`G_k(X) = Σ_{m+n<X} a_m a_n (X - m - n)^k` (natural `k`) and `S(σ) = Σ a_n e^{-nσ}`.
Then, for `s > 0`,

  `∫_ℝ G_k(X) e^{-sX} dX = k! / s^(k+1) · S(s)^2`.

Only absolute convergence of `S` at every `σ > 0` is assumed.
-/
import Mathlib

open MeasureTheory Set Real Filter Topology

namespace RieszSignLaws

/-- The Riesz kernel `(X - c)_+^k`, set to `0` for `X ≤ c` (also when `k = 0`). -/
noncomputable def ramp (k : ℕ) (c X : ℝ) : ℝ := if c < X then (X - c) ^ k else 0

lemma ramp_nonneg (k : ℕ) (c X : ℝ) : 0 ≤ ramp k c X := by
  unfold ramp; split_ifs with h
  · exact pow_nonneg (by linarith) _
  · exact le_rfl

lemma ramp_eq_indicator (k : ℕ) (c : ℝ) (s : ℝ) :
    (fun X => ramp k c X * Real.exp (-(s * X))) =
      (Ioi c).indicator (fun X => (X - c) ^ k * Real.exp (-(s * X))) := by
  funext X
  simp only [ramp, indicator, mem_Ioi]
  split_ifs <;> simp

/-- `∫_{u>0} u^k e^{-su} du = k!/s^(k+1)`. -/
lemma integral_pow_exp_Ioi (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(s * u)) = (Nat.factorial k : ℝ) / s ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := s) (by positivity) hs
  have hcongr : ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(s * u)) =
      ∫ u in Ioi (0 : ℝ), u ^ ((k : ℝ) + 1 - 1) * Real.exp (-(s * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [hcongr, h]
  have hG : Real.Gamma ((k : ℝ) + 1) = (Nat.factorial k : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial k
  rw [hG, div_rpow (by norm_num) hs.le, one_rpow]
  have : s ^ ((k : ℝ) + 1) = s ^ (k + 1) := by
    rw [← Real.rpow_natCast]; push_cast; ring_nf
  rw [this]
  field_simp

lemma integrableOn_pow_exp_Ioi (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(s * u))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := s)
    (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) one_pos hs
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast, neg_mul]

/-- The ramp-exponential is a translate of `u^k e^{-su}` on `u > 0`, times `e^{-sc}`. -/
lemma ramp_exp_eq_shift (k : ℕ) (s c : ℝ) :
    (fun X => ramp k c X * Real.exp (-(s * X))) = fun X => Real.exp (-(s * c)) *
      (Ioi (0 : ℝ)).indicator (fun u => u ^ k * Real.exp (-(s * u))) (X - c) := by
  funext X
  simp only [ramp, indicator, mem_Ioi, sub_pos]
  split_ifs with h
  · rw [mul_comm (Real.exp (-(s * c))), mul_assoc, ← Real.exp_add]
    congr 2; ring
  · simp

lemma integrable_ramp_exp (k : ℕ) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Integrable (fun X => ramp k c X * Real.exp (-(s * X))) := by
  rw [ramp_exp_eq_shift]
  have h0 : Integrable ((Ioi (0 : ℝ)).indicator fun u : ℝ => u ^ k * Real.exp (-(s * u))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_pow_exp_Ioi k hs)
  exact (h0.comp_sub_right c).const_mul _

/-- `∫ (X - c)_+^k e^{-sX} dX = e^{-sc} k!/s^(k+1)`. -/
lemma integral_ramp_exp (k : ℕ) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∫ X, ramp k c X * Real.exp (-(s * X)) =
      Real.exp (-(s * c)) * ((Nat.factorial k : ℝ) / s ^ (k + 1)) := by
  rw [ramp_exp_eq_shift, integral_const_mul]
  congr 1
  rw [integral_sub_right_eq_self (fun X => (Ioi (0 : ℝ)).indicator
    (fun u : ℝ => u ^ k * Real.exp (-(s * u))) X) c,
    integral_indicator measurableSet_Ioi, integral_pow_exp_Ioi k hs]


/-! ### The identity for a general sequence -/

section Sequence

variable (a : ℕ → ℝ)

/-- Chebyshev's Abel sum `S(σ) = Σ a_n e^{-nσ}`. -/
noncomputable def S (σ : ℝ) : ℝ := ∑' n, a n * Real.exp (-(σ * n))

/-- `G_k(X) = Σ_{m+n<X} a_m a_n (X - m - n)^k` (ordered pairs, diagonal included). -/
noncomputable def G (k : ℕ) (X : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, a p.1 * a p.2 * ramp k ((p.1 : ℝ) + p.2) X

/-- Absolute convergence of the Abel sum at every `σ > 0`. -/
def AbsAbel : Prop := ∀ σ : ℝ, 0 < σ → Summable fun n => |a n| * Real.exp (-(σ * n))

variable {a}

/-- For fixed `X` only finitely many pairs contribute. -/
lemma G_support_finite (k : ℕ) (X : ℝ) (b : ℕ → ℝ) (f : ℝ → ℝ) :
    (Function.support fun p : ℕ × ℕ => b p.1 * b p.2 * (ramp k ((p.1 : ℝ) + p.2) X * f X)).Finite := by
  refine (Set.finite_Iic (⌈X⌉₊, ⌈X⌉₊)).subset fun p hp => ?_
  simp only [Function.mem_support, ne_eq] at hp
  have hr : ramp k ((p.1 : ℝ) + p.2) X ≠ 0 := fun h => hp (by rw [h, zero_mul, mul_zero])
  have hlt : (p.1 : ℝ) + p.2 < X := by
    by_contra h; exact hr (by simp [ramp, h])
  have h1 : (p.1 : ℝ) ≤ ⌈X⌉₊ := by
    have := (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2); have := Nat.le_ceil X; linarith
  have h2 : (p.2 : ℝ) ≤ ⌈X⌉₊ := by
    have := (Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1); have := Nat.le_ceil X; linarith
  exact Prod.mk_le_mk.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma summable_of_finite_support' {f : ℕ × ℕ → ℝ} (h : (Function.support f).Finite) :
    Summable f :=
  summable_of_ne_finset_zero (s := h.toFinset) fun b hb => by
    by_contra hne; exact hb (h.mem_toFinset.mpr hne)

/-- The pair terms of `G_k(X) e^{-sX}`. -/
noncomputable def F (b : ℕ → ℝ) (k : ℕ) (s : ℝ) (p : ℕ × ℕ) (X : ℝ) : ℝ :=
  b p.1 * b p.2 * (ramp k ((p.1 : ℝ) + p.2) X * Real.exp (-(s * X)))

lemma summable_F (b : ℕ → ℝ) (k : ℕ) (s X : ℝ) : Summable fun p => F b k s p X :=
  summable_of_finite_support' (G_support_finite k X b fun X => Real.exp (-(s * X)))

lemma G_mul_exp (k : ℕ) (s X : ℝ) : G a k X * Real.exp (-(s * X)) = ∑' p, F a k s p X := by
  rw [G, ← tsum_mul_right]
  congr 1; funext p; simp only [F]; ring

lemma measurable_ramp (k : ℕ) (c : ℝ) : Measurable (ramp k c) := by
  unfold ramp
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma measurable_F (b : ℕ → ℝ) (k : ℕ) (s : ℝ) (p : ℕ × ℕ) : Measurable (F b k s p) := by
  unfold F
  exact (measurable_ramp k _ |>.mul (by fun_prop)).const_mul _

lemma measurable_tsum_F (b : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    Measurable fun X => ∑' p, F b k s p X := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (ℕ × ℕ)))
    (f := fun T X => ∑ p ∈ T, F b k s p X) (fun T => ?_) ?_
  · exact Finset.measurable_sum _ fun p _ => measurable_F b k s p
  · exact tendsto_pi_nhds.mpr fun X => (summable_F b k s X).hasSum

lemma integrable_F (b : ℕ → ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) (p : ℕ × ℕ) :
    Integrable (F b k s p) :=
  (integrable_ramp_exp k hs _).const_mul _

lemma integral_F (b : ℕ → ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) (p : ℕ × ℕ) :
    ∫ X, F b k s p X = b p.1 * Real.exp (-(s * p.1)) * (b p.2 * Real.exp (-(s * p.2))) *
      ((Nat.factorial k : ℝ) / s ^ (k + 1)) := by
  simp only [F]
  rw [integral_const_mul, integral_ramp_exp k hs]
  have : Real.exp (-(s * ((p.1 : ℝ) + p.2))) = Real.exp (-(s * p.1)) * Real.exp (-(s * p.2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

lemma norm_F (b : ℕ → ℝ) (k : ℕ) (s : ℝ) (p : ℕ × ℕ) (X : ℝ) :
    ‖F b k s p X‖ = F (fun n => |b n|) k s p X := by
  simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ramp_nonneg _ _ _),
    abs_of_pos (Real.exp_pos _)]

lemma summable_abel_prod (b : ℕ → ℝ) {s : ℝ} (hb : Summable fun n => |b n| * Real.exp (-(s * n))) :
    Summable fun p : ℕ × ℕ => |b p.1| * Real.exp (-(s * p.1)) * (|b p.2| * Real.exp (-(s * p.2))) := by
  have hn : Summable fun n => ‖|b n| * Real.exp (-(s * n))‖ := by
    simpa [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)] using hb
  exact (summable_mul_of_summable_norm hn hn).congr fun p => by simp

lemma summable_integral_norm_F (b : ℕ → ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s)
    (hb : Summable fun n => |b n| * Real.exp (-(s * n))) :
    Summable fun p => ∫ X, ‖F b k s p X‖ := by
  simp_rw [norm_F, integral_F (fun n => |b n|) k hs]
  exact (summable_abel_prod b hb).mul_right _

/-- **Laplace identity (L)**, value form: `∫ G_k(X) e^{-sX} dX = k!/s^(k+1) · S(s)²`. -/
theorem laplace_G (ha : AbsAbel a) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ X, G a k X * Real.exp (-(s * X)) = (Nat.factorial k : ℝ) / s ^ (k + 1) * S a s ^ 2 := by
  simp_rw [G_mul_exp]
  rw [← integral_tsum_of_summable_integral_norm (integrable_F a k hs)
    (summable_integral_norm_F a k hs (ha s hs))]
  simp_rw [integral_F a k hs]
  have hn : Summable fun n => ‖a n * Real.exp (-(s * n))‖ := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using ha s hs
  rw [tsum_mul_right, ← tsum_mul_tsum_of_summable_norm hn hn, S]
  ring

/-- **Laplace identity (L)**, integrability: `G_k(X) e^{-sX}` is integrable for `s > 0`. -/
theorem integrable_G (ha : AbsAbel a) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable fun X => G a k X * Real.exp (-(s * X)) := by
  simp_rw [G_mul_exp]
  set b : ℕ → ℝ := fun n => |a n|
  -- dominating function: the same series with `|a|`
  have hdom : Integrable fun X => ∑' p, F b k s p X := by
    have hnn : ∀ p X, 0 ≤ F b k s p X := fun p X => by
      simp only [F, b]; exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (ramp_nonneg _ _ _) (Real.exp_pos _).le)
    refine ⟨(measurable_tsum_F b k s).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun X => tsum_nonneg (hnn · X))]
    have h1 : ∀ X, ENNReal.ofReal (∑' p, F b k s p X) = ∑' p, ENNReal.ofReal (F b k s p X) :=
      fun X => ENNReal.ofReal_tsum_of_nonneg (hnn · X) (summable_F b k s X)
    simp_rw [h1]
    rw [lintegral_tsum fun p => (measurable_F b k s p).ennreal_ofReal.aemeasurable]
    have h2 : ∀ p, ∫⁻ X, ENNReal.ofReal (F b k s p X) = ENNReal.ofReal (∫ X, F b k s p X) :=
      fun p => (ofReal_integral_eq_lintegral_ofReal (integrable_F b k hs p)
        (Eventually.of_forall (hnn p))).symm
    simp_rw [h2]
    have hsum : Summable fun p => ∫ X, F b k s p X := by
      have := summable_integral_norm_F a k hs (ha s hs)
      simpa only [norm_F] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => integral_nonneg (hnn p)) hsum]
    exact ENNReal.ofReal_lt_top
  refine hdom.mono' (measurable_tsum_F a k s).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  calc ‖∑' p, F a k s p X‖ ≤ ∑' p, ‖F a k s p X‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [norm_F]; exact summable_F b k s X)
    _ = ∑' p, F b k s p X := by simp_rw [norm_F]; rfl

end Sequence

end RieszSignLaws
