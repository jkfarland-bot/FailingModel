/-
# EQ3: order 3 and the `Θ₁` law (note s.5.1)

`Θ₁(x) = Σ_n a_n (x - n)_+` and `G_3(X) = 6 ∫_0^X Θ₁(x) Θ₁(X - x) dx`. So if `Θ₁ ≤ 0`
everywhere and `Θ₁ < 0` on `(c, ∞)`, then `G_3 > 0` on `(2c, ∞)`, and by Riesz averaging
every `G_k`, `k ≥ 3`, is positive there.

For χ₋₄ this gives: GRH(χ₋₄) ⟺ `G_3(X) > 0` for every real `X > 6` ⟺ the same for every
`k ≥ 3`, with an EMPTY exception list (`G_k = 0` for `X ≤ 6`). Inputs: Theorem C's two named
inputs, and the `Θ₁` law under GRH (`ThetaLaw4`: GRH(χ₋₄) ⟹ `Θ₁(x) < 0` for `x > 3`; note
s.5.1, proved there by the explicit formula for `x ≥ 10^8` and computation below).
-/
import RieszSignLaws.Averaging
import RieszSignLaws.TheoremC

open MeasureTheory Set Real Filter Topology intervalIntegral

namespace RieszSignLaws

variable {a : ℕ → ℝ}

/-- `Θ₁(x) = Σ_n a_n (x - n)_+`. -/
noncomputable def Theta1 (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, a n * ramp 1 n x

lemma ramp_one_eq (c x : ℝ) : ramp 1 c x = max (x - c) 0 := by
  unfold ramp
  split_ifs with h
  · rw [pow_one, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

lemma continuous_ramp_one (c : ℝ) : Continuous (ramp 1 c) := by
  have : ramp 1 c = fun x => max (x - c) 0 := funext (ramp_one_eq c)
  rw [this]; fun_prop

lemma Theta1_eq_finsum (X : ℝ) {t : ℝ} (ht : t ≤ X) :
    Theta1 a t = ∑ n ∈ Finset.range (⌈X⌉₊ + 1), a n * ramp 1 n t := by
  unfold Theta1
  refine tsum_eq_sum fun n hn => ?_
  have hn' : ⌈X⌉₊ + 1 ≤ n := by simpa using hn
  have : ¬ ((n : ℝ) < t) := by
    have h1 : X ≤ ⌈X⌉₊ := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn'
    linarith
  simp [ramp, this]

/-- `∫_0^X (x - m)_+ (X - x - n)_+ dx = (X - m - n)_+^3 / 6` for `m, n ≥ 0`. -/
lemma integral_ramp_one_mul (m n X : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ∫ x in (0 : ℝ)..X, ramp 1 m x * ramp 1 n (X - x) = ramp 3 (m + n) X / 6 := by
  rcases le_or_gt X (m + n) with hX | hX
  · rw [integral_congr (g := fun _ => (0 : ℝ)) fun x _ => ?_]
    · simp [ramp, not_lt.mpr hX]
    · simp only [ramp_one_eq]
      rcases le_or_gt x m with h | h
      · rw [max_eq_right (by linarith : x - m ≤ 0), zero_mul]
      · rw [max_eq_right (by linarith : X - x - n ≤ 0), mul_zero]
  · set L := X - m - n with hL
    have hL0 : 0 < L := by linarith
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun x => ramp 1 m x * ramp 1 n (X - x)) volume u v :=
      fun u v => ((continuous_ramp_one m).mul ((continuous_ramp_one n).comp
        (continuous_const.sub continuous_id))).intervalIntegrable u v
    rw [← integral_add_adjacent_intervals (hint 0 m) (hint m X),
      ← integral_add_adjacent_intervals (hint m (X - n)) (hint (X - n) X)]
    have h1 : ∫ x in (0 : ℝ)..m, ramp 1 m x * ramp 1 n (X - x) = 0 := by
      rw [integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]; · simp
      rw [uIcc_of_le hm] at hx
      simp only [ramp_one_eq, max_eq_right (by linarith [hx.2] : x - m ≤ 0), zero_mul]
    have h3 : ∫ x in (X - n)..X, ramp 1 m x * ramp 1 n (X - x) = 0 := by
      rw [integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]; · simp
      rw [uIcc_of_le (by linarith)] at hx
      simp only [ramp_one_eq, max_eq_right (by linarith [hx.1] : X - x - n ≤ 0), mul_zero]
    have h2 : ∫ x in m..(X - n), ramp 1 m x * ramp 1 n (X - x) =
        ∫ x in m..(X - n), (L * (x - m) - (x - m) ^ 2) := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      simp only [ramp_one_eq, max_eq_left (by linarith [hx.1] : 0 ≤ x - m),
        max_eq_left (by linarith [hx.2] : 0 ≤ X - x - n), hL]
      ring
    rw [h1, h3, h2, integral_comp_sub_right (fun u => L * u - u ^ 2) m, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    · simp only [ramp, hX, ite_true]
      have : X - n - m = L := by rw [hL]; ring
      rw [this, show X - (m + n) = L by rw [hL]; ring]
      ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_pow 2).intervalIntegrable _ _

lemma continuousOn_Theta1 (X : ℝ) : ContinuousOn (Theta1 a) (Iic X) := by
  have hc : Continuous fun t => ∑ n ∈ Finset.range (⌈X⌉₊ + 1), a n * ramp 1 n t :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_ramp_one _)
  exact hc.continuousOn.congr fun t ht => Theta1_eq_finsum X ht

/-- **EQ3 identity.** `G_3(X) = 6 ∫_0^X Θ₁(x) Θ₁(X - x) dx` for `X ≥ 0`. -/
theorem G3_eq_integral {X : ℝ} (hX : 0 ≤ X) :
    G a 3 X = 6 * ∫ x in (0 : ℝ)..X, Theta1 a x * Theta1 a (X - x) := by
  set B := Finset.range (⌈X⌉₊ + 1)
  have hcongr : ∫ x in (0 : ℝ)..X, Theta1 a x * Theta1 a (X - x) =
      ∫ x in (0 : ℝ)..X, ∑ p ∈ B ×ˢ B, a p.1 * a p.2 * (ramp 1 p.1 x * ramp 1 p.2 (X - x)) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hX] at hx
    rw [Theta1_eq_finsum X hx.2, Theta1_eq_finsum X (by linarith [hx.1]), Finset.sum_mul_sum,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have hintp : ∀ p : ℕ × ℕ, IntervalIntegrable
      (fun x => a p.1 * a p.2 * (ramp 1 p.1 x * ramp 1 p.2 (X - x))) volume 0 X := by
    intro p
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul ((continuous_ramp_one _).mul
      ((continuous_ramp_one _).comp (continuous_const.sub continuous_id)))
  rw [hcongr, integral_finsetSum fun p _ => hintp p, G_eq_finsum 3 X le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_ramp_one_mul _ _ _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)]
  ring

/-- **EQ3 sign step.** If `Θ₁ ≤ 0` everywhere and `Θ₁ < 0` on `(c, ∞)`, then `G_3 > 0`
on `(2c, ∞)`. -/
theorem G3_pos_of_Theta1_neg {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x, Theta1 a x ≤ 0)
    (hlt : ∀ x > c, Theta1 a x < 0) : ∀ X > 2 * c, 0 < G a 3 X := by
  intro X hX
  have hX0 : 0 ≤ X := by linarith
  rw [G3_eq_integral hX0]
  refine mul_pos (by norm_num) ?_
  have hcont : ContinuousOn (fun x => Theta1 a x * Theta1 a (X - x)) (Icc 0 X) := by
    refine ((continuousOn_Theta1 X).mono fun x (hx : x ∈ Icc 0 X) => (hx.2 : x ≤ X)).mul ?_
    refine (continuousOn_Theta1 X).comp (continuous_const.sub continuous_id).continuousOn ?_
    intro x hx
    simp only [mem_Iic]
    linarith [hx.1]
  have hint : ∀ u v, u ∈ Icc 0 X → v ∈ Icc 0 X →
      IntervalIntegrable (fun x => Theta1 a x * Theta1 a (X - x)) volume u v := by
    intro u v hu hv
    refine (hcont.mono ?_).intervalIntegrable
    exact uIcc_subset_Icc hu hv
  have hnn : ∀ x, 0 ≤ Theta1 a x * Theta1 a (X - x) := fun x =>
    mul_nonneg_of_nonpos_of_nonpos (hle x) (hle _)
  have hcX : c ∈ Icc 0 X := ⟨hc, by linarith⟩
  have hXc : X - c ∈ Icc 0 X := ⟨by linarith, by linarith⟩
  rw [← integral_add_adjacent_intervals (hint 0 c ⟨le_rfl, hX0⟩ hcX) (hint c X hcX ⟨hX0, le_rfl⟩),
    ← integral_add_adjacent_intervals (hint c (X - c) hcX hXc) (hint (X - c) X hXc ⟨hX0, le_rfl⟩)]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..c, Theta1 a x * Theta1 a (X - x) :=
    integral_nonneg hc fun x _ => hnn x
  have h3 : 0 ≤ ∫ x in (X - c)..X, Theta1 a x * Theta1 a (X - x) :=
    integral_nonneg (by linarith) fun x _ => hnn x
  have h2 : 0 < ∫ x in c..(X - c), Theta1 a x * Theta1 a (X - x) :=
    intervalIntegral_pos_of_pos_on (hint c (X - c) hcX hXc)
      (fun x hx => mul_pos_of_neg_of_neg (hlt x hx.1) (hlt _ (by linarith [hx.2])))
      (by linarith)
  linarith

/-- `G_3 ≥ 0` everywhere when `Θ₁ ≤ 0` everywhere. -/
theorem G3_nonneg_of_Theta1_nonpos (hle : ∀ x, Theta1 a x ≤ 0) : ∀ X, 0 ≤ G a 3 X := by
  intro X
  rcases le_or_gt X 0 with h | h
  · rw [G_eq_zero_of_nonpos 3 h]
  · rw [G3_eq_integral h.le]
    exact mul_nonneg (by norm_num) (integral_nonneg h.le fun x _ =>
      mul_nonneg_of_nonpos_of_nonpos (hle x) (hle _))

/-- **Every order `k ≥ 3`.** Under the same hypotheses, `G_k > 0` on `(2c, ∞)` for all `k ≥ 3`. -/
theorem Gk_pos_of_Theta1_neg {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x, Theta1 a x ≤ 0)
    (hlt : ∀ x > c, Theta1 a x < 0) (k : ℕ) (hk : 3 ≤ k) : ∀ X > 2 * c, 0 < G a k X :=
  (G_pos_of_le 3 (G3_nonneg_of_Theta1_nonpos hle) (G3_pos_of_Theta1_neg hc hle hlt) k hk).2

/-! ### χ₋₄: EQ3 with an empty exception list -/

lemma a4_eq_zero_of_lt_three {n : ℕ} (hn : n < 3) : a4 n = 0 := by
  unfold a4
  interval_cases n <;> simp [chi4]

lemma Theta1_a4_eq_zero {x : ℝ} (hx : x ≤ 3) : Theta1 a4 x = 0 := by
  unfold Theta1
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rcases lt_or_ge n 3 with h | h
  · rw [a4_eq_zero_of_lt_three h, zero_mul]
  · have : ¬ ((n : ℝ) < x) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    simp [ramp, this]

/-- **The `Θ₁` law under GRH** (named input; note s.5.1, Theorem EQ-Theta "⟸" direction of
the converse: BP12 S2 + computation to `10^8`): GRH(χ₋₄) ⟹ `Θ₁(x) < 0` for every `x > 3`. -/
def ThetaLaw4 : Prop := GRH4 → ∀ x > 3, Theta1 a4 x < 0

/-- **Theorem EQ3 / EQk (χ₋₄).** With the named inputs, for every `k ≥ 3`:
GRH(χ₋₄) ⟺ `G_k(X) > 0` for every real `X > 6`. Exception list empty. -/
theorem EQk (hns : NotSqrtSmall a4) (hland : LandauStep4) (hθ : ThetaLaw4)
    (k : ℕ) (hk : 3 ≤ k) : GRH4 ↔ ∀ X > 6, 0 < G4 k X := by
  constructor
  · intro hgrh
    have hlt := hθ hgrh
    have hle : ∀ x, Theta1 a4 x ≤ 0 := fun x => by
      rcases le_or_gt x 3 with h | h
      · rw [Theta1_a4_eq_zero h]
      · exact (hlt x h).le
    have := Gk_pos_of_Theta1_neg (by norm_num : (0 : ℝ) ≤ 3) hle hlt k hk
    intro X hX
    exact this X (by linarith)
  · intro hpos
    exact theoremC hns hland k 7 fun X hX => (hpos X (by linarith)).le

end RieszSignLaws
