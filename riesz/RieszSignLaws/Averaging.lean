/-
# Riesz averaging (note s.2, (RL))

`G_{k+1}(X) = (k+1) ∫_0^X G_k(t) dt` for `X ≥ 0`. Consequently positivity moves up the
orders: if `G_k ≥ 0` everywhere and `G_k > 0` on `(X₁, ∞)`, then `G_{k+1} > 0` on `(X₁, ∞)`.
-/
import RieszSignLaws.StepOne

open MeasureTheory Set Real Filter Topology intervalIntegral

namespace RieszSignLaws

variable {a : ℕ → ℝ}

lemma ramp_monotone (k : ℕ) (c : ℝ) : Monotone (ramp k c) := by
  intro x y hxy
  unfold ramp
  split_ifs with hx hy hy
  · exact pow_le_pow_left₀ (by linarith) (by linarith) k
  · exact absurd (lt_of_lt_of_le hx hxy) hy
  · exact pow_nonneg (by linarith) k
  · exact le_rfl

lemma intervalIntegrable_ramp (k : ℕ) (c x y : ℝ) : IntervalIntegrable (ramp k c) volume x y :=
  (ramp_monotone k c).intervalIntegrable

lemma integral_ramp_zero_of_le (k : ℕ) {c y : ℝ} (hc : 0 ≤ c) (hy : y ≤ c) :
    ∫ t in (0 : ℝ)..y, ramp k c t = 0 := by
  rw [integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · have : t ≤ c := by
      rcases mem_uIcc.mp ht with h | h
      · exact h.2.trans hy
      · exact h.2.trans hc
    simp [ramp, not_lt.mpr this]

lemma integral_ramp (k : ℕ) {c X : ℝ} (hc : 0 ≤ c) :
    ∫ t in (0 : ℝ)..X, ramp k c t = ramp (k + 1) c X / (k + 1) := by
  rcases le_or_gt X c with hX | hX
  · rw [integral_ramp_zero_of_le k hc hX]
    simp [ramp, not_lt.mpr hX]
  · rw [← integral_add_adjacent_intervals (intervalIntegrable_ramp k c 0 c)
      (intervalIntegrable_ramp k c c X), integral_ramp_zero_of_le k hc le_rfl, zero_add]
    have h1 : ∫ t in c..X, ramp k c t = ∫ t in c..X, (t - c) ^ k := by
      refine integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hX.le] at ht
      simp [ramp, ht.1]
    rw [h1, integral_comp_sub_right (fun u => u ^ k) c, sub_self, integral_pow]
    simp [ramp, hX]

/-- On `(-∞, X]`, `G_k` is a finite sum over the box `[0, ⌈X⌉] × [0, ⌈X⌉]`. -/
lemma G_eq_finsum (k : ℕ) (X : ℝ) {t : ℝ} (ht : t ≤ X) :
    G a k t = ∑ p ∈ Finset.range (⌈X⌉₊ + 1) ×ˢ Finset.range (⌈X⌉₊ + 1),
      a p.1 * a p.2 * ramp k ((p.1 : ℝ) + p.2) t := by
  unfold G
  refine tsum_eq_sum fun p hp => ?_
  have hX : ⌈X⌉₊ < p.1 ∨ ⌈X⌉₊ < p.2 := by
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    omega
  have hc : ¬ ((p.1 : ℝ) + p.2 < t) := by
    have hX' : X ≤ ⌈X⌉₊ := Nat.le_ceil X
    have h1 := (Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)
    have h2 := (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)
    rcases hX with h | h
    · have : ((⌈X⌉₊ : ℕ) : ℝ) + 1 ≤ p.1 := by exact_mod_cast h
      linarith
    · have : ((⌈X⌉₊ : ℕ) : ℝ) + 1 ≤ p.2 := by exact_mod_cast h
      linarith
  simp [ramp, hc]

lemma intervalIntegrable_G (k : ℕ) (X : ℝ) : IntervalIntegrable (G a k) volume 0 X := by
  have hfin : IntervalIntegrable (∑ p ∈ Finset.range (⌈max X 0⌉₊ + 1) ×ˢ
      Finset.range (⌈max X 0⌉₊ + 1), fun t => a p.1 * a p.2 * ramp k ((p.1 : ℝ) + p.2) t)
      volume 0 X :=
    IntervalIntegrable.sum _ fun p _ => (intervalIntegrable_ramp k _ 0 X).const_mul _
  refine hfin.congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => ?_)
  have : t ≤ max X 0 := by
    rcases le_total 0 X with h | h
    · rw [uIoc_of_le h] at ht; exact ht.2.trans (le_max_left _ _)
    · rw [uIoc_of_ge h] at ht; exact ht.2.trans (le_max_right _ _)
  rw [Finset.sum_apply]
  exact (G_eq_finsum k (max X 0) this).symm

/-- **Riesz averaging (RL).** `G_{k+1}(X) = (k+1) ∫_0^X G_k`. -/
theorem G_succ_eq_integral (k : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    G a (k + 1) X = (k + 1) * ∫ t in (0 : ℝ)..X, G a k t := by
  have hcongr : ∫ t in (0 : ℝ)..X, G a k t = ∫ t in (0 : ℝ)..X, ∑ p ∈ Finset.range (⌈X⌉₊ + 1) ×ˢ
      Finset.range (⌈X⌉₊ + 1), a p.1 * a p.2 * ramp k ((p.1 : ℝ) + p.2) t := by
    refine integral_congr fun t ht => G_eq_finsum k X ?_
    rw [uIcc_of_le hX] at ht; exact ht.2
  rw [hcongr, integral_finsetSum fun p _ => (intervalIntegrable_ramp k _ 0 X).const_mul _,
    G_eq_finsum (k + 1) X le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_ramp k (by positivity)]
  have : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- **Positivity moves up.** If `G_k ≥ 0` everywhere and `G_k > 0` on `(X₁, ∞)`, then
`G_{k+1} > 0` on `(X₁, ∞)`. -/
theorem G_succ_pos (k : ℕ) {X₁ : ℝ} (hnn : ∀ t, 0 ≤ G a k t) (hpos : ∀ t > X₁, 0 < G a k t) :
    ∀ X > X₁, 0 < G a (k + 1) X := by
  intro X hX
  have hX1 : 0 ≤ X₁ := by
    by_contra h
    push Not at h
    have := hpos (X₁ / 2) (by linarith)
    rw [G_eq_zero_of_nonpos k (by linarith)] at this
    exact lt_irrefl _ this
  have hX0 : 0 ≤ X := by linarith
  rw [G_succ_eq_integral k hX0]
  refine mul_pos (by positivity) ?_
  rw [← integral_add_adjacent_intervals (b := X₁) (intervalIntegrable_G k X₁)
    ((intervalIntegrable_G k X₁).symm.trans (intervalIntegrable_G k X))]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..X₁, G a k t := integral_nonneg hX1 fun t _ => hnn t
  have h2 : 0 < ∫ t in X₁..X, G a k t :=
    intervalIntegral_pos_of_pos_on ((intervalIntegrable_G k X₁).symm.trans
      (intervalIntegrable_G k X)) (fun t ht => hpos t ht.1) hX
  linarith

lemma G_succ_nonneg (k : ℕ) (hnn : ∀ t, 0 ≤ G a k t) : ∀ X, 0 ≤ G a (k + 1) X := by
  intro X
  rcases le_or_gt X 0 with h | h
  · rw [G_eq_zero_of_nonpos _ h]
  · rw [G_succ_eq_integral k h.le]
    exact mul_nonneg (by positivity) (integral_nonneg h.le fun t _ => hnn t)

/-- Iterated form: positivity of `G_k` on `(X₁, ∞)` (with `G_k ≥ 0` everywhere) gives
positivity of every `G_j`, `j ≥ k`, on `(X₁, ∞)`. -/
theorem G_pos_of_le (k : ℕ) {X₁ : ℝ} (hnn : ∀ t, 0 ≤ G a k t) (hpos : ∀ t > X₁, 0 < G a k t) :
    ∀ j ≥ k, (∀ t, 0 ≤ G a j t) ∧ ∀ X > X₁, 0 < G a j X := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨hnn, hpos⟩
  | succ j _ ih => exact ⟨G_succ_nonneg j ih.1, G_succ_pos j ih.1 ih.2⟩

end RieszSignLaws
