/-
# Theorem C, Step 1, and Theorem C'(a) (note s.4)

Abstract form, for any real sequence `a` whose Abel sum converges absolutely for `σ > 0`,
and any natural order `k`:

* if `G_k(X) ≥ 0` for all `X ≥ X₀` and `S` has zeros accumulating at `0⁺`, then
  `S(σ)² ≤ K σ^(k+1)` for all `σ ∈ (0, 1]`;
* if `G_k(X) ≤ 0` for all `X ≥ X₀`, then (with no hypothesis on zeros) the same bound holds.

Hence, under the *input* that `S` is not `O(σ^(1/2))` near `0` (for `a_p = χ(p) log p` this is
the pole of `Σ χ(p) log p p^(-w)` at `w = 1/2` coming from the prime squares), `G_k` cannot be
`≤ 0` eventually (Theorem C'(a)), and `G_k ≥ 0` eventually forces `S` to have no zeros near `0`
(Theorem C, Step 1).
-/
import RieszSignLaws.Laplace

open MeasureTheory Set Real Filter Topology

namespace RieszSignLaws

variable {a : ℕ → ℝ}

lemma G_eq_zero_of_nonpos (k : ℕ) {X : ℝ} (hX : X ≤ 0) : G a k X = 0 := by
  unfold G
  have : ∀ p : ℕ × ℕ, a p.1 * a p.2 * ramp k ((p.1 : ℝ) + p.2) X = 0 := by
    intro p
    have hc : ¬ ((p.1 : ℝ) + p.2 < X) := by
      have := (Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)
      have := (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)
      linarith
    simp [ramp, hc]
  simp [this]

/-- The Laplace transform `I(σ) = ∫ G_k(X) e^{-σX} dX`. -/
noncomputable def I (a : ℕ → ℝ) (k : ℕ) (σ : ℝ) : ℝ := ∫ X, G a k X * Real.exp (-(σ * X))

/-- The near part of `I(σ)` (below `X₁ ≥ 0`) is bounded uniformly in `σ > 0`. -/
lemma near_part_bound (ha : AbsAbel a) (k : ℕ) {X₁ : ℝ} (_hX₁ : 0 ≤ X₁) :
    ∃ C, ∀ σ > 0, |∫ X in Iio X₁, G a k X * Real.exp (-(σ * X))| ≤ C := by
  have hint := integrable_G ha k (s := 1) one_pos
  refine ⟨Real.exp X₁ * ∫ X, |G a k X * Real.exp (-(1 * X))|, fun σ hσ => ?_⟩
  have hbound : ∀ X ∈ Iio X₁, ‖G a k X * Real.exp (-(σ * X))‖ ≤
      Real.exp X₁ * |G a k X * Real.exp (-(1 * X))| := by
    intro X hX
    rcases le_or_gt X 0 with h0 | h0
    · simp [G_eq_zero_of_nonpos k h0]
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]
      have e1 : Real.exp (-(σ * X)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have e2 : 1 ≤ Real.exp X₁ * Real.exp (-(1 * X)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; have : X < X₁ := hX; linarith
      calc |G a k X| * Real.exp (-(σ * X)) ≤ |G a k X| * 1 :=
            mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
        _ ≤ |G a k X| * (Real.exp X₁ * Real.exp (-(1 * X))) :=
            mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
        _ = _ := by ring
  calc |∫ X in Iio X₁, G a k X * Real.exp (-(σ * X))|
      = ‖∫ X in Iio X₁, G a k X * Real.exp (-(σ * X))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ X in Iio X₁, Real.exp X₁ * |G a k X * Real.exp (-(1 * X))| :=
        norm_integral_le_of_norm_le ((hint.abs.const_mul _).integrableOn)
          ((ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall hbound))
    _ ≤ ∫ X, Real.exp X₁ * |G a k X * Real.exp (-(1 * X))| :=
        setIntegral_le_integral (hint.abs.const_mul _)
          (Eventually.of_forall fun X => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    _ = _ := integral_const_mul _ _

lemma I_split (ha : AbsAbel a) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (X₁ : ℝ) :
    I a k σ = (∫ X in Iio X₁, G a k X * Real.exp (-(σ * X))) +
      ∫ X in Ici X₁, G a k X * Real.exp (-(σ * X)) := by
  unfold I
  rw [← integral_add_compl (measurableSet_Ici (a := X₁)) (integrable_G ha k hσ), compl_Ici,
    add_comm]

lemma I_eq (ha : AbsAbel a) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    I a k σ = (Nat.factorial k : ℝ) / σ ^ (k + 1) * S a σ ^ 2 :=
  laplace_G ha k hσ

/-- From `I(σ) ≤ C` for all `σ ∈ (0,1]` to `S(σ)² ≤ K σ^(k+1)`. -/
lemma sq_bound_of_I_le {k : ℕ} (ha : AbsAbel a) {C : ℝ}
    (hC : ∀ σ > 0, I a k σ ≤ C) :
    ∀ σ > 0, S a σ ^ 2 ≤ C / (Nat.factorial k : ℝ) * σ ^ (k + 1) := by
  intro σ hσ
  have h := hC σ hσ
  rw [I_eq ha k hσ] at h
  have hf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have hp : 0 < σ ^ (k + 1) := pow_pos hσ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hf]
  nlinarith [h]

/-- **Theorem C'(a), analytic core.** If `G_k ≤ 0` on `[X₀, ∞)`, then
`S(σ)² ≤ K σ^(k+1)` for every `σ > 0`. -/
theorem sq_bound_of_eventually_nonpos (ha : AbsAbel a) (k : ℕ) (X₀ : ℝ)
    (hneg : ∀ X ≥ X₀, G a k X ≤ 0) :
    ∃ K, ∀ σ > 0, S a σ ^ 2 ≤ K * σ ^ (k + 1) := by
  set X₁ := max X₀ 0
  obtain ⟨C, hC⟩ := near_part_bound ha k (le_max_right X₀ 0)
  refine ⟨C / (Nat.factorial k : ℝ), sq_bound_of_I_le ha fun σ hσ => ?_⟩
  rw [I_split ha k hσ X₁]
  have hB : ∫ X in Ici X₁, G a k X * Real.exp (-(σ * X)) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ici fun X hX => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (hneg X ((le_max_left _ _).trans hX)) (Real.exp_pos _).le
  linarith [(abs_le.mp (hC σ hσ)).2]

/-- **Theorem C, Step 1, analytic core.** If `G_k ≥ 0` on `[X₀, ∞)` and `S` has zeros
arbitrarily close to `0⁺`, then `S(σ)² ≤ K σ^(k+1)` for every `σ > 0`. -/
theorem sq_bound_of_eventually_nonneg_of_zeros (ha : AbsAbel a) (k : ℕ) (X₀ : ℝ)
    (hpos : ∀ X ≥ X₀, 0 ≤ G a k X)
    (hzeros : ∀ ε > 0, ∃ σ ∈ Ioo 0 ε, S a σ = 0) :
    ∃ K, ∀ σ > 0, S a σ ^ 2 ≤ K * σ ^ (k + 1) := by
  set X₁ := max X₀ 0
  have hX₁ : 0 ≤ X₁ := le_max_right _ _
  obtain ⟨C, hC⟩ := near_part_bound ha k hX₁
  refine ⟨(C + C) / (Nat.factorial k : ℝ), sq_bound_of_I_le ha fun σ hσ => ?_⟩
  obtain ⟨σ', ⟨hσ'0, hσ'σ⟩, hz⟩ := hzeros σ hσ
  -- at the zero `σ'`, the far part equals minus the near part, so it is `≤ C`
  have hIz : I a k σ' = 0 := by rw [I_eq ha k hσ'0, hz]; ring
  have hfar' : ∫ X in Ici X₁, G a k X * Real.exp (-(σ' * X)) ≤ C := by
    have := I_split ha k hσ'0 X₁
    rw [hIz] at this
    linarith [(abs_le.mp (hC σ' hσ'0)).1]
  -- the far part is antitone in `σ` because `G ≥ 0` there and `X ≥ 0`
  have hmono : ∫ X in Ici X₁, G a k X * Real.exp (-(σ * X)) ≤
      ∫ X in Ici X₁, G a k X * Real.exp (-(σ' * X)) := by
    refine setIntegral_mono_on (integrable_G ha k hσ).integrableOn
      (integrable_G ha k hσ'0).integrableOn measurableSet_Ici fun X hX => ?_
    have hX0 : 0 ≤ X := hX₁.trans hX
    refine mul_le_mul_of_nonneg_left ?_ (hpos X ((le_max_left _ _).trans hX))
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [I_split ha k hσ X₁]
  linarith [(abs_le.mp (hC σ hσ)).2]

/-- The *prime-square input*: `S` is not `O(σ^(1/2))` as `σ → 0⁺`. For `a_p = χ(p) log p`
(`χ` real non-principal) it follows from the pole of `Γ(w) Σ χ(p) log p p^(-w)` at `w = 1/2`,
whose residue `-(1/2 + ord_{1/2} L(s, χ)) Γ(1/2)` is non-zero (note s.4, Step 1). -/
def NotSqrtSmall (a : ℕ → ℝ) : Prop :=
  ∀ K : ℝ, ∃ σ ∈ Ioc (0 : ℝ) 1, K * σ < S a σ ^ 2

lemma not_bound_of_notSqrtSmall (h : NotSqrtSmall a) (k : ℕ) :
    ¬ ∃ K, ∀ σ > 0, S a σ ^ 2 ≤ K * σ ^ (k + 1) := by
  rintro ⟨K, hK⟩
  obtain ⟨σ, ⟨hσ0, hσ1⟩, hlt⟩ := h (max K 0)
  have hpow : σ ^ (k + 1) ≤ σ := by
    calc σ ^ (k + 1) = σ * σ ^ k := by ring
      _ ≤ σ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hσ0.le hσ1) hσ0.le
      _ = σ := mul_one σ
  have := hK σ hσ0
  have h1 : K * σ ^ (k + 1) ≤ max K 0 * σ := by
    calc K * σ ^ (k + 1) ≤ max K 0 * σ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hσ0.le _)
      _ ≤ max K 0 * σ := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  linarith

/-- **Theorem C'(a).** Under the prime-square input, `G_k(X) > 0` for arbitrarily large `X`. -/
theorem G_pos_frequently (ha : AbsAbel a) (hns : NotSqrtSmall a) (k : ℕ) :
    ∀ X₀, ∃ X ≥ X₀, 0 < G a k X := by
  intro X₀
  by_contra h
  push Not at h
  exact not_bound_of_notSqrtSmall hns k (sq_bound_of_eventually_nonpos ha k X₀ h)

/-- **Theorem C, Step 1.** Under the prime-square input, `G_k ≥ 0` eventually forces the Abel
sum `S` to have no zero on some interval `(0, ε)`. -/
theorem abel_no_zeros_near_zero (ha : AbsAbel a) (hns : NotSqrtSmall a) (k : ℕ) (X₀ : ℝ)
    (hpos : ∀ X ≥ X₀, 0 ≤ G a k X) :
    ∃ ε > 0, ∀ σ ∈ Ioo 0 ε, S a σ ≠ 0 := by
  by_contra h
  push Not at h
  exact not_bound_of_notSqrtSmall hns k
    (sq_bound_of_eventually_nonneg_of_zeros ha k X₀ hpos h)

end RieszSignLaws
