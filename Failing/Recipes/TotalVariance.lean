module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# The two-class total-variance step (v22A R-4, `lanes/R/R-4/PROOF.md` s.3)

R-4's request (`lean/REQUESTS.md`): on a finite type with weights `w ≥ 0`, `∑ w = 1`, and `f` real,
`∑ w f² - (∑ w f)² ≥ P(C) (E[f | C] - E f)² + P(Cᶜ) (E[f | Cᶜ] - E f)²`.

* `weighted_cauchy_schwarz`: `(∑_s w g)² ≤ (∑_s w) (∑_s w g²)` for `w ≥ 0` on `s`.
* `mass_mul_sq_cond_sub_le`: one class: `P(s) (E[f | s] - E)² ≤ ∑_s w (f - E)²` for every real `E`
  (with `E[f | s] = (∑_s w f) / P(s)`, and the left side `0` when `P(s) = 0`).
* `sum_mul_sq_sub_eq_var`: `∑ w (f - E f)² = ∑ w f² - (E f)²` when `∑ w = 1`.
* `total_variance_two`: the requested inequality, for any `C : Finset ι`.
-/

open Finset

namespace Failing.Recipes

variable {ι : Type*}

/-- **Weighted Cauchy–Schwarz.** `(∑_s w g)² ≤ (∑_s w) (∑_s w g²)` for `w ≥ 0` on `s`. -/
theorem weighted_cauchy_schwarz (s : Finset ι) (w g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * g i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * g i ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

/-- **One class.** `P(s) (E[f | s] - E)² ≤ ∑_s w (f - E)²`, `E[f | s] = (∑_s w f) / P(s)`. -/
theorem mass_mul_sq_cond_sub_le (s : Finset ι) (w f : ι → ℝ) (E : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) * ((∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i) - E) ^ 2 ≤
      ∑ i ∈ s, w i * (f i - E) ^ 2 := by
  have hR : 0 ≤ ∑ i ∈ s, w i * (f i - E) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rcases (sum_nonneg hw).eq_or_lt with hP | hP
  · rw [← hP, zero_mul]
    exact hR
  · have hA : ∑ i ∈ s, w i * (f i - E) = ∑ i ∈ s, w i * f i - E * ∑ i ∈ s, w i := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hcs := weighted_cauchy_schwarz s w (fun i => f i - E) hw
    have hq : (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i) - E =
        (∑ i ∈ s, w i * (f i - E)) / ∑ i ∈ s, w i := by
      rw [hA]
      field_simp
    rw [hq, div_pow, mul_div_assoc', show (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (f i - E)) ^ 2 /
        (∑ i ∈ s, w i) ^ 2 = (∑ i ∈ s, w i * (f i - E)) ^ 2 / ∑ i ∈ s, w i by
      field_simp, div_le_iff₀ hP]
    linarith [hcs]

/-- `∑ w (f - E f)² = ∑ w f² - (E f)²` when `∑ w = 1`, `E f = ∑ w f`. -/
theorem sum_mul_sq_sub_eq_var [Fintype ι] (w f : ι → ℝ) (h1 : ∑ i, w i = 1) :
    ∑ i, w i * (f i - ∑ j, w j * f j) ^ 2 = ∑ i, w i * f i ^ 2 - (∑ j, w j * f j) ^ 2 := by
  set E := ∑ j, w j * f j with hE
  have e : ∀ i, w i * (f i - E) ^ 2 = w i * f i ^ 2 - 2 * E * (w i * f i) + E ^ 2 * w i :=
    fun i => by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, ← hE]
  ring

/-- **R-4's total-variance step (two classes).** Weights `w ≥ 0` with `∑ w = 1`, `f` real,
`C` any class: `∑ w f² - (∑ w f)² ≥ P(C) (E[f | C] - E f)² + P(Cᶜ) (E[f | Cᶜ] - E f)²`, with
`P(C) = ∑_C w`, `E[f | C] = (∑_C w f) / P(C)` (the term is `0` when `P(C) = 0`). -/
theorem total_variance_two [Fintype ι] [DecidableEq ι] (w f : ι → ℝ) (C : Finset ι)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    (∑ i ∈ C, w i) * ((∑ i ∈ C, w i * f i) / (∑ i ∈ C, w i) - ∑ i, w i * f i) ^ 2 +
      (∑ i ∈ Cᶜ, w i) * ((∑ i ∈ Cᶜ, w i * f i) / (∑ i ∈ Cᶜ, w i) - ∑ i, w i * f i) ^ 2 ≤
      ∑ i, w i * f i ^ 2 - (∑ i, w i * f i) ^ 2 := by
  rw [← sum_mul_sq_sub_eq_var w f h1,
    ← sum_add_sum_compl C (fun i => w i * (f i - ∑ j, w j * f j) ^ 2)]
  exact add_le_add (mass_mul_sq_cond_sub_le C w f (∑ j, w j * f j) fun i _ => hw i)
    (mass_mul_sq_cond_sub_le Cᶜ w f (∑ j, w j * f j) fun i _ => hw i)

end Failing.Recipes
