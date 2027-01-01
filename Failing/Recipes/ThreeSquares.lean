module

public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sums of three squares: the 4-adic reduction of the least square

Lemma A of the run's recipe engine (`v22A/run6h_1231/lanes/R/R-2/PROOF.md`, §3), for the recipe
`y4 x` = the least `y` with `x - y²` a sum of two squares (equivalently, `x = y² + u² + w²`).

* `not_sum_three_sq_of_mod_eight`: no `x ≡ 7 (mod 8)` is a sum of three squares.
* `even_of_four_mul_eq_sum_three_sq`: if `4x = a² + b² + c²`, then `a`, `b`, `c` are all even.
* `y4_four_mul`: `y4 (4x) = 2 * y4 x` (with `y4 x = 0` when `x` is not a sum of three squares).
-/

namespace Failing.Recipes.ThreeSquares

/-- Squares are `0`, `1` or `4` modulo `8`. -/
lemma sq_mod_eight (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (show 8 > 0 by norm_num)
  interval_cases (a % 8) <;> simp

/-- Squares of even numbers are `0` and squares of odd numbers are `1` modulo `4`. -/
lemma sq_mod_four (a : ℕ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h] <;> omega

/-- **Request (a).** No `x ≡ 7 (mod 8)` is a sum of three squares. -/
theorem not_sum_three_sq_of_mod_eight {x : ℕ} (hx : x % 8 = 7) :
    ¬ ∃ a b c : ℕ, x = a ^ 2 + b ^ 2 + c ^ 2 := by
  rintro ⟨a, b, c, rfl⟩
  rcases sq_mod_eight a with ha | ha | ha <;> rcases sq_mod_eight b with hb | hb | hb <;>
    rcases sq_mod_eight c with hc | hc | hc <;> omega

/-- **Request (b).** If `4x = a² + b² + c²`, then `a`, `b` and `c` are even. -/
theorem even_of_four_mul_eq_sum_three_sq {x a b c : ℕ} (h : 4 * x = a ^ 2 + b ^ 2 + c ^ 2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  rcases sq_mod_four a with ha | ha <;> rcases sq_mod_four b with hb | hb <;>
    rcases sq_mod_four c with hc | hc <;> omega

/-- `x` is a sum of three squares, with first square `y²`. -/
def Rep (x y : ℕ) : Prop := ∃ u w : ℕ, x = y ^ 2 + u ^ 2 + w ^ 2

open Classical in
/-- The least `y` with `x = y² + u² + w²` for some `u, w`, and `0` if there is none. -/
noncomputable def y4 (x : ℕ) : ℕ := if h : ∃ y, Rep x y then Nat.find h else 0

/-- `4x` has a three-square representation with first square `(2y)²` when `x` has one with `y²`. -/
lemma rep_four_mul {x y : ℕ} (h : Rep x y) : Rep (4 * x) (2 * y) := by
  obtain ⟨u, w, rfl⟩ := h
  exact ⟨2 * u, 2 * w, by ring⟩

/-- A three-square representation of `4x` halves to one of `x`. -/
lemma rep_of_rep_four_mul {x Y : ℕ} (h : Rep (4 * x) Y) : 2 ∣ Y ∧ Rep x (Y / 2) := by
  obtain ⟨U, W, hU⟩ := h
  obtain ⟨⟨y, rfl⟩, ⟨u, rfl⟩, ⟨w, rfl⟩⟩ := even_of_four_mul_eq_sum_three_sq hU
  refine ⟨⟨y, rfl⟩, u, w, ?_⟩
  rw [Nat.mul_div_cancel_left y (by norm_num)]
  have : 4 * x = 4 * (y ^ 2 + u ^ 2 + w ^ 2) := by rw [hU]; ring
  omega

/-- **Request (c).** `y4 (4x) = 2 * y4 x`. -/
theorem y4_four_mul (x : ℕ) : y4 (4 * x) = 2 * y4 x := by
  classical
  by_cases h : ∃ y, Rep x y
  · have h4 : ∃ y, Rep (4 * x) y := ⟨2 * Nat.find h, rep_four_mul (Nat.find_spec h)⟩
    simp only [y4, dite_eq_left h, dite_eq_left h4]
    refine le_antisymm (Nat.find_min' h4 (rep_four_mul (Nat.find_spec h))) ?_
    obtain ⟨⟨Y, hY⟩, hrep⟩ := rep_of_rep_four_mul (Nat.find_spec h4)
    have hle : Nat.find h ≤ Nat.find h4 / 2 := Nat.find_min' h hrep
    omega
  · have h4 : ¬ ∃ y, Rep (4 * x) y := fun ⟨Y, hY⟩ => h ⟨Y / 2, (rep_of_rep_four_mul hY).2⟩
    simp only [y4, dite_eq_right h, dite_eq_right h4]

end Failing.Recipes.ThreeSquares
