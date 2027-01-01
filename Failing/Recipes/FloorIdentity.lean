module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# The floor identity of v22A R-4 (Proposition R4-3, `lanes/R/R-4/PROOF.md` s.3)

For `q ≥ 3`, `P = 1/q`, `r = (q-1)/(q-2)`:
`P (1 - P) (r - 1)² / (1 + P (r - 1))² = 1/(q - 1)³`.
-/

namespace Failing.Recipes

/-- **R-4 floor identity** (exact rational identity). -/
theorem floor_identity (q : ℚ) (hq : 3 ≤ q) :
    let P := 1 / q
    let r := (q - 1) / (q - 2)
    P * (1 - P) * (r - 1) ^ 2 / (1 + P * (r - 1)) ^ 2 = 1 / (q - 1) ^ 3 := by
  intro P r
  have h0 : q ≠ 0 := (by linarith : (0 : ℚ) < q).ne'
  have h1 : q - 1 ≠ 0 := (by linarith : (0 : ℚ) < q - 1).ne'
  have h2 : q - 2 ≠ 0 := (by linarith : (0 : ℚ) < q - 2).ne'
  have hr : r - 1 = 1 / (q - 2) := by simp only [r]; field_simp; ring
  have hden : 1 + P * (r - 1) = (q - 1) ^ 2 / (q * (q - 2)) := by
    rw [hr]; simp only [P]; field_simp; ring
  rw [hden, hr]
  simp only [P]
  field_simp

end Failing.Recipes
