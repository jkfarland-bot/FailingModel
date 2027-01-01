module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Pell step: an existential induction instance

Part (1) of request LR-M1-a of seat M-1 of the v22A run (`lanes/M/M-1/MODELS.md`, §1). In a
discretely ordered commutative ring, the formula

`φ c := ∃ x y, 0 ≤ y ≤ x ≤ 6c + 6 ∧ c < x ∧ x² = 2y² + 1`

holds at `0` and passes from `c` to `c + 1` for `c ≥ 0`: if the witness `x` is `c + 1`, the next
solution `(3x + 4y, 2x + 3y)` of `x² - 2y² = 1` is a witness for `c + 1`. So `∀ c ≥ 0, φ c` is an
instance of existential (`E₁`) induction; the request's parts (2) and (3), that it fails in the
models of the library, are not formalised here.
-/

namespace Failing.Pell

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The `E₁` formula of the Pell step: a solution of `x² = 2y² + 1` with `c < x ≤ 6c + 6`. -/
def PellPhi (c : R) : Prop :=
  ∃ x y : R, 0 ≤ y ∧ y ≤ x ∧ x ≤ 6 * c + 6 ∧ c < x ∧ x * x = 2 * y * y + 1

/-- **Pell step.** In a discretely ordered commutative ring, `PellPhi 0` holds and
`PellPhi c → PellPhi (c + 1)` for `c ≥ 0`. -/
theorem pell_step (hdisc : ∀ z : R, ¬ (0 < z ∧ z < 1)) :
    PellPhi (0 : R) ∧ ∀ c : R, 0 ≤ c → PellPhi c → PellPhi (c + 1) := by
  refine ⟨⟨1, 0, le_refl _, zero_le_one, by norm_num, zero_lt_one, by ring⟩, ?_⟩
  rintro c hc ⟨x, y, hy0, hyx, hx6, hcx, hxy⟩
  have hc1 : c + 1 ≤ x := by
    by_contra hlt
    push Not at hlt
    exact hdisc (x - c) ⟨by linarith, by linarith⟩
  rcases hc1.lt_or_eq with hlt | heq
  · exact ⟨x, y, hy0, hyx, by linarith, hlt, hxy⟩
  · have hx0 : 0 < x := by linarith
    have h4y : 4 * y ≤ 3 * x := by nlinarith
    exact ⟨3 * x + 4 * y, 2 * x + 3 * y, by linarith, by linarith, by linarith, by linarith,
      by nlinarith⟩

end Failing.Pell
