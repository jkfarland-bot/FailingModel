module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Automorphs of binary quadratic forms

The automorph identity requested by seat R-1 of the v22A run (`lanes/R/R-1/PROOF.md`, §1): a
solution of `t² - D u² = 4` with `D = B² - 4AC` and `t ≡ B u (mod 2)` gives a matrix of determinant
`1` that preserves the form `A y² + B y w + C w²`.
-/

namespace Failing.Recipes.Automorph

/-- **Automorph identity.** If `t² - (B² - 4AC) u² = 4` and `2 ∣ t - B u`, then the matrix
`g = [[(t - B u)/2, -C u], [A u, (t + B u)/2]]` has determinant `1` and preserves
`A y² + B y w + C w²`. -/
theorem automorph_identity (A B C t u : ℤ) (h : t ^ 2 - (B ^ 2 - 4 * A * C) * u ^ 2 = 4)
    (h2 : 2 ∣ t - B * u) :
    ((t - B * u) / 2) * ((t + B * u) / 2) - (-C * u) * (A * u) = 1 ∧
    ∀ y w : ℤ, A * (((t - B * u) / 2) * y + (-C * u) * w) ^ 2
      + B * (((t - B * u) / 2) * y + (-C * u) * w) * ((A * u) * y + ((t + B * u) / 2) * w)
      + C * ((A * u) * y + ((t + B * u) / 2) * w) ^ 2 = A * y ^ 2 + B * y * w + C * w ^ 2 := by
  obtain ⟨a, ha⟩ := h2
  have ht : t = 2 * a + B * u := by linarith
  have h1 : (t - B * u) / 2 = a := by rw [ha]; omega
  have h3 : (t + B * u) / 2 = a + B * u := by rw [ht]; omega
  have hdet : a * a + a * B * u + A * C * u ^ 2 = 1 := by
    subst ht
    nlinarith
  rw [h1, h3]
  refine ⟨by linear_combination hdet, fun y w => ?_⟩
  linear_combination (A * y ^ 2 + B * y * w + C * w ^ 2) * hdet

end Failing.Recipes.Automorph
