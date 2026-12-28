module

public import Failing.Shep.OpenInd
public import Failing.Order

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Shepherdson route, stage S5: the UFD model satisfies open induction

The skeleton `K = Kf ⊆ ℝ*` with `ι : ℚ[x⃗] → Kf`, and `M = R_{τ₀}`. Viewed inside `ℝ*`, `M`
* is discretely ordered (`Failing.discrete`);
* has floors for roots of nonzero polynomials over it: such a root is algebraic over some
  `R_N ⊆ Kf` (`coeffs_in_rof`, `mem_rof_of_algOver`), so lies in `Kf`, and `M` is an integer part
  of `Kf` (`Failing.integer_part`).

So `open_induction` applies (`ufd_model_iopen`). This removes the citation of Shepherdson's
criterion from the UFD rung, for the direction we use.
-/

open Polynomial Failing.Skel

namespace Failing.Shep

noncomputable section

/-- The skeleton record for `Kf` (as in `Skel.skeleton_exists`). -/
lemma skelKf : Skeleton Kf ι :=
  { inj := ι_injective, rc := rc, algebraic := algebraic, fin_rat := fin_rat, dense := dense,
    x0_inf := x0_inf, bound := bound }

/-- The UFD model `R_{τ₀}` as a subring of `ℝ*`. -/
def Mu : Subring ℝ* := (M τ₀).map (Kf.subtype.comp ι)

lemma mem_Mu {x : ℝ*} : x ∈ Mu ↔ ∃ m ∈ M τ₀, ((ι m : Kf) : ℝ*) = x := by
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

lemma discrete_Mu : Discrete Mu := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := mem_Mu.1 hx
  exact Failing.discrete τ₀ skelKf hm

lemma rootFloors_Mu : RootFloors Mu := by
  rintro z ⟨p, hp0, hz⟩
  set Q := p.map Mu.subtype
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff Mu.subtype_injective).2 hp0
  have hQK : CoeffIn Kf Q := by
    intro i
    rw [coeff_map]
    obtain ⟨m, _, hm⟩ := mem_Mu.1 (p.coeff i).2
    rw [Subring.coe_subtype, ← hm]
    exact (ι m).2
  obtain ⟨N, hN⟩ := coeffs_in_rof Q hQK
  have hzK : z ∈ Kf := rof_le_Kf N (mem_rof_of_algOver ⟨Q, hQ0, hN, hz⟩)
  obtain ⟨m, hm, h1, h2⟩ := Failing.integer_part τ₀ skelKf ⟨z, hzK⟩
  exact ⟨_, mem_Mu.2 ⟨m, hm, rfl⟩, h1, h2⟩

/-- **The UFD model satisfies open induction** (one-variable open formulas with parameters). -/
theorem ufd_model_iopen (φ : OForm Mu) (h0 : φ.Holds 0)
    (hstep : ∀ x ∈ Mu, 0 ≤ x → φ.Holds x → φ.Holds (x + 1)) :
    ∀ x ∈ Mu, 0 ≤ x → φ.Holds x :=
  open_induction discrete_Mu rootFloors_Mu φ h0 hstep

end

end Failing.Shep
