import Failing.Shep.OpenInd
import Failing.Pid.OrderD

set_option linter.unusedSectionVars false

/-!
# Shepherdson route, stage S2: the PID model satisfies open induction

The PID model `M = MD ⊆ D ⊆ ℝ*`, viewed as a subring `Mω` of `ℝ*`:
* is discretely ordered (`discreteD`);
* has floors for roots of nonzero polynomials over it: such a root is algebraic over some
  `ℚ(G N)`, hence lies in `R_N ⊆ K` (`mem_rq_of_algOver`), and `M` is an integer part of `K`
  (`integer_partD`).

So `open_induction` applies (`pid_model_iopen`).
-/

open Polynomial Failing.Skel Failing.Pid

namespace Failing.Shep

noncomputable section

/-- The PID model as a subring of `ℝ*`. -/
def Mω : Subring ℝ* := MD.map (D.val : D →ₐ[ℚ] ℝ*).toRingHom

lemma mem_Mω {x : ℝ*} : x ∈ Mω ↔ ∃ m : MD, ((m : D) : ℝ*) = x := by
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm⟩, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, m.2, rfl⟩

lemma discrete_Mω : Discrete Mω := by
  intro x hx
  obtain ⟨m, rfl⟩ := mem_Mω.1 hx
  exact discreteD m

lemma rootFloors_Mω : RootFloors Mω := by
  rintro z ⟨p, hp0, hz⟩
  set P := p.map Mω.subtype
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff Mω.subtype_injective).2 hp0
  have hPK : CoeffIn KD P := by
    intro i
    rw [coeff_map]
    obtain ⟨m, hm⟩ := mem_Mω.1 (p.coeff i).2
    rw [Subring.coe_subtype, ← hm]
    exact D_le_KD (m : D).2
  obtain ⟨N, hN⟩ := coeffs_in_rq P hPK
  have hzK : z ∈ KD := mem_KD.2 ⟨N, mem_rq_of_algOver ⟨P, hP0, hN, hz⟩⟩
  obtain ⟨m, h1, h2⟩ := integer_partD hzK
  exact ⟨_, mem_Mω.2 ⟨m, rfl⟩, h1, h2⟩

/-- **The PID model satisfies open induction** (one-variable open formulas with parameters). -/
theorem pid_model_iopen (φ : OForm Mω) (h0 : φ.Holds 0)
    (hstep : ∀ x ∈ Mω, 0 ≤ x → φ.Holds x → φ.Holds (x + 1)) :
    ∀ x ∈ Mω, 0 ≤ x → φ.Holds x :=
  open_induction discrete_Mω rootFloors_Mω φ h0 hstep

end

end Failing.Shep
