module

public import Failing.Shep.OpenInd
public import Failing.Pid.OrderD

@[expose] public section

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

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- A residue model over the tower, viewed as an ordered subring of `ℝ*`. -/
def residueModel (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) : Subring ℝ* :=
  (FailingR.MR e).map (D.val : D →ₐ[ℚ] ℝ*).toRingHom

lemma mem_residueModel (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) {x : ℝ*} :
    x ∈ residueModel e ↔ ∃ m : FailingR.MR e, ((m : D) : ℝ*) = x := by
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm⟩, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, m.2, rfl⟩

lemma discrete_residueModel (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) : Discrete (residueModel e) := by
  intro x hx
  obtain ⟨m, rfl⟩ := (mem_residueModel e).1 hx
  exact discrete_residue e m

lemma rootFloors_residueModel (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ])
    (he : FailingR.StarR e) : RootFloors (residueModel e) := by
  rintro z ⟨p, hp0, hz⟩
  set P := p.map (residueModel e).subtype
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (residueModel e).subtype_injective).2 hp0
  have hPK : CoeffIn KD P := by
    intro i
    rw [coeff_map]
    obtain ⟨m, hm⟩ := (mem_residueModel e).1 (p.coeff i).2
    rw [Subring.coe_subtype, ← hm]
    exact D_le_KD (m : D).2
  obtain ⟨N, hN⟩ := coeffs_in_rq P hPK
  have hzK : z ∈ KD := mem_KD.2 ⟨N, mem_rq_of_algOver ⟨P, hP0, hN, hz⟩⟩
  obtain ⟨m, h1, h2⟩ := integer_part_residue e he hzK
  exact ⟨_, (mem_residueModel e).2 ⟨m, rfl⟩, h1, h2⟩

/-- The failing PID model as a subring of `ℝ*`. -/
def Mω : Subring ℝ* := residueModel Failing.Pid.ev

lemma mem_Mω {x : ℝ*} : x ∈ Mω ↔ ∃ m : MD, ((m : D) : ℝ*) = x :=
  mem_residueModel Failing.Pid.ev

lemma discrete_Mω : Discrete Mω := discrete_residueModel Failing.Pid.ev

lemma rootFloors_Mω : RootFloors Mω := rootFloors_residueModel Failing.Pid.ev Failing.Pid.star

/-- **The PID model satisfies open induction** (one-variable open formulas with parameters). -/
theorem pid_model_iopen (φ : OForm Mω) (h0 : φ.Holds 0)
    (hstep : ∀ x ∈ Mω, 0 ≤ x → φ.Holds x → φ.Holds (x + 1)) :
    ∀ x ∈ Mω, 0 ≤ x → φ.Holds x :=
  open_induction discrete_Mω rootFloors_Mω φ h0 hstep

end

end Failing.Shep
