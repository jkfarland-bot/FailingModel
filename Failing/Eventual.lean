module

public import Failing.FirstOrder
public import Failing.Pid.BoundedSums

@[expose] public section

/-! First-order consequences of the cofinal counterexamples in the PID. -/

open FirstOrder FirstOrder.Language Failing.Shep Failing.Pid
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

/-- Cofinal even and odd counterexamples in the ordered-ring presentation of the PID. -/
theorem cofinal_Mω_no_bounded_prime_sums (r : ℕ) (b : Mω) :
    ∃ u : Mω, max b 2 < 2 * u ∧
      ∀ s : List Mω, s.length ≤ r → (∀ a ∈ s, Prime a ∧ 0 < a) →
        s.sum ≠ 2 * u ∧ s.sum ≠ 2 * u + 1 := by
  obtain ⟨u, hu, hno⟩ := cofinal_no_bounded_prime_sums r (pidEquiv.symm b)
  refine ⟨pidEquiv u, ?_, ?_⟩
  · change ((max b 2 : Mω) : ℝ*) < ((2 * pidEquiv u : Mω) : ℝ*)
    change max (((pidEquiv.symm b : MD) : D) : ℝ*) 2 < 2 * ((u : D) : ℝ*) at hu
    rw [coe_pidEquiv_symm] at hu
    have hmax : ((max b 2 : Mω) : ℝ*) = max (b : ℝ*) 2 := by
      rcases le_total b (2 : Mω) with h | h
      · have hb : (b : ℝ*) ≤ 2 := h
        rw [max_eq_right h, max_eq_right hb]
        rfl
      · have hb : (2 : ℝ*) ≤ (b : ℝ*) := h
        rw [max_eq_left h, max_eq_left hb]
    rw [hmax]
    exact hu
  · intro s hlen hpr
    let t := s.map pidEquiv.symm
    have ht : ∀ a ∈ t, Prime a ∧ 0 < modelVal a := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hpp, hpos⟩ := hpr p hp
      refine ⟨(MulEquiv.prime_iff pidEquiv.symm.toMulEquiv).2 hpp, ?_⟩
      change (0 : ℝ*) < (((pidEquiv.symm p : MD) : D) : ℝ*)
      rwa [coe_pidEquiv_symm]
    have hv : modelVal t.sum = (s.sum : ℝ*) := by
      rw [show t.sum = pidEquiv.symm s.sum from (map_list_sum pidEquiv.symm s).symm]
      exact coe_pidEquiv_symm _
    obtain ⟨he, ho⟩ := hno t (by simpa [t] using hlen) ht
    rw [hv] at he ho
    constructor <;> intro heq
    · apply he
      exact congrArg (fun a : Mω => (a : ℝ*)) heq
    · apply ho
      exact congrArg (fun a : Mω => (a : ℝ*)) heq

/-- Every threshold in Farland's PID has an even counterexample above it. -/
theorem pid_not_eventualGoldbach : ¬ Mω ⊨ eventualGoldbach := by
  intro h
  obtain ⟨b, hb⟩ := (realize_eventualGoldbach Mω).1 h
  obtain ⟨u, hu, hno⟩ := cofinal_Mω_no_bounded_prime_sums 2 b
  obtain ⟨p, q, hposp, hp, hposq, hq, heq⟩ := hb (2 * u)
    ((le_max_left _ _).trans_lt hu) ⟨u, rfl⟩
  have hpair : ∀ a ∈ [p, q], Prime a ∧ 0 < a := by
    simp [hp, hq, hposp, hposq]
  exact (hno [p, q] (by simp) hpair).1 (by simpa using heq.symm)

/-- `theoryT` does not semantically entail eventual Goldbach. -/
theorem not_entails_eventualGoldbach : ¬ (theoryT ⊨ᵇ eventualGoldbach) := by
  intro h
  let _ : Mω ⊨ theoryT := pid_model_T
  exact pid_not_eventualGoldbach (h.realize_sentence Mω)

/-- Odd counterexamples to ternary Goldbach are cofinal in the failing PID. -/
theorem pid_not_eventualTernaryGoldbach : ¬ Mω ⊨ eventualTernaryGoldbach := by
  intro h
  obtain ⟨b, hb⟩ := (realize_eventualTernaryGoldbach Mω).1 h
  obtain ⟨u, hu, hno⟩ := cofinal_Mω_no_bounded_prime_sums 3 b
  have hgt : b < 2 * u + 1 := by
    have hlt := (le_max_left b (2 : Mω)).trans_lt hu
    linarith
  have hodd : Odd (2 * u + 1) := ⟨u, by ring⟩
  obtain ⟨p, q, r, hposp, hp, hposq, hq, hposr, hr, heq⟩ :=
    hb (2 * u + 1) hgt hodd
  have htriple : ∀ a ∈ [p, q, r], Prime a ∧ 0 < a := by
    simp [hp, hq, hr, hposp, hposq, hposr]
  exact (hno [p, q, r] (by simp) htriple).2 (by simpa [add_assoc] using heq.symm)

/-- The same model falsifies the first-order ternary Goldbach sentence. -/
theorem pid_not_ternaryGoldbach : ¬ Mω ⊨ ternaryGoldbach := by
  intro h
  exact pid_not_eventualTernaryGoldbach ((realize_eventualTernaryGoldbach Mω).2
    ⟨5, (realize_ternaryGoldbach Mω).1 h⟩)

/-- `theoryT` does not semantically entail ternary Goldbach. -/
theorem not_entails_ternaryGoldbach : ¬ (theoryT ⊨ᵇ ternaryGoldbach) := by
  intro h
  let _ : Mω ⊨ theoryT := pid_model_T
  exact pid_not_ternaryGoldbach (h.realize_sentence Mω)

/-- A countermodel rules out a derivation in any sound proof system for the language. -/
theorem not_provable_of_not_entails (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) {T : Lor.Theory} {φ : Lor.Sentence}
    (h : ¬ (T ⊨ᵇ φ)) : ¬ proves T φ := fun hp => h (sound hp)

/-- The ordinary Goldbach sentence is unprovable in `theoryT` in every sound calculus. -/
theorem goldbach_unprovable (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) : ¬ proves theoryT goldbach :=
  not_provable_of_not_entails proves sound not_entails_goldbach

/-- Ternary Goldbach is unprovable in `theoryT` in every sound calculus. -/
theorem ternaryGoldbach_unprovable (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) : ¬ proves theoryT ternaryGoldbach :=
  not_provable_of_not_entails proves sound not_entails_ternaryGoldbach

end

end Failing.FirstOrder
