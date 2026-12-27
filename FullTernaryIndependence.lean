module

public import Failing.StandardModel
public import GoldbachSolution

@[expose] public section

open FirstOrder FirstOrder.Language Failing.Shep
open scoped FirstOrder

namespace Failing.FirstOrder

attribute [local instance] orderedRingStructure

/-!
# Full ternary Goldbach independence

The holding direction uses `PalomarTernaryGoldbach.ternary_goldbach`, Elliot Glazer's Lean proof
of ternary Goldbach, registered on Palomar as PALOMAR-2026-12-19-000074 (commit `bfc85f92`).
The failing direction is FailingModel's nonstandard principal ideal domain.
-/

/-- Glazer's registered theorem supplies the standard integer model of ternary Goldbach. -/
theorem int_ternaryGoldbach : ℤ ⊨ ternaryGoldbach :=
  int_realize_ternaryGoldbach_iff.mpr PalomarTernaryGoldbach.ternary_goldbach

/-- The comparison theory entails neither full ternary Goldbach nor its negation. -/
theorem ternaryGoldbach_independent :
    ¬ (theoryT ⊨ᵇ ternaryGoldbach) ∧ ¬ (theoryT ⊨ᵇ ∼ternaryGoldbach) :=
  ⟨not_entails_ternaryGoldbach,
    not_entails_not_ternaryGoldbach_of_nat PalomarTernaryGoldbach.ternary_goldbach⟩

/-- Full ternary Goldbach is independent in every sound proof calculus for the language. -/
theorem ternaryGoldbach_unprovable_both_ways
    (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) :
    ¬ proves theoryT ternaryGoldbach ∧ ¬ proves theoryT (∼ternaryGoldbach) :=
  ternaryGoldbach_independent_of_nat PalomarTernaryGoldbach.ternary_goldbach proves sound

end Failing.FirstOrder
