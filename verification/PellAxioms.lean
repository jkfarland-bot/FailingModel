module

public import Failing.PellFails
public import Failing.PellTower
public import Failing.PellFO
public import Failing.ModelIrreducible

@[expose] public section

/-! Prints the axioms of the Pell instance of existential induction in the library's models
(`Failing/PellFails.lean`): Pell solutions in `ℚ[X_i]` are constant; in the UFD rung `ι(R_τ)` both
hypotheses of `I_Pell` hold and its conclusion fails; in the residue models over `D` (`Mω`,
`hybridModel S` for every `S`) the same holds given `PellDRational` (part (2) of LR-M1-a).
`Failing/PellTower.lean` proves part (2) (`pell_D_rational`, `pellDRational`), so the failure is
unconditional in every residue model with `StarR` residues (hybrid, `Mω`, positive, pattern,
linear); `Failing/PellFO.lean` states it first-order: none of these models is a model of `ie1Theory`
(discretely ordered rings + bounded-existential induction). Each should list only `propext`,
`Classical.choice` and `Quot.sound` (or a subset). LB-5 (v22A): `ie1Theory` is existential induction
`I∃₁` (one-sided bounds); the honest `IE₁` is `ie1Theory2` (two-sided bounded existential induction,
`IsBoundedEx2`), and the same models are not models of it (`*_not_models_ie1'`).
`Failing/ModelIrreducible.lean`: under `Star τ` every irreducible of `R_τ` is prime
(`irreducible_prime`, BP-10 s.3(E)). Run with `lake env lean verification/PellAxioms.lean`.
LB-6 (v22A): `ℤ ⊨ inductionAxiom pellFormula2` (PR-6's request), `ℤ ⊨ ie1Theory2`, `ℤ ⊨ ie1Theory`,
and `I∃₁ ⊢ IE₁` semantically (`models_ie1Theory2_of_ie1Theory`: every model of `ie1Theory` is a
model of `ie1Theory2`), the Pell sentence `σ_Pell` (`pellSentence`: true in `ℤ`, false in every
library model), with the definitions of `Failing/PellFO.lean` and the earlier v22A definitions.
-/

#print axioms Failing.Pell.eq_C_of_map_eq_C
#print axioms Failing.Pell.mvPolynomial_pell_const
#print axioms Failing.Pell.ufdRung_discrete
#print axioms Failing.Pell.ufdRung_pell_hyps
#print axioms Failing.Pell.ufdRung_pell_rat
#print axioms Failing.Pell.ufdRung_not_forall_pellPhi
#print axioms Failing.Pell.ufdRung_IPell_fails
#print axioms Failing.Pell.subring_D_not_forall_pellPhi_of
#print axioms Failing.Pell.subring_pell_hyps
#print axioms Failing.Pell.residueModel_le_D
#print axioms Failing.Pell.residueModel_IPell_fails_of
#print axioms Failing.Pell.omega_mem_DZ0
#print axioms Failing.Pell.hybridModel_IPell_fails_of
#print axioms Failing.Pell.Mω_IPell_fails_of
#print axioms Failing.Pell.poly_pell_natDegree
#print axioms Failing.Pell.poly_pell_natDegree_of_map
#print axioms Failing.Pell.pell_adjoin_const
#print axioms Failing.Pell.pell_adjoin_mem
#print axioms Failing.Pell.mem_of_pow_mul_mem
#print axioms Failing.Pell.pellRat_zero
#print axioms Failing.Pell.pellRat_insert
#print axioms Failing.Pell.pellRat_bez
#print axioms Failing.Pell.pellRat_succ
#print axioms Failing.Pell.pellRat_all
#print axioms Failing.Pell.pell_D_rational
#print axioms Failing.Pell.pellDRational
#print axioms Failing.Pell.residueModel_exists_infinite
#print axioms Failing.Pell.residueModel_IPell_fails
#print axioms Failing.Pell.hybridModel_IPell_fails
#print axioms Failing.Pell.Mω_IPell_fails
#print axioms Failing.Pell.positiveModel_IPell_fails
#print axioms Failing.Pell.linearModel_IPell_fails
#print axioms Failing.Pell.patternModel_IPell_fails
#print axioms Failing.Pell.pellMatrix_isQF
#print axioms Failing.Pell.pellFormula_isBoundedEx
#print axioms Failing.Pell.pellInduction_mem_ie1
#print axioms Failing.Pell.realize_pellFormula
#print axioms Failing.Pell.not_models_pellInduction
#print axioms Failing.Pell.not_models_ie1
#print axioms Failing.Pell.int_forall_pellPhi
#print axioms Failing.Pell.residueModel_not_models_ie1
#print axioms Failing.Pell.hybridModel_not_models_ie1
#print axioms Failing.Pell.Mω_not_models_ie1
#print axioms Failing.Pell.positiveModel_not_models_ie1
#print axioms Failing.Pell.patternModel_not_models_ie1
#print axioms Failing.Pell.linearModel_not_models_ie1
#print axioms Failing.Pell.pellFormula2_isBoundedEx2
#print axioms Failing.Pell.pellInduction2_mem_ie1Theory2
#print axioms Failing.Pell.realize_pellFormula2
#print axioms Failing.Pell.realize_pellFormula2_iff
#print axioms Failing.Pell.not_models_pellInduction2
#print axioms Failing.Pell.not_models_ie1'
#print axioms Failing.Pell.residueModel_not_models_ie1'
#print axioms Failing.Pell.hybridModel_not_models_ie1'
#print axioms Failing.Pell.Mω_not_models_ie1'
#print axioms Failing.Pell.positiveModel_not_models_ie1'
#print axioms Failing.Pell.patternModel_not_models_ie1'
#print axioms Failing.Pell.linearModel_not_models_ie1'
#print axioms Failing.exists_prime_dvd
#print axioms Failing.irreducible_prime
#print axioms Failing.irreducible_iff_prime

-- LB-6 (v22A): ℤ is a model; I∃₁ ⊢ IE₁ (Failing/PellFO.lean)
#print axioms Failing.Pell.models_inductionAxiom_of
#print axioms Failing.Pell.models_inductionAxiom_congr
#print axioms Failing.Pell.int_models_pellInduction2
#print axioms Failing.Pell.int_models_pellInduction
#print axioms Failing.Pell.int_models_inductionAxiom
#print axioms Failing.Pell.int_models_discreteOrderedRingTheory
#print axioms Failing.Pell.int_models_ie1Theory2
#print axioms Failing.Pell.int_models_ie1Theory
#print axioms Failing.Pell.IsBoundedEx.exists_inf
#print axioms Failing.Pell.IsBoundedEx2.exists_isBoundedEx
#print axioms Failing.Pell.models_ie1Theory2_of_ie1Theory
#print axioms Failing.Pell.not_models_ie1_of_not_models_ie1'
#print axioms Failing.Pell.models_inductionAxiom_iff_of_equiv
#print axioms Failing.Pell.models_ie1Theory2_of_ie1Theory_struct
#print axioms Failing.Pell.ie1Theory_models_ie1Theory2
-- LB-6 (v22A): the Pell sentence σ_Pell (M-7 M7-3)
#print axioms Failing.Pell.pellSentence
#print axioms Failing.Pell.realize_pellSentence
#print axioms Failing.Pell.int_models_pellSentence
#print axioms Failing.Pell.ufdRung_not_models_pellSentence
#print axioms Failing.Pell.residueModel_not_models_pellSentence
#print axioms Failing.Pell.hybridModel_not_models_pellSentence
#print axioms Failing.Pell.Mω_not_models_pellSentence
#print axioms Failing.Pell.positiveModel_not_models_pellSentence
#print axioms Failing.Pell.patternModel_not_models_pellSentence
#print axioms Failing.Pell.linearModel_not_models_pellSentence
-- LB-6 (v22A): definitions of the v22A Pell files, for the audit
#print axioms Failing.Pell.IsBoundedEx
#print axioms Failing.Pell.e1InductionTheory
#print axioms Failing.Pell.ie1Theory
#print axioms Failing.Pell.cVar
#print axioms Failing.Pell.pellBound
#print axioms Failing.Pell.pellMatrix
#print axioms Failing.Pell.pellFormula
#print axioms Failing.Pell.IsBoundedEx2
#print axioms Failing.Pell.e1InductionTheory2
#print axioms Failing.Pell.ie1Theory2
#print axioms Failing.Pell.pellFormula2
#print axioms Failing.Pell.ufdRung
#print axioms Failing.Pell.PellDRational
#print axioms Failing.Pell.PellRat
