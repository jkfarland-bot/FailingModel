module

public import Failing.PellFails

@[expose] public section

/-! Prints the axioms of the Pell instance of existential induction in the library's models
(`Failing/PellFails.lean`): Pell solutions in `ℚ[X_i]` are constant; in the UFD rung `ι(R_τ)` both
hypotheses of `I_Pell` hold and its conclusion fails; in the residue models over `D` (`Mω`,
`hybridModel S` for every `S`) the same holds given `PellDRational` (part (2) of LR-M1-a, which is
a hypothesis, not an axiom, and is not proved). Each should list only `propext`,
`Classical.choice` and `Quot.sound` (or a subset). Run with
`lake env lean verification/PellAxioms.lean`. -/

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
