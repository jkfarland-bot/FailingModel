module

public import FailingPNT.Recipes.DivisorPair

@[expose] public section

/-! Prints the axioms of Theorem D′ (divisor-pair recipes) and its inputs. The two classical sieve
bounds `TwoFormSieve` and `BrunTitchmarsh` are hypotheses of the theorems, not axioms. Each line
should list only `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean verification/RecipesPNTAxioms.lean`. -/

#print axioms Failing.Recipes.exists_div_totient_le
#print axioms Failing.Recipes.exists_div_totient_le_uniform
#print axioms Failing.Recipes.densityZero_fixedD
#print axioms Failing.Recipes.densityZero_pairSucc_ab_zero
#print axioms Failing.Recipes.pairSucc_subset_of_bc_zero
#print axioms Failing.Recipes.cnt_regD_le
#print axioms Failing.Recipes.reg_errF
#print axioms Failing.Recipes.cnt_btD_le
#print axioms Failing.Recipes.bt_errF
#print axioms Failing.Recipes.regular_of_large
#print axioms Failing.Recipes.densityZero_pairSucc
#print axioms Failing.Recipes.densityZero_succ_of_divisorPair
#print axioms Failing.Recipes.failTogether_of_divisorPair
