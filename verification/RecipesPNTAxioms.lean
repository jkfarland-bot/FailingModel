module

public import FailingPNT.Recipes.TwoForm

@[expose] public section

/-! Prints the axioms of Theorem D′ (divisor-pair recipes) and its inputs. The two classical sieve
bounds `TwoFormSieve` and `BrunTitchmarsh` are proved (`twoFormSieve`, `brunTitchmarsh`) from the
Selberg sieve of PrimeNumberTheoremAnd, so `densityZero_succ_of_divisorPair'` and
`failTogether_of_divisorPair'` carry no hypotheses. Each line should list only `propext`,
`Classical.choice` and `Quot.sound`. Run with `lake env lean verification/RecipesPNTAxioms.lean`. -/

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
#print axioms Failing.Recipes.coprime_harmonic_ge
#print axioms Failing.Recipes.boundingSum_ge_sum_filter
#print axioms Failing.Recipes.apSieve_bound
#print axioms Failing.Recipes.brunTitchmarshBound
#print axioms Failing.Recipes.brunTitchmarsh
#print axioms Failing.Recipes.sq_harmonic_le
#print axioms Failing.Recipes.rootCount_mul
#print axioms Failing.Recipes.formSieve_bound
#print axioms Failing.Recipes.twoFormBound
#print axioms Failing.Recipes.twoFormSieve
#print axioms Failing.Recipes.densityZero_succ_of_divisorPair'
#print axioms Failing.Recipes.failTogether_of_divisorPair'
