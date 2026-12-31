module

public import Failing.Recipes.Basic
public import Failing.Recipes.PropE

@[expose] public section

/-! Prints the axioms of the IE₁ recipe-criterion counting layer (density reduction and Lemma M)
and of the elementary core of Proposition E (the least divisor of `x² + 1` above `x`). Each should
list only `propext`, `Classical.choice` and `Quot.sound` (or a subset). Run with
`lake env lean verification/RecipesAxioms.lean`. -/

#print axioms Failing.Recipes.densityZero_primes
#print axioms Failing.Recipes.DensityZero.infinite_compl
#print axioms Failing.Recipes.DensityZero.biUnion_list
#print axioms Failing.Recipes.densityZero_of_fiber
#print axioms Failing.Recipes.densityZero_of_rel
#print axioms Failing.Recipes.densityZero_succ_of_fiber
#print axioms Failing.Recipes.densityZero_succ_of_mirror_fiber
#print axioms Failing.Recipes.densityZero_succ_of_injective
#print axioms Failing.Recipes.densityZero_succ_of_injOn
#print axioms Failing.Recipes.densityZero_succ_of_strictMonoOn
#print axioms Failing.Recipes.densityZero_succ_of_mirror_injOn
#print axioms Failing.Recipes.densityZero_succ_of_unit_steps
#print axioms Failing.Recipes.failTogether_of_densityZero
#print axioms Failing.Recipes.PropE.sq_add_one_lt_mul
#print axioms Failing.Recipes.PropE.not_mul_dvd_sq_add_one
#print axioms Failing.Recipes.PropE.not_exists_two_primes_gt
#print axioms Failing.Recipes.PropE.not_sq_dvd_sq_add_one
#print axioms Failing.Recipes.PropE.prime_gt_unique
#print axioms Failing.Recipes.PropE.cofactor_le
#print axioms Failing.Recipes.PropE.dvd_sq_add_one_iff_exists_le
#print axioms Failing.Recipes.PropE.lt_tE
#print axioms Failing.Recipes.PropE.tE_dvd
#print axioms Failing.Recipes.PropE.tE_le_of_dvd
#print axioms Failing.Recipes.PropE.tE_le
#print axioms Failing.Recipes.PropE.tE_eq_of_prime
#print axioms Failing.Recipes.PropE.tE_prime_iff
#print axioms Failing.Recipes.PropE.tE_eq_iff
#print axioms Failing.Recipes.PropE.tE_not_prime_iff
#print axioms Failing.Recipes.PropE.sq_add_one_eq_tE_mul
