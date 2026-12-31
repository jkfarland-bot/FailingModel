module

public import Failing.Recipes.Basic

@[expose] public section

/-! Prints the axioms of the IE₁ recipe-criterion counting layer (density reduction and Lemma M).
Each should list only `propext`, `Classical.choice` and `Quot.sound`. Run with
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
