module

public import Failing.Hybrid
public import Failing.Shadow

@[expose] public section

/-! Prints the axioms of the hybrid-model results and of the Dirichlet obstruction for split rings.
Each should list only `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean verification/HybridAxioms.lean`. -/

open Failing.FirstOrder Failing.Pid Failing.Shadow
-- Split rings: Carl's Dirichlet obstruction
#print axioms shadow_eq_one_or_neg_one
#print axioms prime_congr_pm_one
#print axioms no_infinite_prime_in_class
#print axioms primes_two_mod_five_bounded
-- The hybrid PID
#print axioms hstar
#print axioms MH_isPID
#print axioms classify_h
#print axioms no_sum_S
#print axioms hybrid_pair
#print axioms hybrid_chen
#print axioms hybrid_cofinal
-- First-order statements
#print axioms hybridModel_T
#print axioms hybridModel_no_sum
#print axioms hybridModel_goldbach
#print axioms hybridModel_chen
#print axioms pow_no_sum
#print axioms pow_eventualChen
#print axioms pow_not_eventualGoldbach
#print axioms chen_not_entails_eventualGoldbach
#print axioms one_no_sum
#print axioms one_goldbach
#print axioms one_eventualGoldbach
#print axioms one_not_goldbach
#print axioms eventualGoldbach_not_entails_goldbach
#print axioms hybrid_unprovable
