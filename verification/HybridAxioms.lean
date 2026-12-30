module

public import Failing.Hybrid
public import Failing.HybridMore
public import Failing.HybridDickson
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
#print axioms hev_dir
#print axioms hev_form_unit
#print axioms hybrid_dirichlet
#print axioms hybrid_linear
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
-- Bertrand, Dirichlet, prime k-tuples, Chen's threshold, one exception
#print axioms realize_bertrand
#print axioms realize_dirichlet
#print axioms realize_chenFrom
#print axioms realize_atMostOneException
#print axioms hybridModel_bertrand
#print axioms hybridModel_dirichlet
#print axioms hybridModel_patterns
#print axioms hybridModel_primeAxioms
#print axioms hybridModel_T_prime
#print axioms hybridModel_chenFrom
#print axioms prime_chen_not_entails_eventualGoldbach
#print axioms prime_chenFrom_not_entails_eventualGoldbach
#print axioms prime_eventualGoldbach_not_entails_goldbach
#print axioms one_atMostOneException
#print axioms atMostOne_not_entails_goldbach
-- Dickson's conjecture, ternary Goldbach, lacunary exceptions
#print axioms hybridModel_linear
#print axioms exists_good
#print axioms eligible_of_good
#print axioms hybridModel_dickson
#print axioms hybridModel_eventualTernary
#print axioms hybridModel_ternary
#print axioms hybridModel_dicksonTheory
#print axioms realize_lacunary
#print axioms int_lacunary_eventualGoldbach
#print axioms pow_lacunary
#print axioms dickson_not_entails_eventualGoldbach
#print axioms dickson_std_not_entails_eventualGoldbach
#print axioms dickson_eventualGoldbach_not_entails_goldbach
#print axioms dickson_atMostOne_not_entails_goldbach
#print axioms lacunary_not_entails_eventualGoldbach
