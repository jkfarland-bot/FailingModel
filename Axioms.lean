module

public import Failing

/-! Prints the axioms of the main results. Each should list only `propext`, `Classical.choice`
and `Quot.sound`. Run with `lake env lean Axioms.lean`. -/

-- UFD rung
#print axioms Failing.iopen_failing_model
#print axioms Failing.M_no_sum
#print axioms Failing.Shep.ufd_model_IOpen
-- PID rung
#print axioms Failing.Pid.pid_failing_model
#print axioms Failing.Pid.no_sum
#print axioms Failing.Shep.pid_model_IOpen
-- Shepherdson direction
#print axioms Failing.Shep.open_induction
#print axioms Failing.Shep.iopen_syntactic
-- First-order consequences and the positive construction
#print axioms Failing.Pid.cofinal_no_bounded_prime_sums
#print axioms Failing.Pid.fresh_prime_dvd_multiplicity
#print axioms Failing.Pid.stdPrime_of_prime_sum_of_multiplicity_le_two
#print axioms Failing.Pid.intCast_of_prime_sum_of_multiplicity_le_two
#print axioms Failing.Pid.cofinal_no_prime_sums_of_bounded_multiplicity
#print axioms Failing.FirstOrder.pid_model_T
#print axioms Failing.FirstOrder.goldbach_unprovable
#print axioms Failing.FirstOrder.ternaryGoldbach_unprovable
#print axioms Failing.FirstOrder.positive_model_T
#print axioms Failing.FirstOrder.positive_infinite_even_sum
#print axioms Failing.FirstOrder.positive_infinite_even_disjoint_pairs
#print axioms Failing.FirstOrder.eventualDisjointPrimePairs_independent
#print axioms Failing.FirstOrder.eventualGoldbach_independent
#print axioms Failing.FirstOrder.eventualGoldbach_unprovable
#print axioms Failing.FirstOrder.int_model_T
#print axioms Failing.FirstOrder.int_realize_ternaryGoldbach_iff
#print axioms Failing.FirstOrder.ternaryGoldbach_independent_of_nat
#print axioms Failing.FirstOrder.eventualTernaryGoldbach_independent
