module

public import Failing.Progression

@[expose] public section

/-! Prints the axioms of the twin-prime, prime-pattern, linear-pattern and progression results. Each should list only
`propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean verification/PatternAxioms.lean`. -/

open Failing.FirstOrder
-- The two models
#print axioms pid_not_primePattern
#print axioms pid_not_twinPrimes
#print axioms patternModel_T
#print axioms patternModel_primePattern
#print axioms exists_twin_model
-- Independence
#print axioms primePattern_independent
#print axioms twinPrimes_independent
#print axioms twinPrimes_unprovable
#print axioms gapPairs_independent
#print axioms primeTriplets_independent
#print axioms primeQuadruplets_independent
-- Refutation inside every model of `theoryT`
#print axioms models_of_rings
#print axioms primePattern_refuted
#print axioms linearPattern_refuted
-- Linear patterns `a x + c`
#print axioms pid_not_linearPattern
#print axioms linearModel_T
#print axioms linearModel_linearPattern
#print axioms linearPattern_independent
#print axioms linearPattern_refutable_iff
#print axioms linearPattern_settled_iff
#print axioms sophieGermain_independent
#print axioms cunninghamChain_independent
-- The dichotomy for shift patterns
#print axioms primePattern_refutable_iff
#print axioms primePattern_provable_iff
#print axioms primePattern_settled_iff
-- Progressions of primes
#print axioms pid_no_threeAP
#print axioms pid_not_primeAP
#print axioms primeAP_independent
#print axioms primeAP_provable_iff
#print axioms primeAP_not_refutable
