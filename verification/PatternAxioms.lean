module

public import Failing.Pattern

@[expose] public section

/-! Prints the axioms of the twin-prime and prime-pattern results. Each should list only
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
