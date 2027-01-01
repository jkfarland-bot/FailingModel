module

public import Failing.Certificates.Provable

@[expose] public section

/-! Prints the axioms of the positive certificates (unprovability-benchmark note, 31 Dec 2026).
Each should list only `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean verification/CertificatesAxioms.lean`. -/

#print axioms Failing.FirstOrder.sqrtTwoIrrational_provable
#print axioms Failing.FirstOrder.cubeRootTwoIrrational_provable
#print axioms Failing.FirstOrder.natCast_prime_of_T
#print axioms Failing.FirstOrder.goldbach_entails_ternaryGoldbach
#print axioms Failing.FirstOrder.goldbach_entails_bertrandWeak
#print axioms Failing.FirstOrder.models_of_rings_insert
#print axioms Failing.FirstOrder.goldbach_entails_eventualGoldbach
