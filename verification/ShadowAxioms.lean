module

public import Failing.Shadow

@[expose] public section
open Failing.Shadow

-- Each should list only `propext`, `Classical.choice`, `Quot.sound`.
#print axioms neg_one_le_shadow_of_prime
#print axioms shadow_sum_ge
#print axioms not_sum_primes
#print axioms not_sum_two_primes
#print axioms goldbach_fails_cofinally
