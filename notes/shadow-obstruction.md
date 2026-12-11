# Shadow obstruction (Failing/Shadow.lean)

A *split ring* is a discretely ordered commutative ring `M` with a ring homomorphism
`ε : M →+* ℤ` such that `x - ε x` is divisible by every non-zero integer. Examples:
Conway's omnific integers (ε = constant term), Shepherdson's model, and every truncation
integer part `ℤ + K((G<0))` of a non-archimedean real closed field.

Proved in Lean (standard axioms only):

* `neg_one_le_shadow_of_prime`: a positive prime has `ε p ≥ -1`
  (if `c = ε p ≤ -2`, then `p = c·(1 + y)` is a non-trivial factorisation).
* `shadow_sum_ge` / `not_sum_primes`: a sum of `k` positive primes has shadow `≥ -k`.
* `not_sum_two_primes`: shadow `≤ -3` ⇒ not a sum of two positive primes.
* `goldbach_fails_cofinally`: if `M` has a non-integer element, then above every `b`
  there is a positive even `x` with `ε x = -4` that is not a sum of two positive primes
  (for example `ω - 4 = (ω^{1/2} - 2)(ω^{1/2} + 2)` in the omnific integers).

Context: Carl (arXiv 1605.09222) shows no nonstandard model of IE₂ has ℤ as an additive
direct summand, so this mechanism lives strictly below IE₂; the PID/UFD failing models
in this repository need a different mechanism. Full write-up: the surreal Goldbach note
(Farland, 11 Dec 2026).
