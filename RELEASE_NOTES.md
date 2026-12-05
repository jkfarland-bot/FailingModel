# FailingModel v1.1.0

This software release formalizes **full ternary Goldbach independence** over discretely ordered
rings with open induction and the Bézout, prime-divisor, and prime-cofinality axioms. The first-order
sentence says that every odd element greater than 5 is a sum of three positive primes. The failing
PID provides the countermodel, and Elliot Glazer's closed Lean proof supplies the standard integer
model. `Failing.FirstOrder.ternaryGoldbach_unprovable_both_ways` gives the corresponding result
for any proof calculus sound for first-order semantics. [Lean declarations](FullTernaryIndependence.lean) · [Pinned upstream proof](https://github.com/elliotglazer/ternary-goldbach/blob/3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b/CompletedGoldbach.lean)

The core library also formalizes the positive PID, independence of eventual binary and eventual
ternary Goldbach, cofinal failures of bounded prime sums, and disjoint prime-pair representations in
the positive PID. The research notes include paper proofs for prescribed cofinal prime patterns
and stronger combinations of Goldbach properties. [Core results and scope](README.md#scope)

The release pins Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The local verification built the core and all 732 modules in the `CompletedFiniteRows` source
dependency closure. The successful closed-proof check used the publisher's SHA-256-verified compact
RH and GRH cache. Both axiom audits report only `propext`, `Classical.choice`, and `Quot.sound`.
[Build instructions](README.md#closed-ternary-goldbach-build) · [Verification record](verification/README.md)

The software and the companion preprint have separate Zenodo records.
[Software concept DOI](https://doi.org/10.5281/zenodo.24802868) · [Preprint concept DOI](https://doi.org/10.5281/zenodo.24802899)
