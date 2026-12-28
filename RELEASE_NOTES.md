# FailingModel v1.2.0

This release rebuilds **full ternary Goldbach independence** on Elliot Glazer's registered Lean
proof of ternary Goldbach. The theory is discretely ordered rings with open induction and the
Bézout, prime-divisor, and prime-cofinality axioms. The failing PID provides the countermodel,
and Glazer's proof supplies the standard integer model. That proof is registered on Palomar as
PALOMAR-2026-12-19-000074 at commit `bfc85f92`. It builds on C. Reams's formalization of
Helfgott's work, and it uses the Riemann hypothesis and GRH for Dirichlet characters as proved
Lean theorems from OpenAI's development, through M. V. Prizmic's port to Lean 4.36. The credit
for the formal proof of ternary Goldbach belongs to these authors.
[Full ternary section](README.md#full-ternary-goldbach-independence-palomar-entry)

- The release pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Every source file uses the Lean module system, as the Palomar registry requires.
- The core `Failing` library imports Mathlib alone. It states full ternary independence with the
  natural-number theorem as a hypothesis (`Failing.FirstOrder.ternaryGoldbach_independent_of_nat`).
- The `FullTernary*` libraries discharge it (`Failing.FirstOrder.ternaryGoldbach_independent`) and
  package the Palomar entry (`PalomarFullTernary.fullTernaryIndependent`,
  `comparator-full-ternary.json`, `palomar/full-ternary/formalization.yaml`). The official
  preflight workflow (profile `palomar-standard-v1`) passed on 27 December 2026. The entry awaits
  registration. The eventual results are registered as PALOMAR-2026-12-05-000023.
- The v1.1.0 route through Glazer's earlier commit `3ca2fcf7` and the precompiled compact RH and
  GRH cache is superseded. Its receipts remain in the v1.1.0 tag.

The core library also contains the companion results described in Parts II and III of the
preprint: the shadow obstruction (`Failing.Shadow`), Selberg's parity barrier for type I sieve
data and its conditional Goldbach variants (`Failing.Parity`), and the case of Bombieri's
asymptotic sieve that Ford left open (`Failing.Ford.ford_positive`). The `FailingPNT` library
discharges the prime number theorem inputs with PrimeNumberTheoremAnd (`471f10c8164d`); new in
this release, `Failing.Parity.parity_barrier_oddOmega` states the unconditional barrier for the
integers with an odd number of prime factors.
[Companion results](README.md#companion-results)

The axiom audits for this release were run on 28 December 2026: the core-library audits at commit
`586767d`, after the review corrections, and the full ternary audit at commit `18389f9`. Every
audited declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
[v1.2.0 verification record](verification/README.md)

The companion preprint, version 3.0, has three parts under the preprint concept DOI. The software
and the preprint have separate Zenodo records. No external human reviewer has checked the
mathematics or the formalization.
[Software concept DOI](https://doi.org/10.5281/zenodo.24802868) · [Preprint concept DOI](https://doi.org/10.5281/zenodo.24802899)

## Previous release: FailingModel v1.1.0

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
