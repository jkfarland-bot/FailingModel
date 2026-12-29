module

public import FailingPNT
public import Failing.Ford.Sharp.LemmaS

@[expose] public section

/-! Prints the axioms of Theorem B at `k = 1` (Ford's boundary line `α + ν = 1`), its pieces, and
Lemma S of Theorem C. Each should list only `propext`, `Classical.choice` and `Quot.sound`.
`DITBounded` and `DivisorWindow` are hypotheses of the statements, not axioms. Run with
`lake env lean verification/FordBoundaryAxioms.lean`. -/

open Failing.Ford
-- Theorem B at `k = 1`
#print axioms ford_boundary_k1
#print axioms ford_boundary_k1_weak
#print axioms ford_boundary_k1_pnt
-- Theorem B given the residual
#print axioms ford_boundary_k1_of_residual
#print axioms ford_boundary_k1_weak_of_residual
#print axioms boundary_pointwise
#print axioms typeIVar_tendsto_of_levelW
#print axioms nonsqf_vonMangoldt_tendsto
-- Lemma N: the non-squarefree residual
#print axioms nonSqfResidual_of_inputs
#print axioms abs_LamV_le_level
#print axioms abs_Vf_prime_mul_le
#print axioms Mpart_sq_sum_le
#print axioms exists_squarefull_mul
#print axioms sum_squarefull_le
#print axioms Sig2_le
#print axioms Gs_le_uniform
#print axioms Gs_eventually_le
#print axioms sum_gex_le
#print axioms Ks_le
-- Lemma S of Theorem C
open Failing.Ford.Sharp
#print axioms lemmaS
#print axioms exists_good_set
#print axioms lemmaS_params
