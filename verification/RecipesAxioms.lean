module

public import Failing.Recipes.Basic
public import Failing.Recipes.PropE
public import Failing.Recipes.Window
public import Failing.Recipes.ThreeSquares
public import Failing.Recipes.Automorph
public import Failing.PellStep
public import Failing.Recipes.FareyPell
public import Failing.Recipes.WindowPD
public import Failing.Recipes.WindowWL
public import Failing.Recipes.Closure
public import Failing.Recipes.Diagonal
public import Failing.Recipes.FloorIdentity
public import Failing.Recipes.DiagonalCount
public import Failing.Recipes.TotalVariance
public import Failing.Recipes.OneSidedG2
public import Failing.Recipes.LemmaMLoc

@[expose] public section

/-! Prints the axioms of the IE₁ recipe-criterion counting layer (density reduction and Lemma M),
of the elementary core of Proposition E (the least divisor `tE x` of `x² + 1` above `x`, its prime
values, and its density-zero Goldbach success set), of the order of the failure conditions
(Bertrand windows and Goldbach pairs), of the 4-adic reduction for three squares, of the automorph
identity for binary quadratic forms, of the Pell step (an existential induction instance), and of
seat R-3's Pell prime lemma and Farey step, and of the Bertrand-window results (Lemma M_B, the
prime-divisor theorem PD, the window lemma WL with its counting corollary, 3P, Sophie Germain's
identity). Each
should list only `propext`, `Classical.choice` and `Quot.sound` (or a subset). Run with
`lake env lean verification/RecipesAxioms.lean`. 
LB-5 (v22A): R-7's closure lemmas (selector, mirror, thin-image embedding, density zero of the
squares), SK-E3's Lemma D (diagonal reduction `x + k ∣ F(x,u) - F(-k,u)`), R-4's floor identity.
LB-6 (v22A): Corollary D1 of the diagonal reduction, counting form (`Recipes/DiagonalCount.lean`),
R-4's two-class total-variance step (`Recipes/TotalVariance.lean`), SK-E3's Proposition G2 as two
separate bounds (`Recipes/OneSidedG2.lean`), R-3's Lemma M_loc (`Recipes/LemmaMLoc.lean`),
and the audit lines for the earlier v22A declarations not listed before (definitions and helper
lemmas).
-/

#print axioms Failing.Recipes.densityZero_primes
#print axioms Failing.Recipes.DensityZero.infinite_compl
#print axioms Failing.Recipes.DensityZero.biUnion_list
#print axioms Failing.Recipes.densityZero_of_fiber
#print axioms Failing.Recipes.densityZero_of_rel
#print axioms Failing.Recipes.densityZero_succ_of_fiber
#print axioms Failing.Recipes.densityZero_succ_of_mirror_fiber
#print axioms Failing.Recipes.densityZero_succ_of_injective
#print axioms Failing.Recipes.densityZero_succ_of_injOn
#print axioms Failing.Recipes.densityZero_succ_of_strictMonoOn
#print axioms Failing.Recipes.densityZero_succ_of_mirror_injOn
#print axioms Failing.Recipes.densityZero_succ_of_unit_steps
#print axioms Failing.Recipes.failTogether_of_densityZero
#print axioms Failing.Recipes.PropE.sq_add_one_lt_mul
#print axioms Failing.Recipes.PropE.not_mul_dvd_sq_add_one
#print axioms Failing.Recipes.PropE.not_exists_two_primes_gt
#print axioms Failing.Recipes.PropE.not_sq_dvd_sq_add_one
#print axioms Failing.Recipes.PropE.prime_gt_unique
#print axioms Failing.Recipes.PropE.cofactor_le
#print axioms Failing.Recipes.PropE.dvd_sq_add_one_iff_exists_le
#print axioms Failing.Recipes.PropE.lt_tE
#print axioms Failing.Recipes.PropE.tE_dvd
#print axioms Failing.Recipes.PropE.tE_le_of_dvd
#print axioms Failing.Recipes.PropE.tE_le
#print axioms Failing.Recipes.PropE.tE_eq_of_prime
#print axioms Failing.Recipes.PropE.tE_prime_iff
#print axioms Failing.Recipes.PropE.tE_eq_iff
#print axioms Failing.Recipes.PropE.tE_not_prime_iff
#print axioms Failing.Recipes.PropE.sq_add_one_eq_tE_mul
#print axioms Failing.Recipes.PropE.eq_or_add_eq_of_dvd_sq_add_one
#print axioms Failing.Recipes.PropE.card_le_two_of_tE_eq
#print axioms Failing.Recipes.PropE.densityZero_succ_tE
#print axioms Failing.Recipes.PropE.dvd_sq_add_one_iff_zmod
#print axioms Failing.Recipes.PropE.exists_tE_eq_iff
#print axioms Failing.Recipes.PropE.infinite_setOf_tE_prime
#print axioms Failing.Recipes.no_goldbach_pair_of_no_window_prime
#print axioms Failing.Recipes.not_mem_succ_of_no_window_prime
#print axioms Failing.Recipes.not_mem_succB_of_no_prime_above
#print axioms Failing.Recipes.mem_succB_bigSummand
#print axioms Failing.Recipes.succ_subset_succB_union
#print axioms Failing.Recipes.densityZero_succ_of_succB
#print axioms Failing.Recipes.failTogether_of_window
#print axioms Failing.Recipes.failTogether_of_densityZero_succB
#print axioms Failing.Recipes.densityZero_succB_of_fiber
#print axioms Failing.Recipes.PropE.densityZero_succB_tE
#print axioms Failing.Recipes.PropE.sq_add_one_family
#print axioms Failing.Recipes.PropE.not_prime_tE_family
#print axioms Failing.Recipes.PropE.infinite_setOf_tE_not_prime
#print axioms Failing.Recipes.window_of_pair_succ
#print axioms Failing.Recipes.window_prime_of_succ_succ
#print axioms Failing.Recipes.mem_succB_bigSummandSucc
#print axioms Failing.Recipes.failTogether_of_window_succ
#print axioms Failing.Recipes.failTogether_of_window_pair
#print axioms Failing.Recipes.ThreeSquares.not_sum_three_sq_of_mod_eight
#print axioms Failing.Recipes.ThreeSquares.even_of_four_mul_eq_sum_three_sq
#print axioms Failing.Recipes.ThreeSquares.y4_four_mul
#print axioms Failing.Recipes.Automorph.automorph_identity
#print axioms Failing.Pell.pell_step
#print axioms Failing.Recipes.R3.pell_prime_lemma
#print axioms Failing.Recipes.R3.farey_identity
#print axioms Failing.Recipes.R3.farey_bound
#print axioms Failing.Recipes.card_filter_prime_range
#print axioms Failing.Recipes.cnt_succB_le_of_fiber
#print axioms Failing.Recipes.cnt_succB_le_of_fiber'
#print axioms Failing.Recipes.map_ne_zero_of_isPrimitive
#print axioms Failing.Recipes.card_le_natDegree_of_dvd
#print axioms Failing.Recipes.card_le_of_dvd_family
#print axioms Failing.Recipes.fiber_le_of_polys
#print axioms Failing.Recipes.cnt_succB_le_of_polys
#print axioms Failing.Recipes.densityZero_succB_of_polys
#print axioms Failing.Recipes.cnt_succB_le_of_dvd_poly
#print axioms Failing.Recipes.densityZero_succB_of_dvd_poly
#print axioms Failing.Recipes.cnt_le_cnt_succ
#print axioms Failing.Recipes.cnt_succB_le_of_polys_growing
#print axioms Failing.Recipes.densityZero_succB_of_polys_growing
#print axioms Failing.Recipes.isPrimitive_X_sq_add_one
#print axioms Failing.Recipes.natDegree_X_sq_add_one
#print axioms Failing.Recipes.dvd_eval_X_sq_add_one
#print axioms Failing.Recipes.tW_dvd_of_mem_succB
#print axioms Failing.Recipes.cnt_succB_tW_le
#print axioms Failing.Recipes.densityZero_succB_tW
#print axioms Failing.Recipes.cnt_succB_tE_le
#print axioms Failing.Recipes.add_le_mul_add_one
#print axioms Failing.Recipes.add_eq_succ_of_window
#print axioms Failing.Recipes.threeP
#print axioms Failing.Recipes.succB_subset_of_sum_of_cofactors
#print axioms Failing.Recipes.sophie_germain
#print axioms Failing.Recipes.sq_add_one_dvd_pow_four_add_four_int
#print axioms Failing.Recipes.sq_add_one_dvd_pow_four_add_four
#print axioms Failing.Recipes.window_lemma
#print axioms Failing.Recipes.window_value_form
#print axioms Failing.Recipes.card_wlData
#print axioms Failing.Recipes.fiber_le_window
#print axioms Failing.Recipes.cnt_succB_le_window
#print axioms Failing.Recipes.densityZero_succB_window
#print axioms Failing.Recipes.succ_subset_of_selector
#print axioms Failing.Recipes.succ_mirror
#print axioms Failing.Recipes.succ_mirror_of_le
#print axioms Failing.Recipes.thinSq_sq
#print axioms Failing.Recipes.succ_thinSq_subset
#print axioms Failing.Recipes.succ_thinSq_comp_sq
#print axioms Failing.Recipes.cnt_squares_le
#print axioms Failing.Recipes.densityZero_squares
#print axioms Failing.Recipes.densityZero_succ_thinSq
#print axioms Failing.Recipes.dvd_eval_sub_eval
#print axioms Failing.Recipes.lemmaD
#print axioms Failing.Recipes.lemmaD_filter
#print axioms Failing.Recipes.lemmaD_poly
#print axioms Failing.Recipes.lemmaD_poly_int
#print axioms Failing.Recipes.floor_identity

-- LB-6 (v22A): Corollary D1 (Recipes/DiagonalCount.lean)
#print axioms Failing.Recipes.cnt_succB_le_of_near
#print axioms Failing.Recipes.cnt_succB_le_of_window_mem
#print axioms Failing.Recipes.cnt_succB_le_diagonal
-- LB-6 (v22A): R-4's two-class total-variance step (Recipes/TotalVariance.lean)
#print axioms Failing.Recipes.weighted_cauchy_schwarz
#print axioms Failing.Recipes.mass_mul_sq_cond_sub_le
#print axioms Failing.Recipes.sum_mul_sq_sub_eq_var
#print axioms Failing.Recipes.total_variance_two
-- LB-6 (v22A): SK-E3 Proposition G2 as two separate bounds (Recipes/OneSidedG2.lean)
#print axioms Failing.Recipes.gapCount
#print axioms Failing.Recipes.emptyCount
#print axioms Failing.Recipes.gapCount_le
#print axioms Failing.Recipes.card_le_of_big_prime
#print axioms Failing.Recipes.card_succ_le_g2
#print axioms Failing.Recipes.card_succB_mirror_le_g2
-- LB-6 (v22A): R-3 (c) Lemma M_loc (Recipes/LemmaMLoc.lean)
#print axioms Failing.Recipes.cnt_prime_le_blocks
#print axioms Failing.Recipes.densityZero_succ_of_blocks
-- LB-6 (v22A): audit completion for v22A declarations (LB-1..LB-5) not listed before
#print axioms Failing.Recipes.PropE.exists_dvd_sq_add_one_gt
#print axioms Failing.Recipes.PropE.tE
#print axioms Failing.Recipes.PropE.tE_pos
#print axioms Failing.Recipes.ThreeSquares.sq_mod_eight
#print axioms Failing.Recipes.ThreeSquares.sq_mod_four
#print axioms Failing.Recipes.ThreeSquares.Rep
#print axioms Failing.Recipes.ThreeSquares.y4
#print axioms Failing.Recipes.ThreeSquares.rep_four_mul
#print axioms Failing.Recipes.ThreeSquares.rep_of_rep_four_mul
#print axioms Failing.Recipes.SuccB
#print axioms Failing.Recipes.mem_succB
#print axioms Failing.Recipes.bigSummand
#print axioms Failing.Recipes.bigSummandSucc
#print axioms Failing.Recipes.tW
#print axioms Failing.Recipes.WindowShapes
#print axioms Failing.Recipes.wlData
#print axioms Failing.Recipes.thinSq
#print axioms Failing.Pell.PellPhi
