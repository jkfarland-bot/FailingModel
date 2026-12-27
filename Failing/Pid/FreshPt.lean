module

public import Failing.Pid.Points

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# Points mod `ℓ` on a prime hypersurface (the fresh-point input)

`fresh_point`: if `t` is prime in `ℚ[G N]` and does not divide `g`, then for arbitrarily large
primes `ℓ` there is a ring map `ℤ[G N] → 𝔽_ℓ` killing `t` but not `g`.

* Jacobson + Zariski: a maximal ideal `m ∋ t`, `g ∉ m`, with `L = ℚ[G N]/m` a number field.
* `L = ℚ(α)` with `α` an algebraic integer; `f = minpoly ℤ α`.
* Schur: `f` has a root mod `ℓ` for arbitrarily large primes `ℓ`; Hensel lifts it (for `ℓ` past
  finitely many bad primes) to a root `β ∈ ℤ_ℓ`, giving `L → ℚ_ℓ` integral on the generators,
  with `g` a unit.
-/

namespace Failing.Pid

open Polynomial IntermediateField Failing.Skel Hyperreal

noncomputable section

/-! ### Schur: a nonconstant integer polynomial has roots mod arbitrarily large primes -/

theorem schur (f : ℤ[X]) (hf : 0 < f.natDegree) (B : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ c : ℤ, (ℓ : ℤ) ∣ f.eval c := by
  obtain ⟨ℓ0, hℓ0B, hℓ0⟩ := Nat.exists_infinite_primes (B + 1)
  by_cases h0 : f.eval 0 = 0
  · exact ⟨ℓ0, hℓ0, by omega, 0, by rw [h0]; exact dvd_zero _⟩
  set a := f.eval 0
  set K : ℤ := (B.factorial : ℤ)
  have hK : K ≠ 0 := by simp [K, Nat.factorial_ne_zero]
  set P : ℤ[X] := f.comp (C (a * K) * X)
  have hPdeg : 0 < P.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ (mul_ne_zero h0 hK)]; simpa using hf
  -- some value of `P` is not `±a`
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, P.eval m ≠ a ∧ P.eval m ≠ -a := by
    by_contra hall
    push Not at hall
    have hQ : (P - C a) * (P + C a) = 0 := by
      apply eq_zero_of_infinite_isRoot
      apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℤ)) Nat.cast_injective
      intro n
      simp only [Set.mem_setOf_eq, IsRoot.def, eval_mul, eval_sub, eval_add, eval_C]
      by_cases h : P.eval (n : ℤ) = a
      · rw [h, sub_self, zero_mul]
      · rw [hall (n : ℤ) h, neg_add_cancel, mul_zero]
    rcases mul_eq_zero.1 hQ with h | h
    · have : P = C a := sub_eq_zero.1 h
      rw [this, natDegree_C] at hPdeg; exact lt_irrefl _ hPdeg
    · have : P = -C a := eq_neg_of_add_eq_zero_left h
      rw [this, natDegree_neg, natDegree_C] at hPdeg; exact lt_irrefl _ hPdeg
  set x := K * m
  have hPm : P.eval m = f.eval (a * x) := by simp [P, x, eval_comp]; ring_nf
  obtain ⟨k, hk⟩ : (a * x - 0) ∣ f.eval (a * x) - f.eval 0 := sub_dvd_eval_sub _ _ _
  set Nn := 1 + x * k
  have hfa : f.eval (a * x) = a * Nn := by
    simp only [Nn]; linear_combination hk
  by_cases hN0 : Nn = 0
  · exact ⟨ℓ0, hℓ0, by omega, a * x, by rw [hfa, hN0, mul_zero]; exact dvd_zero _⟩
  have hN1 : Nn.natAbs ≠ 1 := by
    intro h1
    rcases Int.natAbs_eq_iff.1 h1 with h | h
    · apply hm1; rw [hPm, hfa, h]; push_cast; ring
    · apply hm2; rw [hPm, hfa, h]; push_cast; ring
  obtain ⟨ℓ, hℓ, hℓN⟩ := Nat.exists_prime_and_dvd hN1
  have hℓN' : (ℓ : ℤ) ∣ Nn := Int.natCast_dvd.2 hℓN
  refine ⟨ℓ, hℓ, ?_, a * x, by rw [hfa]; exact dvd_mul_of_dvd_right hℓN' _⟩
  by_contra hle
  push Not at hle
  have hdK : (ℓ : ℤ) ∣ K := by
    simp only [K]; exact_mod_cast Nat.dvd_factorial hℓ.pos hle
  have hdx : (ℓ : ℤ) ∣ x * k := (hdK.mul_right m).mul_right k
  have h1 : (ℓ : ℤ) ∣ 1 := by
    have := dvd_sub hℓN' hdx
    simpa [Nn] using this
  have := Int.eq_one_of_dvd_one (by positivity) h1
  have : ℓ = 1 := by exact_mod_cast this
  exact hℓ.one_lt.ne' this

/-! ### Number fields have integral points at arbitrarily large primes -/

section NF

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma norm_rat_le_one {r : ℚ} (h : ¬ ℓ ∣ r.den) : ‖(r : ℚ_[ℓ])‖ ≤ 1 := by
  have h1 : ‖((r.den : ℕ) : ℚ_[ℓ])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
  have h2 : ‖((r.num : ℤ) : ℚ_[ℓ])‖ ≤ 1 := Padic.norm_int_le_one _
  have e : (r : ℚ_[ℓ]) * (r.den : ℚ_[ℓ]) = (r.num : ℚ_[ℓ]) := by
    exact_mod_cast Rat.mul_den_eq_num r
  have := congrArg norm e
  rw [norm_mul, h1, mul_one] at this
  linarith

/-- The sum of the denominators of the coefficients. -/
def denSum (h : ℚ[X]) : ℕ := ∑ n ∈ h.support, (h.coeff n).den

lemma coeff_norm_le {h : ℚ[X]} (hℓ : denSum h < ℓ) (n : ℕ) :
    ‖((h.coeff n : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
  apply norm_rat_le_one
  intro hd
  by_cases hn : n ∈ h.support
  · have hle : (h.coeff n).den ≤ denSum h :=
      Finset.single_le_sum (f := fun n => (h.coeff n).den) (fun _ _ => Nat.zero_le _) hn
    have := Nat.le_of_dvd (Rat.den_pos _) hd
    omega
  · rw [Polynomial.notMem_support_iff.1 hn, Rat.den_zero] at hd
    exact (Fact.out : ℓ.Prime).one_lt.ne' (Nat.dvd_one.1 hd)

lemma norm_aeval_le {h : ℚ[X]} (hc : ∀ n, ‖((h.coeff n : ℚ) : ℚ_[ℓ])‖ ≤ 1) {β : ℚ_[ℓ]}
    (hβ : ‖β‖ ≤ 1) : ‖aeval β h‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  induction Finset.range (h.natDegree + 1) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ih)
    rw [Algebra.smul_def, eq_ratCast (algebraMap ℚ ℚ_[ℓ]), norm_mul, norm_pow]
    exact mul_le_one₀ (hc i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hβ)

end NF

theorem nf_point {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (s : Finset L) (y : L) (hy : y ≠ 0) (B : ℕ) :
    ∃ ℓ : ℕ, ∃ hℓ : ℓ.Prime, B < ℓ ∧ haveI : Fact ℓ.Prime := ⟨hℓ⟩
      ∃ σ : L →+* ℚ_[ℓ], (∀ x ∈ s, ‖σ x‖ ≤ 1) ∧ ‖σ y‖ = 1 := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ L
  have hθZ : IsAlgebraic ℤ θ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (IsAlgebraic.of_finite ℚ θ)
  obtain ⟨d, hd0, hdint⟩ := hθZ.exists_integral_multiple
  set α := d • θ
  have hαQ : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have hα : ℚ⟮α⟯ = ⊤ := by
    rw [eq_top_iff, ← hθ, adjoin_simple_le_iff]
    have : θ = ((d : ℚ)⁻¹) • α := by
      simp only [α]
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hd0),
        one_smul]
    rw [this]; exact smul_mem _ (mem_adjoin_simple_self ℚ α)
  have hsub : ∀ x : L, ∃ h : ℚ[X], aeval α h = x := by
    intro x
    have hx : x ∈ (ℚ⟮α⟯).toSubalgebra := by rw [hα]; simp
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hαQ.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨h, rfl⟩ := hx; exact ⟨h, rfl⟩
  choose hp hhp using hsub
  set f := minpoly ℤ α
  have hmp : minpoly ℚ α = f.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hdint
  have hirr := minpoly.irreducible hαQ
  have hcop : IsCoprime (minpoly ℚ α) (hp y) := by
    rw [hirr.coprime_iff_not_dvd]
    intro hdv
    apply hy; rw [← hhp y]; exact minpoly.dvd_iff.1 hdv
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨u', v', huv'⟩ := hirr.separable
  set B' := B + denSum v + denSum u' + denSum v' + denSum (hp y) + ∑ x ∈ s, denSum (hp x)
  obtain ⟨ℓ, hℓ, hℓB, c, hc⟩ := schur f (minpoly.natDegree_pos hdint) B'
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hsx : ∀ x ∈ s, denSum (hp x) < ℓ := fun x hx => by
    have := Finset.single_le_sum (f := fun x => denSum (hp x)) (fun _ _ => Nat.zero_le _) hx
    omega
  -- evaluation of `minpoly ℚ α` and its derivative through `f`
  have hev : ∀ r : ℚ_[ℓ], aeval r (minpoly ℚ α) = aeval r f := fun r => by
    rw [hmp, aeval_map_algebraMap]
  have hev' : ∀ r : ℚ_[ℓ], aeval r (derivative (minpoly ℚ α)) = aeval r (derivative f) :=
    fun r => by rw [hmp, derivative_map, aeval_map_algebraMap]
  have hint : ∀ (k : ℤ) (F : ℤ[X]), aeval (k : ℚ_[ℓ]) F = ((F.eval k : ℤ) : ℚ_[ℓ]) := by
    intro k F
    rw [← eq_intCast (algebraMap ℤ ℚ_[ℓ]), aeval_algebraMap_apply_eq_algebraMap_eval,
      eq_intCast]
  have hcn : ‖((c : ℤ) : ℚ_[ℓ])‖ ≤ 1 := Padic.norm_int_le_one c
  -- the derivative is a unit at `c`
  have hf1 : ‖((f.eval c : ℤ) : ℚ_[ℓ])‖ < 1 := by
    rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).2 hc
  have hd1 : ‖(((derivative f).eval c : ℤ) : ℚ_[ℓ])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) ?_
    by_contra hlt
    push Not at hlt
    have e := congrArg (aeval (c : ℚ_[ℓ])) huv'
    rw [map_add, map_mul, map_mul, map_one, hev, hev', hint, hint] at e
    have hu1 := norm_aeval_le (coeff_norm_le (h := u') (by omega)) hcn
    have hv1 := norm_aeval_le (coeff_norm_le (h := v') (by omega)) hcn
    have h1 : ‖aeval (c : ℚ_[ℓ]) u' * ((f.eval c : ℤ) : ℚ_[ℓ])‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (aeval (c : ℚ_[ℓ]) u'),
        norm_nonneg ((f.eval c : ℤ) : ℚ_[ℓ])]
    have h2 : ‖aeval (c : ℚ_[ℓ]) v' * (((derivative f).eval c : ℤ) : ℚ_[ℓ])‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (aeval (c : ℚ_[ℓ]) v'),
        norm_nonneg (((derivative f).eval c : ℤ) : ℚ_[ℓ])]
    have := (Padic.nonarchimedean _ _).trans_lt (max_lt h1 h2)
    rw [e, norm_one] at this
    exact lt_irrefl _ this
  -- Hensel
  have hZ : ∀ (k : ℤ) (F : ℤ[X]), aeval (k : ℤ_[ℓ]) F = ((F.eval k : ℤ) : ℤ_[ℓ]) := by
    intro k F
    rw [← eq_intCast (algebraMap ℤ ℤ_[ℓ]), aeval_algebraMap_apply_eq_algebraMap_eval,
      eq_intCast]
  have hnorm : ‖aeval (c : ℤ_[ℓ]) f‖ < ‖aeval (c : ℤ_[ℓ]) (derivative f)‖ ^ 2 := by
    rw [hZ, hZ, PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_intCast,
      PadicInt.coe_intCast, hd1, one_pow]
    exact hf1
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  set β : ℚ_[ℓ] := (z : ℚ_[ℓ])
  have hβ1 : ‖β‖ ≤ 1 := z.2
  have hβf : aeval β f = 0 := by
    have := aeval_algHom_apply (PadicInt.Coe.ringHom (p := ℓ)).toIntAlgHom z f
    simp only [hz, map_zero] at this
    exact this
  have hβroot : β ∈ (minpoly ℚ α).aroots ℚ_[ℓ] :=
    mem_aroots.2 ⟨minpoly.ne_zero hαQ, by rw [hev]; exact hβf⟩
  set σ0 := (algHomAdjoinIntegralEquiv ℚ hαQ).symm ⟨β, hβroot⟩
  have hσ0 := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hαQ ⟨β, hβroot⟩
  let ι : L →+* ℚ⟮α⟯ :=
    { toFun := fun x => ⟨x, by rw [hα]; exact IntermediateField.mem_top⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  set σA : L →+* ℚ_[ℓ] := (σ0 : ℚ⟮α⟯ →+* ℚ_[ℓ]).comp ι
  have hσα : σA α = β := hσ0
  have hσh : ∀ h : ℚ[X], σA (aeval α h) = aeval β h := by
    intro h
    rw [aeval_def, aeval_def, hom_eval₂, hσα]
    congr 1
    exact RingHom.ext_rat _ _
  refine ⟨ℓ, hℓ, by omega, σA, fun x hx => ?_, ?_⟩
  · show ‖σA x‖ ≤ 1
    rw [← hhp x, hσh]; exact norm_aeval_le (coeff_norm_le (hsx x hx)) hβ1
  · show ‖σA y‖ = 1
    rw [← hhp y, hσh]
    have hy1 := norm_aeval_le (coeff_norm_le (h := hp y) (by omega)) hβ1
    have hv1 := norm_aeval_le (coeff_norm_le (h := v) (by omega)) hβ1
    have e1 := congrArg (aeval β) huv
    rw [map_add, map_mul, map_mul, map_one, hev, hβf, mul_zero, zero_add] at e1
    have e2 := congrArg norm e1
    rw [norm_mul, norm_one] at e2
    refine le_antisymm hy1 ?_
    by_contra hlt; push Not at hlt
    nlinarith [norm_nonneg (aeval β v), norm_nonneg (aeval β (hp y))]

/-! ### Residue maps from ring maps integral on the generators -/

section ResOf

variable {q : ℕ} [Fact q.Prime] {H : Set ℝ*}

lemma norm_dz_le (f : DZ H →+* ℚ_[q])
    (hf : ∀ z (hz : z ∈ H), ‖f ⟨z, Algebra.subset_adjoin hz⟩‖ ≤ 1) (x : DZ H) : ‖f x‖ ≤ 1 := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact hf z hz
  | algebraMap k =>
    rw [show (⟨algebraMap ℤ ℝ* k, Subalgebra.algebraMap_mem _ k⟩ : DZ H) = (k : DZ H) from
      Subtype.ext (by simp), map_intCast]
    exact_mod_cast Padic.norm_int_le_one k
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, add_mem hx hy⟩ : DZ H) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)
  | mul x y hx hy h1 h2 =>
    rw [show (⟨x * y, mul_mem hx hy⟩ : DZ H) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) h2

/-- `f` as a map to `ℤ_q`. -/
def toZqOf (f : DZ H →+* ℚ_[q])
    (hf : ∀ z (hz : z ∈ H), ‖f ⟨z, Algebra.subset_adjoin hz⟩‖ ≤ 1) : DZ H →+* ℤ_[q] where
  toFun x := ⟨f x, norm_dz_le f hf x⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x y)
  map_zero' := Subtype.ext f.map_zero
  map_add' x y := Subtype.ext (f.map_add x y)

lemma toZqOf_val (f : DZ H →+* ℚ_[q])
    (hf : ∀ z (hz : z ∈ H), ‖f ⟨z, Algebra.subset_adjoin hz⟩‖ ≤ 1) (x : DZ H) :
    ((toZqOf f hf x : ℤ_[q]) : ℚ_[q]) = f x := rfl

lemma res_zero (f : DZ H →+* ℚ_[q]) (hf) {x : DZ H} (hx : f x = 0) :
    PadicInt.toZMod (toZqOf f hf x) = 0 := by
  have : toZqOf f hf x = 0 := Subtype.ext (by rw [toZqOf_val, hx]; rfl)
  rw [this, map_zero]

lemma res_ne_zero (f : DZ H →+* ℚ_[q]) (hf) {x : DZ H} (hx : ‖f x‖ = 1) :
    PadicInt.toZMod (toZqOf f hf x) ≠ 0 := by
  have hu : IsUnit (toZqOf f hf x) := PadicInt.isUnit_iff.2 (by rw [PadicInt.norm_def]; exact hx)
  intro h0
  have hm : toZqOf f hf x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[q] →+* ZMod q) := h0
  rw [PadicInt.ker_toZMod] at hm
  exact (IsLocalRing.mem_maximalIdeal _).1 hm hu

end ResOf

/-! ### The fresh-point input -/

/-- **The fresh-point input.** -/
theorem fresh_point (N : ℕ) (t g : DZ (G N))
    (ht : Prime (⟨t, dz_le_dq _ _ t.2⟩ : DQ (G N)))
    (htg : ¬ (⟨t, dz_le_dq _ _ t.2⟩ : DQ (G N)) ∣ ⟨g, dz_le_dq _ _ g.2⟩) (B : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ ρ : DZ (G N) →+* ZMod ℓ, ρ t = 0 ∧ ρ g ≠ 0 := by
  classical
  set A := DQ (G N)
  set t' : A := ⟨t, dz_le_dq _ _ t.2⟩
  set g' : A := ⟨g, dz_le_dq _ _ g.2⟩
  have hfin := (linv_all N).fin
  haveI : Algebra.FiniteType ℚ A :=
    (Subalgebra.fg_iff_finiteType _).1 ⟨hfin.toFinset, by simp [A, DQ]⟩
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℚ)
  set P := Ideal.span {t'}
  have hP : P.IsPrime := (Ideal.span_singleton_prime ht.ne_zero).2 ht
  have hgP : g' ∉ P := by rw [Ideal.mem_span_singleton]; exact htg
  have hJ : P.jacobson = P := IsJacobsonRing.out' P hP.isRadical
  obtain ⟨m, ⟨hPm, hm⟩, hgm⟩ : ∃ m : Ideal A, (P ≤ m ∧ m.IsMaximal) ∧ g' ∉ m := by
    by_contra hcon
    push Not at hcon
    apply hgP
    rw [← hJ]
    exact Ideal.mem_sInf.2 fun {J} hJ' => hcon J hJ'
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite ℚ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  set π : A →+* A ⧸ m := Ideal.Quotient.mk m
  haveI : Finite (G N) := hfin.to_subtype
  set F : G N → A ⧸ m := fun z => π ⟨z.1, Algebra.subset_adjoin z.2⟩
  have hy : π g' ≠ 0 := by rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hgm
  obtain ⟨ℓ, hℓ, hℓB, hσ⟩ := nf_point (Set.finite_range F).toFinset (π g') hy B
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨σ, hs, hy1⟩ := hσ
  let incl : DZ (G N) →+* A :=
    { toFun := fun x => ⟨x, dz_le_dq _ _ x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  set τ : DZ (G N) →+* ℚ_[ℓ] := σ.comp (π.comp incl)
  have hτ : ∀ z (hz : z ∈ G N), ‖τ ⟨z, Algebra.subset_adjoin hz⟩‖ ≤ 1 := fun z hz =>
    hs _ ((Set.finite_range F).mem_toFinset.2 ⟨⟨z, hz⟩, rfl⟩)
  refine ⟨ℓ, hℓ, hℓB, PadicInt.toZMod.comp (toZqOf τ hτ), ?_, ?_⟩
  · apply res_zero
    show σ (π t') = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hPm (Ideal.mem_span_singleton_self t')), map_zero]
  · exact res_ne_zero τ hτ hy1

end

end Failing.Pid
