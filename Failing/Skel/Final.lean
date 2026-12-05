module

public import Failing.SkelDef
public import Failing.Skel.Chain

@[expose] public section

/-!
# B4 Lemma A: the skeleton exists

`K = ⋃ₙ R_n ⊆ ℝ*` and `ι = aeval x : ℚ[x⃗] → K`.
-/

open Polynomial ArchimedeanClass Hyperreal

namespace Failing.Skel

noncomputable section

def Kf : Subfield ℝ* := ⨆ n, Rof xx n

lemma rof_le {m n : ℕ} (h : m ≤ n) : Rof xx m ≤ Rof xx n := fun y hy => rof_mono h y hy

lemma mem_Kf {y : ℝ*} : y ∈ Kf ↔ ∃ n, y ∈ Rof xx n :=
  Subfield.mem_iSup_of_directed (Monotone.directed_le fun _ _ h => rof_le h)

lemma rof_le_Kf (n : ℕ) {y : ℝ*} (hy : y ∈ Rof xx n) : y ∈ Kf := mem_Kf.2 ⟨n, hy⟩

lemma aeval_mem_aof (f : MvPolynomial ℕ ℚ) : ∃ N, MvPolynomial.aeval xx f ∈ Aof xx N := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by rw [MvPolynomial.aeval_C]; exact (Aof xx 0).algebraMap_mem a⟩
  | add f g hf hg =>
    obtain ⟨N1, h1⟩ := hf; obtain ⟨N2, h2⟩ := hg
    refine ⟨max N1 N2, ?_⟩
    rw [map_add]
    exact add_mem (aof_mono (le_max_left _ _) h1) (aof_mono (le_max_right _ _) h2)
  | mul_X f i hf =>
    obtain ⟨N, h⟩ := hf
    refine ⟨max N i, ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem (aof_mono (le_max_left _ _) h) (mem_aof_of_le (le_max_right _ _))

lemma aeval_mem_Kf (f : MvPolynomial ℕ ℚ) : MvPolynomial.aeval xx f ∈ Kf := by
  obtain ⟨N, h⟩ := aeval_mem_aof f
  exact rof_le_Kf N (aof_le_rof xx N _ h)

def ι : P →+* Kf :=
  (MvPolynomial.aeval xx : MvPolynomial ℕ ℚ →ₐ[ℚ] ℝ*).toRingHom.codRestrict Kf aeval_mem_Kf

lemma ι_val (f : P) : (ι f : ℝ*) = MvPolynomial.aeval xx f := rfl

lemma indep : AlgebraicIndependent ℚ xx := by
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  obtain ⟨N, hN⟩ := ht.bddAbove
  have hsub : t ⊆ Set.Iic N := fun i hi => hN hi
  exact (inv_all N).2.2.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)

lemma ι_injective : Function.Injective ι := by
  intro f g h
  have h' : MvPolynomial.aeval xx f = MvPolynomial.aeval xx g := congrArg Subtype.val h
  exact (algebraicIndependent_iff_injective_aeval.1 indep) h'

lemma abs_val (a : Kf) : ((|a| : Kf) : ℝ*) = |(a : ℝ*)| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (show (0 : ℝ*) ≤ a from h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (show (a : ℝ*) ≤ 0 from h)]; rfl

lemma coeffs_in_rof (P : ℝ*[X]) (hP : CoeffIn Kf P) : ∃ N, CoeffIn (Rof xx N) P := by
  have h : ∀ i < P.natDegree + 1, ∃ n, P.coeff i ∈ Rof xx n := fun i _ => mem_Kf.1 (hP i)
  have key : ∀ m, (∀ i < m, ∃ n, P.coeff i ∈ Rof xx n) → ∃ N, ∀ i < m, P.coeff i ∈ Rof xx N := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨N, hN⟩ := ih fun i hi => hm i (by omega)
      obtain ⟨n, hn⟩ := hm m (by omega)
      refine ⟨max N n, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact rof_mono (le_max_left _ _) _ (hN i hi)
      · exact rof_mono (le_max_right _ _) _ hn
  obtain ⟨N, hN⟩ := key _ h
  refine ⟨N, fun i => ?_⟩
  by_cases hi : i < P.natDegree + 1
  · exact hN i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _

lemma rc : RealClosedData Kf where
  sqrt := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_Kf.1 y.2
    obtain ⟨z, hz⟩ := hyper_sqrt (y : ℝ*) hy
    have hzR : z ∈ Rof xx m := by
      apply mem_rof_of_algOver
      refine ⟨X ^ 2 - C (y : ℝ*), ?_, fun i => ?_, ?_⟩
      · exact X_pow_sub_C_ne_zero (by norm_num) _
      · rw [coeff_sub, coeff_X_pow, coeff_C]
        split_ifs <;> first
          | (rw [sub_zero]; exact one_mem _) | (rw [zero_sub]; exact neg_mem hm)
          | (rw [sub_zero]; exact zero_mem _) | exact sub_mem (one_mem _) hm
      · simp [sq, hz]
    exact ⟨⟨z, rof_le_Kf m hzR⟩, Subtype.ext hz⟩
  odd_root := by
    intro p hp
    set P : ℝ*[X] := p.map Kf.subtype
    have hdeg : P.natDegree = p.natDegree := natDegree_map_eq_of_injective Kf.subtype_injective p
    obtain ⟨z, hz⟩ := hyper_odd_root P (hdeg ▸ hp)
    obtain ⟨N, hN⟩ := coeffs_in_rof P (fun i => by rw [coeff_map]; exact (p.coeff i).2)
    have hP0 : P ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; rw [← hdeg] at hp; exact Nat.not_odd_zero hp
    have hzR : z ∈ Rof xx N := mem_rof_of_algOver ⟨P, hP0, hN, hz⟩
    refine ⟨⟨z, rof_le_Kf N hzR⟩, ?_⟩
    apply Kf.subtype_injective
    rw [map_zero, ← eval₂_hom, ← eval_map]
    exact hz

lemma fof_le_closure (m : ℕ) : ∀ y ∈ Fof xx m, ∀ h : y ∈ Kf,
    (⟨y, h⟩ : Kf) ∈ Subfield.closure (Set.range ι) := by
  have hle : Fof xx m ≤ (Subfield.closure (Set.range ι)).map Kf.subtype := by
    rw [Fof, Subfield.closure_le]
    rintro _ ⟨i, -, rfl⟩
    exact ⟨ι (MvPolynomial.X i), Subfield.subset_closure ⟨_, rfl⟩, by simp [ι_val]⟩
  intro y hy h
  obtain ⟨w, hw, hwy⟩ := hle hy
  have : w = ⟨y, h⟩ := Subtype.ext hwy
  rw [← this]; exact hw

lemma algebraic (a : Kf) : ∃ p : Polynomial Kf, p ≠ 0 ∧ p.eval a = 0 ∧
    ∀ i, p.coeff i ∈ Subfield.closure (Set.range ι) := by
  obtain ⟨m, hm⟩ := mem_Kf.1 a.2
  obtain ⟨P, hP0, hPc, hPa⟩ := algOver_of_isAlgebraic (mem_rof.1 hm)
  have hPK : ∀ i, P.coeff i ∈ Kf := fun i => rof_le_Kf m (fof_le_rof xx m _ (hPc i))
  obtain ⟨p, hp⟩ := lift_poly (K := Kf) Kf.subtype_injective P (fun i => ⟨⟨_, hPK i⟩, rfl⟩)
  refine ⟨p, ?_, ?_, fun i => ?_⟩
  · rintro rfl; simp at hp; exact hP0 hp.symm
  · apply Kf.subtype_injective
    rw [map_zero, ← eval₂_hom]
    change eval₂ (algebraMap Kf ℝ*) _ p = 0
    rw [eval₂_eq_eval_map, hp]; exact hPa
  · have hc : (p.coeff i : ℝ*) = P.coeff i := by
      have := congrArg (fun q => q.coeff i) hp
      simp only [coeff_map] at this
      exact this
    have : p.coeff i = ⟨P.coeff i, hPK i⟩ := Subtype.ext hc
    rw [this]; exact fof_le_closure m _ (hPc i) _

lemma bdd_of_abs_le_nat {a : Kf} {n : ℕ} (h : |a| ≤ n) : Bdd (a : ℝ*) := by
  rw [bdd_iff]; refine ⟨n, ?_⟩
  rw [← abs_val]; exact h

lemma fin_rat (f : P) (h : ∃ n : ℕ, |ι f| ≤ n) : ∃ q : ℚ, f = MvPolynomial.C q := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨N, hN⟩ := aeval_mem_aof f
  obtain ⟨q, hq⟩ := (inv_all N).1 _ hN (bdd_of_abs_le_nat hn)
  refine ⟨q, ι_injective (Subtype.ext ?_)⟩
  rw [ι_val, ι_val, hq, MvPolynomial.aeval_C, eq_ratCast]

lemma aof_sub_range (n : ℕ) {c : ℝ*} (hc : c ∈ Aof xx n) : ∃ f : P, MvPolynomial.aeval xx f = c := by
  have h1 : Aof xx n ≤ Algebra.adjoin ℚ (Set.range xx) :=
    Algebra.adjoin_mono (Set.image_subset_range _ _)
  have h2 := h1 hc
  rw [Algebra.adjoin_range_eq_range_aeval] at h2
  exact h2

lemma dense (a : Kf) : ∃ f : P, ∃ n : ℕ, |a - ι f| ≤ n := by
  obtain ⟨m, hm⟩ := mem_Kf.1 a.2
  obtain ⟨k, hk⟩ := enum_surj _ (rof_countable xx m) hm
  set n := Nat.pair m k
  have ht : target xx n = a := by simp only [target, n, Nat.unpair_pair]; exact hk
  have hsmall : ∀ f : P, ∀ N : ℕ, |(a : ℝ*) - MvPolynomial.aeval xx f| ≤ N → |a - ι f| ≤ N := by
    intro f N h
    have : ((a - ι f : Kf) : ℝ*) = (a : ℝ*) - MvPolynomial.aeval xx f := rfl
    have h' : ((|a - ι f| : Kf) : ℝ*) ≤ ((N : Kf) : ℝ*) := by
      rw [abs_val, this]; simpa using h
    exact h'
  by_cases hfar : Far (target xx n) (Aof xx n)
  · refine ⟨MvPolynomial.X (n + 1), 1, hsmall _ _ ?_⟩
    rw [MvPolynomial.aeval_X, xx_succ, next, if_pos hfar, ht, mul_one, sub_add_cancel_left,
      abs_neg, ← coe_abs, Nat.cast_one, ← coe_one, coe_le_coe]
    obtain ⟨h0, h1, -⟩ := dlt_spec (Rof xx n) (rof_countable xx n)
    rw [abs_of_pos h0]; exact h1.le
  · simp only [Far, not_forall, not_not] at hfar
    obtain ⟨c, hc, hb⟩ := hfar
    obtain ⟨f, rfl⟩ := aof_sub_range n hc
    obtain ⟨N, hN⟩ := bdd_iff.1 hb
    exact ⟨f, N, hsmall _ _ (by rw [← ht]; exact hN)⟩

lemma x0_inf (n : ℕ) : (n : Kf) < ι (MvPolynomial.X 0) := by
  show ((n : Kf) : ℝ*) < (ι (MvPolynomial.X 0) : ℝ*)
  rw [ι_val, MvPolynomial.aeval_X, xx_zero]
  simpa using natCast_lt_omega n

lemma bound (f : P) : ∃ k : ℕ, |ι f| ≤ ι (MvPolynomial.X 0) ^ k := by
  obtain ⟨N, hN⟩ := aeval_mem_aof f
  obtain ⟨k, hk⟩ := tame_le ((inv_all N).2.1 _ (aof_le_rof xx N _ hN))
  refine ⟨k, ?_⟩
  show ((|ι f| : Kf) : ℝ*) ≤ ((ι (MvPolynomial.X 0) ^ k : Kf) : ℝ*)
  rw [abs_val, SubmonoidClass.coe_pow, ι_val, ι_val, MvPolynomial.aeval_X, xx_zero]
  exact hk

/-- **B4 Lemma A (formerly Axiom 3).** -/
theorem skeleton_exists : ∃ (K : Type) (_ : Field K) (_ : LinearOrder K)
    (_ : IsStrictOrderedRing K) (ι : P →+* K), Skeleton K ι :=
  ⟨Kf, inferInstance, inferInstance, inferInstance, ι,
    { inj := ι_injective
      rc := rc
      algebraic := algebraic
      fin_rat := fin_rat
      dense := dense
      x0_inf := x0_inf
      bound := bound }⟩

end

end Failing.Skel
