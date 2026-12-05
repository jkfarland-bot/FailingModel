module

public import Failing.Pid.ModelR
public import Failing.Construct

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# ℓ-adic points of the tower (B5 Theorem 2, simplifications 1–2)

* `extend`: a field map `F → E` extends over a simple transcendental extension `F⟮t⟯`, sending `t`
  to any `w` that no nonzero polynomial kills.
* `exists_generic`: every residue disc of `ℤ_ℓ` contains points transcendental over a countable
  subfield.
-/

namespace Failing.Pid

open Polynomial IntermediateField
open scoped nonZeroDivisors

section Extend

variable {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L]

/-- Extend `σ : F → E` to `F⟮t⟯` with `t ↦ w`. -/
lemma extend (σ : F →+* E) {t : L} (ht : Transcendental F t) (w : E)
    (hw : ∀ g : F[X], g ≠ 0 → g.eval₂ σ w ≠ 0) :
    ∃ σ' : F⟮t⟯ →+* E, (∀ x : F, σ' (algebraMap F _ x) = σ x) ∧
      σ' (AdjoinSimple.gen F t) = w := by
  classical
  set e := RatFunc.algEquivOfTranscendental t ht
  have hφ : F[X]⁰ ≤ E⁰.comap (eval₂RingHom σ w) := by
    intro g hg
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, coe_eval₂RingHom]
    exact hw g (nonZeroDivisors.ne_zero hg)
  set φ := RatFunc.liftRingHom (eval₂RingHom σ w) hφ
  refine ⟨φ.comp e.symm.toAlgHom.toRingHom, fun x => ?_, ?_⟩
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgEquiv.toAlgHom_toRingHom,
      RingHom.coe_coe, AlgEquiv.commutes]
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, RatFunc.liftRingHom_algebraMap]
    simp
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgEquiv.toAlgHom_toRingHom,
      RingHom.coe_coe, e, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]
    simp

end Extend

section Generic


lemma padicInt_uncountable (ℓ : ℕ) [Fact ℓ.Prime] : ¬ (Set.univ : Set ℤ_[ℓ]).Countable := by
  intro h
  have hℓ1 : (1 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hℓ0 : ((ℓ : ℕ) : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hcov : (Set.univ : Set ℚ_[ℓ]) ⊆
      ⋃ k : ℕ, (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ]) / ((ℓ : ℕ) : ℚ_[ℓ]) ^ k) '' Set.univ := by
    intro x _
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ hℓ1
    have hn : ‖x * ((ℓ : ℕ) : ℚ_[ℓ]) ^ k‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
      have hpos : (0 : ℝ) < ((ℓ : ℕ) : ℝ) ^ k := by positivity
      rw [mul_inv_le_iff₀ hpos, one_mul]; exact hk.le
    refine Set.mem_iUnion.2 ⟨k, ⟨x * ((ℓ : ℕ) : ℚ_[ℓ]) ^ k, hn⟩, trivial, ?_⟩
    show x * ((ℓ : ℕ) : ℚ_[ℓ]) ^ k / ((ℓ : ℕ) : ℚ_[ℓ]) ^ k = x
    field_simp
  have hc : (Set.univ : Set ℚ_[ℓ]).Countable :=
    (Set.countable_iUnion fun k => h.image _).mono hcov
  have : Countable ℚ_[ℓ] := Set.countable_univ_iff.1 hc
  exact (padic_uncountable ⟨ℓ, Fact.out⟩).not_ge Cardinal.mk_le_aleph0

/-- A generic point in a residue disc. -/
lemma exists_generic (ℓ : ℕ) [Fact ℓ.Prime] {F : Type*} [Field F] [Countable F] (σ : F →+* ℚ_[ℓ])
    (c : ℤ_[ℓ]) : ∃ w : ℤ_[ℓ], PadicInt.toZMod w = PadicInt.toZMod c ∧
      ∀ g : F[X], g ≠ 0 → g.eval₂ σ (w : ℚ_[ℓ]) ≠ 0 := by
  classical
  let _ : Countable F[X] := .of_equiv (ℕ →₀ F)
    (AddMonoidAlgebra.coeffEquiv.symm.trans (Polynomial.toFinsuppIso F).toEquiv.symm)
  set Rt : Set ℚ_[ℓ] := ⋃ g : F[X], {x | g ≠ 0 ∧ g.eval₂ σ x = 0}
  have hRt : Rt.Countable := by
    refine Set.countable_iUnion fun g => ?_
    by_cases hg : g = 0
    · simp [hg]
    · refine ((g.map σ).roots.toFinset.finite_toSet.countable).mono ?_
      intro x hx
      have hm : g.map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hg
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hm, IsRoot.def, eval_map]
      exact hx.2
  set f : ℤ_[ℓ] → ℚ_[ℓ] := fun z => ((c + (ℓ : ℕ) * z : ℤ_[ℓ]) : ℚ_[ℓ])
  have hf : Function.Injective f := by
    intro z1 z2 h
    have h' : (c + (ℓ : ℕ) * z1 : ℤ_[ℓ]) = c + (ℓ : ℕ) * z2 := Subtype.ext h
    have hℓ0 : ((ℓ : ℕ) : ℤ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
    exact mul_left_cancel₀ hℓ0 (add_left_cancel h')
  have hpre : (f ⁻¹' Rt).Countable := hRt.preimage hf
  obtain ⟨z, hz⟩ : ∃ z, z ∉ f ⁻¹' Rt := by
    by_contra hcon; push Not at hcon
    exact padicInt_uncountable ℓ (hpre.mono fun z _ => hcon z)
  refine ⟨c + (ℓ : ℕ) * z, ?_, fun g hg h0 => hz (Set.mem_iUnion.2 ⟨g, hg, h0⟩)⟩
  rw [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

end Generic

/-! ### The shape of one level step -/

open Failing.Skel Hyperreal

lemma fq_mono {G H : Set ℝ*} (h : G ⊆ H) : FQ G ≤ FQ H := Subfield.closure_mono h

lemma dz_le_fq (G : Set ℝ*) : ∀ x ∈ DZ G, x ∈ FQ G := fun x hx => dq_le_fq G x (dz_le_dq G x hx)

/-- One step of the tower adds nothing, one free generator `t`, or a Bézout pair `t`,
`(1 - t a)/b`. -/
lemma level_shape (n : ℕ) :
    G (n + 1) = G n ∨
    (∃ t, GoodExt (DQ (G n)) (RQ (G n)) t ∧ G (n + 1) = insert t (G n)) ∨
    (∃ a b t : ℝ*, a ∈ DZ (G n) ∧ b ∈ DZ (G n) ∧ a ≠ 0 ∧ b ≠ 0 ∧
      GoodExt (DQ (G n)) (RQ (G n)) t ∧ G (n + 1) = insert t (insert ((1 - t * a) / b) (G n))) := by
  have h := linv_all n
  have hm : G (n / 2).unpair.1 ⊆ G n := G_mono (lvl_le n)
  obtain ⟨hδ0, hδ1, hδ⟩ := dlt_spec (RQ (G n)) (rq_countable h.fin)
  rw [G_succ]
  simp only [nextG]
  split_ifs with hpar hfar hsplit hbez
  · right; left
    have hta : tgt n (G (n / 2).unpair.1) ∈ RQ (G n) := by
      have hc : (RQ (G (n / 2).unpair.1) : Set ℝ*).Countable :=
        rq_countable ((h.fin).subset hm)
      exact rq_mono hm _ (enum_mem _ hc _)
    exact ⟨_, step (DQ (G n)) (RQ (G n)) (dq_le_rq _) h.finRat h.tame hδ0 hδ1 hδ hta
      (RQ (G n)).one_mem (by simp) (Or.inr ⟨rfl, hfar⟩), rfl⟩
  · right; left
    exact ⟨_, splitGen_good ⟨hpar, hsplit⟩, rfl⟩
  · left; rfl
  · right; right
    obtain ⟨ha, hb, -, -, -, ha0, hb0, -, -, hnc⟩ :=
      hbez.choose_spec.choose_spec.choose_spec
    set a := hbez.choose
    set b := hbez.choose_spec.choose
    have hbQ0 : (⟨b, dz_le_dq _ _ hb⟩ : DQ (G n)) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
    have hbinf : ¬ Bdd b := not_bdd_of_not_coprime h.finRat hbQ0 hnc
    have hb1 : 1 ≤ |b| := by
      by_contra h'; push Not at h'
      exact hbinf (bdd_of_abs_le (bdd_rat 1) (by simpa using h'.le))
    have hg := step (DQ (G n)) (RQ (G n)) (dq_le_rq _) h.finRat h.tame hδ0 hδ1 hδ
      (RQ (G n)).zero_mem (dq_le_rq _ _ (dz_le_dq _ _ hb)) hb1 (Or.inl hbinf)
    rw [zero_add] at hg
    exact ⟨a, b, _, ha, hb, ha0, hb0, hg, rfl⟩
  · left; rfl

lemma transc_fq {n : ℕ} {t : ℝ*} (hg : GoodExt (DQ (G n)) (RQ (G n)) t) :
    Transcendental (FQ (G n)) t := by
  rintro ⟨g, hg0, hgt⟩
  set P : ℝ*[X] := g.map (FQ (G n)).subtype
  have hP : CoeffIn (RQ (G n)) P := by
    intro i; simp only [P, coeff_map]; exact fq_le_rq _ _ (g.coeff i).2
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (FQ (G n)).subtype_injective).2 hg0
  apply (hg.2 P hP hP0).1
  rw [aeval_def] at hgt
  simp only [P]
  rw [eval_map]
  convert hgt
  ext x; rfl

/-- Extend a level map over a simple transcendental extension containing the next level. -/
lemma extend_level {n : ℕ} {E : Type*} [Field E] (σ : FQ (G n) →+* E) {t : ℝ*}
    (ht : Transcendental (FQ (G n)) t)
    (hle : ∀ x ∈ FQ (G (n + 1)), x ∈ (FQ (G n))⟮t⟯) (w : E)
    (hw : ∀ g : (FQ (G n))[X], g ≠ 0 → g.eval₂ σ w ≠ 0) :
    ∃ σ' : FQ (G (n + 1)) →+* E,
      (∀ x (hx : x ∈ FQ (G n)), σ' ⟨x, fq_mono (G_sub_succ n) hx⟩ = σ ⟨x, hx⟩) ∧
      (∀ ht' : t ∈ FQ (G (n + 1)), σ' ⟨t, ht'⟩ = w) := by
  obtain ⟨σ0, h1, h2⟩ := extend σ ht w hw
  let ι : FQ (G (n + 1)) →+* (FQ (G n))⟮t⟯ :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨σ0.comp ι, fun x hx => ?_, fun ht' => ?_⟩
  · rw [RingHom.comp_apply, ← h1]; rfl
  · rw [RingHom.comp_apply, ← h2]; rfl

/-! ### Residues on generators propagate to the whole `ℤ`-form -/


/-- `σ` sends `x` into `ℤ_ℓ` with residue `r`. -/
def HasRes (ℓ : ℕ) [Fact ℓ.Prime] (y : ℚ_[ℓ]) (r : ZMod ℓ) : Prop :=
  ∃ h : ‖y‖ ≤ 1, PadicInt.toZMod (⟨y, h⟩ : ℤ_[ℓ]) = r

lemma HasRes.add {ℓ : ℕ} [Fact ℓ.Prime] {y z : ℚ_[ℓ]} {r s : ZMod ℓ} (h1 : HasRes ℓ y r)
    (h2 : HasRes ℓ z s) : HasRes ℓ (y + z) (r + s) := by
  obtain ⟨h1, e1⟩ := h1; obtain ⟨h2, e2⟩ := h2
  refine ⟨(Padic.nonarchimedean _ _).trans (max_le h1 h2), ?_⟩
  rw [← e1, ← e2]; exact map_add PadicInt.toZMod (⟨y, h1⟩ : ℤ_[ℓ]) ⟨z, h2⟩

lemma HasRes.mul {ℓ : ℕ} [Fact ℓ.Prime] {y z : ℚ_[ℓ]} {r s : ZMod ℓ} (h1 : HasRes ℓ y r)
    (h2 : HasRes ℓ z s) : HasRes ℓ (y * z) (r * s) := by
  obtain ⟨h1, e1⟩ := h1; obtain ⟨h2, e2⟩ := h2
  refine ⟨by rw [norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h2, ?_⟩
  rw [← e1, ← e2]; exact map_mul PadicInt.toZMod (⟨y, h1⟩ : ℤ_[ℓ]) ⟨z, h2⟩

lemma HasRes.int (ℓ : ℕ) [Fact ℓ.Prime] (k : ℤ) : HasRes ℓ (k : ℚ_[ℓ]) (k : ZMod ℓ) :=
  ⟨by exact_mod_cast Padic.norm_int_le_one k,
    (congrArg PadicInt.toZMod (Subtype.ext (by simp) : (⟨(k : ℚ_[ℓ]), by
      exact_mod_cast Padic.norm_int_le_one k⟩ : ℤ_[ℓ]) = (k : ℤ_[ℓ]))).trans
      (map_intCast PadicInt.toZMod k)⟩

lemma HasRes.padicInt {ℓ : ℕ} [Fact ℓ.Prime] (w : ℤ_[ℓ]) : HasRes ℓ (w : ℚ_[ℓ]) (PadicInt.toZMod w) :=
  ⟨w.2, rfl⟩

/-- Residues on the generators give residues on all of `ℤ[G]`. -/
lemma hasRes_dz {ℓ : ℕ} [Fact ℓ.Prime] {Gm : Set ℝ*} (σ : FQ Gm →+* ℚ_[ℓ]) (ρ : DZ Gm →+* ZMod ℓ)
    (h : ∀ z (hz : z ∈ Gm), HasRes ℓ (σ ⟨z, Subfield.subset_closure hz⟩)
      (ρ ⟨z, Algebra.subset_adjoin hz⟩)) :
    ∀ x (hx : x ∈ DZ Gm), HasRes ℓ (σ ⟨x, dz_le_fq Gm x hx⟩) (ρ ⟨x, hx⟩) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap k =>
    have e1 : σ ⟨algebraMap ℤ ℝ* k, dz_le_fq Gm _ (Subalgebra.algebraMap_mem _ k)⟩ = (k : ℚ_[ℓ]) := by
      rw [show (⟨algebraMap ℤ ℝ* k, _⟩ : FQ Gm) = (k : FQ Gm) from Subtype.ext (by simp),
        map_intCast]
    have e2 : ρ ⟨algebraMap ℤ ℝ* k, Subalgebra.algebraMap_mem _ k⟩ = (k : ZMod ℓ) := by
      rw [show (⟨algebraMap ℤ ℝ* k, _⟩ : DZ Gm) = (k : DZ Gm) from Subtype.ext (by simp),
        map_intCast]
    rw [e1, e2]; exact HasRes.int ℓ k
  | add x y hx hy h1 h2 =>
    have := h1.add h2
    rw [← map_add, ← map_add] at this
    exact this
  | mul x y hx hy h1 h2 =>
    have := h1.mul h2
    rw [← map_mul, ← map_mul] at this
    exact this

lemma HasRes.of_mul {ℓ : ℕ} [Fact ℓ.Prime] {X B Y : ℚ_[ℓ]} {rb ry : ZMod ℓ} (hB : HasRes ℓ B rb)
    (hrb : rb ≠ 0) (hY : HasRes ℓ Y ry) (h : X * B = Y) : HasRes ℓ X (ry * rb⁻¹) := by
  obtain ⟨hB1, eB⟩ := hB; obtain ⟨hY1, eY⟩ := hY
  set B' : ℤ_[ℓ] := ⟨B, hB1⟩
  have hu : IsUnit B' := by
    by_contra hnu
    have : B' ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
      rw [PadicInt.ker_toZMod]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu
    exact hrb (eB ▸ this)
  have hB0 : B ≠ 0 := fun h0 => hu.ne_zero (Subtype.ext h0)
  set X' : ℤ_[ℓ] := ⟨Y, hY1⟩ * ↑(hu.unit⁻¹)
  have hX : (X' : ℚ_[ℓ]) = X := by
    have h1 : ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * B' = 1 := hu.unit.inv_mul
    have h2 : (((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) * B = 1 := by
      have := congrArg (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) h1
      simp only [PadicInt.coe_mul, PadicInt.coe_one] at this; exact this
    show Y * (((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = X
    rw [← h]; field_simp
    linear_combination X * h2
  refine ⟨hX ▸ X'.2, ?_⟩
  have e : (⟨X, hX ▸ X'.2⟩ : ℤ_[ℓ]) = X' := Subtype.ext hX.symm
  rw [e]
  have hm : PadicInt.toZMod X' = PadicInt.toZMod (⟨Y, hY1⟩ : ℤ_[ℓ]) *
      PadicInt.toZMod ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := map_mul _ _ _
  rw [hm, eY]
  congr 1
  have h1 : PadicInt.toZMod (((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) * rb = 1 := by
    have hh : ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * B' = 1 := hu.unit.inv_mul
    rw [← eB, ← map_mul, hh, map_one]
  exact eq_inv_of_mul_eq_one_left h1

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Residues on the generators of level `m`, against a point `ρ` of level `N ≥ m`. -/
def GenRes {N m : ℕ} (hm : m ≤ N) (σ : FQ (G m) →+* ℚ_[ℓ]) (ρ : DZ (G N) →+* ZMod ℓ) : Prop :=
  ∀ z (hz : z ∈ G m), HasRes ℓ (σ ⟨z, Subfield.subset_closure hz⟩)
    (ρ ⟨z, Algebra.subset_adjoin (G_mono hm hz)⟩)

lemma genRes_dz {N m : ℕ} (hm : m ≤ N) (σ : FQ (G m) →+* ℚ_[ℓ]) (ρ : DZ (G N) →+* ZMod ℓ)
    (h : GenRes ℓ hm σ ρ) :
    ∀ x (hx : x ∈ DZ (G m)), HasRes ℓ (σ ⟨x, dz_le_fq _ x hx⟩) (ρ ⟨x, dzG_mono hm hx⟩) :=
  hasRes_dz σ (ρ.comp (Subalgebra.inclusion (dzG_mono hm)).toRingHom) h

lemma lift_res (r : ZMod ℓ) : ∃ c : ℤ_[ℓ], PadicInt.toZMod c = r := ⟨(r.val : ℤ_[ℓ]), by simp⟩

lemma mem_adj_of {F : Subfield ℝ*} {t x : ℝ*} (hx : x ∈ F) : x ∈ F⟮t⟯ :=
  F⟮t⟯.algebraMap_mem (⟨x, hx⟩ : F)

lemma fq_le_adj {n : ℕ} {t : ℝ*} {S : Set ℝ*} (hS : ∀ z ∈ S, z ∈ (FQ (G n))⟮t⟯) :
    ∀ x ∈ FQ (S ∪ G n), x ∈ (FQ (G n))⟮t⟯ := by
  intro x hx
  refine (Subfield.closure_le (t := ((FQ (G n))⟮t⟯).toSubfield)).2 ?_ hx
  rintro z (hz | hz)
  · exact hS z hz
  · exact mem_adj_of (Subfield.subset_closure hz)


private abbrev StepHomResult (n N : ℕ) (ρ : DZ (G N) →+* ZMod ℓ)
    (σ : FQ (G n) →+* ℚ_[ℓ]) : Prop :=
  ∃ σ' : FQ (G (n + 1)) →+* ℚ_[ℓ],
    (∀ x (hx : x ∈ FQ (G n)), σ' ⟨x, fq_mono (G_sub_succ n) hx⟩ = σ ⟨x, hx⟩) ∧
    (∀ h : n + 1 ≤ N, GenRes ℓ h σ' ρ)

private lemma step_hom_on_old (n N : ℕ) (ρ : DZ (G N) →+* ZMod ℓ)
    (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n + 1 ≤ N, GenRes ℓ (Nat.le_of_succ_le h) σ ρ) :
    ∀ (σ' : FQ (G (n + 1)) →+* ℚ_[ℓ]),
    (∀ x (hx : x ∈ FQ (G n)), σ' ⟨x, fq_mono (G_sub_succ n) hx⟩ = σ ⟨x, hx⟩) →
    ∀ (h : n + 1 ≤ N) z (hz : z ∈ G n), HasRes ℓ (σ' ⟨z, Subfield.subset_closure
      (G_sub_succ n hz)⟩) (ρ ⟨z, Algebra.subset_adjoin (G_mono h (G_sub_succ n hz))⟩) := by
  intro σ' hc h z hz
  have hv : σ' ⟨z, Subfield.subset_closure (G_sub_succ n hz)⟩ =
      σ ⟨z, Subfield.subset_closure hz⟩ := hc z (Subfield.subset_closure hz)
  exact Eq.mp (congrArg (fun value =>
    HasRes ℓ value (ρ ⟨z, Algebra.subset_adjoin (G_mono h (G_sub_succ n hz))⟩)) hv.symm)
      (hσ h z hz)

private lemma step_hom_same (n N : ℕ) (ρ : DZ (G N) →+* ZMod ℓ)
    (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n + 1 ≤ N, GenRes ℓ (Nat.le_of_succ_le h) σ ρ)
    (heq : G (n + 1) = G n) : StepHomResult ℓ n N ρ σ := by
  have hFQ : FQ (G (n + 1)) = FQ (G n) := congrArg FQ heq
  let ι : FQ (G (n + 1)) →+* FQ (G n) := Subfield.inclusion (le_of_eq hFQ)
  refine ⟨σ.comp ι, fun x hx => rfl, fun h z hz => ?_⟩
  have hz' : z ∈ G n := Eq.mp (congrArg (fun stage => z ∈ stage) heq) hz
  exact step_hom_on_old ℓ n N ρ σ hσ (σ.comp ι) (fun x hx => rfl) h z hz'

set_option maxHeartbeats 1000000 in
private lemma step_hom_adjoin (n N : ℕ) (ρ : DZ (G N) →+* ZMod ℓ)
    (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n + 1 ≤ N, GenRes ℓ (Nat.le_of_succ_le h) σ ρ)
    {t : ℝ*} (hg : GoodExt (DQ (G n)) (RQ (G n)) t)
    (heq : G (n + 1) = insert t (G n)) : StepHomResult ℓ n N ρ σ := by
  have : Countable (FQ (G n)) := (fq_countable (linv_all n).fin).to_subtype
  have old := step_hom_on_old ℓ n N ρ σ hσ
  have ht := transc_fq hg
  have hle : ∀ x ∈ FQ (G (n + 1)), x ∈ (FQ (G n))⟮t⟯ := by
    rw [heq, show insert t (G n) = {t} ∪ G n by rfl]
    exact fq_le_adj (by rintro z rfl; exact mem_adjoin_simple_self _ _)
  have htG : t ∈ G (n + 1) := by rw [heq]; exact Set.mem_insert _ _
  obtain ⟨w, hwr, hw⟩ : ∃ w : ℤ_[ℓ], (∀ h : n + 1 ≤ N, PadicInt.toZMod w =
      ρ ⟨t, Algebra.subset_adjoin (G_mono h htG)⟩) ∧
      ∀ g : (FQ (G n))[X], g ≠ 0 → g.eval₂ σ (w : ℚ_[ℓ]) ≠ 0 := by
    by_cases hN : n + 1 ≤ N
    · obtain ⟨c, hc⟩ := lift_res ℓ (ρ ⟨t, Algebra.subset_adjoin (G_mono hN htG)⟩)
      obtain ⟨w, hw1, hw2⟩ := exists_generic ℓ σ c
      exact ⟨w, fun _ => hw1.trans hc, hw2⟩
    · obtain ⟨w, -, hw2⟩ := exists_generic ℓ σ 0
      exact ⟨w, fun h => absurd h hN, hw2⟩
  obtain ⟨σ', hc, hval⟩ := extend_level σ ht hle (w : ℚ_[ℓ]) hw
  refine ⟨σ', hc, fun h z hz => ?_⟩
  have hz' := hz
  rw [heq] at hz'
  rcases hz' with hzt | hz'
  · convert HasRes.padicInt w using 1
    · exact (congrArg σ' (Subtype.ext (a2 := ⟨t, Subfield.subset_closure htG⟩) hzt)).trans (hval _)
    · exact ((congrArg ρ (Subtype.ext (a2 := ⟨t, Algebra.subset_adjoin (G_mono h htG)⟩) hzt)).trans (hwr h).symm)
  · exact old σ' hc h z hz'

set_option maxHeartbeats 2500000 in
private lemma step_hom_bezout (n N : ℕ) (ρ : DZ (G N) →+* ZMod ℓ)
    (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n + 1 ≤ N, GenRes ℓ (Nat.le_of_succ_le h) σ ρ)
    {a b t : ℝ*} (ha : a ∈ DZ (G n)) (hb : b ∈ DZ (G n))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hg : GoodExt (DQ (G n)) (RQ (G n)) t)
    (heq : G (n + 1) = insert t (insert ((1 - t * a) / b) (G n))) :
    StepHomResult ℓ n N ρ σ := by
  have : Countable (FQ (G n)) := (fq_countable (linv_all n).fin).to_subtype
  have old := step_hom_on_old ℓ n N ρ σ hσ
  set v := (1 - t * a) / b with hvdef
  have hrel : a * t + b * v = 1 := by rw [hvdef]; field_simp; ring
  have ht := transc_fq hg
  have haF : a ∈ FQ (G n) := dz_le_fq _ a ha
  have hbF : b ∈ FQ (G n) := dz_le_fq _ b hb
  have hv : Transcendental (FQ (G n)) v := by
    have ha' : (⟨a, haF⟩ : FQ (G n)) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    exact transcendental_of_rel (A := FQ (G n)) (b := ⟨b, hbF⟩) ha' hrel ht
  have hG2 : G (n + 1) = {t, v} ∪ G n := by rw [heq]; ext; simp [or_assoc]
  have htG : t ∈ G (n + 1) := by rw [heq]; exact Set.mem_insert _ _
  have hvG : v ∈ G (n + 1) := by rw [heq]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hleT : ∀ x ∈ FQ (G (n + 1)), x ∈ (FQ (G n))⟮t⟯ := by
    rw [hG2]
    refine fq_le_adj ?_
    rintro z (rfl | rfl)
    · exact mem_adjoin_simple_self _ _
    · exact div_mem (sub_mem (one_mem _) (mul_mem (mem_adjoin_simple_self _ _)
        (mem_adj_of haF))) (mem_adj_of hbF)
  have hleV : ∀ x ∈ FQ (G (n + 1)), x ∈ (FQ (G n))⟮v⟯ := by
    rw [hG2]
    refine fq_le_adj ?_
    rintro z (rfl | rfl)
    · have : z = (1 - b * v) / a := by
        rw [eq_div_iff ha0]; linear_combination hrel
      rw [this]
      exact div_mem (sub_mem (one_mem _) (mul_mem (mem_adj_of hbF)
        (mem_adjoin_simple_self _ _))) (mem_adj_of haF)
    · exact mem_adjoin_simple_self _ _
  -- the relation inside the next level
  have hrelF : ∀ σ' : FQ (G (n + 1)) →+* ℚ_[ℓ],
      σ' ⟨a, fq_mono (G_sub_succ n) haF⟩ * σ' ⟨t, Subfield.subset_closure htG⟩ +
      σ' ⟨b, fq_mono (G_sub_succ n) hbF⟩ * σ' ⟨v, Subfield.subset_closure hvG⟩ = 1 := by
    intro σ'
    rw [← map_mul, ← map_mul, ← map_add, ← map_one σ']
    congr 1; exact Subtype.ext hrel
  by_cases hN : n + 1 ≤ N
  · have hnN : n ≤ N := Nat.le_of_succ_le hN
    have hA := genRes_dz ℓ hnN σ ρ (hσ hN) a ha
    have hB := genRes_dz ℓ hnN σ ρ (hσ hN) b hb
    set ra := ρ ⟨a, dzG_mono hnN ha⟩
    set rb := ρ ⟨b, dzG_mono hnN hb⟩
    set rt := ρ ⟨t, Algebra.subset_adjoin (G_mono hN htG)⟩
    set rv := ρ ⟨v, Algebra.subset_adjoin (G_mono hN hvG)⟩
    have hρ : ra * rt + rb * rv = 1 := by
      simp only [ra, rb, rt, rv]
      rw [← map_mul, ← map_mul, ← map_add, ← map_one ρ]
      congr 1; exact Subtype.ext hrel
    by_cases hrb : rb ≠ 0
    · obtain ⟨c, hc⟩ := lift_res ℓ rt
      obtain ⟨w, hw1, hw2⟩ := exists_generic ℓ σ c
      obtain ⟨σ', hc', hval⟩ := extend_level σ ht hleT (w : ℚ_[ℓ]) hw2
      refine ⟨σ', hc', fun h z hz => ?_⟩
      have hz' := hz
      rw [heq] at hz'
      rcases hz' with hzt | hzv | hz'
      · convert HasRes.padicInt w using 1
        · exact (congrArg σ' (Subtype.ext (a2 := ⟨t, Subfield.subset_closure htG⟩) hzt)).trans (hval _)
        · exact (congrArg ρ (Subtype.ext (a2 := ⟨t, Algebra.subset_adjoin (G_mono h htG)⟩) hzt)).trans (hw1.trans hc).symm
      · have hrel' := hrelF σ'
        rw [hc' a haF, hc' b hbF, hval (Subfield.subset_closure htG)] at hrel'
        rw [show (⟨z, Subfield.subset_closure hz⟩ : FQ (G (n + 1))) =
          ⟨v, Subfield.subset_closure hvG⟩ from Subtype.ext hzv,
          show (⟨z, Algebra.subset_adjoin (G_mono h hz)⟩ : DZ (G N)) =
          ⟨v, Algebra.subset_adjoin (G_mono hN hvG)⟩ from Subtype.ext hzv]
        have hY : HasRes ℓ (1 - σ ⟨a, haF⟩ * w) (1 - ra * rt) := by
          have h1 := (HasRes.int ℓ 1).add ((HasRes.int ℓ (-1)).mul (hA.mul
            ((HasRes.padicInt w))))
          rw [hw1.trans hc] at h1
          convert h1 using 1 <;> push_cast <;> ring
        have := HasRes.of_mul (X := σ' ⟨v, Subfield.subset_closure hvG⟩) hB hrb hY
          (by rw [mul_comm]; linear_combination hrel')
        convert this using 1
        rw [eq_mul_inv_iff_mul_eq₀ hrb]; linear_combination hρ
      · exact old σ' hc' h z hz'
    · push Not at hrb
      have hra : ra ≠ 0 := by
        intro h0; rw [h0, hrb] at hρ; simp at hρ
      obtain ⟨c, hc⟩ := lift_res ℓ rv
      obtain ⟨w, hw1, hw2⟩ := exists_generic ℓ σ c
      obtain ⟨σ', hc', hval⟩ := extend_level σ hv hleV (w : ℚ_[ℓ]) hw2
      refine ⟨σ', hc', fun h z hz => ?_⟩
      have hz' := hz
      rw [heq] at hz'
      rcases hz' with hzt | hzv | hz'
      · have hrel' := hrelF σ'
        rw [hc' a haF, hc' b hbF, hval (Subfield.subset_closure hvG)] at hrel'
        rw [show (⟨z, Subfield.subset_closure hz⟩ : FQ (G (n + 1))) =
          ⟨t, Subfield.subset_closure htG⟩ from Subtype.ext hzt,
          show (⟨z, Algebra.subset_adjoin (G_mono h hz)⟩ : DZ (G N)) =
          ⟨t, Algebra.subset_adjoin (G_mono hN htG)⟩ from Subtype.ext hzt]
        have hY : HasRes ℓ (1 - σ ⟨b, hbF⟩ * w) (1 - rb * rv) := by
          have h1 := (HasRes.int ℓ 1).add ((HasRes.int ℓ (-1)).mul (hB.mul
            ((HasRes.padicInt w))))
          rw [hw1.trans hc] at h1
          convert h1 using 1 <;> push_cast <;> ring
        have := HasRes.of_mul (X := σ' ⟨t, Subfield.subset_closure htG⟩) hA hra hY
          (by rw [mul_comm]; linear_combination hrel')
        convert this using 1
        rw [eq_mul_inv_iff_mul_eq₀ hra]; linear_combination hρ
      · convert HasRes.padicInt w using 1
        · exact (congrArg σ' (Subtype.ext (a2 := ⟨v, Subfield.subset_closure hvG⟩) hzv)).trans (hval _)
        · exact (congrArg ρ (Subtype.ext (a2 := ⟨v, Algebra.subset_adjoin (G_mono h hvG)⟩) hzv)).trans (hw1.trans hc).symm
      · exact old σ' hc' h z hz'
  · obtain ⟨w, -, hw2⟩ := exists_generic ℓ σ 0
    obtain ⟨σ', hc', -⟩ := extend_level σ ht hleT (w : ℚ_[ℓ]) hw2
    exact ⟨σ', hc', fun h => absurd h hN⟩

/-- **One level of an `ℓ`-adic decision.** -/
lemma step_hom (n N : ℕ) (ρ : DZ (G N) →+* ZMod ℓ) (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n + 1 ≤ N, GenRes ℓ (Nat.le_of_succ_le h) σ ρ) :
    ∃ σ' : FQ (G (n + 1)) →+* ℚ_[ℓ],
      (∀ x (hx : x ∈ FQ (G n)), σ' ⟨x, fq_mono (G_sub_succ n) hx⟩ = σ ⟨x, hx⟩) ∧
      (∀ h : n + 1 ≤ N, GenRes ℓ h σ' ρ) := by
  rcases level_shape n with heq | ⟨t, hg, heq⟩ | ⟨a, b, t, ha, hb, ha0, hb0, hg, heq⟩
  · exact step_hom_same ℓ n N ρ σ hσ heq
  · exact step_hom_adjoin ℓ n N ρ σ hσ hg heq
  · exact step_hom_bezout ℓ n N ρ σ hσ ha hb ha0 hb0 hg heq

/-! ### The base level and the whole decision -/

lemma omega_transc : Transcendental ℚ ω := by
  obtain ⟨-, -, hind⟩ := inv_all 0
  have := hind.transcendental ⟨0, by simp⟩
  simpa [xx_zero] using this

lemma base_hom (N : ℕ) (ρ : DZ (G N) →+* ZMod ℓ) :
    ∃ σ : FQ (G 0) →+* ℚ_[ℓ], ∀ h : 0 ≤ N, GenRes ℓ h σ ρ := by
  have hωG : ω ∈ G 0 := by rw [G_zero]; rfl
  obtain ⟨c, hc⟩ := lift_res ℓ (ρ ⟨ω, Algebra.subset_adjoin (G_mono (Nat.zero_le N) hωG)⟩)
  obtain ⟨w, hw1, hw2⟩ := exists_generic ℓ (Rat.castHom ℚ_[ℓ]) c
  obtain ⟨σ0, -, hval⟩ := extend (Rat.castHom ℚ_[ℓ]) omega_transc (w : ℚ_[ℓ]) hw2
  have hle : ∀ x ∈ FQ (G 0), x ∈ ℚ⟮ω⟯ := by
    intro x hx
    refine (Subfield.closure_le (t := (ℚ⟮ω⟯).toSubfield)).2 ?_ hx
    intro z hz
    rw [G_zero] at hz
    rw [Set.mem_singleton_iff.1 hz]
    exact mem_adjoin_simple_self _ _
  let ι : FQ (G 0) →+* ℚ⟮ω⟯ :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨σ0.comp ι, fun h z hz => ?_⟩
  have hz' : z = ω := by rw [G_zero] at hz; exact hz
  convert HasRes.padicInt w using 1
  · exact (congrArg (σ0.comp ι) (Subtype.ext (a2 := ⟨ω, Subfield.subset_closure hωG⟩) hz')).trans
      hval
  · exact (congrArg ρ (Subtype.ext (a2 := ⟨ω, Algebra.subset_adjoin (G_mono h hωG)⟩) hz')).trans
      (hw1.trans hc).symm

/-- A decision at `ℓ`: a level `N` and a point of `ℤ[G N]` mod `ℓ`. -/
structure Dec where
  N : ℕ
  ρ : DZ (G N) →+* ZMod ℓ

variable {ℓ}

/-- The level maps of a decision. -/
noncomputable def sig (d : Dec ℓ) : (n : ℕ) → {σ : FQ (G n) →+* ℚ_[ℓ] //
    ∀ h : n ≤ d.N, GenRes ℓ h σ d.ρ}
  | 0 => ⟨(base_hom ℓ d.N d.ρ).choose, (base_hom ℓ d.N d.ρ).choose_spec⟩
  | n + 1 =>
    let h := step_hom ℓ n d.N d.ρ (sig d n).1 (fun h => (sig d n).2 (Nat.le_of_succ_le h))
    ⟨h.choose, h.choose_spec.2⟩

lemma sig_succ (d : Dec ℓ) (n : ℕ) (x : ℝ*) (hx : x ∈ FQ (G n)) :
    (sig d (n + 1)).1 ⟨x, fq_mono (G_sub_succ n) hx⟩ = (sig d n).1 ⟨x, hx⟩ :=
  (step_hom ℓ n d.N d.ρ (sig d n).1 (fun h => (sig d n).2 (Nat.le_of_succ_le h))).choose_spec.1 x hx

lemma sig_mono (d : Dec ℓ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ*) (hx : x ∈ FQ (G m)) :
    (sig d n).1 ⟨x, fq_mono (G_mono hmn) hx⟩ = (sig d m).1 ⟨x, hx⟩ := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    exact sig_succ d n x (fq_mono (G_mono hmn) hx)

lemma mem_D_lvl {x : ℝ*} (hx : x ∈ D) : ∃ n, x ∈ FQ (G n) := by
  obtain ⟨n, hn⟩ := mem_D.1 hx; exact ⟨n, dq_le_fq _ x hn⟩

open Classical in
/-- The value of a decision on an element of `D`. -/
noncomputable def tauF (d : Dec ℓ) (x : D) : ℚ_[ℓ] :=
  (sig d (Nat.find (mem_D_lvl x.2))).1 ⟨x, Nat.find_spec (mem_D_lvl x.2)⟩

lemma tauF_eq (d : Dec ℓ) (x : D) {n : ℕ} (hx : (x : ℝ*) ∈ FQ (G n)) :
    tauF d x = (sig d n).1 ⟨x, hx⟩ := by
  classical
  unfold tauF
  set m := Nat.find (mem_D_lvl x.2)
  have hm := Nat.find_spec (mem_D_lvl x.2)
  rw [← sig_mono d (le_max_left m n) _ hm, ← sig_mono d (le_max_right m n) _ hx]

/-- **The decision as a ring map `D → ℚ_ℓ`.** -/
noncomputable def tau (d : Dec ℓ) : D →+* ℚ_[ℓ] where
  toFun := tauF d
  map_one' := by
    rw [tauF_eq d 1 (n := 0) (one_mem _)]
    exact (sig d 0).1.map_one
  map_mul' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx; have hy' := dq_le_fq _ _ hy
    rw [tauF_eq d _ (n := n) (mul_mem hx' hy'), tauF_eq d x hx', tauF_eq d y hy', ← map_mul]
    rfl
  map_zero' := by
    rw [tauF_eq d 0 (n := 0) (zero_mem _)]
    exact (sig d 0).1.map_zero
  map_add' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx; have hy' := dq_le_fq _ _ hy
    rw [tauF_eq d _ (n := n) (add_mem hx' hy'), tauF_eq d x hx', tauF_eq d y hy', ← map_add]
    rfl

lemma tau_injective (d : Dec ℓ) : Function.Injective (tau d) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn⟩ := mem_D_lvl x.2
  have h0 : (sig d n).1 ⟨x, hn⟩ = 0 := by rw [← tauF_eq d x hn]; exact hx
  have := (map_eq_zero _).1 h0
  exact Subtype.ext (by simpa using congrArg Subtype.val this)

/-- On `ℤ[G N]` the decision has the prescribed residues. -/
lemma tau_res (d : Dec ℓ) (x : ℝ*) (hx : x ∈ DZ (G d.N)) :
    HasRes ℓ (tau d ⟨x, dq_le_D _ (dz_le_dq _ _ hx)⟩) (d.ρ ⟨x, hx⟩) := by
  have h := genRes_dz ℓ le_rfl (sig d d.N).1 d.ρ ((sig d d.N).2 le_rfl) x hx
  show HasRes ℓ (tauF d _) _
  rw [tauF_eq d _ (dz_le_fq _ x hx)]
  exact h

end Failing.Pid
