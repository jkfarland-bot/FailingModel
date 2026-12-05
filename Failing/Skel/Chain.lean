module

public import Mathlib.RingTheory.Algebraic.Cardinality

public import Failing.Skel.Step

@[expose] public section

/-!
# Wilkie's chain inside `ℝ*`

`x₀ = ω`; at stage `n` the target `a` is the `k`-th element of `R_m` where `n = ⟪m, k⟫`, and
`x_{n+1} = a + δ` if `a` is far from `A_n`, else `x_{n+1} = δ ω`.
-/

open Polynomial ArchimedeanClass Hyperreal

namespace Failing.Skel

noncomputable section

def Aof (x : ℕ → ℝ*) (n : ℕ) : Subalgebra ℚ ℝ* := Algebra.adjoin ℚ (x '' Set.Iic n)
def Fof (x : ℕ → ℝ*) (n : ℕ) : Subfield ℝ* := Subfield.closure (x '' Set.Iic n)
def Rof' (x : ℕ → ℝ*) (n : ℕ) : IntermediateField (Fof x n) ℝ* := algebraicClosure (Fof x n) ℝ*
def Rof (x : ℕ → ℝ*) (n : ℕ) : Subfield ℝ* := (Rof' x n).toSubfield

open Classical in
def enum (S : Subfield ℝ*) : ℕ → ℝ* :=
  if h : (S : Set ℝ*).Countable then (h.exists_eq_range ⟨0, S.zero_mem⟩).choose else fun _ => 0

open Classical in
def dlt (R : Subfield ℝ*) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Avoids (Res R) δ then h.choose else 1 / 2

def target (x : ℕ → ℝ*) (n : ℕ) : ℝ* := enum (Rof x n.unpair.1) n.unpair.2

open Classical in
def next (x : ℕ → ℝ*) (n : ℕ) : ℝ* :=
  if Far (target x n) (Aof x n) then target x n + (dlt (Rof x n) : ℝ*) * 1
  else 0 + (dlt (Rof x n) : ℝ*) * ω

def seq : ℕ → ℕ → ℝ*
  | 0 => fun _ => ω
  | n + 1 => Function.update (seq n) (n + 1) (next (seq n) n)

def xx (i : ℕ) : ℝ* := seq i i

/-! ### Basic properties of the stages -/

lemma mem_rof {x : ℕ → ℝ*} {n : ℕ} {y : ℝ*} : y ∈ Rof x n ↔ IsAlgebraic (Fof x n) y :=
  mem_algebraicClosure_iff

lemma image_congr {x y : ℕ → ℝ*} {n m : ℕ} (h : ∀ i ≤ n, x i = y i) (hm : m ≤ n) :
    x '' Set.Iic m = y '' Set.Iic m :=
  Set.image_congr fun i hi => h i (le_trans hi hm)

lemma rof_congr {F G : Subfield ℝ*} (h : F = G) :
    (algebraicClosure F ℝ*).toSubfield = (algebraicClosure G ℝ*).toSubfield := by
  subst h; rfl

lemma next_congr {x y : ℕ → ℝ*} {n : ℕ} (h : ∀ i ≤ n, x i = y i) : next x n = next y n := by
  have h1 : Aof x n = Aof y n := by simp only [Aof, image_congr h le_rfl]
  have h2 : ∀ m ≤ n, Rof x m = Rof y m := by
    intro m hm
    have hF : Fof x m = Fof y m := by simp only [Fof, image_congr h hm]
    exact rof_congr hF
  have h3 : target x n = target y n := by
    simp only [target, h2 _ (Nat.unpair_left_le n)]
  simp only [next]
  rw [h3, h1, h2 n le_rfl]

lemma seq_stable : ∀ n i, i ≤ n → seq n i = xx i := by
  intro n
  induction n with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · simp only [seq]
      rw [Function.update_of_ne (by omega)]
      exact ih i (by omega)
    · rfl

lemma xx_zero : xx 0 = ω := rfl

lemma xx_succ (n : ℕ) : xx (n + 1) = next xx n := by
  show seq (n + 1) (n + 1) = _
  simp only [seq, Function.update_self]
  exact next_congr fun i hi => seq_stable n i hi

lemma Iic_succ_image (x : ℕ → ℝ*) (n : ℕ) :
    x '' Set.Iic (n + 1) = insert (x (n + 1)) (x '' Set.Iic n) := by
  rw [← Set.image_insert_eq]
  congr 1
  ext i; simp only [Set.mem_Iic, Set.mem_insert_iff]; omega

lemma Iic_zero_image (x : ℕ → ℝ*) : x '' Set.Iic 0 = insert (x 0) (x '' ∅) := by
  rw [Set.image_empty]
  ext y; simp [Set.mem_Iic, eq_comm]

lemma aof_le_fof (x : ℕ → ℝ*) (n : ℕ) : ∀ y ∈ Aof x n, y ∈ Fof x n := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact Subfield.subset_closure hz
  | algebraMap q => rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

lemma fof_le_rof (x : ℕ → ℝ*) (n : ℕ) : ∀ y ∈ Fof x n, y ∈ Rof x n := by
  intro y hy
  exact (Rof' x n).algebraMap_mem ⟨y, hy⟩

lemma aof_le_rof (x : ℕ → ℝ*) (n : ℕ) : ∀ y ∈ Aof x n, y ∈ Rof x n :=
  fun y hy => fof_le_rof x n y (aof_le_fof x n y hy)

lemma mem_aof_of_le {x : ℕ → ℝ*} {i n : ℕ} (h : i ≤ n) : x i ∈ Aof x n :=
  Algebra.subset_adjoin ⟨i, h, rfl⟩

lemma aof_mono {x : ℕ → ℝ*} {m n : ℕ} (h : m ≤ n) : Aof x m ≤ Aof x n :=
  Algebra.adjoin_mono (Set.image_mono (Set.Iic_subset_Iic.2 h))

lemma fof_mono {x : ℕ → ℝ*} {m n : ℕ} (h : m ≤ n) : Fof x m ≤ Fof x n :=
  Subfield.closure_mono (Set.image_mono (Set.Iic_subset_Iic.2 h))

/-- Algebraic over a subfield, in polynomial form. -/
def AlgOver (F : Subfield ℝ*) (y : ℝ*) : Prop := ∃ P : ℝ*[X], P ≠ 0 ∧ CoeffIn F P ∧ P.eval y = 0

/-- Lift a polynomial with coefficients in a subset to the subtype. -/
lemma lift_poly {K : Type*} [Field K] [Algebra K ℝ*] (hinj : Function.Injective (algebraMap K ℝ*))
    (P : ℝ*[X]) (hP : ∀ i, P.coeff i ∈ Set.range (algebraMap K ℝ*)) :
    ∃ p : K[X], p.map (algebraMap K ℝ*) = P := by
  choose c hc using hP
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (c i) * X ^ i, ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hc]

lemma isAlgebraic_of_algOver_if {B : Subfield ℝ*} (K : IntermediateField B ℝ*) {y : ℝ*}
    (h : AlgOver K.toSubfield y) : IsAlgebraic K y := by
  obtain ⟨P, hP0, hPc, hPy⟩ := h
  obtain ⟨p, hp⟩ := lift_poly (K := K) (fun a b h => Subtype.ext h) P
    (fun i => ⟨⟨P.coeff i, hPc i⟩, rfl⟩)
  refine ⟨p, ?_, ?_⟩
  · rintro rfl; simp at hp; exact hP0 hp.symm
  · rw [aeval_def, eval₂_eq_eval_map, hp, hPy]

lemma algOver_of_isAlgebraic {F : Subfield ℝ*} {y : ℝ*} (h : IsAlgebraic F y) : AlgOver F y := by
  obtain ⟨p, hp0, hpy⟩ := h
  refine ⟨p.map (algebraMap F ℝ*), ?_, fun i => ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (fun a b h => Subtype.ext h)).2 hp0
  · rw [coeff_map]; exact (p.coeff i).2
  · rw [← eval₂_eq_eval_map, ← aeval_def]; exact hpy

/-- Algebraic over `R_n` implies in `R_n`. -/
lemma mem_rof_of_algOver {x : ℕ → ℝ*} {n : ℕ} {y : ℝ*} (h : AlgOver (Rof x n) y) : y ∈ Rof x n := by
  have h1 : IsAlgebraic (Rof' x n) y := isAlgebraic_of_algOver_if (Rof' x n) h
  have h2 : IsAlgebraic (Fof x n) y := by
    haveI : Algebra.IsAlgebraic (Fof x n) (Rof' x n) := algebraicClosure.isAlgebraic _ _
    exact h1.restrictScalars _
  exact mem_rof.2 h2

lemma rof_mono {x : ℕ → ℝ*} {m n : ℕ} (h : m ≤ n) : ∀ y ∈ Rof x m, y ∈ Rof x n := by
  intro y hy
  apply mem_rof_of_algOver
  obtain ⟨P, hP0, hPc, hPy⟩ := algOver_of_isAlgebraic (mem_rof.1 hy)
  exact ⟨P, hP0, fun i => fof_le_rof x n _ (fof_mono h (hPc i)), hPy⟩

/-! ### Countability -/

lemma fof_countable (x : ℕ → ℝ*) (n : ℕ) : (Fof x n : Set ℝ*).Countable := by
  have h := Subfield.cardinalMk_closure_le_max (x '' Set.Iic n)
  have hfin : (x '' Set.Iic n).Finite := (Set.finite_Iic n).image x
  have : Cardinal.mk (x '' Set.Iic n) ≤ Cardinal.aleph0 := hfin.countable.le_aleph0
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  exact h.trans (max_le this le_rfl)

set_option synthInstance.maxHeartbeats 200000 in
lemma rof_countable (x : ℕ → ℝ*) (n : ℕ) : (Rof x n : Set ℝ*).Countable := by
  haveI : Countable (Fof x n) := (fof_countable x n).to_subtype
  haveI : Algebra.IsAlgebraic (Fof x n) (Rof' x n) := algebraicClosure.isAlgebraic _ _
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (Fof x n) (Rof' x n)
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  exact h.trans (max_le Cardinal.mk_le_aleph0 le_rfl)

lemma enum_mem (S : Subfield ℝ*) (hS : (S : Set ℝ*).Countable) (k : ℕ) : enum S k ∈ S := by
  simp only [enum, dif_pos hS]
  set h := hS.exists_eq_range ⟨0, S.zero_mem⟩
  have hk : h.choose k ∈ Set.range h.choose := ⟨k, rfl⟩
  rw [← h.choose_spec] at hk
  exact hk

lemma enum_surj (S : Subfield ℝ*) (hS : (S : Set ℝ*).Countable) {a : ℝ*} (ha : a ∈ S) :
    ∃ k, enum S k = a := by
  set h := hS.exists_eq_range ⟨0, S.zero_mem⟩
  have ha' : a ∈ (S : Set ℝ*) := ha
  rw [h.choose_spec] at ha'
  obtain ⟨k, hk⟩ := ha'
  exact ⟨k, by simp only [enum, dif_pos hS]; exact hk⟩

lemma dlt_spec (R : Subfield ℝ*) (hR : (R : Set ℝ*).Countable) :
    0 < dlt R ∧ dlt R < 1 ∧ Avoids (Res R) (dlt R) := by
  have hres : (Res R).Countable := by
    have : Res R ⊆ stdPart '' (R : Set ℝ*) := by
      rintro r ⟨y, hy, -, rfl⟩; exact ⟨y, hy, rfl⟩
    exact (hR.image _).mono this
  have h := exists_avoid _ hres
  simp only [dlt, dif_pos h]
  exact h.choose_spec

/-! ### The invariant -/

def Inv (n : ℕ) : Prop :=
  FinRat (Aof xx n) ∧ TameField (Rof xx n) ∧ AlgebraicIndepOn ℚ xx (Set.Iic n)

lemma rat_tame : TameField (⊥ : IntermediateField ℚ ℝ*).toSubfield := by
  intro y hy
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
  rw [eq_ratCast]; exact tame_rat q

lemma tame_rof_of {n : ℕ} {R : Subfield ℝ*} {A : Subalgebra ℚ ℝ*} {t : ℝ*} (hR : TameField R)
    (hg : GoodExt A R t) (hsub : ∀ y ∈ Fof xx n, y ∈ Subfield.closure ((R : Set ℝ*) ∪ {t})) :
    TameField (Rof xx n) := by
  have hF : TameField (Fof xx n) := fun y hy => tame_adjoin hR hg y (hsub y hy)
  intro y hy
  exact alg_tame (Fof xx n) hF (mem_rof.1 hy)

theorem inv_all : ∀ n, Inv n := by
  intro n
  induction n with
  | zero =>
    set R0 := (⊥ : IntermediateField ℚ ℝ*).toSubfield
    have hg : GoodExt (Algebra.adjoin ℚ ((xx '' ∅) : Set ℝ*)) R0 (xx 0) := by
      rw [Set.image_empty, Algebra.adjoin_empty, xx_zero]; exact base_good
    have hAR : ∀ y ∈ Algebra.adjoin ℚ ((xx '' ∅) : Set ℝ*), y ∈ R0 := by
      intro y hy
      rw [Set.image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hy
      obtain ⟨q, rfl⟩ := hy
      exact IntermediateField.mem_bot.2 ⟨q, rfl⟩
    have hfin0 : FinRat (Algebra.adjoin ℚ ((xx '' ∅) : Set ℝ*)) := by
      intro y hy _
      rw [Set.image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hy
      obtain ⟨q, rfl⟩ := hy
      exact ⟨q, by rw [eq_ratCast]⟩
    refine ⟨?_, ?_, ?_⟩
    · have := finRat_insert hfin0 hg
      rwa [← Iic_zero_image] at this
    · refine tame_rof_of rat_tame hg fun y hy => ?_
      refine Subfield.closure_mono ?_ hy
      rw [Iic_zero_image, Set.image_empty]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hz
      exact Or.inr hz
    · have h := AlgebraicIndepOn.insert (R := ℚ) (x := xx) (s := ∅) (i := 0)
        (algebraicIndependent_empty_type) (transcendental_of_good hAR hg)
      have hI : (insert 0 ∅ : Set ℕ) = Set.Iic 0 := by ext i; simp [Set.mem_Iic]
      rwa [hI] at h
  | succ n ih =>
    obtain ⟨hfin, htame, hind⟩ := ih
    set R := Rof xx n
    set A := Aof xx n
    have hRc := rof_countable xx n
    obtain ⟨hδ0, hδ1, hδ⟩ := dlt_spec R hRc
    set δ := dlt R
    have hAR : ∀ y ∈ A, y ∈ R := aof_le_rof xx n
    have hω : ω ∈ R := hAR _ (by rw [← xx_zero]; exact mem_aof_of_le (Nat.zero_le n))
    have hta : target xx n ∈ R := by
      have hm := Nat.unpair_left_le n
      exact rof_mono hm _ (enum_mem _ (rof_countable xx _) _)
    have hg : GoodExt A R (xx (n + 1)) := by
      rw [xx_succ]
      simp only [next]
      split_ifs with hfar
      · exact step A R hAR hfin htame hδ0 hδ1 hδ hta R.one_mem (by simp) (Or.inr ⟨rfl, hfar⟩)
      · refine step A R hAR hfin htame hδ0 hδ1 hδ R.zero_mem hω ?_ (Or.inl not_bdd_omega)
        rw [abs_of_pos omega_pos]; exact one_le_omega
    refine ⟨?_, ?_, ?_⟩
    · have := finRat_insert hfin hg
      rwa [← Iic_succ_image] at this
    · refine tame_rof_of htame hg fun y hy => ?_
      refine Subfield.closure_mono ?_ hy
      rw [Iic_succ_image]
      intro z hz
      rcases hz with rfl | hz
      · exact Or.inr rfl
      · exact Or.inl (fof_le_rof xx n z (Subfield.subset_closure hz))
    · have h := hind.insert (i := n + 1) (transcendental_of_good hAR hg)
      have hI : insert (n + 1) (Set.Iic n) = Set.Iic (n + 1) := by
        ext i; simp only [Set.mem_insert_iff, Set.mem_Iic]; omega
      rwa [hI] at h

end

end Failing.Skel
