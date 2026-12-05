module

public import Failing.Skel.Roots

@[expose] public section

/-!
# One step of Wilkie's chain

`GoodExt A R t`: every nonconstant `P` with coefficients in `A` is infinite at `t`, and every nonzero
`P` with coefficients in `R` is nonzero and tame at `t`.  It holds for `t = a + δ b` when `b` is
infinite (any `a`), or when `b = 1` and `a` is at infinite distance from `A`.
-/

open Polynomial ArchimedeanClass Hyperreal

namespace Failing.Skel

/-- The finite elements of `A` are rational. -/
def FinRat (A : Subalgebra ℚ ℝ*) : Prop := ∀ y ∈ A, Bdd y → ∃ q : ℚ, y = q

/-- `a` is at infinite distance from every element of `A`. -/
def Far (a : ℝ*) (A : Subalgebra ℚ ℝ*) : Prop := ∀ c ∈ A, ¬ Bdd (a - c)

def CoeffIn (S : Set ℝ*) (P : ℝ*[X]) : Prop := ∀ i, P.coeff i ∈ S

def GoodExt (A : Subalgebra ℚ ℝ*) (R : Subfield ℝ*) (t : ℝ*) : Prop :=
  (∀ P : ℝ*[X], CoeffIn A P → 0 < P.natDegree → ¬ Bdd (P.eval t)) ∧
  (∀ P : ℝ*[X], CoeffIn R P → P ≠ 0 → P.eval t ≠ 0 ∧ Tame (P.eval t))

lemma eval_mem_of_coeffIn (R : Subfield ℝ*) {f : ℝ*[X]} (hf : CoeffIn R f) {a : ℝ*} (ha : a ∈ R) :
    f.eval a ∈ R := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hf i) (pow_mem ha _)

lemma rat_smul_mem (A : Subalgebra ℚ ℝ*) (q : ℚ) {y : ℝ*} (hy : y ∈ A) : (q : ℝ*) * y ∈ A := by
  have := A.smul_mem hy q
  rwa [Algebra.smul_def, eq_ratCast] at this

/-! ### The step lemma -/

theorem step (A : Subalgebra ℚ ℝ*) (R : Subfield ℝ*) (hAR : ∀ y ∈ A, y ∈ R) (hfin : FinRat A)
    (hR : TameField R) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : Avoids (Res R) δ)
    {a b : ℝ*} (ha : a ∈ R) (hb : b ∈ R) (hb1 : 1 ≤ |b|)
    (hcase : ¬ Bdd b ∨ (b = 1 ∧ Far a A)) : GoodExt A R (a + δ * b) := by
  -- the expansion `P(a + δ b) = ∑ c_k δ^k`
  have expand : ∀ P : ℝ*[X], P.eval (a + δ * b) =
      ∑ k ∈ Finset.range (P.natDegree + 1), ((taylor a P).coeff k * b ^ k) * (δ : ℝ*) ^ k := by
    intro P
    rw [← natDegree_taylor P a, add_comm, ← taylor_eval, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have cmem : ∀ P : ℝ*[X], CoeffIn R P → ∀ k, (taylor a P).coeff k * b ^ k ∈ R := by
    intro P hP k
    refine mul_mem ?_ (pow_mem hb _)
    rw [taylor_coeff]
    refine eval_mem_of_coeffIn R (fun n => ?_) ha
    rw [hasseDeriv_coeff]
    exact mul_mem (natCast_mem _ _) (hP _)
  have ctop : ∀ P : ℝ*[X], (taylor a P).coeff P.natDegree = P.leadingCoeff := by
    intro P
    rw [← leadingCoeff_taylor a P]
    simp only [leadingCoeff, natDegree_taylor]
  -- comparability with the largest coefficient
  have main : ∀ P : ℝ*[X], CoeffIn R P → P ≠ 0 → ∃ j ≤ P.natDegree, ∃ e : ℝ, 0 < e ∧
      (taylor a P).coeff j * b ^ j ≠ 0 ∧
      (∀ k ≤ P.natDegree, |(taylor a P).coeff k * b ^ k| ≤ |(taylor a P).coeff j * b ^ j|) ∧
      (e : ℝ*) * |(taylor a P).coeff j * b ^ j| ≤ |P.eval (a + δ * b)| ∧
      |P.eval (a + δ * b)| ≤ ((P.natDegree + 1 : ℕ) : ℝ*) * |(taylor a P).coeff j * b ^ j| := by
    intro P hP hP0
    set c : ℕ → ℝ* := fun k => (taylor a P).coeff k * b ^ k
    have hb0 : b ≠ 0 := by rintro rfl; rw [abs_zero] at hb1; exact absurd hb1 (by norm_num)
    have hcd : c P.natDegree ≠ 0 := by
      simp only [c, ctop]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hP0) (pow_ne_zero _ hb0)
    obtain ⟨j, hj, hcj, hmax⟩ := exists_max P.natDegree c le_rfl hcd
    obtain ⟨e, he, hle⟩ := residue R hδ P.natDegree c (cmem P hP) hcj hmax hj
    refine ⟨j, hj, e, he, hcj, hmax, ?_, ?_⟩
    · rw [expand]; exact hle
    · rw [expand]; exact sum_le P.natDegree c hδ0.le hδ1.le hmax
  refine ⟨fun P hP hd => ?_, fun P hP hP0 => ?_⟩
  · have hPR : CoeffIn R P := fun i => hAR _ (hP i)
    have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hd
    obtain ⟨j, hj, e, he, hcj, hmax, hlow, -⟩ := main P hPR hP0
    -- some coefficient is infinite
    suffices hk : ∃ k ≤ P.natDegree, ¬ Bdd ((taylor a P).coeff k * b ^ k) by
      obtain ⟨k, hk, hkb⟩ := hk
      have hjb : ¬ Bdd ((taylor a P).coeff j * b ^ j) := fun h => hkb (bdd_of_abs_le h (hmax k hk))
      exact not_bdd_of_ge he hlow hjb
    set L := P.leadingCoeff
    have hL0 : L ≠ 0 := leadingCoeff_ne_zero.2 hP0
    have hLA : L ∈ A := hP _
    have hbd : 1 ≤ |b ^ P.natDegree| := by rw [abs_pow]; exact one_le_pow₀ hb1
    by_cases hLb : Bdd L
    · obtain ⟨q, hq⟩ := hfin L hLA hLb
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hL0 hq
      rcases hcase with hbinf | ⟨rfl, hfar⟩
      · refine ⟨P.natDegree, le_rfl, ?_⟩
        rw [ctop]
        refine not_bdd_of_ge (r := |(q : ℝ)|) (w := b) (by positivity) ?_ hbinf
        rw [abs_mul, show P.leadingCoeff = (q : ℝ*) from hq]
        have hqq : ((|(q : ℝ)| : ℝ) : ℝ*) = |(q : ℝ*)| := by
          rw [coe_abs]; congr 1; exact (map_ratCast Hyperreal.coeRingHom q)
        rw [hqq]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_pow]
        calc |b| = |b| ^ 1 := (pow_one _).symm
          _ ≤ |b| ^ P.natDegree := pow_le_pow_right₀ hb1 hd
      · -- `b = 1` and `a` is far from `A`: the coefficient of `δ^{d-1}` is infinite
        obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 1 := ⟨P.natDegree - 1, by omega⟩
        refine ⟨m, by omega, ?_⟩
        rw [one_pow, mul_one, taylor_coeff]
        set H := hasseDeriv m P
        have hH : ∀ n, H.coeff n = ((n + m).choose m : ℝ*) * P.coeff (n + m) := fun n =>
          hasseDeriv_coeff m P n
        have hHdeg : H.natDegree < 2 := by
          rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
          intro n hn
          rw [hH, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        have hev : H.eval a = P.coeff m + (m + 1 : ℝ*) * L * a := by
          rw [eval_eq_sum_range' hHdeg, Finset.sum_range_succ, Finset.sum_range_one, hH, hH]
          simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one,
            pow_one]
          rw [show 1 + m = m + 1 by omega, Nat.choose_succ_self_right]
          simp only [L, leadingCoeff, hm]; push_cast; ring
        rw [hev]
        intro hbdd
        -- `a` would be at finite distance from `-P_m / ((m+1) q)`
        set κ : ℚ := -(1 / ((m + 1 : ℚ) * q))
        have hκA : (κ : ℝ*) * P.coeff m ∈ A := rat_smul_mem A κ (hP m)
        apply hfar _ hκA
        have hm1 : ((m : ℝ*) + 1) ≠ 0 := by positivity
        have hqE : (q : ℝ*) ≠ 0 := by exact_mod_cast hq0
        have : a - (κ : ℝ*) * P.coeff m =
            ((1 / ((m + 1 : ℚ) * q) : ℚ) : ℝ*) * (P.coeff m + (m + 1 : ℝ*) * L * a) := by
          simp only [κ, hq]; push_cast; field_simp; ring
        rw [this]
        exact bdd_mul (bdd_rat _) hbdd
    · refine ⟨P.natDegree, le_rfl, ?_⟩
      rw [ctop]
      refine not_bdd_of_ge (r := 1) (w := L) one_pos ?_ hLb
      rw [abs_mul, Hyperreal.coe_one, one_mul]
      calc |L| = |L| * 1 := (mul_one _).symm
        _ ≤ |L| * |b ^ P.natDegree| := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  · obtain ⟨j, hj, e, he, hcj, hmax, hlow, hup⟩ := main P hP hP0
    have hcjR := cmem P hP j
    have hpos : 0 < |P.eval (a + δ * b)| :=
      lt_of_lt_of_le (mul_pos (coe_pos.2 he) (abs_pos.2 hcj)) hlow
    exact ⟨abs_pos.1 hpos, tame_of_comparable (hR _ hcjR) hcj he _ hlow hup⟩

/-! ### The base step `t = ω` -/

theorem base_good : GoodExt ⊥ (⊥ : IntermediateField ℚ ℝ*).toSubfield ω := by
  have hrat : ∀ P : ℝ*[X], CoeffIn (⊥ : IntermediateField ℚ ℝ*).toSubfield P →
      ∀ i, ∃ q : ℚ, P.coeff i = q := by
    intro P hP i
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (hP i)
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  refine ⟨fun P hP hd => ?_, fun P hP hP0 => ?_⟩
  · have hP' : ∀ i, ∃ q : ℚ, P.coeff i = q := by
      intro i
      obtain ⟨q, hq⟩ := Algebra.mem_bot.1 (hP i)
      exact ⟨q, by rw [← hq, eq_ratCast]⟩
    exact (omega_poly P (ne_zero_of_natDegree_gt hd) hP').2.2 hd
  · have := omega_poly P hP0 (hrat P hP)
    exact ⟨this.1, this.2.1⟩

/-! ### Consequences of `GoodExt` -/

lemma mem_adjoin_insert {s : Set ℝ*} {t y : ℝ*} (hy : y ∈ Algebra.adjoin ℚ (insert t s)) :
    ∃ P : ℝ*[X], CoeffIn (Algebra.adjoin ℚ s) P ∧ P.eval t = y := by
  rw [Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin,
    Subalgebra.mem_restrictScalars, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := hy
  refine ⟨p.map (Algebra.adjoin ℚ s).val, fun i => ?_, ?_⟩
  · rw [coeff_map]; exact (p.coeff i).2
  · rw [eval_map]; change _ = aeval t p; rw [aeval_def]; rfl

lemma finRat_insert {s : Set ℝ*} {R : Subfield ℝ*} {t : ℝ*} (hfin : FinRat (Algebra.adjoin ℚ s))
    (hg : GoodExt (Algebra.adjoin ℚ s) R t) : FinRat (Algebra.adjoin ℚ (insert t s)) := by
  intro y hy hb
  obtain ⟨P, hP, rfl⟩ := mem_adjoin_insert hy
  rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
  · rw [eq_C_of_natDegree_eq_zero hd, eval_C] at hb ⊢
    exact hfin _ (hP 0) hb
  · exact absurd hb (hg.1 P hP hd)

lemma transcendental_of_good {s : Set ℝ*} {R : Subfield ℝ*} {t : ℝ*}
    (hAR : ∀ y ∈ Algebra.adjoin ℚ s, y ∈ R) (hg : GoodExt (Algebra.adjoin ℚ s) R t) :
    Transcendental (Algebra.adjoin ℚ s) t := by
  rintro ⟨p, hp0, hpt⟩
  set f : Algebra.adjoin ℚ s →+* ℝ* := algebraMap _ _
  have hf : Function.Injective f := fun x y h => Subtype.ext h
  set P : ℝ*[X] := p.map f
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff hf).2 hp0
  have hPR : CoeffIn R P := fun i => by rw [coeff_map]; exact hAR _ (p.coeff i).2
  apply (hg.2 P hPR hP0).1
  rw [eval_map, ← aeval_def]; exact hpt

lemma tame_adjoin {R : Subfield ℝ*} {A : Subalgebra ℚ ℝ*} {t : ℝ*} (hR : TameField R)
    (hg : GoodExt A R t) : ∀ y ∈ Subfield.closure ((R : Set ℝ*) ∪ {t}), Tame y := by
  intro y hy
  have hle : Subfield.closure ((R : Set ℝ*) ∪ {t}) ≤ (IntermediateField.adjoin R {t}).toSubfield := by
    rw [Subfield.closure_le]
    rintro z (hz | rfl)
    · exact (IntermediateField.adjoin R {t}).algebraMap_mem ⟨z, hz⟩
    · exact IntermediateField.mem_adjoin_simple_self R z
  have hy' := hle hy
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff R y).1 hy'
  have key : ∀ p : R[X], Tame (aeval t p) := by
    intro p
    set P : ℝ*[X] := p.map R.subtype
    have hev : aeval t p = P.eval t := by rw [eval_map, aeval_def]; rfl
    have hPR : CoeffIn R P := fun i => by rw [coeff_map]; exact (p.coeff i).2
    rcases eq_or_ne P 0 with h0 | h0
    · rw [hev, h0, eval_zero]; exact Or.inl rfl
    · rw [hev]; exact (hg.2 P hPR h0).2
  exact tame_div (key r) (key s)

end Failing.Skel
