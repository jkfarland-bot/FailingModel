module

public import Failing.Pid.Level

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# The Bézout tower (B5 Lemma S)

Levels `G 0 = {ω}`, `G (n+1) = nextG n (G n) (G m)` with `m = (n/2).unpair.1 ≤ n`:
* even `n`: step (i) on the `k`-th element `a` of `R_m` (`k = (n/2).unpair.2`): if `a` is far from
  `ℚ[G n]`, adjoin `a + δ`. If `a` is positive, infinite, and already in `ℚ[G n]`, adjoin `δ a`;
* odd `n`: step (ii) on the `k`-th pair `(p₁, p₂)` of `ℚ[G m]`: if `p₁ = d a`, `p₂ = d b` with
  `a, b ∈ ℤ[G n]` jointly primitive, `a, b` relatively prime but not comaximal in `ℚ[G n]`, adjoin
  `u = θ b` and `v = (1 - u a)/b`.
Every level satisfies `LInv`, and consecutive levels satisfy `StepOK`.
-/

namespace Failing.Pid

open Polynomial Failing.Skel Hyperreal

noncomputable section

open Classical in
/-- An enumeration of pairs of elements of a countable subalgebra. -/
def enumP (S : Subalgebra ℚ ℝ*) : ℕ → ℝ* × ℝ* :=
  if h : ((S : Set ℝ*) ×ˢ (S : Set ℝ*)).Countable then
    (h.exists_eq_range ⟨(0, 0), S.zero_mem, S.zero_mem⟩).choose
  else fun _ => (0, 0)

lemma enumP_surj (S : Subalgebra ℚ ℝ*) (hS : (S : Set ℝ*).Countable) {p : ℝ* × ℝ*}
    (hp : p.1 ∈ S ∧ p.2 ∈ S) : ∃ k, enumP S k = p := by
  have hc : ((S : Set ℝ*) ×ˢ (S : Set ℝ*)).Countable := hS.prod hS
  set h := hc.exists_eq_range ⟨(0, 0), S.zero_mem, S.zero_mem⟩
  have hp' : p ∈ (S : Set ℝ*) ×ˢ (S : Set ℝ*) := hp
  rw [h.choose_spec] at hp'
  obtain ⟨k, hk⟩ := hp'
  exact ⟨k, by simp only [enumP, dif_pos hc]; exact hk⟩

/-- The condition for a Bézout step on the pair `p`, with data `(a, b, d)`. -/
def BezCond (G : Set ℝ*) (p : ℝ* × ℝ*) (a b d : ℝ*) : Prop :=
  ∃ (ha : a ∈ DZ G) (hb : b ∈ DZ G), d ∈ DQ G ∧ p.1 = d * a ∧ p.2 = d * b ∧ a ≠ 0 ∧ b ≠ 0 ∧
    (∀ ℓ : ℕ, ℓ.Prime → ¬ (algebraMap ℤ (DZ G) ℓ ∣ ⟨a, ha⟩ ∧ algebraMap ℤ (DZ G) ℓ ∣ ⟨b, hb⟩)) ∧
    IsRelPrime (⟨a, dz_le_dq G _ ha⟩ : DQ G) ⟨b, dz_le_dq G _ hb⟩ ∧
    ¬ IsCoprime (⟨a, dz_le_dq G _ ha⟩ : DQ G) ⟨b, dz_le_dq G _ hb⟩

/-- Target of the step-(i) stage `n`. -/
def tgt (n : ℕ) (Gm : Set ℝ*) : ℝ* := enum (RQ Gm) (n / 2).unpair.2

/-- Target of the step-(ii) stage `n`. -/
def tgtP (n : ℕ) (Gm : Set ℝ*) : ℝ* × ℝ* := enumP (DQ Gm) (n / 2).unpair.2

/-- A positive infinite element of the current ring can be split by a free polynomial extension. -/
def IsSplitTarget (H : Set ℝ*) (a : ℝ*) : Prop := a ∈ DQ H ∧ 0 < a ∧ ¬ Bdd a

private lemma not_far_of_mem_dq {H : Set ℝ*} {a : ℝ*} (ha : a ∈ DQ H) : ¬ Far a (DQ H) := by
  intro h
  apply h a ha
  rw [sub_self]
  exact bdd_iff.2 ⟨0, by simp⟩

private lemma split_good {H : Set ℝ*} (hH : LInv H) {a : ℝ*} (ha : IsSplitTarget H a) :
    GoodExt (DQ H) (RQ H) ((dlt (RQ H) : ℝ*) * a) := by
  obtain ⟨hδ0, hδ1, hδ⟩ := dlt_spec (RQ H) (rq_countable hH.fin)
  have ha1 : 1 ≤ |a| := by
    by_contra h
    exact ha.2.2 (bdd_iff.2 ⟨1, by simpa only [Nat.cast_one] using (lt_of_not_ge h).le⟩)
  simpa only [zero_add] using step (DQ H) (RQ H) (dq_le_rq _) hH.finRat hH.tame hδ0 hδ1 hδ
    (RQ H).zero_mem (dq_le_rq _ _ ha.1) ha1 (Or.inl ha.2.2)

open Classical in
def nextG (n : ℕ) (Gn Gm : Set ℝ*) : Set ℝ* :=
  if n % 2 = 0 then
    if Far (tgt n Gm) (DQ Gn) then insert (tgt n Gm + (dlt (RQ Gn) : ℝ*) * 1) Gn
    else if IsSplitTarget Gn (tgt n Gm) then insert ((dlt (RQ Gn) : ℝ*) * tgt n Gm) Gn
    else Gn
  else
    if h : ∃ a b d : ℝ*, BezCond Gn (tgtP n Gm) a b d then
      insert (bezU (dlt (RQ Gn)) h.choose_spec.choose)
        (insert (bezV (dlt (RQ Gn)) h.choose h.choose_spec.choose) Gn)
    else Gn

lemma lvl_lt (n : ℕ) : (n / 2).unpair.1 < n + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.div_le_self _ _))

/-- The levels. -/
def G : ℕ → Set ℝ*
  | 0 => {ω}
  | n + 1 => nextG n (G n) (G (n / 2).unpair.1)
decreasing_by all_goals first | exact lvl_lt _ | omega

lemma G_zero : G 0 = {ω} := by rw [G.eq_def]
lemma G_succ (n : ℕ) : G (n + 1) = nextG n (G n) (G (n / 2).unpair.1) := by rw [G.eq_def]

lemma G_sub_succ (n : ℕ) : G n ⊆ G (n + 1) := by
  rw [G_succ]
  simp only [nextG]
  split_ifs
  · exact Set.subset_insert _ _
  · exact Set.subset_insert _ _
  · exact subset_rfl
  · exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  · exact subset_rfl

lemma G_mono : Monotone G := monotone_nat_of_le_succ G_sub_succ

lemma lvl_le (n : ℕ) : (n / 2).unpair.1 ≤ n :=
  (Nat.unpair_left_le _).trans (Nat.div_le_self _ _)

/-! ### The base level -/

lemma linv_zero : LInv (G 0) := by
  rw [G_zero]
  obtain ⟨hfin, htame, hind⟩ := inv_all 0
  have himg : xx '' Set.Iic 0 = {ω} := by
    ext y; simp [Set.mem_Iic, xx_zero, eq_comm]
  have hω : Transcendental ℚ ω := by
    have := hind.transcendental ⟨0, by simp⟩
    simpa [xx_zero] using this
  have hωZ : Transcendental ℤ ω := by
    rintro ⟨p, hp0, hpt⟩
    apply hω
    refine ⟨p.map (Int.castRingHom ℚ), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hp0
    · rw [aeval_def, eval₂_map]
      have : (algebraMap ℚ ℝ*).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ* := by ext x; simp
      rw [this]; exact hpt
  refine ⟨Set.finite_singleton _, rfl, ?_, ?_, ?_, ?_⟩
  · have : DQ {ω} = Aof xx 0 := by show DQ {ω} = DQ (xx '' Set.Iic 0); rw [himg]
    rw [this]; exact hfin
  · have : RQ {ω} = Rof xx 0 := by show RQ {ω} = RQ (xx '' Set.Iic 0); rw [himg]
    rw [this]; exact htame
  · exact Transcendental.uniqueFactorizationMonoid_adjoin hω
  · intro ℓ hℓ
    exact prime_adj hωZ (Nat.prime_iff_prime_int.mp hℓ)

/-! ### All levels -/

lemma stepOK_refl (G : Set ℝ*) : StepOK G G where
  sub := subset_rfl
  prime := fun p hp => by
    have : Subalgebra.inclusion (dq_mono (subset_rfl : G ⊆ G)) p = p := Subtype.ext rfl
    rw [this]; exact hp
  ell_div := fun _ _ _ _ hw _ => hw

theorem step_ok (n : ℕ) (h : LInv (G n)) : LInv (G (n + 1)) ∧ StepOK (G n) (G (n + 1)) := by
  have hm : G (n / 2).unpair.1 ⊆ G n := G_mono (lvl_le n)
  obtain ⟨hδ0, hδ1, hδ⟩ := dlt_spec (RQ (G n)) (rq_countable h.fin)
  rw [G_succ]
  simp only [nextG]
  split_ifs with hpar hfar hsplit hbez
  · have hta : tgt n (G (n / 2).unpair.1) ∈ RQ (G n) := by
      have hc : (RQ (G (n / 2).unpair.1) : Set ℝ*).Countable :=
        rq_countable ((h.fin).subset hm)
      exact rq_mono hm _ (enum_mem _ hc _)
    have hg := step (DQ (G n)) (RQ (G n)) (dq_le_rq _) h.finRat h.tame hδ0 hδ1 hδ hta
      (RQ (G n)).one_mem (by simp) (Or.inr ⟨rfl, hfar⟩)
    exact linv_insert h hg
  · exact linv_insert h (split_good h hsplit)
  · exact ⟨h, stepOK_refl _⟩
  · obtain ⟨ha, hb, -, -, -, ha0, hb0, hpa, hrel, hnc⟩ := hbez.choose_spec.choose_spec.choose_spec
    exact linv_bez h ⟨_, ha⟩ ⟨_, hb⟩ ha0 hb0 hpa hrel hnc
  · exact ⟨h, stepOK_refl _⟩

theorem linv_all : ∀ n, LInv (G n) := by
  intro n
  induction n with
  | zero => exact linv_zero
  | succ n ih => exact (step_ok n ih).1

theorem stepOK_all (n : ℕ) : StepOK (G n) (G (n + 1)) := (step_ok n (linv_all n)).2

/-! ### Splitter stages -/

def splitTarget (n : ℕ) : ℝ* := tgt n (G (n / 2).unpair.1)

def splitGen (n : ℕ) : ℝ* := (dlt (RQ (G n)) : ℝ*) * splitTarget n

/-- Even stages split their target if it is a positive infinite element of the current ring. -/
def IsSplitStage (n : ℕ) : Prop := n % 2 = 0 ∧ IsSplitTarget (G n) (splitTarget n)

lemma splitTarget_mem {n : ℕ} (hs : IsSplitStage n) : splitTarget n ∈ DQ (G n) := hs.2.1

lemma splitGen_shape {n : ℕ} (hs : IsSplitStage n) : G (n + 1) = insert (splitGen n) (G n) := by
  have hsplit : IsSplitTarget (G n) (tgt n (G (n / 2).unpair.1)) := hs.2
  rw [G_succ, nextG, ite_eq_left hs.1, ite_eq_right (not_far_of_mem_dq hsplit.1), ite_eq_left hsplit]
  rfl

lemma splitGen_good {n : ℕ} (hs : IsSplitStage n) :
    GoodExt (DQ (G n)) (RQ (G n)) (splitGen n) := split_good (linv_all n) hs.2

lemma splitGen_pos_lt {n : ℕ} (hs : IsSplitStage n) : 0 < splitGen n ∧ splitGen n < splitTarget n := by
  obtain ⟨hδ0, hδ1, -⟩ := dlt_spec (RQ (G n)) (rq_countable (linv_all n).fin)
  have hδ0' : (0 : ℝ*) < (dlt (RQ (G n)) : ℝ*) := coe_pos.2 hδ0
  have hδ1' : (dlt (RQ (G n)) : ℝ*) < 1 := by rw [← coe_one, coe_lt_coe]; exact hδ1
  have ha := hs.2.2.1
  exact ⟨mul_pos hδ0' ha, by simpa only [splitGen, one_mul] using mul_lt_mul_of_pos_right hδ1' ha⟩

lemma splitGen_not_mem_level {n : ℕ} (hs : IsSplitStage n) : splitGen n ∉ DQ (G n) := by
  intro h
  exact transcendental_of_good (s := G n) (dq_le_rq _) (splitGen_good hs)
    (isAlgebraic_algebraMap (A := ℝ*) (⟨splitGen n, h⟩ : DQ (G n)))

lemma splitOther_not_mem_level {n : ℕ} (hs : IsSplitStage n) :
    splitTarget n - splitGen n ∉ DQ (G n) := by
  intro h
  apply splitGen_not_mem_level hs
  simpa only [sub_sub_cancel] using sub_mem (splitTarget_mem hs) h

lemma splitGen_ne_splitOther {n : ℕ} (hs : IsSplitStage n) :
    splitGen n ≠ splitTarget n - splitGen n := by
  intro h
  apply splitGen_not_mem_level hs
  have hmem := rat_smul_mem (DQ (G n)) (1 / 2) (splitTarget_mem hs)
  have he : ((1 / 2 : ℚ) : ℝ*) * splitTarget n = splitGen n := by
    push_cast
    linarith
  rwa [he] at hmem

/-- Every eligible target is split at stages arbitrarily far along the tower. -/
lemma split_stage_exists_ge (N : ℕ) {a : ℝ*} (hmem : ∃ m, a ∈ DQ (G m))
    (hpos : 0 < a) (hinf : ¬ Bdd a) : ∃ n, N ≤ n ∧ IsSplitStage n ∧ splitTarget n = a := by
  obtain ⟨m, hm⟩ := hmem
  let M := max N m
  have haM := dq_mono (G_mono (le_max_right N m)) hm
  obtain ⟨k, hk⟩ := enum_surj _ (rq_countable (linv_all M).fin) (dq_le_rq _ _ haM)
  set n := 2 * Nat.pair M k
  have hn2 : n / 2 = Nat.pair M k := by omega
  have hlev : (n / 2).unpair.1 = M := by rw [hn2, Nat.unpair_pair]
  have hMn : M ≤ n := hlev ▸ lvl_le n
  have ht : splitTarget n = a := by
    simp only [splitTarget, tgt, hn2, Nat.unpair_pair]
    exact hk
  refine ⟨n, (le_max_left N m).trans hMn, ⟨by omega, ?_⟩, ht⟩
  show IsSplitTarget (G n) (splitTarget n)
  rw [ht]
  exact ⟨dq_mono (G_mono hMn) haM, hpos, hinf⟩

lemma split_stage_exists {a : ℝ*} (hmem : ∃ m, a ∈ DQ (G m)) (hpos : 0 < a) (hinf : ¬ Bdd a) :
    ∃ n, IsSplitStage n ∧ splitTarget n = a := by
  obtain ⟨n, -, hs, ht⟩ := split_stage_exists_ge 0 hmem hpos hinf
  exact ⟨n, hs, ht⟩

end

end Failing.Pid
