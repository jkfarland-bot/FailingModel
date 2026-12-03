import Failing.Pid.Level

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# The Bézout tower (B5 Lemma S)

Levels `G 0 = {ω}`, `G (n+1) = nextG n (G n) (G m)` with `m = (n/2).unpair.1 ≤ n`:
* even `n`: step (i) on the `k`-th element `a` of `R_m` (`k = (n/2).unpair.2`): if `a` is far from
  `ℚ[G n]`, adjoin `a + δ`;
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

open Classical in
def nextG (n : ℕ) (Gn Gm : Set ℝ*) : Set ℝ* :=
  if n % 2 = 0 then
    if Far (tgt n Gm) (DQ Gn) then insert (tgt n Gm + (dlt (RQ Gn) : ℝ*) * 1) Gn else Gn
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
  split_ifs with hpar hfar hbez
  · have hta : tgt n (G (n / 2).unpair.1) ∈ RQ (G n) := by
      have hc : (RQ (G (n / 2).unpair.1) : Set ℝ*).Countable :=
        rq_countable ((h.fin).subset hm)
      exact rq_mono hm _ (enum_mem _ hc _)
    have hg := step (DQ (G n)) (RQ (G n)) (dq_le_rq _) h.finRat h.tame hδ0 hδ1 hδ hta
      (RQ (G n)).one_mem (by simp) (Or.inr ⟨rfl, hfar⟩)
    exact linv_insert h hg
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

end

end Failing.Pid
