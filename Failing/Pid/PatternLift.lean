module

public import Failing.Pid.PositiveLift

@[expose] public section

/-!
# Residue decisions for prime patterns

The front of a decision realizes a given finite residue point, as for the positive Goldbach
model. At every later splitting step the new generator is sent to a generic point of one
prescribed residue class `b` mod `ℓ`. With `b` chosen so that `b + h ≠ 0` for every shift `h`
of an admissible pattern, all the shifted generators are `ℓ`-adic units.
-/

namespace Failing.Pid

open Polynomial Hyperreal IntermediateField

noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime]

private structure PatternStep (b : ZMod ℓ) (d : Dec ℓ) (n : ℕ) (σ : FQ (G n) →+* ℚ_[ℓ])
    (σ' : FQ (G (n + 1)) →+* ℚ_[ℓ]) : Prop where
  extends_map : ∀ x (hx : x ∈ FQ (G n)),
    σ' ⟨x, fq_mono (G_sub_succ n) hx⟩ = σ ⟨x, hx⟩
  prescribed : ∀ h : n + 1 ≤ d.N, GenRes ℓ h σ' d.ρ
  tail_res : ∀ (hs : IsSplitStage n), d.N ≤ n →
    HasRes ℓ (σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs)⟩) b

private lemma exists_pattern_step (b : ZMod ℓ) (d : Dec ℓ) (n : ℕ) (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n ≤ d.N, GenRes ℓ h σ d.ρ) :
    ∃ σ' : FQ (G (n + 1)) →+* ℚ_[ℓ], PatternStep b d n σ σ' := by
  classical
  by_cases ht : d.N ≤ n ∧ IsSplitStage n
  · obtain ⟨hn, hs⟩ := ht
    have : Countable (FQ (G n)) := (fq_countable (linv_all n).fin).to_subtype
    have hle : ∀ y ∈ FQ (G (n + 1)), y ∈ (FQ (G n))⟮splitGen n⟯ := by
      rw [splitGen_shape hs, Set.insert_eq]
      exact fq_le_adj (by rintro y rfl; exact mem_adjoin_simple_self _ _)
    obtain ⟨c, hc⟩ := lift_res ℓ b
    obtain ⟨w, hwr, hw⟩ := exists_generic ℓ σ c
    have hwb : HasRes ℓ (w : ℚ_[ℓ]) b := by
      rw [← hwr.trans hc]
      exact HasRes.padicInt w
    obtain ⟨σ', hcompat, hval⟩ := extend_level σ (transc_fq (splitGen_good hs))
      hle (w : ℚ_[ℓ]) hw
    refine ⟨σ', hcompat, fun h => (Nat.not_succ_le_self n (h.trans hn)).elim, ?_⟩
    intro hs' _
    rw [hval (Subfield.subset_closure (splitGen_mem_generators hs'))]
    exact hwb
  · obtain ⟨σ', hcompat, hprescribed⟩ := step_hom ℓ n d.N d.ρ σ
      (fun h => hσ (Nat.le_of_succ_le h))
    exact ⟨σ', hcompat, hprescribed, fun hs hn => (ht ⟨hn, hs⟩).elim⟩

private noncomputable def patternSig (b : ZMod ℓ) (d : Dec ℓ) :
    (n : ℕ) → {σ : FQ (G n) →+* ℚ_[ℓ] // ∀ h : n ≤ d.N, GenRes ℓ h σ d.ρ}
  | 0 => ⟨(base_hom ℓ d.N d.ρ).choose, (base_hom ℓ d.N d.ρ).choose_spec⟩
  | n + 1 =>
    let h := exists_pattern_step b d n (patternSig b d n).1 (patternSig b d n).2
    ⟨h.choose, h.choose_spec.prescribed⟩

private lemma patternSig_step (b : ZMod ℓ) (d : Dec ℓ) (n : ℕ) :
    PatternStep b d n (patternSig b d n).1 (patternSig b d (n + 1)).1 :=
  (exists_pattern_step b d n (patternSig b d n).1 (patternSig b d n).2).choose_spec

private lemma patternSig_mono (b : ZMod ℓ) (d : Dec ℓ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ*)
    (hx : x ∈ FQ (G m)) :
    (patternSig b d n).1 ⟨x, fq_mono (G_mono hmn) hx⟩ = (patternSig b d m).1 ⟨x, hx⟩ := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    exact (patternSig_step b d n).extends_map x (fq_mono (G_mono hmn) hx)

open Classical in
private noncomputable def patternTauFun (b : ZMod ℓ) (d : Dec ℓ) (x : D) : ℚ_[ℓ] :=
  (patternSig b d (Nat.find (mem_D_lvl x.2))).1 ⟨x, Nat.find_spec (mem_D_lvl x.2)⟩

private lemma patternTauFun_eq (b : ZMod ℓ) (d : Dec ℓ) (x : D) {n : ℕ}
    (hx : (x : ℝ*) ∈ FQ (G n)) :
    patternTauFun b d x = (patternSig b d n).1 ⟨x, hx⟩ := by
  classical
  unfold patternTauFun
  set m := Nat.find (mem_D_lvl x.2)
  have hm := Nat.find_spec (mem_D_lvl x.2)
  rw [← patternSig_mono b d (le_max_left m n) _ hm,
    ← patternSig_mono b d (le_max_right m n) _ hx]

/-- Interpret a finite residue point, then send each later splitting generator to a generic point
of the residue class `b`. -/
@[no_expose]
noncomputable def patternTau (b : ZMod ℓ) (d : Dec ℓ) : D →+* ℚ_[ℓ] where
  toFun := patternTauFun b d
  map_one' := by
    rw [patternTauFun_eq b d 1 (n := 0) (one_mem _)]
    exact (patternSig b d 0).1.map_one
  map_mul' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx
    have hy' := dq_le_fq _ _ hy
    rw [patternTauFun_eq b d _ (n := n) (mul_mem hx' hy'), patternTauFun_eq b d x hx',
      patternTauFun_eq b d y hy', ← map_mul]
    rfl
  map_zero' := by
    rw [patternTauFun_eq b d 0 (n := 0) (zero_mem _)]
    exact (patternSig b d 0).1.map_zero
  map_add' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx
    have hy' := dq_le_fq _ _ hy
    rw [patternTauFun_eq b d _ (n := n) (add_mem hx' hy'), patternTauFun_eq b d x hx',
      patternTauFun_eq b d y hy', ← map_add]
    rfl

lemma patternTau_injective (b : ZMod ℓ) (d : Dec ℓ) : Function.Injective (patternTau b d) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn⟩ := mem_D_lvl x.2
  have h0 : (patternSig b d n).1 ⟨x, hn⟩ = 0 := by
    rw [← patternTauFun_eq b d x hn]
    exact hx
  have := (map_eq_zero _).1 h0
  exact Subtype.ext (by simpa using congrArg Subtype.val this)

/-- On the prescribed finite level the map realizes the residue point. -/
lemma patternTau_res (b : ZMod ℓ) (d : Dec ℓ) (x : ℝ*) (hx : x ∈ DZ (G d.N)) :
    HasRes ℓ (patternTau b d ⟨x, dq_le_D _ (dz_le_dq _ _ hx)⟩) (d.ρ ⟨x, hx⟩) := by
  have h := genRes_dz ℓ le_rfl (patternSig b d d.N).1 d.ρ ((patternSig b d d.N).2 le_rfl) x hx
  show HasRes ℓ (patternTauFun b d _) _
  rw [patternTauFun_eq b d _ (dz_le_fq _ x hx)]
  exact h

/-- At a splitting step after the residue prefix, the new generator has residue `b`. -/
lemma patternTau_gen (b : ZMod ℓ) (d : Dec ℓ) {n : ℕ} (hs : IsSplitStage n) (hn : d.N ≤ n) :
    HasRes ℓ (patternTau b d (splitGenD hs)) b := by
  have hy : patternTau b d (splitGenD hs) =
      (patternSig b d (n + 1)).1
        ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs)⟩ :=
    patternTauFun_eq b d (splitGenD hs) (n := n + 1)
      (Subfield.subset_closure (splitGen_mem_generators hs))
  rw [hy]
  exact (patternSig_step b d n).tail_res hs hn

end

end Failing.Pid
