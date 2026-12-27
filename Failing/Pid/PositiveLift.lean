module

public import Failing.Pid.Freeze

@[expose] public section

/-!
# Residue decisions for the positive model

The front of a decision realizes a given finite residue point. At later splitting steps the
free coordinate is chosen so that an even integral target has two unit-valued summands.
-/

namespace Failing.Pid

open Polynomial Hyperreal IntermediateField

noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma hasRes_sub {x y : ℚ_[ℓ]} {a b : ZMod ℓ}
    (hx : HasRes ℓ x a) (hy : HasRes ℓ y b) : HasRes ℓ (x - y) (a - b) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using
    hx.add ((HasRes.int ℓ (-1)).mul hy)

private lemma split_residue (x : ℚ_[ℓ]) (hx : ‖x / 2‖ ≤ 1) :
    ∃ a b : ZMod ℓ, HasRes ℓ x a ∧ b ≠ 0 ∧ a - b ≠ 0 := by
  let z : ℤ_[ℓ] := ⟨x / 2, hx⟩
  let a := (2 : ZMod ℓ) * PadicInt.toZMod z
  have hx' : HasRes ℓ x a := by
    have h2 : HasRes ℓ (2 : ℚ_[ℓ]) (2 : ZMod ℓ) := by exact_mod_cast HasRes.int ℓ 2
    have h := h2.mul (HasRes.padicInt z)
    change HasRes ℓ ((2 : ℚ_[ℓ]) * (x / 2)) a at h
    have he : (2 : ℚ_[ℓ]) * (x / 2) = x := by
      rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
    rwa [he] at h
  by_cases hℓ : ℓ = 2
  · have htwo : (2 : ZMod ℓ) = 0 := by
      change ((2 : ℕ) : ZMod ℓ) = 0
      exact (ZMod.natCast_eq_zero_iff 2 ℓ).2 (by simp [hℓ])
    refine ⟨a, 1, hx', one_ne_zero, ?_⟩
    simp [a, htwo]
  · by_cases ha : a = 1
    · refine ⟨a, 2, hx', ?_, ?_⟩
      · change ((2 : ℕ) : ZMod ℓ) ≠ 0
        intro h
        have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).1 h
        have hp : ℓ.Prime := Fact.out
        exact hℓ (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
      · rw [ha]
        intro h
        exact (one_ne_zero : (1 : ZMod ℓ) ≠ 0) (by linear_combination -h)
    · exact ⟨a, 1, hx', one_ne_zero, sub_ne_zero.mpr ha⟩

private lemma exists_split_value {F : Type*} [Field F] [Countable F]
    (σ : F →+* ℚ_[ℓ]) (x : ℚ_[ℓ]) :
    ∃ w : ℤ_[ℓ], (∀ g : F[X], g ≠ 0 → g.eval₂ σ (w : ℚ_[ℓ]) ≠ 0) ∧
      (‖x / 2‖ ≤ 1 → ‖(w : ℚ_[ℓ])‖ = 1 ∧ ‖x - w‖ = 1) := by
  classical
  by_cases hx : ‖x / 2‖ ≤ 1
  · obtain ⟨a, b, ha, hb, hab⟩ := split_residue x hx
    obtain ⟨c, hc⟩ := lift_res ℓ b
    obtain ⟨w, hwr, hw⟩ := exists_generic ℓ σ c
    have hwb : HasRes ℓ (w : ℚ_[ℓ]) b := by
      rw [← hwr.trans hc]
      exact HasRes.padicInt w
    exact ⟨w, hw, fun _ => ⟨hwb.norm_eq_one hb, (hasRes_sub ha hwb).norm_eq_one hab⟩⟩
  · obtain ⟨w, -, hw⟩ := exists_generic ℓ σ 0
    exact ⟨w, hw, fun hx' => (hx hx').elim⟩

lemma splitGen_mem_generators {n : ℕ} (hs : IsSplitStage n) :
    splitGen n ∈ G (n + 1) := by
  rw [splitGen_shape hs]
  exact Set.mem_insert _ _

private lemma splitTarget_mem_fq {n : ℕ} (hs : IsSplitStage n) :
    splitTarget n ∈ FQ (G n) :=
  dq_le_fq _ _ (splitTarget_mem hs)

def splitTargetD {n : ℕ} (hs : IsSplitStage n) : D :=
  ⟨splitTarget n, dq_le_D n (splitTarget_mem hs)⟩

def splitGenD {n : ℕ} (hs : IsSplitStage n) : D :=
  ⟨splitGen n, mem_D_of_G (splitGen_mem_generators hs)⟩

private structure PositiveStep (d : Dec ℓ) (n : ℕ) (σ : FQ (G n) →+* ℚ_[ℓ])
    (σ' : FQ (G (n + 1)) →+* ℚ_[ℓ]) : Prop where
  extends_map : ∀ x (hx : x ∈ FQ (G n)),
    σ' ⟨x, fq_mono (G_sub_succ n) hx⟩ = σ ⟨x, hx⟩
  prescribed : ∀ h : n + 1 ≤ d.N, GenRes ℓ h σ' d.ρ
  tail_split : ∀ (hs : IsSplitStage n), d.N ≤ n →
    let x := σ ⟨splitTarget n, splitTarget_mem_fq hs⟩
    let y := σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs)⟩
    ‖x / 2‖ ≤ 1 → ‖y‖ = 1 ∧ ‖x - y‖ = 1

private lemma exists_positive_step (d : Dec ℓ) (n : ℕ) (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n ≤ d.N, GenRes ℓ h σ d.ρ) :
    ∃ σ' : FQ (G (n + 1)) →+* ℚ_[ℓ], PositiveStep d n σ σ' := by
  classical
  by_cases ht : d.N ≤ n ∧ IsSplitStage n
  · obtain ⟨hn, hs⟩ := ht
    let x := σ ⟨splitTarget n, splitTarget_mem_fq hs⟩
    have : Countable (FQ (G n)) := (fq_countable (linv_all n).fin).to_subtype
    have hle : ∀ y ∈ FQ (G (n + 1)), y ∈ (FQ (G n))⟮splitGen n⟯ := by
      rw [splitGen_shape hs, Set.insert_eq]
      exact fq_le_adj (by rintro y rfl; exact mem_adjoin_simple_self _ _)
    obtain ⟨w, hw, hunit⟩ := exists_split_value σ x
    obtain ⟨σ', hcompat, hval⟩ := extend_level σ (transc_fq (splitGen_good hs))
      hle (w : ℚ_[ℓ]) hw
    refine ⟨σ', hcompat, fun h => (Nat.not_succ_le_self n (h.trans hn)).elim, ?_⟩
    intro hs' _
    change ‖x / 2‖ ≤ 1 →
      ‖σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs')⟩‖ = 1 ∧
      ‖x - σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs')⟩‖ = 1
    have hy := hval (Subfield.subset_closure (splitGen_mem_generators hs'))
    simpa only [hy] using hunit
  · obtain ⟨σ', hcompat, hprescribed⟩ := step_hom ℓ n d.N d.ρ σ
      (fun h => hσ (Nat.le_of_succ_le h))
    exact ⟨σ', hcompat, hprescribed, fun hs hn => (ht ⟨hn, hs⟩).elim⟩

private noncomputable def positiveSig (d : Dec ℓ) :
    (n : ℕ) → {σ : FQ (G n) →+* ℚ_[ℓ] // ∀ h : n ≤ d.N, GenRes ℓ h σ d.ρ}
  | 0 => ⟨(base_hom ℓ d.N d.ρ).choose, (base_hom ℓ d.N d.ρ).choose_spec⟩
  | n + 1 =>
    let h := exists_positive_step d n (positiveSig d n).1 (positiveSig d n).2
    ⟨h.choose, h.choose_spec.prescribed⟩

private lemma positiveSig_step (d : Dec ℓ) (n : ℕ) :
    PositiveStep d n (positiveSig d n).1 (positiveSig d (n + 1)).1 :=
  (exists_positive_step d n (positiveSig d n).1 (positiveSig d n).2).choose_spec

private lemma positiveSig_mono (d : Dec ℓ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ*)
    (hx : x ∈ FQ (G m)) :
    (positiveSig d n).1 ⟨x, fq_mono (G_mono hmn) hx⟩ = (positiveSig d m).1 ⟨x, hx⟩ := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    exact (positiveSig_step d n).extends_map x (fq_mono (G_mono hmn) hx)

open Classical in
private noncomputable def positiveTauFun (d : Dec ℓ) (x : D) : ℚ_[ℓ] :=
  (positiveSig d (Nat.find (mem_D_lvl x.2))).1 ⟨x, Nat.find_spec (mem_D_lvl x.2)⟩

private lemma positiveTauFun_eq (d : Dec ℓ) (x : D) {n : ℕ} (hx : (x : ℝ*) ∈ FQ (G n)) :
    positiveTauFun d x = (positiveSig d n).1 ⟨x, hx⟩ := by
  classical
  unfold positiveTauFun
  set m := Nat.find (mem_D_lvl x.2)
  have hm := Nat.find_spec (mem_D_lvl x.2)
  rw [← positiveSig_mono d (le_max_left m n) _ hm,
    ← positiveSig_mono d (le_max_right m n) _ hx]

/-- Interpret a finite residue point and impose the unit condition at later splitting steps. -/
@[no_expose]
noncomputable def positiveTau (d : Dec ℓ) : D →+* ℚ_[ℓ] where
  toFun := positiveTauFun d
  map_one' := by
    rw [positiveTauFun_eq d 1 (n := 0) (one_mem _)]
    exact (positiveSig d 0).1.map_one
  map_mul' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx
    have hy' := dq_le_fq _ _ hy
    rw [positiveTauFun_eq d _ (n := n) (mul_mem hx' hy'), positiveTauFun_eq d x hx',
      positiveTauFun_eq d y hy', ← map_mul]
    rfl
  map_zero' := by
    rw [positiveTauFun_eq d 0 (n := 0) (zero_mem _)]
    exact (positiveSig d 0).1.map_zero
  map_add' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx
    have hy' := dq_le_fq _ _ hy
    rw [positiveTauFun_eq d _ (n := n) (add_mem hx' hy'), positiveTauFun_eq d x hx',
      positiveTauFun_eq d y hy', ← map_add]
    rfl

lemma positiveTau_injective (d : Dec ℓ) : Function.Injective (positiveTau d) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn⟩ := mem_D_lvl x.2
  have h0 : (positiveSig d n).1 ⟨x, hn⟩ = 0 := by rw [← positiveTauFun_eq d x hn]; exact hx
  have := (map_eq_zero _).1 h0
  exact Subtype.ext (by simpa using congrArg Subtype.val this)

/-- On the prescribed finite level the map realizes the residue point. -/
lemma positiveTau_res (d : Dec ℓ) (x : ℝ*) (hx : x ∈ DZ (G d.N)) :
    HasRes ℓ (positiveTau d ⟨x, dq_le_D _ (dz_le_dq _ _ hx)⟩) (d.ρ ⟨x, hx⟩) := by
  have h := genRes_dz ℓ le_rfl (positiveSig d d.N).1 d.ρ ((positiveSig d d.N).2 le_rfl) x hx
  show HasRes ℓ (positiveTauFun d _) _
  rw [positiveTauFun_eq d _ (dz_le_fq _ x hx)]
  exact h

/-- At a splitting step after the residue prefix, an even integral target splits into units. -/
lemma positiveTau_split (d : Dec ℓ) {n : ℕ} (hs : IsSplitStage n) (hn : d.N ≤ n)
    (h : ‖positiveTau d (splitTargetD hs) / 2‖ ≤ 1) :
    ‖positiveTau d (splitGenD hs)‖ = 1 ∧
      ‖positiveTau d (splitTargetD hs - splitGenD hs)‖ = 1 := by
  have hx : positiveTau d (splitTargetD hs) =
      (positiveSig d n).1 ⟨splitTarget n, splitTarget_mem_fq hs⟩ :=
    positiveTauFun_eq d _ (splitTarget_mem_fq hs)
  have hy : positiveTau d (splitGenD hs) =
      (positiveSig d (n + 1)).1
        ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs)⟩ :=
    positiveTauFun_eq d (splitGenD hs) (n := n + 1)
      (Subfield.subset_closure (splitGen_mem_generators hs))
  rw [hx] at h
  rw [map_sub, hx, hy]
  exact (positiveSig_step d n).tail_split hs hn h

end

end Failing.Pid
