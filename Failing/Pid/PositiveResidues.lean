module

public import Failing.Pid.NoSumD
public import Failing.Pid.PositiveLift
public import Failing.Pid.Split

@[expose] public section

/-!
# Residues for the model with eventual Goldbach

At each rational prime, use one finite filler point to make the specified nonzero elements
and early split terms units. Extend it with the constrained splitter lifts. The finite
requirements grow with the rational prime, giving finite valuation support.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal

noncomputable section

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

private lemma finite_filler (N : ℕ) (S : Finset ℝ*)
    (hS : ∀ x ∈ S, x ∈ DQ (G N) ∧ x ≠ 0) :
    ∃ B : ℕ, ∀ ℓ : Nat.Primes, B < (ℓ : ℕ) →
      ∃ ρ : DZ (G N) →+* ZMod (ℓ : ℕ),
        ∀ x (hx : x ∈ S), ‖positiveTau (⟨N, ρ⟩ : Dec (ℓ : ℕ))
          ⟨x, dq_le_D N (hS x hx).1⟩‖ = 1 := by
  classical
  have hc (x : ↥S) : ∃ d : ℕ, 0 < d ∧ (d : ℝ*) * x.1 ∈ DZ (G N) :=
    den_clear (hS x x.2).1
  let d (x : ↥S) : ℕ := (hc x).choose
  have hd (x : ↥S) : 0 < d x ∧ (d x : ℝ*) * x.1 ∈ DZ (G N) := (hc x).choose_spec
  let z (x : ↥S) : DZ (G N) := ⟨(d x : ℝ*) * x.1, (hd x).2⟩
  let g : DZ (G N) := ∏ x ∈ S.attach, z x
  have hg : g ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x _ hx
    have he : (d x : ℝ*) * x.1 = 0 := congrArg Subtype.val hx
    exact (mul_ne_zero (by exact_mod_cast (hd x).1.ne') (hS x x.2).2) he
  obtain ⟨B, hB⟩ := filler_point N g hg
  refine ⟨max B (S.attach.sup d), ?_⟩
  intro ℓ hℓ
  obtain ⟨ρ, hρ⟩ := hB ℓ ℓ.2 ((le_max_left _ _).trans_lt hℓ)
  refine ⟨ρ, ?_⟩
  intro x hx
  let a : ↥S := ⟨x, hx⟩
  let τ := positiveTau (⟨N, ρ⟩ : Dec (ℓ : ℕ))
  have hρz : ρ (z a) ≠ 0 := by
    change ρ (∏ y ∈ S.attach, z y) ≠ 0 at hρ
    rw [map_prod] at hρ
    exact Finset.prod_ne_zero_iff.mp hρ _ (Finset.mem_attach _ _)
  have hz := (positiveTau_res (⟨N, ρ⟩ : Dec (ℓ : ℕ)) (z a).1 (z a).2).norm_eq_one hρz
  change ‖τ (⟨(d a : ℝ*) * x, _⟩ : D)‖ = 1 at hz
  have he : (⟨(d a : ℝ*) * x, dq_le_D N (dz_le_dq _ _ (z a).2)⟩ : D) =
      (d a : D) * ⟨x, dq_le_D N (hS x hx).1⟩ := Subtype.ext (by simp)
  rw [he, map_mul, norm_mul, map_natCast] at hz
  have hda : d a < (ℓ : ℕ) := ((Finset.le_sup (f := d) (Finset.mem_attach _ _)).trans
    (le_max_right _ _)).trans_lt hℓ
  have hunit : ‖(d a : ℚ_[(ℓ : ℕ)])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.Prime.coprime_iff_not_dvd ℓ.2).mpr
      (fun h => (Nat.not_le_of_lt hda) (Nat.le_of_dvd (hd a).1 h)))
  rwa [hunit, one_mul] at hz

private lemma enumD_exists : ∃ e : ℕ → ℝ*, (D : Set ℝ*) = Set.range e :=
  D_countable.exists_eq_range ⟨0, D.zero_mem⟩

private def enumD (i : ℕ) : ℝ* := enumD_exists.choose i

private lemma enumD_mem (i : ℕ) : enumD i ∈ D := by
  change enumD i ∈ (D : Set ℝ*)
  rw [enumD_exists.choose_spec]
  exact Set.mem_range_self i

open Classical in
private def entry (i : ℕ) : ℝ* := if enumD i = 0 then 1 else enumD i

private lemma entry_mem (i : ℕ) : entry i ∈ D := by
  unfold entry
  split_ifs with h
  · exact D.one_mem
  · exact enumD_mem i

private lemma entry_ne_zero (i : ℕ) : entry i ≠ 0 := by
  classical
  by_cases h : enumD i = 0 <;> simp [entry, h]

private lemma entry_surj {x : ℝ*} (hx : x ∈ D) (hn : x ≠ 0) : ∃ i, entry i = x := by
  change x ∈ (D : Set ℝ*) at hx
  rw [enumD_exists.choose_spec] at hx
  obtain ⟨i, hi⟩ := hx
  have he : enumD i = x := hi
  exact ⟨i, by simp [entry, he, hn]⟩

open Classical in
private def entryLevel (i : ℕ) : ℕ := Nat.find (mem_D.mp (entry_mem i))

private def prefixLevel (j : ℕ) : ℕ := (Finset.range (j + 1)).sup entryLevel

private lemma entry_mem_prefix {i j : ℕ} (h : i ≤ j) : entry i ∈ DQ (G (prefixLevel j)) := by
  classical
  have hi : entry i ∈ DQ (G (entryLevel i)) := Nat.find_spec (mem_D.mp (entry_mem i))
  have hlevel : entryLevel i ≤ prefixLevel j :=
    Finset.le_sup (f := entryLevel) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  exact dqG_mono hlevel hi

open Classical in
private def prefixEntries (j : ℕ) : Finset ℝ* :=
  let stages := (Finset.range (prefixLevel j)).filter IsSplitStage
  (Finset.range (j + 1)).image entry ∪
    (stages.image splitGen ∪ stages.image (fun i => splitTarget i - splitGen i))

private lemma prefixEntries_ok (j : ℕ) :
    ∀ x ∈ prefixEntries j, x ∈ DQ (G (prefixLevel j)) ∧ x ≠ 0 := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨entry_mem_prefix (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), entry_ne_zero i⟩
  have hGen (i : ℕ) (hi : i < prefixLevel j) (hs : IsSplitStage i) :
      splitGen i ∈ DQ (G (prefixLevel j)) := by
    apply dqG_mono (Nat.succ_le_of_lt hi)
    exact splitGen_mem_level hs
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hlev, hs⟩ := Finset.mem_filter.mp hi
    exact ⟨hGen i (Finset.mem_range.mp hlev) hs, (splitGen_pos_lt hs).1.ne'⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hlev, hs⟩ := Finset.mem_filter.mp hi
    have hlt := Finset.mem_range.mp hlev
    exact ⟨sub_mem (dqG_mono hlt.le (splitTarget_mem hs)) (hGen i hlt hs),
      (sub_pos.mpr (splitGen_pos_lt hs).2).ne'⟩

private def prefixBound (j : ℕ) : ℕ :=
  max j (finite_filler (prefixLevel j) (prefixEntries j) (prefixEntries_ok j)).choose

private def prefixMap (j : ℕ) (ℓ : Nat.Primes) (h : prefixBound j < (ℓ : ℕ)) :
    DZ (G (prefixLevel j)) →+* ZMod (ℓ : ℕ) :=
  ((finite_filler (prefixLevel j) (prefixEntries j) (prefixEntries_ok j)).choose_spec ℓ
    ((le_max_right _ _).trans_lt h)).choose

private lemma prefixMap_units {j : ℕ} (ℓ : Nat.Primes) (h : prefixBound j < (ℓ : ℕ))
    {x : D} (hx : (x : ℝ*) ∈ prefixEntries j) :
    ‖positiveTau (⟨prefixLevel j, prefixMap j ℓ h⟩ : Dec (ℓ : ℕ)) x‖ = 1 := by
  exact ((finite_filler (prefixLevel j) (prefixEntries j) (prefixEntries_ok j)).choose_spec ℓ
    ((le_max_right _ _).trans_lt h)).choose_spec _ hx

open Classical in
private def chosenPrefix (ℓ : Nat.Primes) : ℕ :=
  Nat.findGreatest (fun j => prefixBound j < (ℓ : ℕ)) ℓ

private lemma chosenPrefix_ok (ℓ : Nat.Primes) (h : ∃ j, prefixBound j < (ℓ : ℕ)) :
    prefixBound (chosenPrefix ℓ) < (ℓ : ℕ) := by
  classical
  obtain ⟨j, hj⟩ := h
  exact Nat.findGreatest_spec (P := fun k => prefixBound k < (ℓ : ℕ))
    ((le_max_left _ _).trans hj.le) hj

open Classical in
private def positiveDecision (ℓ : Nat.Primes) : Dec (ℓ : ℕ) :=
  if h : ∃ j, prefixBound j < (ℓ : ℕ) then
    ⟨prefixLevel (chosenPrefix ℓ), prefixMap _ ℓ (chosenPrefix_ok ℓ h)⟩
  else ⟨0, (base_point ℓ).some⟩

/-- The p-adic maps used for the positive Goldbach model. -/
@[no_expose]
def positiveEv (ℓ : Nat.Primes) : D →+* ℚ_[ℓ] := positiveTau (positiveDecision ℓ)

private lemma large_prime_unit {x : D} {i : ℕ} (hi : entry i = (x : ℝ*))
    (ℓ : Nat.Primes) (hℓ : prefixBound i < (ℓ : ℕ)) : ‖positiveEv ℓ x‖ = 1 := by
  classical
  have he : ∃ j, prefixBound j < (ℓ : ℕ) := ⟨i, hℓ⟩
  have hin : i ≤ chosenPrefix ℓ := Nat.le_findGreatest ((le_max_left _ _).trans hℓ.le) hℓ
  have hx : (x : ℝ*) ∈ prefixEntries (chosenPrefix ℓ) := by
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hin), hi⟩))
  rw [positiveEv, positiveDecision, dite_eq_left he]
  exact prefixMap_units ℓ (chosenPrefix_ok ℓ he) hx

/-- The positive maps are injective and unit-valued off finitely many primes at each nonzero input. -/
theorem positiveStar : FailingR.StarR positiveEv := by
  constructor
  · intro x hx ℓ h
    exact hx (positiveTau_injective (positiveDecision ℓ) (h.trans (map_zero _).symm))
  · intro x hx
    obtain ⟨i, hi⟩ := entry_surj x.2 (fun h => hx (Subtype.ext h))
    refine (Failing.primes_le_finite (prefixBound i)).subset ?_
    intro ℓ h
    exact le_of_not_gt (fun hh => h (large_prime_unit hi ℓ hh))

/-- Both summands from a stage are units if its target has integral half locally. -/
theorem positiveEv_split (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n)
    (h : ‖positiveEv ℓ (splitTargetD hs) / 2‖ ≤ 1) :
    ‖positiveEv ℓ (splitGenD hs)‖ = 1 ∧
      ‖positiveEv ℓ (splitTargetD hs - splitGenD hs)‖ = 1 := by
  classical
  by_cases htail : (positiveDecision ℓ).N ≤ n
  · exact positiveTau_split _ hs htail h
  · by_cases hex : ∃ j, prefixBound j < (ℓ : ℕ)
    · rw [positiveDecision, dite_eq_left hex] at htail
      have hn : n < prefixLevel (chosenPrefix ℓ) := Nat.lt_of_not_ge htail
      have hstage : n ∈ (Finset.range (prefixLevel (chosenPrefix ℓ))).filter IsSplitStage :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hs⟩
      rw [positiveEv, positiveDecision, dite_eq_left hex]
      refine ⟨prefixMap_units ℓ (chosenPrefix_ok ℓ hex) ?_,
        prefixMap_units ℓ (chosenPrefix_ok ℓ hex) ?_⟩
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨n, hstage, rfl⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨n, hstage, rfl⟩))))
    · exact (htail (by simp [positiveDecision, hex])).elim

lemma positiveEv_omega_integral (ℓ : Nat.Primes) :
    ‖positiveEv ℓ ⟨ω, omega_mem_D⟩‖ ≤ 1 := by
  have hω : ω ∈ DZ (G (positiveDecision ℓ).N) :=
    dzG_mono (Nat.zero_le _) (Algebra.subset_adjoin (by rw [G_zero]; rfl))
  obtain ⟨h, -⟩ := positiveTau_res (positiveDecision ℓ) ω hω
  exact h

end

end Failing.Pid
