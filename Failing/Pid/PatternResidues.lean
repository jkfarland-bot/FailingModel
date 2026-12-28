module

public import Failing.Pid.PatternLift
public import Failing.Pid.PositiveResidues

@[expose] public section

/-!
# Residues for models of a linear prime pattern

A linear pattern is a list `Ψ` of pairs `(a, c)`, each standing for the form `a * x + c`, and `β ℓ`
is a residue class mod `ℓ` for each rational prime `ℓ`. At each `ℓ`, one finite filler point makes
the specified nonzero elements and the early values `a * t + c` at splitting generators units, and
every later splitting generator `t` gets residue `β ℓ`. If `a * β ℓ + c ≠ 0` for every form, every
value `a * t + c` is then a unit at every `ℓ` (`linearEv_form`).

A list `H` of natural shifts is the linear pattern of the forms `x + h` (`shiftForms`), and
`patternEv H β` is the map of that pattern.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal

noncomputable section

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable (Ψ : List (ℕ × ℤ)) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ))

private lemma pat_finite_filler (N : ℕ) (S : Finset ℝ*)
    (hS : ∀ x ∈ S, x ∈ DQ (G N) ∧ x ≠ 0) :
    ∃ B : ℕ, ∀ ℓ : Nat.Primes, B < (ℓ : ℕ) →
      ∃ ρ : DZ (G N) →+* ZMod (ℓ : ℕ),
        ∀ x (hx : x ∈ S), ‖patternTau (β ℓ) (⟨N, ρ⟩ : Dec (ℓ : ℕ))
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
  let τ := patternTau (β ℓ) (⟨N, ρ⟩ : Dec (ℓ : ℕ))
  have hρz : ρ (z a) ≠ 0 := by
    change ρ (∏ y ∈ S.attach, z y) ≠ 0 at hρ
    rw [map_prod] at hρ
    exact Finset.prod_ne_zero_iff.mp hρ _ (Finset.mem_attach _ _)
  have hz := (patternTau_res (β ℓ) (⟨N, ρ⟩ : Dec (ℓ : ℕ)) (z a).1 (z a).2).norm_eq_one hρz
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

private lemma patEnumD_exists : ∃ e : ℕ → ℝ*, (D : Set ℝ*) = Set.range e :=
  D_countable.exists_eq_range ⟨0, D.zero_mem⟩

private def patEnumD (i : ℕ) : ℝ* := patEnumD_exists.choose i

private lemma patEnumD_mem (i : ℕ) : patEnumD i ∈ D := by
  change patEnumD i ∈ (D : Set ℝ*)
  rw [patEnumD_exists.choose_spec]
  exact Set.mem_range_self i

open Classical in
private def patEntry (i : ℕ) : ℝ* := if patEnumD i = 0 then 1 else patEnumD i

private lemma patEntry_mem (i : ℕ) : patEntry i ∈ D := by
  unfold patEntry
  split_ifs with h
  · exact D.one_mem
  · exact patEnumD_mem i

private lemma patEntry_ne_zero (i : ℕ) : patEntry i ≠ 0 := by
  classical
  by_cases h : patEnumD i = 0 <;> simp [patEntry, h]

private lemma patEntry_surj {x : ℝ*} (hx : x ∈ D) (hn : x ≠ 0) : ∃ i, patEntry i = x := by
  change x ∈ (D : Set ℝ*) at hx
  rw [patEnumD_exists.choose_spec] at hx
  obtain ⟨i, hi⟩ := hx
  have he : patEnumD i = x := hi
  exact ⟨i, by simp [patEntry, he, hn]⟩

open Classical in
private def patEntryLevel (i : ℕ) : ℕ := Nat.find (mem_D.mp (patEntry_mem i))

private def patLevel (j : ℕ) : ℕ := (Finset.range (j + 1)).sup patEntryLevel

private lemma patEntry_mem_prefix {i j : ℕ} (h : i ≤ j) : patEntry i ∈ DQ (G (patLevel j)) := by
  classical
  have hi : patEntry i ∈ DQ (G (patEntryLevel i)) := Nat.find_spec (mem_D.mp (patEntry_mem i))
  have hlevel : patEntryLevel i ≤ patLevel j :=
    Finset.le_sup (f := patEntryLevel) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  exact dqG_mono hlevel hi

open Classical in
/-- The first `j + 1` nonzero elements of `D`, and every nonzero value `a * t + c` at a splitting
generator `t` of the stages below the level that contains them, for the forms of `Ψ` and the form
`t` itself. -/
private def patEntries (j : ℕ) : Finset ℝ* :=
  let stages := (Finset.range (patLevel j)).filter IsSplitStage
  (Finset.range (j + 1)).image patEntry ∪
    (((((1 : ℕ), (0 : ℤ)) :: Ψ).toFinset ×ˢ stages).image
      (fun p => (p.1.1 : ℝ*) * splitGen p.2 + (p.1.2 : ℝ*))).filter (· ≠ 0)

private lemma patEntries_ok (j : ℕ) :
    ∀ x ∈ patEntries Ψ j, x ∈ DQ (G (patLevel j)) ∧ x ≠ 0 := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨patEntry_mem_prefix (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), patEntry_ne_zero i⟩
  · obtain ⟨h, hne⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨k, i⟩, hi, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨-, hi⟩ := Finset.mem_product.mp hi
    obtain ⟨hlev, hs⟩ := Finset.mem_filter.mp hi
    have hgen : splitGen i ∈ DQ (G (patLevel j)) :=
      dqG_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hlev)) (splitGen_mem_level hs)
    exact ⟨add_mem (mul_mem (natCast_mem _ k.1) hgen) (intCast_mem _ k.2), hne⟩

private def patBound (j : ℕ) : ℕ :=
  max j (pat_finite_filler β (patLevel j) (patEntries Ψ j) (patEntries_ok Ψ j)).choose

private def patMap (j : ℕ) (ℓ : Nat.Primes) (h : patBound Ψ β j < (ℓ : ℕ)) :
    DZ (G (patLevel j)) →+* ZMod (ℓ : ℕ) :=
  ((pat_finite_filler β (patLevel j) (patEntries Ψ j) (patEntries_ok Ψ j)).choose_spec ℓ
    ((le_max_right _ _).trans_lt h)).choose

private lemma patMap_units {j : ℕ} (ℓ : Nat.Primes) (h : patBound Ψ β j < (ℓ : ℕ))
    {x : D} (hx : (x : ℝ*) ∈ patEntries Ψ j) :
    ‖patternTau (β ℓ) (⟨patLevel j, patMap Ψ β j ℓ h⟩ : Dec (ℓ : ℕ)) x‖ = 1 := by
  exact ((pat_finite_filler β (patLevel j) (patEntries Ψ j) (patEntries_ok Ψ j)).choose_spec ℓ
    ((le_max_right _ _).trans_lt h)).choose_spec _ hx

open Classical in
private def patChosen (ℓ : Nat.Primes) : ℕ :=
  Nat.findGreatest (fun j => patBound Ψ β j < (ℓ : ℕ)) ℓ

private lemma patChosen_ok (ℓ : Nat.Primes) (h : ∃ j, patBound Ψ β j < (ℓ : ℕ)) :
    patBound Ψ β (patChosen Ψ β ℓ) < (ℓ : ℕ) := by
  classical
  obtain ⟨j, hj⟩ := h
  exact Nat.findGreatest_spec (P := fun k => patBound Ψ β k < (ℓ : ℕ))
    ((le_max_left _ _).trans hj.le) hj

open Classical in
private def patDecision (ℓ : Nat.Primes) : Dec (ℓ : ℕ) :=
  if h : ∃ j, patBound Ψ β j < (ℓ : ℕ) then
    ⟨patLevel (patChosen Ψ β ℓ), patMap Ψ β _ ℓ (patChosen_ok Ψ β ℓ h)⟩
  else ⟨0, (base_point ℓ).some⟩

/-- The `ℓ`-adic maps used for the model of the linear pattern `Ψ` with residue classes `β`. -/
@[no_expose]
def linearEv (ℓ : Nat.Primes) : D →+* ℚ_[ℓ] := patternTau (β ℓ) (patDecision Ψ β ℓ)

private lemma pat_large_prime_unit {x : D} {i : ℕ} (hi : patEntry i = (x : ℝ*))
    (ℓ : Nat.Primes) (hℓ : patBound Ψ β i < (ℓ : ℕ)) : ‖linearEv Ψ β ℓ x‖ = 1 := by
  classical
  have he : ∃ j, patBound Ψ β j < (ℓ : ℕ) := ⟨i, hℓ⟩
  have hin : i ≤ patChosen Ψ β ℓ := Nat.le_findGreatest ((le_max_left _ _).trans hℓ.le) hℓ
  have hx : (x : ℝ*) ∈ patEntries Ψ (patChosen Ψ β ℓ) := by
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hin), hi⟩))
  rw [linearEv, patDecision, dite_eq_left he]
  exact patMap_units Ψ β ℓ (patChosen_ok Ψ β ℓ he) hx

/-- The maps are injective and unit-valued off finitely many primes at each nonzero input. -/
theorem linearStar : FailingR.StarR (linearEv Ψ β) := by
  constructor
  · intro x hx ℓ h
    exact hx (patternTau_injective _ (patDecision Ψ β ℓ) (h.trans (map_zero _).symm))
  · intro x hx
    obtain ⟨i, hi⟩ := patEntry_surj x.2 (fun h => hx (Subtype.ext h))
    refine (Failing.primes_le_finite (patBound Ψ β i)).subset ?_
    intro ℓ h
    exact le_of_not_gt (fun hh => h (pat_large_prime_unit Ψ β hi ℓ hh))

/-- If `a * β ℓ + c ≠ 0` for every form `(a, c)`, every value `a * t + c` at a splitting generator
is an `ℓ`-adic unit. -/
theorem linearEv_form
    (hβ : ∀ (ℓ : Nat.Primes), ∀ f ∈ Ψ, (f.1 : ZMod (ℓ : ℕ)) * β ℓ + (f.2 : ZMod (ℓ : ℕ)) ≠ 0)
    (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n) {f : ℕ × ℤ} (hf : f ∈ Ψ)
    (hne : (f.1 : ℝ*) * splitGen n + (f.2 : ℝ*) ≠ 0) :
    ‖linearEv Ψ β ℓ ((f.1 : D) * splitGenD hs + (f.2 : D))‖ = 1 := by
  classical
  by_cases htail : (patDecision Ψ β ℓ).N ≤ n
  · have hgen := patternTau_gen (β ℓ) (patDecision Ψ β ℓ) hs htail
    have ha : HasRes (ℓ : ℕ) (((f.1 : ℤ) : ℚ_[(ℓ : ℕ)])) (((f.1 : ℤ) : ZMod (ℓ : ℕ))) :=
      HasRes.int (ℓ : ℕ) (f.1 : ℤ)
    have hc : HasRes (ℓ : ℕ) ((f.2 : ℚ_[(ℓ : ℕ)])) ((f.2 : ZMod (ℓ : ℕ))) :=
      HasRes.int (ℓ : ℕ) f.2
    have hsum := (ha.mul hgen).add hc
    rw [linearEv, map_add, map_mul, map_natCast, map_intCast]
    push_cast at hsum
    exact hsum.norm_eq_one (hβ ℓ f hf)
  · by_cases hex : ∃ j, patBound Ψ β j < (ℓ : ℕ)
    · rw [patDecision, dite_eq_left hex] at htail
      have hn : n < patLevel (patChosen Ψ β ℓ) := Nat.lt_of_not_ge htail
      have hstage : n ∈ (Finset.range (patLevel (patChosen Ψ β ℓ))).filter IsSplitStage :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hs⟩
      rw [linearEv, patDecision, dite_eq_left hex]
      refine patMap_units Ψ β ℓ (patChosen_ok Ψ β ℓ hex) ?_
      have hval : (((f.1 : D) * splitGenD hs + (f.2 : D) : D) : ℝ*) =
          (f.1 : ℝ*) * splitGen n + (f.2 : ℝ*) := by simp [splitGenD]
      rw [hval]
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(f, n), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hf),
          hstage⟩, rfl⟩, hne⟩))
    · exact (htail (by simp [patDecision, hex])).elim

/-- Every splitting generator is integral at every `ℓ`. -/
theorem linearEv_gen_integral (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n) :
    ‖linearEv Ψ β ℓ (splitGenD hs)‖ ≤ 1 := by
  classical
  by_cases htail : (patDecision Ψ β ℓ).N ≤ n
  · obtain ⟨h, -⟩ := patternTau_gen (β ℓ) (patDecision Ψ β ℓ) hs htail
    exact h
  · by_cases hex : ∃ j, patBound Ψ β j < (ℓ : ℕ)
    · rw [patDecision, dite_eq_left hex] at htail
      have hn : n < patLevel (patChosen Ψ β ℓ) := Nat.lt_of_not_ge htail
      have hstage : n ∈ (Finset.range (patLevel (patChosen Ψ β ℓ))).filter IsSplitStage :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hs⟩
      rw [linearEv, patDecision, dite_eq_left hex]
      refine (patMap_units Ψ β ℓ (patChosen_ok Ψ β ℓ hex) ?_).le
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(((1 : ℕ), (0 : ℤ)), n), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr
          List.mem_cons_self, hstage⟩, by simp [splitGenD]⟩, ?_⟩))
      exact (splitGen_pos_lt hs).1.ne'
    · exact (htail (by simp [patDecision, hex])).elim

private lemma splitGen_sub_prime {n : ℕ} (hs : IsSplitStage n) (a : DQ (G n))
    (hm : splitGen n - (a : ℝ*) ∈ D) : Prime (⟨splitGen n - (a : ℝ*), hm⟩ : D) := by
  have ht : Transcendental (DQ (G n)) (splitGen n) :=
    transcendental_of_good (s := G n) (dq_le_rq _) (splitGen_good hs)
  let E := Algebra.adjoin (DQ (G n)) {splitGen n}
  let e := Polynomial.algEquivOfTranscendental (DQ (G n)) (splitGen n) ht
  have heq : (e (Polynomial.X - Polynomial.C a) : ℝ*) = splitGen n - (a : ℝ*) := by simp [e]
  have hE : splitGen n - (a : ℝ*) ∈ E := heq ▸ (e (Polynomial.X - Polynomial.C a)).2
  have hpE : Prime (⟨splitGen n - (a : ℝ*), hE⟩ : E) := by
    have hp := (MulEquiv.prime_iff e.toMulEquiv).2 (Polynomial.prime_X_sub_C a)
    have he : e (Polynomial.X - Polynomial.C a) = (⟨splitGen n - (a : ℝ*), hE⟩ : E) :=
      Subtype.ext heq
    exact he ▸ hp
  have hcarrier : ∀ x, x ∈ DQ (G (n + 1)) ↔ x ∈ E := by
    intro x
    rw [splitGen_shape hs, DQ, Set.insert_eq, Set.union_comm]
    exact mem_adjoin_union_iff _ _ x
  have hL := (hcarrier _).2 hE
  exact prime_D (n := n + 1) hL (prime_congr hcarrier hL hE hpE)

/-- Every shift `t + h` of a splitting generator is prime in `D`, since `D` contains the
polynomial ring in `t` over the previous level. -/
theorem splitGen_add_natCast_prime {n : ℕ} (hs : IsSplitStage n) (h : ℕ) :
    Prime (splitGenD hs + (h : D)) := by
  have hm : splitGen n - ((-(h : DQ (G n)) : DQ (G n)) : ℝ*) ∈ D := by
    have : splitGen n - ((-(h : DQ (G n)) : DQ (G n)) : ℝ*) = ((splitGenD hs + (h : D) : D) : ℝ*) := by
      simp [splitGenD]
    rw [this]
    exact (splitGenD hs + (h : D)).2
  have hp := splitGen_sub_prime hs (-(h : DQ (G n))) hm
  have he : (⟨splitGen n - ((-(h : DQ (G n)) : DQ (G n)) : ℝ*), hm⟩ : D) = splitGenD hs + (h : D) :=
    Subtype.ext (by simp [splitGenD])
  rwa [he] at hp

/-- Every value `a * t + c` (`a ≠ 0`) at a splitting generator is prime in `D`. -/
theorem splitGen_form_prime {n : ℕ} (hs : IsSplitStage n) {a : ℕ} (ha : a ≠ 0) (c : ℤ) :
    Prime ((a : D) * splitGenD hs + (c : D)) := by
  set q : ℚ := -(c : ℚ) / a with hq
  have hm : splitGen n - ((algebraMap ℚ (DQ (G n)) q : DQ (G n)) : ℝ*) ∈ D := by
    have : splitGen n - ((algebraMap ℚ (DQ (G n)) q : DQ (G n)) : ℝ*) =
        ((splitGenD hs - algebraMap ℚ D q : D) : ℝ*) := by
      simp [splitGenD]
    rw [this]
    exact (splitGenD hs - algebraMap ℚ D q).2
  have hp := splitGen_sub_prime hs (algebraMap ℚ (DQ (G n)) q) hm
  have hunit : IsUnit (a : D) := by
    refine isUnit_iff_exists_inv.2 ⟨algebraMap ℚ D (1 / a), ?_⟩
    apply Subtype.ext
    have ha' : (a : ℝ*) ≠ 0 := by exact_mod_cast ha
    simp [ha']
  have he : (a : D) * (⟨splitGen n - ((algebraMap ℚ (DQ (G n)) q : DQ (G n)) : ℝ*), hm⟩ : D) =
      (a : D) * splitGenD hs + (c : D) := by
    apply Subtype.ext
    have ha' : (a : ℝ*) ≠ 0 := by exact_mod_cast ha
    have hqa : (a : ℝ*) * (q : ℝ*) = -(c : ℝ*) := by
      rw [hq]; push_cast; field_simp
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, splitGenD]
    rw [show ((algebraMap ℚ (DQ (G n)) q : DQ (G n)) : ℝ*) = (q : ℝ*) by simp]
    linear_combination (-1 : ℝ*) * hqa
  rw [← he]
  exact (associated_unit_mul_left _ _ hunit).symm.prime hp

lemma linearEv_omega_integral (ℓ : Nat.Primes) :
    ‖linearEv Ψ β ℓ ⟨ω, omega_mem_D⟩‖ ≤ 1 := by
  have hω : ω ∈ DZ (G (patDecision Ψ β ℓ).N) :=
    dzG_mono (Nat.zero_le _) (Algebra.subset_adjoin (by rw [G_zero]; rfl))
  obtain ⟨h, -⟩ := patternTau_res (β ℓ) (patDecision Ψ β ℓ) ω hω
  exact h

end

/-! ### Shift patterns -/

noncomputable section

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable (H : List ℕ) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ))

/-- The forms `x + h` of a list of shifts. -/
def shiftForms : List (ℕ × ℤ) := H.map fun h : ℕ => ((1 : ℕ), ((h : ℕ) : ℤ))

/-- The `ℓ`-adic maps used for the model of the pattern `H` with residue classes `β`. -/
abbrev patternEv (ℓ : Nat.Primes) : D →+* ℚ_[ℓ] := linearEv (shiftForms H) β ℓ

/-- The pattern maps are injective and unit-valued off finitely many primes at each nonzero
input. -/
theorem patternStar : FailingR.StarR (patternEv H β) := linearStar (shiftForms H) β

/-- If `β ℓ + h ≠ 0` for every shift `h`, every shifted splitting generator is an `ℓ`-adic unit. -/
theorem patternEv_shift (hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ H, β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0)
    (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n) {h : ℕ} (hh : h ∈ H) :
    ‖patternEv H β ℓ (splitGenD hs + (h : D))‖ = 1 := by
  have hβ' : ∀ (ℓ : Nat.Primes), ∀ f ∈ shiftForms H,
      (f.1 : ZMod (ℓ : ℕ)) * β ℓ + (f.2 : ZMod (ℓ : ℕ)) ≠ 0 := by
    intro ℓ f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    simpa using hβ ℓ k hk
  have hf : ((1 : ℕ), (h : ℤ)) ∈ shiftForms H := List.mem_map.mpr ⟨h, hh, rfl⟩
  have hne : (((1 : ℕ), (h : ℤ)).1 : ℝ*) * splitGen n + ((((1 : ℕ), (h : ℤ)).2 : ℤ) : ℝ*) ≠ 0 := by
    have : (0 : ℝ*) < splitGen n + (h : ℝ*) :=
      add_pos_of_pos_of_nonneg (splitGen_pos_lt hs).1 (Nat.cast_nonneg h)
    simpa using this.ne'
  have := linearEv_form (shiftForms H) β hβ' ℓ hs hf hne
  simpa using this

lemma patternEv_omega_integral (ℓ : Nat.Primes) :
    ‖patternEv H β ℓ ⟨ω, omega_mem_D⟩‖ ≤ 1 := linearEv_omega_integral (shiftForms H) β ℓ

end

end Failing.Pid
