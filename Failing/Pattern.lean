module

public import Failing.Eventual
public import Failing.Pid.PatternResidues

@[expose] public section

/-!
# Twin primes and other prime patterns over `theoryT`

A pattern is a list `H` of natural shifts. The sentence `primePattern H` says that above every
element there is a `p` with every `p + h` (`h ∈ H`) a positive prime; `twinPrimes` is the pattern
`[0, 2]`. A pattern is admissible if for every rational prime `ℓ` some residue class `b` mod `ℓ`
has `b + h ≠ 0` for every shift `h`.

* In the failing PID two primes whose sum lies in `ℤ[G]` are standard or opposite (`no_sum`).
  Applied to `p + a` and `-(p + c)`, a pattern with two distinct shifts has no instance above `ω`.
* For an admissible pattern a residue model on the same tower sends every later splitting
  generator `t` to the residue class `b` at `ℓ`. Each `t + h` is prime in the polynomial ring over
  the previous level and a unit at every `ℓ`, hence prime in the model, and the generators are
  cofinal.

So every admissible pattern with two distinct shifts is independent of `theoryT`. This includes
the twin prime sentence and the sentence for prime pairs at any even gap `2k ≥ 2`.
-/

open FirstOrder FirstOrder.Language Failing.Shep Failing.Pid Failing.Skel Hyperreal
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-! ### The sentences -/

/-- The numeral `n` as the term `0 + 1 + ⋯ + 1`. -/
def numeralTerm {α : Type} : ℕ → Lor.Term α
  | 0 => Constants.term (.inl Ring.zeroFunc)
  | n + 1 => Functions.apply₂ (L := Lor) (.inl Ring.addFunc) (numeralTerm n)
      (Constants.term (.inl Ring.oneFunc))

theorem realize_numeralTerm {α : Type} {R : Type*} [Ring R] [LE R] (v : α → R) (n : ℕ) :
    (numeralTerm n : Lor.Term α).realize v = (n : R) := by
  induction n with
  | zero =>
    change (0 : R) = ((0 : ℕ) : R)
    simp
  | succ n ih =>
    change (numeralTerm n : Lor.Term α).realize v + 1 = ((n + 1 : ℕ) : R)
    rw [ih, Nat.cast_succ]

/-- The term `p + h`, where `p` is the second bound variable. -/
def shiftTerm (h : ℕ) : Lor.Term (Empty ⊕ Fin 2) :=
  Functions.apply₂ (L := Lor) (.inl Ring.addFunc) (&1) (numeralTerm h)

/-- Every `p + h` with `h ∈ H` is a positive prime. -/
def patternBody : List ℕ → Lor.BoundedFormula Empty 2
  | [] => ⊤
  | h :: H => positivePrimeFormula (shiftTerm h) ⊓ patternBody H

/-- Above every element there is a `p` with every `p + h` (`h ∈ H`) a positive prime. -/
def primePattern (H : List ℕ) : Lor.Sentence :=
  ∀' ∃' ((&0).lt &1 ⊓ patternBody H)

/-- Above every element there is a positive prime `p` with `p + 2` prime. -/
def twinPrimes : Lor.Sentence := primePattern [0, 2]

section Realization

variable {R : Type*} [CommRing R] [LinearOrder R]

theorem realize_patternBody (H : List ℕ) {v : Empty → R} {xs : Fin 2 → R} :
    (patternBody H).Realize v xs ↔ ∀ h ∈ H, 0 < xs 1 + h ∧ Prime (xs 1 + h) := by
  induction H with
  | nil => simp [patternBody]
  | cons h H ih =>
    have hs : (shiftTerm h).realize (Sum.elim v xs) = xs 1 + h := by
      change (xs 1 : R) + (numeralTerm h : Lor.Term (Empty ⊕ Fin 2)).realize (Sum.elim v xs) = _
      rw [realize_numeralTerm]
    simp only [patternBody, BoundedFormula.realize_inf, realize_positivePrimeFormula, hs, ih,
      List.mem_cons, forall_eq_or_imp]

variable (R)

theorem realize_primePattern (H : List ℕ) :
    R ⊨ primePattern H ↔ ∀ b : R, ∃ p, b < p ∧ ∀ h ∈ H, 0 < p + h ∧ Prime (p + h) := by
  simp only [primePattern, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_patternBody]
  simp [Fin.snoc]

theorem realize_twinPrimes :
    R ⊨ twinPrimes ↔ ∀ b : R, ∃ p, b < p ∧ 0 < p ∧ Prime p ∧ 0 < p + 2 ∧ Prime (p + 2) := by
  rw [twinPrimes, realize_primePattern]
  simp [and_assoc]

end Realization

/-! ### Admissible patterns -/

/-- A pattern is admissible if, at every rational prime `ℓ`, some residue class `b` keeps every
`b + h` (`h ∈ H`) nonzero mod `ℓ`. -/
def Admissible (H : List ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ b : ZMod ℓ, ∀ h ∈ H, b + (h : ZMod ℓ) ≠ 0

/-- The twin pattern `[0, 2]` is admissible: take `b = -1`. -/
theorem twin_admissible : Admissible [0, 2] := by
  intro ℓ hℓ
  have := Fact.mk hℓ
  refine ⟨-1, ?_⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl <;> norm_num

/-- Every pair pattern `[0, 2k]` is admissible. -/
theorem gap_admissible (k : ℕ) : Admissible [0, 2 * k] := by
  intro ℓ hℓ
  have := Fact.mk hℓ
  by_cases hk : ((2 * k : ℕ) : ZMod ℓ) = 1
  · refine ⟨1, ?_⟩
    have h2 : (2 : ZMod ℓ) ≠ 0 := by
      intro h2
      have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by exact_mod_cast h2)
      have hℓ2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 hd
      subst hℓ2
      have h0 : ((2 * k : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).2 (Dvd.intro k rfl)
      rw [h0] at hk
      exact zero_ne_one hk
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · simp
    · rw [hk, one_add_one_eq_two]
      exact h2
  · refine ⟨-1, ?_⟩
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · simp
    · intro he
      apply hk
      linear_combination he

/-- Only primes `ℓ ≤ H.length` can obstruct admissibility. -/
theorem admissible_of_small {H : List ℕ}
    (h : ∀ ℓ ≤ H.length, ℓ.Prime → ∃ b : ZMod ℓ, ∀ h ∈ H, b + (h : ZMod ℓ) ≠ 0) :
    Admissible H := by
  classical
  intro ℓ hℓ
  by_cases hsmall : ℓ ≤ H.length
  · exact h ℓ hsmall hℓ
  have := Fact.mk hℓ
  let S : Finset (ZMod ℓ) := (H.map (fun h : ℕ => -((h : ℕ) : ZMod ℓ))).toFinset
  have hcard : S.card < (Finset.univ : Finset (ZMod ℓ)).card := by
    rw [Finset.card_univ, ZMod.card]
    calc S.card ≤ (H.map (fun h : ℕ => -((h : ℕ) : ZMod ℓ))).length := List.toFinset_card_le _
      _ = H.length := List.length_map _
      _ < ℓ := Nat.lt_of_not_le hsmall
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨b, fun h hh he => hb ?_⟩
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, ?_⟩)
  linear_combination -he

/-- The prime-triplet pattern `[0, 2, 6]` is admissible. -/
theorem triplet_admissible : Admissible [0, 2, 6] := by
  refine admissible_of_small ?_
  intro ℓ hℓ hp
  simp only [List.length_cons, List.length_nil] at hℓ
  interval_cases ℓ
  · exact absurd hp Nat.not_prime_zero
  · exact absurd hp Nat.not_prime_one
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

/-- The prime-quadruplet pattern `[0, 2, 6, 8]` is admissible. -/
theorem quadruplet_admissible : Admissible [0, 2, 6, 8] := by
  refine admissible_of_small ?_
  intro ℓ hℓ hp
  simp only [List.length_cons, List.length_nil] at hℓ
  interval_cases ℓ
  · exact absurd hp Nat.not_prime_zero
  · exact absurd hp Nat.not_prime_one
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact absurd hp (by decide)

/-! ### The failing PID has no nonstandard instance of a pattern -/

/-- In the failing PID, a pattern with two distinct shifts has no instance above `ω`. -/
theorem pid_not_primePattern {H : List ℕ} {a c : ℕ} (ha : a ∈ H) (hc : c ∈ H) (hac : a ≠ c) :
    ¬ Mω ⊨ primePattern H := by
  intro hP
  let ωM : Mω := ⟨ω, mem_Mω.2 ⟨⟨⟨ω, omega_mem_D⟩, mem_M_of_DZ0 omega_mem_DZ0⟩, rfl⟩⟩
  obtain ⟨p, hωp, hp⟩ := (realize_primePattern Mω H).1 hP ωM
  have hpa := (hp a ha).2
  have hpc := (hp c hc).2
  have hA : Prime (pidEquiv.symm (p + a)) :=
    (MulEquiv.prime_iff pidEquiv.symm.toMulEquiv).2 hpa
  have hB : Prime (pidEquiv.symm (-(p + c))) :=
    (MulEquiv.prime_iff pidEquiv.symm.toMulEquiv).2 hpc.neg
  have hsum : (((pidEquiv.symm (p + a) : MD) : D) : ℝ*) +
      (((pidEquiv.symm (-(p + c)) : MD) : D) : ℝ*) = (((a : ℤ) - c : ℤ) : ℝ*) := by
    rw [coe_pidEquiv_symm, coe_pidEquiv_symm]
    push_cast
    ring
  have hDZ : (((pidEquiv.symm (p + a) : MD) : D) : ℝ*) +
      (((pidEquiv.symm (-(p + c)) : MD) : D) : ℝ*) ∈ DZω := by
    rw [hsum]
    exact intCast_mem _ _
  rcases Failing.Pid.no_sum hA hB hDZ with ⟨hA', -⟩ | hBA
  · obtain ⟨z, hz⟩ := Failing.Pid.std_DZ hA'
    rw [coe_pidEquiv_symm] at hz
    have hωp' : ω < (p : ℝ*) := hωp
    have hpz : (p : ℝ*) ≤ (z : ℝ*) := by
      have hz' : (p : ℝ*) + (a : ℝ*) = (z : ℝ*) := by
        rw [← hz]
        push_cast
        rfl
      have := Nat.cast_nonneg (α := ℝ*) a
      linarith
    have hzω : (z : ℝ*) < ω := by
      have h := natCast_lt_omega z.natAbs
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      exact (le_abs_self _).trans_lt h
    exact absurd (hωp'.trans_le hpz) (not_lt_of_gt hzω)
  · have h1 := congrArg pidEquiv hBA
    rw [RingEquiv.apply_symm_apply, RingEquiv.map_neg, RingEquiv.apply_symm_apply] at h1
    have h2 : ((c : ℕ) : Mω) = (a : Mω) := add_left_cancel (neg_injective h1)
    have h3 : ((c : ℕ) : ℝ*) = (a : ℝ*) := by
      have := congrArg (fun m : Mω => (m : ℝ*)) h2
      simpa using this
    exact hac (by exact_mod_cast h3.symm)

/-! ### The pattern model -/

section PatternModel

variable (H : List ℕ) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ))

/-- The residue model of the pattern `H` with residue classes `β`, as an ordered subring of `ℝ*`. -/
def patternModel : Subring ℝ* := residueModel (patternEv H β)

private def patEquiv : FailingR.MR (patternEv H β) ≃+* patternModel H β :=
  (FailingR.MR (patternEv H β)).equivMapOfInjective (D.val : D →ₐ[ℚ] ℝ*).toRingHom
    Subtype.val_injective

private lemma coe_patEquiv (x : FailingR.MR (patternEv H β)) :
    (patEquiv H β x : ℝ*) = ((x : D) : ℝ*) := rfl

private lemma coe_patEquiv_symm (x : patternModel H β) :
    (((patEquiv H β).symm x : D) : ℝ*) = (x : ℝ*) := by
  rw [← coe_patEquiv, RingEquiv.apply_symm_apply]

private theorem pattern_isPID : IsPrincipalIdealRing (FailingR.MR (patternEv H β)) := by
  let _ := D_ufd
  exact FailingR.M_pid (patternEv H β) D_ratUnits (patternStar H β)
    (FailingR.exists_nat_mul_mem (patternEv H β) (patternStar H β)) D_bezout

private def omegaPat : patternModel H β :=
  patEquiv H β ⟨⟨ω, omega_mem_D⟩, patternEv_omega_integral H β⟩

variable {H β}

/-- If `β ℓ + h ≠ 0` for every shift, the instances of the pattern are cofinal in the model. -/
theorem pattern_cofinal (hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ H, β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0)
    (hH : H ≠ []) (b : patternModel H β) :
    ∃ p : patternModel H β, b < p ∧ ∀ h ∈ H, 0 < p + h ∧ Prime (p + h) := by
  classical
  obtain ⟨h₀, hh₀⟩ := List.exists_mem_of_ne_nil H hH
  set y : patternModel H β := max b 0 + 1 with hydef
  have hy1 : (1 : ℝ*) ≤ (y : ℝ*) := by
    have : (1 : patternModel H β) ≤ y := le_add_of_nonneg_left (le_max_right b 0)
    exact this
  have hby : (b : ℝ*) < (y : ℝ*) := by
    have : b < y := (le_max_left b 0).trans_lt (lt_add_one _)
    exact this
  set x : patternModel H β := omegaPat H β * y with hxdef
  have hxval : (x : ℝ*) = ω * (y : ℝ*) := rfl
  have hxpos : (0 : ℝ*) < (x : ℝ*) := by
    rw [hxval]
    exact mul_pos omega_pos' (zero_lt_one.trans_le hy1)
  have hωx : ω ≤ (x : ℝ*) := by
    rw [hxval]
    exact le_mul_of_one_le_right omega_pos'.le hy1
  have hxinf : ¬ Bdd (x : ℝ*) := by
    intro hb
    obtain ⟨k, hk⟩ := bdd_iff.mp hb
    exact (not_lt_of_ge ((le_abs_self _).trans hk)) ((natCast_lt_omega k).trans_le hωx)
  have hmem : ∃ m, (x : ℝ*) ∈ DQ (G m) := by
    rw [← coe_patEquiv_symm H β x]
    exact mem_D.mp ((patEquiv H β).symm x : D).2
  obtain ⟨n, hs, ht⟩ := split_stage_exists hmem hxpos hxinf
  have hunit : ∀ h ∈ H, FailingR.UnitValR (patternEv H β) (splitGenD hs + (h : D)) :=
    fun h hh ℓ => patternEv_shift H β hβ ℓ hs hh
  have hpmem : splitGenD hs ∈ FailingR.MR (patternEv H β) := by
    have h1 := FailingR.unitVal_mem (patternEv H β) (hunit h₀ hh₀)
    have h2 : (h₀ : D) ∈ FailingR.MR (patternEv H β) := natCast_mem _ h₀
    simpa using sub_mem h1 h2
  let pM : FailingR.MR (patternEv H β) := ⟨splitGenD hs, hpmem⟩
  have hpval : ((patEquiv H β pM : patternModel H β) : ℝ*) = splitGen n := rfl
  refine ⟨patEquiv H β pM, ?_, ?_⟩
  · obtain ⟨hδ0, -, -⟩ := dlt_spec (RQ (G n)) (rq_countable (linv_all n).fin)
    set δ : ℝ := dlt (RQ (G n)) with hδdef
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hkω : ((k : ℝ) : ℝ*) < ω := by exact_mod_cast natCast_lt_omega k
    have h1 : ((1 / δ : ℝ) : ℝ*) < ω := (coe_lt_coe.2 hk).trans hkω
    have hδω : (1 : ℝ*) ≤ (δ : ℝ*) * ω := by
      have he : (δ : ℝ*) * ((1 / δ : ℝ) : ℝ*) = 1 := by
        rw [← coe_mul, mul_one_div_cancel hδ0.ne', coe_one]
      rw [← he]
      exact mul_le_mul_of_nonneg_left h1.le (coe_pos.2 hδ0).le
    have hgen : splitGen n = (δ : ℝ*) * (ω * (y : ℝ*)) := by
      rw [splitGen, ht, hxval]
    change (b : ℝ*) < ((patEquiv H β pM : patternModel H β) : ℝ*)
    rw [hpval, hgen, ← mul_assoc]
    calc (b : ℝ*) < (y : ℝ*) := hby
      _ ≤ ((δ : ℝ*) * ω) * (y : ℝ*) :=
        le_mul_of_one_le_left (zero_le_one.trans hy1) hδω
  · intro h hh
    have hprimeM : Prime (pM + (h : FailingR.MR (patternEv H β))) := by
      have heq : pM + (h : FailingR.MR (patternEv H β)) =
          ⟨splitGenD hs + (h : D), FailingR.unitVal_mem _ (hunit h hh)⟩ :=
        Subtype.ext (by simp [pM])
      rw [heq]
      exact FailingR.unitVal_prime _ (hunit h hh) (splitGen_add_natCast_prime hs h)
    have hprime := (MulEquiv.prime_iff (patEquiv H β).toMulEquiv).2 hprimeM
    have hmap : (patEquiv H β).toMulEquiv (pM + (h : FailingR.MR (patternEv H β))) =
        patEquiv H β pM + (h : patternModel H β) := by
      change patEquiv H β (pM + (h : FailingR.MR (patternEv H β))) = _
      rw [RingEquiv.map_add]
      congr 1
    rw [hmap] at hprime
    refine ⟨?_, hprime⟩
    change (0 : ℝ*) < ((patEquiv H β pM + (h : patternModel H β) : patternModel H β) : ℝ*)
    push_cast
    rw [hpval]
    exact add_pos_of_pos_of_nonneg (splitGen_pos_lt hs).1 (Nat.cast_nonneg h)

/-- The pattern model satisfies `theoryT`. -/
theorem patternModel_T (hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ H, β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0)
    (hH : H ≠ []) : patternModel H β ⊨ theoryT := by
  let _ := pattern_isPID H β
  let _ : IsPrincipalIdealRing (patternModel H β) :=
    IsPrincipalIdealRing.of_surjective (patEquiv H β).toRingHom (patEquiv H β).surjective
  refine models_theoryT_of (patternModel H β) (discrete_residueModel _)
    (rootFloors_residueModel _ (patternStar H β)) ?_
  intro b
  obtain ⟨h₀, hh₀⟩ := List.exists_mem_of_ne_nil H hH
  obtain ⟨p, hbp, hp⟩ := pattern_cofinal hβ hH b
  obtain ⟨hpos, hprime⟩ := hp h₀ hh₀
  exact ⟨p + h₀, hbp.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg h₀)), hpos, hprime⟩

/-- The pattern model satisfies the pattern sentence. -/
theorem patternModel_primePattern
    (hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ H, β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0) (hH : H ≠ []) :
    patternModel H β ⊨ primePattern H :=
  (realize_primePattern _ H).2 (pattern_cofinal hβ hH)

end PatternModel

/-! ### Independence -/

/-- **Every admissible pattern with two distinct shifts is independent of `theoryT`.** -/
theorem primePattern_independent {H : List ℕ} (hadm : Admissible H) {a c : ℕ} (ha : a ∈ H)
    (hc : c ∈ H) (hac : a ≠ c) :
    ¬ (theoryT ⊨ᵇ primePattern H) ∧ ¬ (theoryT ⊨ᵇ ∼(primePattern H)) := by
  constructor
  · intro h
    let _ : Mω ⊨ theoryT := pid_model_T
    exact pid_not_primePattern ha hc hac (h.realize_sentence Mω)
  · intro h
    let β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ) := fun ℓ => (hadm ℓ ℓ.2).choose
    have hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ H, β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0 :=
      fun ℓ => (hadm ℓ ℓ.2).choose_spec
    have hH : H ≠ [] := List.ne_nil_of_mem ha
    let _ := patternModel_T hβ hH
    have hnot := h.realize_sentence (patternModel H β)
    exact ((Sentence.realize_not _).mp hnot) (patternModel_primePattern hβ hH)

/-- **The twin prime sentence is independent of `theoryT`.** -/
theorem twinPrimes_independent :
    ¬ (theoryT ⊨ᵇ twinPrimes) ∧ ¬ (theoryT ⊨ᵇ ∼twinPrimes) :=
  primePattern_independent twin_admissible (a := 0) (c := 2) (by simp) (by simp) (by norm_num)

/-- For every even gap `2k ≥ 2`, cofinal prime pairs at gap `2k` are independent of `theoryT`. -/
theorem gapPairs_independent {k : ℕ} (hk : 0 < k) :
    ¬ (theoryT ⊨ᵇ primePattern [0, 2 * k]) ∧ ¬ (theoryT ⊨ᵇ ∼(primePattern [0, 2 * k])) :=
  primePattern_independent (gap_admissible k) (a := 0) (c := 2 * k) (by simp) (by simp)
    (by omega)

/-- Cofinal prime triplets `p, p + 2, p + 6` are independent of `theoryT`. -/
theorem primeTriplets_independent :
    ¬ (theoryT ⊨ᵇ primePattern [0, 2, 6]) ∧ ¬ (theoryT ⊨ᵇ ∼(primePattern [0, 2, 6])) :=
  primePattern_independent triplet_admissible (a := 0) (c := 2) (by simp) (by simp) (by norm_num)

/-- Cofinal prime quadruplets `p, p + 2, p + 6, p + 8` are independent of `theoryT`. -/
theorem primeQuadruplets_independent :
    ¬ (theoryT ⊨ᵇ primePattern [0, 2, 6, 8]) ∧ ¬ (theoryT ⊨ᵇ ∼(primePattern [0, 2, 6, 8])) :=
  primePattern_independent quadruplet_admissible (a := 0) (c := 2) (by simp) (by simp)
    (by norm_num)

/-- Neither twin primes nor their negation has a derivation from `theoryT` in a sound calculus. -/
theorem twinPrimes_unprovable (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) :
    ¬ proves theoryT twinPrimes ∧ ¬ proves theoryT (∼twinPrimes) :=
  ⟨not_provable_of_not_entails proves sound twinPrimes_independent.1,
    not_provable_of_not_entails proves sound twinPrimes_independent.2⟩

/-- A PID model of `theoryT` with cofinal twin primes, stated without the sentence encoding. -/
theorem exists_twin_model :
    ∃ S : Subring ℝ*, S ⊨ theoryT ∧ IsPrincipalIdealRing S ∧
      ∀ b : S, ∃ p : S, b < p ∧ 0 < p ∧ Prime p ∧ 0 < p + 2 ∧ Prime (p + 2) := by
  let β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ) := fun ℓ => (twin_admissible ℓ ℓ.2).choose
  have hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ ([0, 2] : List ℕ), β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0 :=
    fun ℓ => (twin_admissible ℓ ℓ.2).choose_spec
  have hH : ([0, 2] : List ℕ) ≠ [] := by simp
  let _ := pattern_isPID [0, 2] β
  let _ : IsPrincipalIdealRing (patternModel [0, 2] β) :=
    IsPrincipalIdealRing.of_surjective (patEquiv [0, 2] β).toRingHom
      (patEquiv [0, 2] β).surjective
  exact ⟨patternModel [0, 2] β, patternModel_T hβ hH, inferInstance,
    (realize_twinPrimes _).1 (patternModel_primePattern hβ hH)⟩

/-- In the failing PID every twin pair is standard: there are none above `ω`. -/
theorem pid_not_twinPrimes : ¬ Mω ⊨ twinPrimes :=
  pid_not_primePattern (H := [0, 2]) (a := 0) (c := 2) (by simp) (by simp) (by norm_num)

end

end Failing.FirstOrder
