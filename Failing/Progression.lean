module

public import Failing.Linear

@[expose] public section

/-!
# Arithmetic progressions of primes over `theoryT`

The sentence `primeAP k` says that above every element there is a `p` and a positive `d` with
every `p + i d` (`i < k`) a positive prime.

* **Failing side (`pid_not_primeAP`).** In the failing PID three positive nonstandard primes
  `a < b < c` with `a + c = 2b` would lie in three distinct freezing stages, since one stage holds
  a single positive prime. The prime of the latest stage is then a combination, with coefficient
  `1` or `2`, of primes that lie in the group `W ℓ` of that stage's fresh prime `ℓ > 2`, while it
  does not lie there itself.
* **Holding side.** The admissible shift pattern `0, k!, 2·k!, …, (k-1)·k!` has a model of
  `theoryT`, and each of its instances is a progression with difference `k!`.

So for `k ≥ 3` the sentence is independent of `theoryT` (`primeAP_independent`), while for `k ≤ 2`
it follows from prime cofinality (`primeAP_provable_iff`).
-/

open FirstOrder FirstOrder.Language Failing.Shep Failing.Pid Failing.Skel Hyperreal
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

/-! ### The sentences -/

/-- The term `p + i * d`, where `p` and `d` are the second and third bound variables. -/
def apTerm (i : ℕ) : Lor.Term (Empty ⊕ Fin 3) :=
  Functions.apply₂ (L := Lor) (.inl Ring.addFunc) (&1)
    (Functions.apply₂ (L := Lor) (.inl Ring.mulFunc) (numeralTerm i) (&2))

/-- Every `p + i * d` with `i < k` is a positive prime. -/
def apBody : ℕ → Lor.BoundedFormula Empty 3
  | 0 => ⊤
  | k + 1 => apBody k ⊓ positivePrimeFormula (apTerm k)

/-- Above every element there is a progression `p, p + d, …, p + (k - 1) d` of `k` positive primes
with `d > 0`. -/
def primeAP (k : ℕ) : Lor.Sentence :=
  ∀' ∃' ∃' ((&0).lt &1 ⊓ (numeralTerm 0).lt &2 ⊓ apBody k)

section Realization

variable {R : Type*} [CommRing R] [LinearOrder R]

theorem realize_apBody (k : ℕ) {v : Empty → R} {xs : Fin 3 → R} :
    (apBody k).Realize v xs ↔
      ∀ i < k, 0 < xs 1 + i * xs 2 ∧ Prime (xs 1 + i * xs 2) := by
  induction k with
  | zero => simp [apBody]
  | succ k ih =>
    have ht : (apTerm k).realize (Sum.elim v xs) = xs 1 + k * xs 2 := by
      change xs 1 + (numeralTerm k : Lor.Term (Empty ⊕ Fin 3)).realize (Sum.elim v xs) * xs 2 = _
      rw [realize_numeralTerm]
    simp only [apBody, BoundedFormula.realize_inf, realize_positivePrimeFormula, ht, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

variable (R)

theorem realize_primeAP (k : ℕ) :
    R ⊨ primeAP k ↔ ∀ b : R, ∃ p d, b < p ∧ 0 < d ∧
      ∀ i < k, 0 < p + i * d ∧ Prime (p + i * d) := by
  simp only [primeAP, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_apBody,
    Term.realize_lt, realize_numeralTerm]
  simp [Fin.snoc, and_assoc]

end Realization

/-! ### Short progressions follow from prime cofinality -/

theorem primeAP_provable {k : ℕ} (hk : k ≤ 2) : theoryT ⊨ᵇ primeAP k := by
  apply models_of_rings
  intro R _ _ hR
  have := isStrictOrderedRing_of_T hR
  rw [realize_primeAP]
  intro b
  obtain ⟨p, hbp, hp0, hp⟩ := cofinal_of_T hR b
  obtain ⟨q, hpq, hq0, hq⟩ := cofinal_of_T hR p
  refine ⟨p, q - p, hbp, sub_pos.2 hpq, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simpa using ⟨hp0, hp⟩
  · simpa using ⟨hq0, hq⟩

/-! ### The failing PID has no nonstandard three-term progression of primes -/

/-- Two positive nonstandard primes of the same stage are equal. -/
lemma eq_of_same_stage {s : ℕ} {u v : ℝ*} (hu : NonstdD s u) (hv : NonstdD s v) (hu0 : 0 < u)
    (hv0 : 0 < v) : v = u := by
  rcases Failing.Pid.nonstd_same hu hv with h | h
  · exact h
  · exfalso
    rw [h] at hv0
    linarith

/-- The prime of the latest stage is no combination `k x = y` with `k ∈ {1, 2}` of elements of
the group `W` of that stage's fresh prime. -/
lemma top_stage_contra {s : ℕ} {x y : ℝ*} (hx : NonstdD s x) {k : ℕ} (hk0 : 0 < k) (hk2 : k ≤ 2)
    (hy : y ∈ W (Failing.Pid.ℓs s) (Failing.Pid.ℓs_prime s)) (h : (k : ℝ*) * x = y) : False := by
  have hgt := Failing.Pid.ℓs_gt_two s
  rw [← h] at hy
  exact Failing.Pid.nonstd_bad hx (mem_W_of_natCast_mul (Failing.Pid.ℓs_prime s)
    (fun hd => absurd (Nat.le_of_dvd hk0 hd) (by omega)) hy)

/-- **In the failing PID no progression `p, p + d, p + 2d` of positive primes has `p > ω`.** -/
theorem pid_no_threeAP {p d : Mω} (hp : ω < (p : ℝ*)) (hd : 0 < d)
    (h0 : Prime p) (h1 : Prime (p + d)) (h2 : Prime (p + 2 * d)) : False := by
  set P : ℝ* := (p : ℝ*) with hPdef
  set Q : ℝ* := (d : ℝ*) with hQdef
  have hQ : 0 < Q := hd
  have nonstd_of : ∀ z : Mω, Prime z → ω < (z : ℝ*) → ∃ s, NonstdD s (z : ℝ*) := by
    intro z hz hωz
    have hzM : Prime (pidEquiv.symm z) := (MulEquiv.prime_iff pidEquiv.symm.toMulEquiv).2 hz
    rcases Failing.Pid.classify hzM with hstd | ⟨s, hs⟩
    · exfalso
      obtain ⟨n, hn⟩ := Failing.Pid.std_DZ hstd
      rw [coe_pidEquiv_symm] at hn
      have hnω : (n : ℝ*) < ω := by
        have h := natCast_lt_omega n.natAbs
        rw [Nat.cast_natAbs, Int.cast_abs] at h
        exact (le_abs_self _).trans_lt h
      rw [hn] at hωz
      exact absurd hωz (not_lt_of_gt hnω)
    · exact ⟨s, by rwa [coe_pidEquiv_symm] at hs⟩
  have hv1 : ((p + d : Mω) : ℝ*) = P + Q := by push_cast; rfl
  have hv2 : ((p + 2 * d : Mω) : ℝ*) = P + 2 * Q := by push_cast; rfl
  have hωP : ω < P := hp
  obtain ⟨i, hi⟩ := nonstd_of p h0 hp
  obtain ⟨j, hj⟩ := nonstd_of (p + d) h1 (by rw [hv1]; linarith)
  obtain ⟨l, hl⟩ := nonstd_of (p + 2 * d) h2 (by rw [hv2]; linarith)
  rw [hv1] at hj
  rw [hv2] at hl
  have hP0 : 0 < P := lt_trans omega_pos' hωP
  have hij : i ≠ j := by
    rintro rfl
    have := eq_of_same_stage hi hj hP0 (by linarith)
    linarith
  have hjl : j ≠ l := by
    rintro rfl
    have := eq_of_same_stage hj hl (by linarith) (by linarith)
    linarith
  have hil : i ≠ l := by
    rintro rfl
    have := eq_of_same_stage hi hl hP0 (by linarith)
    linarith
  rcases (by omega : (i < l ∧ j < l) ∨ (i < j ∧ l < j) ∨ (j < i ∧ l < i)) with
    ⟨hil', hjl'⟩ | ⟨hij', hlj'⟩ | ⟨hji', hli'⟩
  · -- the last term is the latest: `c = 2 b - a`
    have ha := Failing.Pid.nonstd_good hil' hi
    have hb := Failing.Pid.nonstd_good hjl' hj
    refine top_stage_contra hl (k := 1) one_pos one_le_two
      (sub_mem (natCast_mul_mem_W _ 2 hb) ha) ?_
    push_cast
    ring
  · -- the middle term is the latest: `2 b = a + c`
    have ha := Failing.Pid.nonstd_good hij' hi
    have hc := Failing.Pid.nonstd_good hlj' hl
    refine top_stage_contra hj (k := 2) two_pos le_rfl (add_mem ha hc) ?_
    push_cast
    ring
  · -- the first term is the latest: `a = 2 b - c`
    have hb := Failing.Pid.nonstd_good hji' hj
    have hc := Failing.Pid.nonstd_good hli' hl
    refine top_stage_contra hi (k := 1) one_pos one_le_two
      (sub_mem (natCast_mul_mem_W _ 2 hb) hc) ?_
    push_cast
    ring

/-- **The failing PID does not satisfy `primeAP k` for `k ≥ 3`.** -/
theorem pid_not_primeAP {k : ℕ} (hk : 3 ≤ k) : ¬ Mω ⊨ primeAP k := by
  intro hP
  obtain ⟨p, d, hp, hd, hall⟩ := (realize_primeAP Mω k).1 hP omegaM
  have h0 := (hall 0 (by omega)).2
  have h1 := (hall 1 (by omega)).2
  have h2 := (hall 2 (by omega)).2
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at h0 h1 h2
  exact pid_no_threeAP hp hd h0 h1 h2

/-! ### The holding side: shift patterns with difference `k!` -/

/-- The shifts `0, k!, 2·k!, …, (k-1)·k!`. -/
def apShifts (k : ℕ) : List ℕ := (List.range k).map fun i : ℕ => i * k.factorial

theorem apShifts_admissible (k : ℕ) : Admissible (apShifts k) := by
  refine admissible_of_small ?_
  intro ℓ hℓ hp
  have := Fact.mk hp
  refine ⟨1, fun h hh => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hh
  have hdvd : ℓ ∣ i * k.factorial := by
    simp only [apShifts, List.length_map, List.length_range] at hℓ
    exact Dvd.dvd.mul_left (Nat.dvd_factorial hp.pos hℓ) i
  rw [(ZMod.natCast_eq_zero_iff _ ℓ).2 hdvd, add_zero]
  exact one_ne_zero

/-- An instance of the shift pattern `apShifts k` is a progression with difference `k!`. -/
theorem primeAP_of_primePattern {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} (h : R ⊨ primePattern (apShifts k)) : R ⊨ primeAP k := by
  rw [realize_primePattern] at h
  rw [realize_primeAP]
  intro b
  obtain ⟨p, hbp, hp⟩ := h b
  refine ⟨p, k.factorial, hbp, by exact_mod_cast k.factorial_pos, fun i hi => ?_⟩
  have hmem : i * k.factorial ∈ apShifts k := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have := hp _ hmem
  push_cast at this
  exact this

/-- **For every `k ≥ 3`, cofinal `k`-term progressions of primes are independent of `theoryT`.** -/
theorem primeAP_independent {k : ℕ} (hk : 3 ≤ k) :
    ¬ (theoryT ⊨ᵇ primeAP k) ∧ ¬ (theoryT ⊨ᵇ ∼(primeAP k)) := by
  constructor
  · intro h
    let _ : Mω ⊨ theoryT := pid_model_T
    exact pid_not_primeAP hk (h.realize_sentence Mω)
  · intro h
    have hadm := apShifts_admissible k
    let β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ) := fun ℓ => (hadm ℓ ℓ.2).choose
    have hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ apShifts k, β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0 :=
      fun ℓ => (hadm ℓ ℓ.2).choose_spec
    have hne : apShifts k ≠ [] := by
      simp [apShifts, List.range_eq_nil]
      omega
    let _ := patternModel_T hβ hne
    have hT : patternModel (apShifts k) β ⊨ theoryT := patternModel_T hβ hne
    have := isStrictOrderedRing_of_T hT
    exact (Sentence.realize_not _).1 (h.realize_sentence (patternModel (apShifts k) β))
      (primeAP_of_primePattern (patternModel_primePattern hβ hne))

/-- **`theoryT` proves `primeAP k` exactly when `k ≤ 2`, and never refutes it.** -/
theorem primeAP_provable_iff (k : ℕ) : theoryT ⊨ᵇ primeAP k ↔ k ≤ 2 :=
  ⟨fun h => by
    by_contra hk
    exact (primeAP_independent (by omega)).1 h, primeAP_provable⟩

theorem primeAP_not_refutable (k : ℕ) : ¬ (theoryT ⊨ᵇ ∼(primeAP k)) := by
  intro h
  rcases le_or_gt k 2 with hk | hk
  · exact not_entails_both (primeAP_provable hk) h
  · exact (primeAP_independent hk).2 h

end

end Failing.FirstOrder
