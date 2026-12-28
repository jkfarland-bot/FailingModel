module

public import Failing.ModelsT

@[expose] public section

/-!
# Linear prime patterns over `theoryT`

A linear pattern is a list `Ψ` of pairs `(a, c)` with `a ≥ 1`, each standing for the form
`a * x + c`. The sentence `linearPattern Ψ` says that above every element there is an `x` at which
every form is a positive prime. Shift patterns are the forms `x + h`; Sophie Germain pairs are
`x, 2x + 1`; Cunningham chains of the first kind are `2^i x + 2^i - 1`.

The pattern is admissible if for every rational prime `ℓ` some residue class `r` mod `ℓ` keeps
every `a * r + c` nonzero mod `ℓ`.

* **Refutation (`linearPattern_refuted`).** If `Ψ` is not admissible, `theoryT` refutes the
  sentence. Inside any model, division by `ℓ` (one instance of open induction) makes some
  `a * x + c` divisible by `ℓ`, so that value is at most `ℓ`.
* **Failing side (`pid_not_linearPattern`).** In the failing PID the nonstandard primes come one
  `±` pair per freezing stage. Two values `A = a x + c`, `B = a' x + c'` of distinct forms satisfy
  `a' A - a B ∈ ℤ`; above the primes of the first few stages, the freshly frozen prime of the later
  stage does not divide the coefficients, and the groups `W ℓ` separate the stages.
* **Holding side (`linearModel_linearPattern`).** For an admissible pattern a residue model sends
  every later splitting generator to an admissible residue class at each `ℓ`.

So a linear pattern with two distinct forms is settled by `theoryT` exactly when it is
inadmissible, and then `theoryT` refutes it (`linearPattern_settled_iff`). For a shift pattern this
gives the complete classification (`primePattern_refutable_iff`, `primePattern_provable_iff`).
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

/-- The integer `c` as a term. -/
def intTerm {α : Type} : ℤ → Lor.Term α
  | .ofNat n => numeralTerm n
  | .negSucc n => Functions.apply₁ (L := Lor) (.inl Ring.negFunc) (numeralTerm (n + 1))

theorem realize_intTerm {α : Type} {R : Type*} [Ring R] [LE R] (v : α → R) (c : ℤ) :
    (intTerm c : Lor.Term α).realize v = (c : R) := by
  cases c with
  | ofNat n =>
    change (numeralTerm n : Lor.Term α).realize v = _
    rw [realize_numeralTerm, Int.ofNat_eq_natCast, Int.cast_natCast]
  | negSucc n =>
    change -(numeralTerm (n + 1) : Lor.Term α).realize v = _
    rw [realize_numeralTerm, Int.cast_negSucc]

/-- The term `a * x + c`, where `x` is the second bound variable. -/
def formTerm (f : ℕ × ℤ) : Lor.Term (Empty ⊕ Fin 2) :=
  Functions.apply₂ (L := Lor) (.inl Ring.addFunc)
    (Functions.apply₂ (L := Lor) (.inl Ring.mulFunc) (numeralTerm f.1) (&1)) (intTerm f.2)

/-- Every form of `Ψ` is a positive prime at `x`. -/
def linearBody : List (ℕ × ℤ) → Lor.BoundedFormula Empty 2
  | [] => ⊤
  | f :: Ψ => positivePrimeFormula (formTerm f) ⊓ linearBody Ψ

/-- Above every element there is an `x` at which every form `a * x + c` of `Ψ` is a positive
prime. -/
def linearPattern (Ψ : List (ℕ × ℤ)) : Lor.Sentence :=
  ∀' ∃' ((&0).lt &1 ⊓ linearBody Ψ)

/-- Above every element there is a Sophie Germain prime: `p` and `2p + 1` both positive primes. -/
def sophieGermain : Lor.Sentence := linearPattern [(1, 0), (2, 1)]

/-- The forms `2^i x + 2^i - 1` (`i < k`) of a Cunningham chain of the first kind. -/
def cunninghamForms (k : ℕ) : List (ℕ × ℤ) :=
  (List.range k).map fun i : ℕ => (2 ^ i, ((2 ^ i : ℕ) : ℤ) - 1)

/-- Above every element starts a Cunningham chain `p, 2p + 1, 4p + 3, …` of `k` primes. -/
def cunninghamChain (k : ℕ) : Lor.Sentence := linearPattern (cunninghamForms k)

section Realization

variable {R : Type*} [CommRing R] [LinearOrder R]

theorem realize_formTerm (f : ℕ × ℤ) {v : Empty → R} {xs : Fin 2 → R} :
    (formTerm f).realize (Sum.elim v xs) = (f.1 : R) * xs 1 + f.2 := by
  change (numeralTerm f.1 : Lor.Term (Empty ⊕ Fin 2)).realize (Sum.elim v xs) * xs 1 +
    (intTerm f.2 : Lor.Term (Empty ⊕ Fin 2)).realize (Sum.elim v xs) = _
  rw [realize_numeralTerm, realize_intTerm]

theorem realize_linearBody (Ψ : List (ℕ × ℤ)) {v : Empty → R} {xs : Fin 2 → R} :
    (linearBody Ψ).Realize v xs ↔
      ∀ f ∈ Ψ, 0 < (f.1 : R) * xs 1 + f.2 ∧ Prime ((f.1 : R) * xs 1 + f.2) := by
  induction Ψ with
  | nil => simp [linearBody]
  | cons f Ψ ih =>
    simp only [linearBody, BoundedFormula.realize_inf, realize_positivePrimeFormula,
      realize_formTerm, ih, List.mem_cons, forall_eq_or_imp]

variable (R)

theorem realize_linearPattern (Ψ : List (ℕ × ℤ)) :
    R ⊨ linearPattern Ψ ↔ ∀ b : R, ∃ x, b < x ∧
      ∀ f ∈ Ψ, 0 < (f.1 : R) * x + f.2 ∧ Prime ((f.1 : R) * x + f.2) := by
  simp only [linearPattern, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_linearBody]
  simp [Fin.snoc]

theorem realize_sophieGermain :
    R ⊨ sophieGermain ↔ ∀ b : R, ∃ p, b < p ∧ 0 < p ∧ Prime p ∧ 0 < 2 * p + 1 ∧
      Prime (2 * p + 1) := by
  rw [sophieGermain, realize_linearPattern]
  simp [and_assoc]

/-- A shift pattern is the linear pattern of its forms `x + h`. -/
theorem realize_primePattern_iff_linear (H : List ℕ) :
    R ⊨ primePattern H ↔ R ⊨ linearPattern (shiftForms H) := by
  rw [realize_primePattern, realize_linearPattern]
  simp [shiftForms]

end Realization

/-! ### Admissibility -/

/-- A linear pattern is admissible if at every rational prime `ℓ` some residue class `r` keeps
every `a * r + c` nonzero mod `ℓ`. -/
def LinAdmissible (Ψ : List (ℕ × ℤ)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ r : ZMod ℓ, ∀ f ∈ Ψ, (f.1 : ZMod ℓ) * r + (f.2 : ZMod ℓ) ≠ 0

theorem admissible_iff_linAdmissible (H : List ℕ) : Admissible H ↔ LinAdmissible (shiftForms H) := by
  simp [Admissible, LinAdmissible, shiftForms]

/-- A Cunningham chain of the first kind is admissible: every form is `-1` at `x = -1`. -/
theorem cunningham_admissible (k : ℕ) : LinAdmissible (cunninghamForms k) := by
  intro ℓ hℓ
  have := Fact.mk hℓ
  refine ⟨-1, ?_⟩
  intro f hf
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
  push_cast
  ring_nf
  exact neg_ne_zero.mpr one_ne_zero

theorem sophieGermain_admissible : LinAdmissible [(1, 0), (2, 1)] := by
  have h := cunningham_admissible 2
  simpa [cunninghamForms, List.range_succ] using h

/-! ### Refutation of inadmissible patterns inside every model of `theoryT` -/

section Refutation

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- In a model of `theoryT`, an inadmissible pattern has no instance above a standard bound. -/
theorem linear_bound_of_not_admissible (h : R ⊨ theoryT) {Ψ : List (ℕ × ℤ)}
    (hΨ : ∀ f ∈ Ψ, 0 < f.1) (hadm : ¬ LinAdmissible Ψ) :
    ∃ B : R, ∀ x : R, B < x →
      ∃ f ∈ Ψ, ¬ (0 < (f.1 : R) * x + f.2 ∧ Prime ((f.1 : R) * x + f.2)) := by
  have := isStrictOrderedRing_of_T h
  have hd := discrete_of_T h
  simp only [LinAdmissible, not_forall, not_exists, exists_prop] at hadm
  obtain ⟨ℓ, hℓ, hcov⟩ := hadm
  have := Fact.mk hℓ
  set C : ℤ := (Ψ.map fun f => |f.2|).sum with hC
  have hC0 : 0 ≤ C := List.sum_nonneg (by
    intro z hz
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _)
  have hCf : ∀ f ∈ Ψ, |f.2| ≤ C := fun f hf =>
    List.single_le_sum (fun z hz => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
      exact abs_nonneg _) _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  refine ⟨(ℓ : R) + (C : R), fun x hx => ?_⟩
  have hC0R : (0 : R) ≤ C := by exact_mod_cast hC0
  have hx0 : 0 ≤ x := by
    have : (0 : R) ≤ ℓ := Nat.cast_nonneg ℓ
    linarith
  obtain ⟨q, r, hr, hxr⟩ := div_of_T h hℓ.pos hx0
  obtain ⟨f, hf, hzero⟩ := hcov (r : ZMod ℓ)
  refine ⟨f, hf, fun ⟨hpos, hprime⟩ => ?_⟩
  have hdvdZ : (ℓ : ℤ) ∣ (f.1 : ℤ) * r + f.2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).1
    push_cast
    exact not_not.mp hzero
  obtain ⟨m, hm⟩ := hdvdZ
  have hmR : (f.1 : R) * r + f.2 = ℓ * m := by exact_mod_cast hm
  have hdvd : (ℓ : R) ∣ (f.1 : R) * x + f.2 :=
    ⟨f.1 * q + m, by rw [hxr]; linear_combination hmR⟩
  have hle := le_of_natCast_dvd_prime hd hℓ.two_le hprime hpos hdvd
  have hf1 : (1 : R) ≤ f.1 := by exact_mod_cast hΨ f hf
  have hxf : x ≤ (f.1 : R) * x := le_mul_of_one_le_left hx0 hf1
  have hcf : -(C : R) ≤ f.2 := by
    have h1 := hCf f hf
    have h2 : -(C : ℤ) ≤ f.2 := by
      have := neg_abs_le f.2
      linarith
    exact_mod_cast h2
  linarith

/-- In a model of `theoryT`, an inadmissible linear pattern fails. -/
theorem not_linearPattern_of_T (h : R ⊨ theoryT) {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1)
    (hadm : ¬ LinAdmissible Ψ) : ¬ R ⊨ linearPattern Ψ := by
  rw [realize_linearPattern]
  intro hP
  obtain ⟨B, hB⟩ := linear_bound_of_not_admissible h hΨ hadm
  obtain ⟨x, hx, hall⟩ := hP B
  obtain ⟨f, hf, hn⟩ := hB x hx
  exact hn (hall f hf)

end Refutation

/-- **`theoryT` refutes every inadmissible linear pattern.** -/
theorem linearPattern_refuted {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1)
    (hadm : ¬ LinAdmissible Ψ) : theoryT ⊨ᵇ ∼(linearPattern Ψ) := by
  apply models_of_rings
  intro R _ _ hR
  exact (Sentence.realize_not _).2 (not_linearPattern_of_T hR hΨ hadm)

/-- **`theoryT` refutes every inadmissible shift pattern.** -/
theorem primePattern_refuted {H : List ℕ} (hadm : ¬ Admissible H) :
    theoryT ⊨ᵇ ∼(primePattern H) := by
  apply models_of_rings
  intro R _ _ hR
  rw [Sentence.realize_not, realize_primePattern_iff_linear]
  refine not_linearPattern_of_T hR ?_ ((admissible_iff_linAdmissible H).not.1 hadm)
  intro f hf
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hf
  exact Nat.one_pos

/-! ### The patterns that `theoryT` proves -/

/-- A shift pattern with at most one distinct shift follows from the prime-cofinality axiom. -/
theorem primePattern_provable {H : List ℕ} (hH : ∀ a ∈ H, ∀ c ∈ H, a = c) :
    theoryT ⊨ᵇ primePattern H := by
  apply models_of_rings
  intro R _ _ hR
  have := isStrictOrderedRing_of_T hR
  rw [realize_primePattern]
  intro b
  cases H with
  | nil => exact ⟨b + 1, lt_add_one b, by simp⟩
  | cons a H =>
    obtain ⟨q, hq, hq0, hqp⟩ := cofinal_of_T hR (b + a)
    refine ⟨q - a, by linarith, fun h hh => ?_⟩
    rw [hH h hh a List.mem_cons_self, sub_add_cancel]
    exact ⟨hq0, hqp⟩

/-- A single form `x + c` follows from the prime-cofinality axiom. -/
theorem linearPattern_shift_provable (c : ℤ) : theoryT ⊨ᵇ linearPattern [(1, c)] := by
  apply models_of_rings
  intro R _ _ hR
  have := isStrictOrderedRing_of_T hR
  rw [realize_linearPattern]
  intro b
  obtain ⟨q, hq, hq0, hqp⟩ := cofinal_of_T hR (b + |(c : R)|)
  refine ⟨q - c, ?_, ?_⟩
  · have := le_abs_self (c : R)
    linarith
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst hf
    simp only [Nat.cast_one, one_mul, sub_add_cancel]
    exact ⟨hq0, hqp⟩

/-- A single form `2x + c` with `c` odd follows from prime cofinality and division by `2`. -/
theorem linearPattern_odd_provable {c : ℤ} (hc : Odd c) :
    theoryT ⊨ᵇ linearPattern [(2, c)] := by
  apply models_of_rings
  intro R _ _ hR
  have := isStrictOrderedRing_of_T hR
  have hd := discrete_of_T hR
  rw [realize_linearPattern]
  intro b
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨q, hq, hq0, hqp⟩ := cofinal_of_T hR (2 * |b| + |((2 * k + 1 : ℤ) : R)| + 2)
  have hb := le_abs_self b
  have hcabs := le_abs_self ((2 * k + 1 : ℤ) : R)
  have hcabs' := neg_abs_le ((2 * k + 1 : ℤ) : R)
  have hbabs := abs_nonneg b
  obtain ⟨y, r, hr, hqr⟩ := div_of_T hR (by norm_num : 0 < 2) hq0.le
  have hr1 : r = 1 := by
    rcases (by omega : r = 0 ∨ r = 1) with h | h
    · exfalso
      subst h
      have hle := le_of_natCast_dvd_prime hd le_rfl hqp hq0
        ⟨y, by rw [hqr]; simp⟩
      push_cast at hle
      linarith
    · exact h
  subst hr1
  refine ⟨y - k, ?_, ?_⟩
  · push_cast at hqr hq hcabs hcabs'
    nlinarith
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst hf
    have he : ((2 : ℕ) : R) * (y - k) + ((2 * k + 1 : ℤ) : R) = q := by
      rw [hqr]; push_cast; ring
    rw [he]
    exact ⟨hq0, hqp⟩

/-- `theoryT` has a model, so it never entails a sentence together with its negation. -/
theorem not_entails_both {φ : Lor.Sentence} (h1 : theoryT ⊨ᵇ φ) (h2 : theoryT ⊨ᵇ ∼φ) : False := by
  let _ : ℤ ⊨ theoryT := int_model_T
  exact (Sentence.realize_not _).1 (h2.realize_sentence ℤ) (h1.realize_sentence ℤ)

/-! ### The failing PID: nonstandard primes are separated by stage -/

lemma mem_W_of_natCast_mul {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℕ} (hk : ¬ ℓ ∣ k) {y : ℝ*}
    (h : (k : ℝ*) * y ∈ W ℓ hℓ) : y ∈ W ℓ hℓ := by
  obtain ⟨d, hd, hdy⟩ := h
  refine ⟨d * k, fun h' => (hℓ.dvd_mul.1 h').elim hd hk, ?_⟩
  have e : ((d * k : ℕ) : ℝ*) * y = (d : ℝ*) * ((k : ℝ*) * y) := by push_cast; ring
  rw [e]
  exact hdy

lemma natCast_mul_mem_W {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) {y : ℝ*} (h : y ∈ W ℓ hℓ) :
    (k : ℝ*) * y ∈ W ℓ hℓ := by
  rw [← nsmul_eq_mul]
  exact AddSubgroup.nsmul_mem _ h k

/-- Two nonstandard primes of stages `i` and `j` with `m a - n b ∈ ℤ[G]` lie in the same stage,
when the fresh prime of each stage exceeds the coefficient of its prime. -/
lemma same_stage_of_rel {i j m n : ℕ} {a b : ℝ*} (ha : NonstdD i a) (hb : NonstdD j b)
    (hrel : (m : ℝ*) * a - (n : ℝ*) * b ∈ DZω) (hm : 0 < m) (hmi : m < Failing.Pid.ℓs i)
    (hn : 0 < n) (hnj : n < Failing.Pid.ℓs j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exfalso
    have haW := natCast_mul_mem_W (Failing.Pid.ℓs_prime j) m (Failing.Pid.nonstd_good hij ha)
    have hrW := dz_W (Failing.Pid.ℓs_prime j) hrel
    have hbW : (n : ℝ*) * b ∈ W (Failing.Pid.ℓs j) (Failing.Pid.ℓs_prime j) := by
      have := sub_mem haW hrW
      rwa [sub_sub_cancel] at this
    exact Failing.Pid.nonstd_bad hb (mem_W_of_natCast_mul (Failing.Pid.ℓs_prime j)
      (fun h => absurd (Nat.le_of_dvd hn h) (by omega)) hbW)
  · rfl
  · exfalso
    have hbW := natCast_mul_mem_W (Failing.Pid.ℓs_prime i) n (Failing.Pid.nonstd_good hij hb)
    have hrW := dz_W (Failing.Pid.ℓs_prime i) hrel
    have haW : (m : ℝ*) * a ∈ W (Failing.Pid.ℓs i) (Failing.Pid.ℓs_prime i) := by
      have := add_mem hrW hbW
      rwa [sub_add_cancel] at this
    exact Failing.Pid.nonstd_bad ha (mem_W_of_natCast_mul (Failing.Pid.ℓs_prime i)
      (fun h => absurd (Nat.le_of_dvd hm h) (by omega)) haW)

/-- The element `ω` of the failing PID. -/
def omegaM : Mω := ⟨ω, mem_Mω.2 ⟨⟨⟨ω, omega_mem_D⟩, mem_M_of_DZ0 omega_mem_DZ0⟩, rfl⟩⟩

/-- An element of the failing PID above `ω` and above every nonstandard prime of the first `J`
stages (each stage has one prime up to sign). -/
lemma early_bound (J : ℕ) : ∃ b : Mω, ω ≤ (b : ℝ*) ∧ ∀ A : MD, Prime A → ∀ j < J,
    NonstdD j ((A : D) : ℝ*) → |((A : D) : ℝ*)| < (b : ℝ*) := by
  classical
  let e : ℕ → Mω := fun j => if h : ∃ A : MD, Prime A ∧ NonstdD j ((A : D) : ℝ*) then
      pidEquiv h.choose * pidEquiv h.choose + 1 else 0
  have he0 : ∀ j, (0 : ℝ*) ≤ (e j : ℝ*) := by
    intro j
    simp only [e]
    split_ifs with h
    · push_cast
      exact add_nonneg (mul_self_nonneg _) zero_le_one
    · simp
  have hsum : (0 : ℝ*) ≤ ∑ j ∈ Finset.range J, (e j : ℝ*) :=
    Finset.sum_nonneg fun j _ => he0 j
  have hcoe : ((omegaM + ∑ j ∈ Finset.range J, e j : Mω) : ℝ*) =
      ω + ∑ j ∈ Finset.range J, (e j : ℝ*) := by
    push_cast
    rfl
  refine ⟨omegaM + ∑ j ∈ Finset.range J, e j, ?_, ?_⟩
  · rw [hcoe]
    linarith
  · intro A hA j hj hAj
    have h : ∃ A : MD, Prime A ∧ NonstdD j ((A : D) : ℝ*) := ⟨A, hA, hAj⟩
    have hej : (e j : ℝ*) = ((h.choose : D) : ℝ*) * ((h.choose : D) : ℝ*) + 1 := by
      simp only [e, h, ↓reduceDIte]
      push_cast
      rfl
    have habs : |((A : D) : ℝ*)| = |((h.choose : D) : ℝ*)| := by
      rcases nonstd_same h.choose_spec.2 hAj with h1 | h1
      · rw [h1]
      · rw [h1, abs_neg]
    have hlt : |((h.choose : D) : ℝ*)| < (e j : ℝ*) := by
      rw [hej]
      have h0 := abs_nonneg ((h.choose : D) : ℝ*)
      have h1 : |((h.choose : D) : ℝ*)| * |((h.choose : D) : ℝ*)| =
          ((h.choose : D) : ℝ*) * ((h.choose : D) : ℝ*) := abs_mul_abs_self _
      nlinarith [sq_nonneg (|((h.choose : D) : ℝ*)| - 1)]
    have hle : (e j : ℝ*) ≤ ∑ i ∈ Finset.range J, (e i : ℝ*) :=
      Finset.single_le_sum (fun i _ => he0 i) (Finset.mem_range.2 hj)
    rw [hcoe, habs]
    linarith [omega_pos']

/-- **The failing PID has no instance of a linear pattern with two distinct forms above a bound.** -/
theorem pid_not_linearPattern {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1) {f g : ℕ × ℤ}
    (hf : f ∈ Ψ) (hg : g ∈ Ψ) (hfg : f ≠ g) : ¬ Mω ⊨ linearPattern Ψ := by
  intro hP
  set J := f.1 + g.1 + 1 with hJ
  obtain ⟨b₀, hωb, hb₀⟩ := early_bound J
  set C : ℤ := |f.2| + |g.2| with hC
  obtain ⟨x, hx, hall⟩ := (realize_linearPattern Mω Ψ).1 hP (b₀ + (C : Mω))
  have hxR : (b₀ : ℝ*) + (C : ℝ*) < (x : ℝ*) := by
    have : ((b₀ + (C : Mω) : Mω) : ℝ*) < (x : ℝ*) := hx
    push_cast at this
    exact this
  set X : ℝ* := (x : ℝ*) with hXdef
  have hC0 : (0 : ℝ*) ≤ C := by
    have : (0 : ℤ) ≤ C := by rw [hC]; positivity
    exact_mod_cast this
  have hX0 : 0 < X := by linarith [omega_pos']
  have stage : ∀ k ∈ Ψ, |k.2| ≤ C → ∃ s, J ≤ s ∧ NonstdD s ((k.1 : ℝ*) * X + k.2) ∧
      (b₀ : ℝ*) < (k.1 : ℝ*) * X + k.2 := by
    intro k hk hkC
    obtain ⟨-, hpr⟩ := hall k hk
    have hP : Prime (pidEquiv.symm ((k.1 : Mω) * x + k.2)) :=
      (MulEquiv.prime_iff pidEquiv.symm.toMulEquiv).2 hpr
    have hval : (((pidEquiv.symm ((k.1 : Mω) * x + k.2) : MD) : D) : ℝ*) =
        (k.1 : ℝ*) * X + k.2 := by
      rw [coe_pidEquiv_symm]
      push_cast
      rfl
    have hbig : (b₀ : ℝ*) < (k.1 : ℝ*) * X + k.2 := by
      have h1 : (1 : ℝ*) ≤ k.1 := by exact_mod_cast hΨ k hk
      have h2 : X ≤ (k.1 : ℝ*) * X := le_mul_of_one_le_left hX0.le h1
      have h3 : -(C : ℝ*) ≤ (k.2 : ℝ*) := by
        have : -C ≤ k.2 := by
          have := neg_abs_le k.2
          linarith
        exact_mod_cast this
      linarith
    rcases classify hP with hstd | ⟨s, hs⟩
    · exfalso
      obtain ⟨z, hz⟩ := std_DZ hstd
      rw [hval] at hz
      have hzω : (z : ℝ*) < ω := by
        have h := natCast_lt_omega z.natAbs
        rw [Nat.cast_natAbs, Int.cast_abs] at h
        exact (le_abs_self _).trans_lt h
      linarith
    · refine ⟨s, ?_, by rwa [hval] at hs, hbig⟩
      by_contra hlt
      push Not at hlt
      have := hb₀ _ hP s hlt hs
      rw [hval] at this
      have := le_abs_self ((k.1 : ℝ*) * X + k.2)
      linarith
  have hfC : |f.2| ≤ C := by rw [hC]; linarith [abs_nonneg g.2]
  have hgC : |g.2| ≤ C := by rw [hC]; linarith [abs_nonneg f.2]
  obtain ⟨i, hiJ, hi, hfbig⟩ := stage f hf hfC
  obtain ⟨j, hjJ, hj, hgbig⟩ := stage g hg hgC
  have hli : ∀ s, J ≤ s → J ≤ Failing.Pid.ℓs s := fun s hs => hs.trans (Failing.Pid.ℓs_strictMono.id_le s)
  have hrel : (g.1 : ℝ*) * ((f.1 : ℝ*) * X + f.2) - (f.1 : ℝ*) * ((g.1 : ℝ*) * X + g.2) ∈ DZω := by
    have e : (g.1 : ℝ*) * ((f.1 : ℝ*) * X + f.2) - (f.1 : ℝ*) * ((g.1 : ℝ*) * X + g.2) =
        (((g.1 : ℤ) * f.2 - f.1 * g.2 : ℤ) : ℝ*) := by
      push_cast
      ring
    rw [e]
    exact intCast_mem _ _
  have hij := same_stage_of_rel hi hj hrel (hΨ g hg) (by have := hli i hiJ; omega) (hΨ f hf)
    (by have := hli j hjJ; omega)
  subst hij
  have hdiff : ((f.2 : ℤ) : ℝ*) - g.2 ≤ C ∧ ((g.2 : ℤ) : ℝ*) - f.2 ≤ C := by
    constructor
    · have : f.2 - g.2 ≤ C := by
        rw [hC]
        linarith [le_abs_self f.2, neg_abs_le g.2]
      exact_mod_cast this
    · have : g.2 - f.2 ≤ C := by
        rw [hC]
        linarith [le_abs_self g.2, neg_abs_le f.2]
      exact_mod_cast this
  rcases nonstd_same hi hj with h | h
  · rcases lt_trichotomy f.1 g.1 with hlt | heq | hgt
    · have h1 : (1 : ℝ*) ≤ (g.1 : ℝ*) - f.1 := by
        have : (f.1 : ℝ*) + 1 ≤ g.1 := by exact_mod_cast hlt
        linarith
      have h2 : X ≤ ((g.1 : ℝ*) - f.1) * X := le_mul_of_one_le_left hX0.le h1
      have h3 : ((g.1 : ℝ*) - f.1) * X = f.2 - g.2 := by linear_combination h
      linarith [hdiff.1, omega_pos']
    · have h2 : ((g.2 : ℤ) : ℝ*) = f.2 := by
        rw [heq] at h
        linarith
      exact hfg (Prod.ext heq (by exact_mod_cast h2.symm))
    · have h1 : (1 : ℝ*) ≤ (f.1 : ℝ*) - g.1 := by
        have : (g.1 : ℝ*) + 1 ≤ f.1 := by exact_mod_cast hgt
        linarith
      have h2 : X ≤ ((f.1 : ℝ*) - g.1) * X := le_mul_of_one_le_left hX0.le h1
      have h3 : ((f.1 : ℝ*) - g.1) * X = g.2 - f.2 := by linear_combination -h
      linarith [hdiff.2, omega_pos']
  · linarith [omega_pos']

/-! ### The linear-pattern model -/

section LinearModel

variable (Ψ : List (ℕ × ℤ)) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ))

/-- The residue model of the linear pattern `Ψ` with residue classes `β`. -/
def linearModel : Subring ℝ* := residueModel (linearEv Ψ β)

private def linEquiv : FailingR.MR (linearEv Ψ β) ≃+* linearModel Ψ β :=
  (FailingR.MR (linearEv Ψ β)).equivMapOfInjective (D.val : D →ₐ[ℚ] ℝ*).toRingHom
    Subtype.val_injective

private lemma coe_linEquiv (x : FailingR.MR (linearEv Ψ β)) :
    (linEquiv Ψ β x : ℝ*) = ((x : D) : ℝ*) := rfl

private lemma coe_linEquiv_symm (x : linearModel Ψ β) :
    (((linEquiv Ψ β).symm x : D) : ℝ*) = (x : ℝ*) := by
  rw [← coe_linEquiv, RingEquiv.apply_symm_apply]

private theorem linear_isPID : IsPrincipalIdealRing (FailingR.MR (linearEv Ψ β)) := by
  let _ := D_ufd
  exact FailingR.M_pid (linearEv Ψ β) D_ratUnits (linearStar Ψ β)
    (FailingR.exists_nat_mul_mem (linearEv Ψ β) (linearStar Ψ β)) D_bezout

private def omegaLin : linearModel Ψ β :=
  linEquiv Ψ β ⟨⟨ω, omega_mem_D⟩, linearEv_omega_integral Ψ β⟩

variable {Ψ β}

/-- If `a * β ℓ + c ≠ 0` for every form, the instances of the pattern are cofinal in the model, and
every value of a form at the instance lies above the given bound. -/
theorem linear_cofinal
    (hβ : ∀ (ℓ : Nat.Primes), ∀ f ∈ Ψ, (f.1 : ZMod (ℓ : ℕ)) * β ℓ + (f.2 : ZMod (ℓ : ℕ)) ≠ 0)
    (hΨ : ∀ f ∈ Ψ, 0 < f.1) (b : linearModel Ψ β) :
    ∃ x : linearModel Ψ β, b < x ∧ ∀ f ∈ Ψ, b < (f.1 : linearModel Ψ β) * x + f.2 ∧
      0 < (f.1 : linearModel Ψ β) * x + f.2 ∧ Prime ((f.1 : linearModel Ψ β) * x + f.2) := by
  classical
  set C : ℤ := (Ψ.map fun f => |f.2|).sum with hC
  have hC0 : 0 ≤ C := List.sum_nonneg (by
    intro z hz
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _)
  have hCf : ∀ f ∈ Ψ, |f.2| ≤ C := fun f hf =>
    List.single_le_sum (fun z hz => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
      exact abs_nonneg _) _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  set y : linearModel Ψ β := max b 0 + 1 + (C : linearModel Ψ β) with hydef
  have hyval : (y : ℝ*) = ((max b 0 : linearModel Ψ β) : ℝ*) + 1 + (C : ℝ*) := by
    rw [hydef]
    push_cast
    rfl
  have hmax : (b : ℝ*) ≤ ((max b 0 : linearModel Ψ β) : ℝ*) ∧
      (0 : ℝ*) ≤ ((max b 0 : linearModel Ψ β) : ℝ*) := by
    constructor
    · exact (le_max_left b 0 : b ≤ max b 0)
    · exact (le_max_right b 0 : (0 : linearModel Ψ β) ≤ max b 0)
  have hC0R : (0 : ℝ*) ≤ C := by exact_mod_cast hC0
  have hy1 : (1 : ℝ*) ≤ (y : ℝ*) := by rw [hyval]; linarith [hmax.2]
  set x : linearModel Ψ β := omegaLin Ψ β * y with hxdef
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
    rw [← coe_linEquiv_symm Ψ β x]
    exact mem_D.mp ((linEquiv Ψ β).symm x : D).2
  obtain ⟨n, hs, ht⟩ := split_stage_exists hmem hxpos hxinf
  have hyt : (y : ℝ*) ≤ splitGen n := by
    obtain ⟨hδ0, -, -⟩ := dlt_spec (RQ (G n)) (rq_countable (linv_all n).fin)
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
    rw [hgen, ← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans hy1) hδω
  have hval : ∀ f ∈ Ψ, (y : ℝ*) - |(f.2 : ℝ*)| ≤ (f.1 : ℝ*) * splitGen n + f.2 := by
    intro f hf
    have h1 : (1 : ℝ*) ≤ f.1 := by exact_mod_cast hΨ f hf
    have h2 : splitGen n ≤ (f.1 : ℝ*) * splitGen n :=
      le_mul_of_one_le_left (splitGen_pos_lt hs).1.le h1
    have h3 := neg_abs_le (f.2 : ℝ*)
    linarith
  have hfC : ∀ f ∈ Ψ, |(f.2 : ℝ*)| ≤ C := by
    intro f hf
    have := hCf f hf
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hbig : ∀ f ∈ Ψ, (b : ℝ*) + 1 ≤ (f.1 : ℝ*) * splitGen n + f.2 := by
    intro f hf
    have := hval f hf
    have := hfC f hf
    rw [hyval] at *
    linarith [hmax.1]
  have hne : ∀ f ∈ Ψ, (f.1 : ℝ*) * splitGen n + (f.2 : ℝ*) ≠ 0 := by
    intro f hf
    have := hval f hf
    have := hfC f hf
    rw [hyval] at *
    have : (0 : ℝ*) < (f.1 : ℝ*) * splitGen n + f.2 := by linarith [hmax.2]
    exact this.ne'
  have hunit : ∀ f ∈ Ψ,
      FailingR.UnitValR (linearEv Ψ β) ((f.1 : D) * splitGenD hs + (f.2 : D)) :=
    fun f hf ℓ => linearEv_form Ψ β hβ ℓ hs hf (hne f hf)
  let tM : FailingR.MR (linearEv Ψ β) := ⟨splitGenD hs, fun ℓ => linearEv_gen_integral Ψ β ℓ hs⟩
  have htval : ((linEquiv Ψ β tM : linearModel Ψ β) : ℝ*) = splitGen n := rfl
  have hformval : ∀ f : ℕ × ℤ, (((f.1 : linearModel Ψ β) * linEquiv Ψ β tM + f.2 :
      linearModel Ψ β) : ℝ*) = (f.1 : ℝ*) * splitGen n + f.2 := by
    intro f
    push_cast
    rw [htval]
  refine ⟨linEquiv Ψ β tM, ?_, fun f hf => ⟨?_, ?_, ?_⟩⟩
  · change (b : ℝ*) < ((linEquiv Ψ β tM : linearModel Ψ β) : ℝ*)
    rw [htval]
    have : (b : ℝ*) < (y : ℝ*) := by rw [hyval]; linarith [hmax.1]
    exact this.trans_le hyt
  · change (b : ℝ*) < (((f.1 : linearModel Ψ β) * linEquiv Ψ β tM + f.2 : linearModel Ψ β) : ℝ*)
    rw [hformval]
    linarith [hbig f hf]
  · change (0 : ℝ*) < (((f.1 : linearModel Ψ β) * linEquiv Ψ β tM + f.2 : linearModel Ψ β) : ℝ*)
    rw [hformval]
    have := hval f hf
    have := hfC f hf
    rw [hyval] at *
    linarith [hmax.2]
  · have hprimeM : Prime ((f.1 : FailingR.MR (linearEv Ψ β)) * tM +
        (f.2 : FailingR.MR (linearEv Ψ β))) := by
      have heq : (f.1 : FailingR.MR (linearEv Ψ β)) * tM + (f.2 : FailingR.MR (linearEv Ψ β)) =
          ⟨(f.1 : D) * splitGenD hs + (f.2 : D), FailingR.unitVal_mem _ (hunit f hf)⟩ :=
        Subtype.ext (by simp [tM])
      rw [heq]
      exact FailingR.unitVal_prime _ (hunit f hf) (splitGen_form_prime hs (hΨ f hf).ne' f.2)
    have hprime := (MulEquiv.prime_iff (linEquiv Ψ β).toMulEquiv).2 hprimeM
    have hmap : (linEquiv Ψ β).toMulEquiv ((f.1 : FailingR.MR (linearEv Ψ β)) * tM +
        (f.2 : FailingR.MR (linearEv Ψ β))) =
        (f.1 : linearModel Ψ β) * linEquiv Ψ β tM + (f.2 : linearModel Ψ β) := by
      apply Subtype.ext
      rw [hformval]
      change (((f.1 : FailingR.MR (linearEv Ψ β)) * tM + (f.2 : FailingR.MR (linearEv Ψ β)) :
        FailingR.MR (linearEv Ψ β)) : D).1 = _
      simp [tM, splitGenD]
    rwa [hmap] at hprime

/-- The linear-pattern model satisfies `theoryT`. -/
theorem linearModel_T
    (hβ : ∀ (ℓ : Nat.Primes), ∀ f ∈ Ψ, (f.1 : ZMod (ℓ : ℕ)) * β ℓ + (f.2 : ZMod (ℓ : ℕ)) ≠ 0)
    (hΨ : ∀ f ∈ Ψ, 0 < f.1) (hne : Ψ ≠ []) : linearModel Ψ β ⊨ theoryT := by
  let _ := linear_isPID Ψ β
  let _ : IsPrincipalIdealRing (linearModel Ψ β) :=
    IsPrincipalIdealRing.of_surjective (linEquiv Ψ β).toRingHom (linEquiv Ψ β).surjective
  refine models_theoryT_of (linearModel Ψ β) (discrete_residueModel _)
    (rootFloors_residueModel _ (linearStar Ψ β)) ?_
  intro b
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil Ψ hne
  obtain ⟨x, -, hx⟩ := linear_cofinal hβ hΨ b
  obtain ⟨hb, hpos, hprime⟩ := hx f₀ hf₀
  exact ⟨_, hb, hpos, hprime⟩

/-- The linear-pattern model satisfies the pattern sentence. -/
theorem linearModel_linearPattern
    (hβ : ∀ (ℓ : Nat.Primes), ∀ f ∈ Ψ, (f.1 : ZMod (ℓ : ℕ)) * β ℓ + (f.2 : ZMod (ℓ : ℕ)) ≠ 0)
    (hΨ : ∀ f ∈ Ψ, 0 < f.1) : linearModel Ψ β ⊨ linearPattern Ψ := by
  rw [realize_linearPattern]
  intro b
  obtain ⟨x, hbx, hx⟩ := linear_cofinal hβ hΨ b
  exact ⟨x, hbx, fun f hf => (hx f hf).2⟩

end LinearModel

/-! ### Classification -/

/-- An admissible linear pattern is not refuted by `theoryT`. -/
theorem linearPattern_not_refutable {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1)
    (hadm : LinAdmissible Ψ) : ¬ (theoryT ⊨ᵇ ∼(linearPattern Ψ)) := by
  intro h
  by_cases hne : Ψ = []
  · subst hne
    let _ : ℤ ⊨ theoryT := int_model_T
    refine (Sentence.realize_not _).1 (h.realize_sentence ℤ) ?_
    rw [realize_linearPattern]
    intro b
    exact ⟨b + 1, by omega, by simp⟩
  · let β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ) := fun ℓ => (hadm ℓ ℓ.2).choose
    have hβ : ∀ (ℓ : Nat.Primes), ∀ f ∈ Ψ,
        (f.1 : ZMod (ℓ : ℕ)) * β ℓ + (f.2 : ZMod (ℓ : ℕ)) ≠ 0 :=
      fun ℓ => (hadm ℓ ℓ.2).choose_spec
    let _ := linearModel_T hβ hΨ hne
    exact (Sentence.realize_not _).1 (h.realize_sentence (linearModel Ψ β))
      (linearModel_linearPattern hβ hΨ)

/-- **`theoryT` refutes a linear pattern exactly when it is inadmissible.** -/
theorem linearPattern_refutable_iff {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1) :
    theoryT ⊨ᵇ ∼(linearPattern Ψ) ↔ ¬ LinAdmissible Ψ :=
  ⟨fun h hadm => linearPattern_not_refutable hΨ hadm h, linearPattern_refuted hΨ⟩

/-- A linear pattern with two distinct forms is not provable from `theoryT`. -/
theorem linearPattern_not_provable {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1) {f g : ℕ × ℤ}
    (hf : f ∈ Ψ) (hg : g ∈ Ψ) (hfg : f ≠ g) : ¬ (theoryT ⊨ᵇ linearPattern Ψ) := by
  intro h
  let _ : Mω ⊨ theoryT := pid_model_T
  exact pid_not_linearPattern hΨ hf hg hfg (h.realize_sentence Mω)

/-- **Every admissible linear pattern with two distinct forms is independent of `theoryT`.** -/
theorem linearPattern_independent {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1)
    (hadm : LinAdmissible Ψ) {f g : ℕ × ℤ} (hf : f ∈ Ψ) (hg : g ∈ Ψ) (hfg : f ≠ g) :
    ¬ (theoryT ⊨ᵇ linearPattern Ψ) ∧ ¬ (theoryT ⊨ᵇ ∼(linearPattern Ψ)) :=
  ⟨linearPattern_not_provable hΨ hf hg hfg, linearPattern_not_refutable hΨ hadm⟩

/-- **`theoryT` settles a linear pattern with two distinct forms only for congruence reasons:** it
decides the sentence exactly when the pattern is inadmissible, and then refutes it. -/
theorem linearPattern_settled_iff {Ψ : List (ℕ × ℤ)} (hΨ : ∀ f ∈ Ψ, 0 < f.1) {f g : ℕ × ℤ}
    (hf : f ∈ Ψ) (hg : g ∈ Ψ) (hfg : f ≠ g) :
    ((theoryT ⊨ᵇ linearPattern Ψ) ∨ (theoryT ⊨ᵇ ∼(linearPattern Ψ))) ↔ ¬ LinAdmissible Ψ := by
  constructor
  · rintro (h | h) hadm
    · exact linearPattern_not_provable hΨ hf hg hfg h
    · exact linearPattern_not_refutable hΨ hadm h
  · exact fun hadm => Or.inr (linearPattern_refuted hΨ hadm)

/-- **Cofinal Sophie Germain primes are independent of `theoryT`.** -/
theorem sophieGermain_independent :
    ¬ (theoryT ⊨ᵇ sophieGermain) ∧ ¬ (theoryT ⊨ᵇ ∼sophieGermain) :=
  linearPattern_independent (by simp) sophieGermain_admissible (f := (1, 0)) (g := (2, 1))
    (by simp) (by simp) (by simp)

/-- **For every length `k ≥ 2`, cofinal Cunningham chains of the first kind are independent of
`theoryT`.** -/
theorem cunninghamChain_independent {k : ℕ} (hk : 2 ≤ k) :
    ¬ (theoryT ⊨ᵇ cunninghamChain k) ∧ ¬ (theoryT ⊨ᵇ ∼(cunninghamChain k)) := by
  have hΨ : ∀ f ∈ cunninghamForms k, 0 < f.1 := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    exact pow_pos (by norm_num) i
  refine linearPattern_independent hΨ (cunningham_admissible k) (f := (1, 0)) (g := (2, 1))
    ?_ ?_ (by simp)
  · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩
  · exact List.mem_map.mpr ⟨1, List.mem_range.mpr (by omega), by simp⟩

/-! ### Shift patterns: the complete classification -/

/-- **`theoryT` refutes a shift pattern exactly when it is inadmissible.** -/
theorem primePattern_refutable_iff (H : List ℕ) :
    theoryT ⊨ᵇ ∼(primePattern H) ↔ ¬ Admissible H := by
  refine ⟨fun h hadm => ?_, primePattern_refuted⟩
  by_cases hne : H = []
  · subst hne
    exact not_entails_both (primePattern_provable (by simp)) h
  · let β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ) := fun ℓ => (hadm ℓ ℓ.2).choose
    have hβ : ∀ (ℓ : Nat.Primes), ∀ h ∈ H, β ℓ + (h : ZMod (ℓ : ℕ)) ≠ 0 :=
      fun ℓ => (hadm ℓ ℓ.2).choose_spec
    let _ := patternModel_T hβ hne
    exact (Sentence.realize_not _).1 (h.realize_sentence (patternModel H β))
      (patternModel_primePattern hβ hne)

/-- **`theoryT` proves a shift pattern exactly when it has at most one distinct shift.** -/
theorem primePattern_provable_iff (H : List ℕ) :
    theoryT ⊨ᵇ primePattern H ↔ ∀ a ∈ H, ∀ c ∈ H, a = c := by
  refine ⟨fun h a ha c hc => ?_, primePattern_provable⟩
  by_contra hac
  let _ : Mω ⊨ theoryT := pid_model_T
  exact pid_not_primePattern ha hc hac (h.realize_sentence Mω)

/-- **A shift pattern with two distinct shifts is settled by `theoryT` exactly when it is
inadmissible.** -/
theorem primePattern_settled_iff {H : List ℕ} {a c : ℕ} (ha : a ∈ H) (hc : c ∈ H) (hac : a ≠ c) :
    ((theoryT ⊨ᵇ primePattern H) ∨ (theoryT ⊨ᵇ ∼(primePattern H))) ↔ ¬ Admissible H := by
  rw [primePattern_provable_iff, primePattern_refutable_iff]
  constructor
  · rintro (h | h)
    · exact absurd (h a ha c hc) hac
    · exact h
  · exact Or.inr

end

end Failing.FirstOrder
