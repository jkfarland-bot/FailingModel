module

public import Failing.Hybrid
public import Failing.Pattern
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Hybrid models: Bertrand, Dirichlet, prime `k`-tuples, Chen's threshold, one exception

The hybrid models of `Failing/Hybrid.lean` satisfy more of prime number theory.

* Bertrand's postulate (`hybridModel_bertrand`): below infinite elements the larger summand of a
  splitting pair lies in `(y, 2y]`; the finite elements are integers, where Mathlib's Bertrand
  applies. This needs `2 y` and `2 y + 2` never both in `S`.
* Dirichlet's theorem for every class `b` mod `m` with `b` prime to `m` (`hybridModel_dirichlet`):
  the generators of the Dirichlet stages of type `(m, b)` (`Pid/HybridLift.lean`).
* The prime `k`-tuples conjecture for every admissible pattern (`hybridModel_patterns`): the
  generators of the linear stages for the shift forms `x + h`, which are kept prime.

`primeAxioms` collects these three. With the natural-number theorems as hypotheses, the models also
satisfy Chen's theorem with its standard threshold and, for `S = {2 ω}`, the statement that
Goldbach has at most one exception.

* `prime_chen_not_entails_eventualGoldbach`:
  `theoryT + primeAxioms + eventual Chen ⊬ eventual Goldbach`.
* `prime_chenFrom_not_entails_eventualGoldbach`: the same with Chen's standard threshold `c`,
  given that every even `n > c` is `p + q` or `p + q r` in `ℕ`.
* `prime_eventualGoldbach_not_entails_goldbach`:
  `theoryT + primeAxioms + eventual Goldbach ⊬ Goldbach`.
* `atMostOne_not_entails_goldbach`: if Goldbach holds in `ℕ`, then
  `theoryT + primeAxioms + eventual Goldbach + "at most one exception" ⊬ Goldbach`.
-/

open FirstOrder FirstOrder.Language Failing.Shep Failing.Pid Failing.Skel Hyperreal
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

local instance {α : Type} : One (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.oneFunc)⟩
local instance {α : Type} : Add (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.addFunc)⟩
local instance {α : Type} : Mul (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.mulFunc)⟩

/-! ### The sentences -/

/-- Bertrand's postulate: for every `y ≥ 1` there is a positive prime `p` with `y < p ≤ 2 y`. -/
def bertrand : Lor.Sentence :=
  ∀' (((1 : Lor.Term _).le &0) ⟹
    ∃' (positivePrimeFormula &1 ⊓ ((&0).lt &1) ⊓ ((&1).le (two * &0))))

/-- Chen's theorem with threshold `c`: every even element above `c` is `p + q` or `p + q r`. -/
def chenFrom (c : ℕ) : Lor.Sentence :=
  ∀' (((numeralTerm c).lt &0 ⊓ divides two &0) ⟹
    (∃' ∃' ∃' (positivePrimeFormula &1 ⊓ positivePrimeFormula &2 ⊓
      ((&0 =' (&1 + &2)) ⊔ (positivePrimeFormula &3 ⊓ (&0 =' (&1 + &2 * &3)))))))

/-- Goldbach has at most one exception: two even elements above `2` that are not sums of two
positive primes are equal. -/
def atMostOneException : Lor.Sentence :=
  ∀' ∀' ((((two : Lor.Term _).lt &0) ⊓ divides two &0 ⊓
      ∼(∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ (&0 =' (&2 + &3))))) ⟹
    ((((two : Lor.Term _).lt &1) ⊓ divides two &1 ⊓
      ∼(∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ (&1 =' (&2 + &3))))) ⟹
      (&0 =' &1)))

/-- Dirichlet's theorem for the class `b` mod `m`: above every element there is a positive prime
`p = b + m k`. -/
def dirichlet (m b : ℕ) : Lor.Sentence :=
  ∀' ∃' ∃' ((positivePrimeFormula &1 ⊓ (&0).lt &1) ⊓
    (&1 =' (numeralTerm b + numeralTerm m * &2)))

/-- Dirichlet's theorem for every class `b` mod `m` with `1 < m` and `b` prime to `m`. -/
def dirichletAxioms : Lor.Theory := {φ | ∃ m b, 1 < m ∧ Nat.Coprime b m ∧ φ = dirichlet m b}

/-- The prime `k`-tuples conjecture, qualitatively: every admissible pattern containing `0` has
prime instances above every element. (Every admissible pattern is a shift of one containing `0`.)
-/
def patternAxioms : Lor.Theory := {φ | ∃ H : List ℕ, 0 ∈ H ∧ Admissible H ∧ φ = primePattern H}

/-- The prime-distribution axioms added to `theoryT`: Bertrand's postulate, Dirichlet's theorem
and the prime `k`-tuples conjecture. -/
def primeAxioms : Lor.Theory := insert bertrand (dirichletAxioms ∪ patternAxioms)

/-- Every even natural number above `c` is `p + q` or `p + q r` with `p, q, r` prime. Chen's
theorem gives such a `c`. -/
def ChenNat (c : ℕ) : Prop :=
  ∀ n : ℕ, c < n → Even n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ (n = p + q ∨ (r.Prime ∧ n = p + q * r))

/-- Goldbach's conjecture for the natural numbers. -/
def GoldbachNat : Prop := ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- `x` is a sum of two positive primes. -/
def IsGoldbachSum {R : Type*} [CommRing R] [LinearOrder R] (x : R) : Prop :=
  ∃ p q, (0 < p ∧ Prime p) ∧ (0 < q ∧ Prime q) ∧ x = p + q

section Realization

variable {α : Type} {R : Type*} [Ring R] [LE R]

@[local simp] private theorem realize_one' (v : α → R) : (1 : Lor.Term α).realize v = 1 := rfl
@[local simp] private theorem realize_add' (v : α → R) (a b : Lor.Term α) :
    (a + b).realize v = a.realize v + b.realize v := rfl
@[local simp] private theorem realize_mul' (v : α → R) (a b : Lor.Term α) :
    (a * b).realize v = a.realize v * b.realize v := rfl

variable (R : Type*) [CommRing R] [LinearOrder R]

theorem realize_bertrand :
    R ⊨ bertrand ↔ ∀ y : R, 1 ≤ y → ∃ p, (0 < p ∧ Prime p) ∧ y < p ∧ p ≤ 2 * y := by
  simp [bertrand, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    and_assoc, realize_positivePrimeFormula]

theorem realize_chenFrom (c : ℕ) :
    R ⊨ chenFrom c ↔ ∀ x : R, (c : R) < x → 2 ∣ x →
      ∃ p q r, (0 < p ∧ Prime p) ∧ (0 < q ∧ Prime q) ∧
        (x = p + q ∨ (0 < r ∧ Prime r ∧ x = p + q * r)) := by
  simp [chenFrom, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    and_assoc, and_imp, realize_divides, realize_positivePrimeFormula, realize_numeralTerm]

theorem realize_dirichlet (m b : ℕ) :
    R ⊨ dirichlet m b ↔ ∀ y : R, ∃ p k, (0 < p ∧ Prime p) ∧ y < p ∧ p = b + m * k := by
  simp [dirichlet, Sentence.Realize, Formula.Realize, Fin.snoc, and_assoc,
    realize_positivePrimeFormula, realize_numeralTerm]

theorem realize_atMostOneException :
    R ⊨ atMostOneException ↔ ∀ x y : R, 2 < x → 2 ∣ x → ¬ IsGoldbachSum x →
      2 < y → 2 ∣ y → ¬ IsGoldbachSum y → x = y := by
  simp [atMostOneException, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    and_assoc, and_imp, realize_divides, realize_positivePrimeFormula, IsGoldbachSum]

end Realization

/-! ### Finite elements and standard primes in a hybrid model -/

section Hybrid

variable (S : Set ℝ*)

/-- The bounded elements of a hybrid model are integers. -/
lemma hybrid_bdd_int {x : hybridModel S} (hb : Bdd (x : ℝ*)) : ∃ z : ℤ, x = z := by
  set y := (hybridEquiv S).symm x
  have hyb : Bdd (((y : D) : ℝ*)) := by rw [coe_hybridEquiv_symm]; exact hb
  obtain ⟨q, hq⟩ := D_finRat _ (y : D).2 hyb
  have hyq : (y : D) = algebraMap ℚ D q := Subtype.ext (by rw [coe_rat_D]; exact hq)
  obtain ⟨z, rfl⟩ := (FailingR.rat_mem_iff_int (hev S) q).1 (hyq ▸ y.2)
  refine ⟨z, Subtype.ext ?_⟩
  rw [← coe_hybridEquiv_symm, hq]
  push_cast; rfl

/-- Standard primes are primes of a hybrid model. -/
lemma hybrid_natPrime {p : ℕ} (hp : p.Prime) : Prime ((p : ℕ) : hybridModel S) := by
  have h := (hybrid_prime_iff S ((p : ℕ) : MH S)).2 (FailingR.std_prime (hev S) ⟨p, hp⟩)
  rwa [map_natCast] at h

lemma hybrid_coe_lt {a b : hybridModel S} : a < b ↔ (a : ℝ*) < (b : ℝ*) := Iff.rfl
lemma hybrid_coe_le {a b : hybridModel S} : a ≤ b ↔ (a : ℝ*) ≤ (b : ℝ*) := Iff.rfl

@[simp, norm_cast] lemma hybrid_coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : hybridModel S) : ℝ*) = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat, Subring.coe_natCast, Nat.cast_ofNat]

/-- A positive prime of a hybrid model is at least `2`. -/
lemma hybrid_two_le {p : hybridModel S} (hp0 : 0 < p) (hp : Prime p) : (2 : ℝ*) ≤ (p : ℝ*) := by
  have hd := discrete_residueModel (hev S)
  have h1 : (1 : ℝ*) ≤ (p : ℝ*) := by
    by_contra h; push Not at h
    exact hd _ p.2 ⟨hp0, h⟩
  have hne : (p : ℝ*) ≠ 1 := fun h => hp.not_isUnit (by
    have : p = 1 := Subtype.ext h
    rw [this]; exact isUnit_one)
  have hlt : (1 : ℝ*) < (p : ℝ*) := lt_of_le_of_ne h1 (Ne.symm hne)
  have hm : (p : ℝ*) - 1 ∈ hybridModel S := sub_mem p.2 (one_mem _)
  have h2 : ¬ (0 < (p : ℝ*) - 1 ∧ (p : ℝ*) - 1 < 1) := hd _ hm
  by_contra h; push Not at h
  exact h2 ⟨by linarith, by linarith⟩

/-- A standard even element of a hybrid model is an even integer. -/
lemma hybrid_even_int {z : ℤ} (h : (2 : hybridModel S) ∣ (z : hybridModel S)) : Even z := by
  obtain ⟨w, hw⟩ := h
  have hwb : Bdd (w : ℝ*) := by
    refine bdd_iff.mpr ⟨z.natAbs, ?_⟩
    have e : (z : ℝ*) = 2 * (w : ℝ*) := by
      have := congrArg (fun a : hybridModel S => (a : ℝ*)) hw
      simpa using this
    have h2 : |(w : ℝ*)| ≤ |(z : ℝ*)| := by
      rw [e, abs_mul, abs_two]; linarith [abs_nonneg (w : ℝ*)]
    refine h2.trans ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  obtain ⟨k, rfl⟩ := hybrid_bdd_int S hwb
  refine ⟨k, ?_⟩
  have := congrArg (fun a : hybridModel S => (a : ℝ*)) hw
  simp only [Subring.coe_intCast, Subring.coe_mul, hybrid_coe_ofNat] at this
  have h' : ((z : ℤ) : ℝ*) = ((k + k : ℤ) : ℝ*) := by push_cast at this ⊢; linarith
  exact_mod_cast h'

/-- Lemma B with distinct summands. -/
theorem hybridModel_goldbach_ne {x : hybridModel S} (hx : 0 < x) (hinf : ¬ Bdd (x : ℝ*))
    (heven : (2 : hybridModel S) ∣ x) (hS : (x : ℝ*) ∉ S) :
    ∃ p q : hybridModel S, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q ∧ p ≠ q := by
  obtain ⟨y, hy⟩ := hybrid_half S heven
  have hx' : 0 < (((hybridEquiv S).symm x : D) : ℝ*) := by rw [coe_hybridEquiv_symm]; exact hx
  obtain ⟨n, hs, p, q, hp, hq, hsum, hpv, hqv⟩ := hybrid_pair S hy hx' (by simpa using hinf)
    (by simpa using hS)
  refine ⟨hybridEquiv S p, hybridEquiv S q, ?_, (hybrid_prime_iff S p).2 hp, ?_,
    (hybrid_prime_iff S q).2 hq, ?_, ?_⟩
  · change (0 : ℝ*) < ((p : D) : ℝ*)
    rw [hpv]; exact (splitGen_pos_lt hs).1
  · change (0 : ℝ*) < ((q : D) : ℝ*)
    rw [hqv]; exact sub_pos.mpr (splitGen_pos_lt hs).2
  · calc x = hybridEquiv S ((hybridEquiv S).symm x) := ((hybridEquiv S).apply_symm_apply x).symm
      _ = hybridEquiv S (p + q) := congrArg _ hsum
      _ = hybridEquiv S p + hybridEquiv S q := (hybridEquiv S).map_add p q
  · intro he
    apply splitGen_ne_splitOther hs
    have h1 : ((p : D) : ℝ*) = ((q : D) : ℝ*) := by
      have := congrArg (fun a : hybridModel S => (a : ℝ*)) he
      simpa only [coe_hybridEquiv] using this
    rw [hpv, hqv] at h1
    exact h1

/-! ### Bertrand -/

/-- **Bertrand's postulate in a hybrid model**, when `2 y` and `2 y + 2` are never both in `S`. -/
theorem hybridModel_bertrand (hS : ∀ y : ℝ*, 2 * y ∈ S → 2 * y + 2 ∈ S → False) :
    hybridModel S ⊨ bertrand := by
  rw [realize_bertrand]
  intro y hy
  have hy' : (1 : ℝ*) ≤ (y : ℝ*) := hy
  by_cases hb : Bdd (y : ℝ*)
  · obtain ⟨z, rfl⟩ := hybrid_bdd_int S hb
    have hz : (1 : ℤ) ≤ z := by exact_mod_cast (show ((1 : ℤ) : ℝ*) ≤ (z : ℝ*) by simpa using hy')
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
    obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    refine ⟨(p : hybridModel S), ⟨?_, hybrid_natPrime S hp⟩, ?_, ?_⟩
    · change (0 : ℝ*) < ((p : hybridModel S) : ℝ*)
      push_cast; exact_mod_cast hp.pos
    · change (((n : ℤ) : hybridModel S) : ℝ*) < ((p : hybridModel S) : ℝ*)
      push_cast; exact_mod_cast hnp
    · change ((p : hybridModel S) : ℝ*) ≤ ((2 * ((n : ℤ) : hybridModel S) : hybridModel S) : ℝ*)
      push_cast; exact_mod_cast hp2
  · -- the target `2 y` or `2 y + 2`, whichever lies outside `S`
    have key : ∀ c : hybridModel S, (c = 0 ∨ c = 1) → ((2 * y + 2 * c : hybridModel S) : ℝ*) ∉ S →
        ∃ p, (0 < p ∧ Prime p) ∧ y < p ∧ p ≤ 2 * y := by
      intro c hc hcS
      have hc0 : (0 : ℝ*) ≤ (c : ℝ*) := by rcases hc with rfl | rfl <;> simp
      have hc1 : (c : ℝ*) ≤ 1 := by rcases hc with rfl | rfl <;> simp
      have hxr : ((2 * y + 2 * c : hybridModel S) : ℝ*) = 2 * (y : ℝ*) + 2 * (c : ℝ*) := by
        push_cast; rfl
      have hx0 : 0 < 2 * y + 2 * c := by
        change (0 : ℝ*) < ((2 * y + 2 * c : hybridModel S) : ℝ*)
        rw [hxr]; linarith
      have hxinf : ¬ Bdd ((2 * y + 2 * c : hybridModel S) : ℝ*) := by
        intro hb'
        apply hb
        refine bdd_of_abs_le hb' ?_
        rw [hxr, abs_of_nonneg (show (0 : ℝ*) ≤ (y : ℝ*) by linarith),
          abs_of_nonneg (show (0 : ℝ*) ≤ 2 * (y : ℝ*) + 2 * (c : ℝ*) by linarith)]
        linarith
      obtain ⟨p, q, hp0, hp, hq0, hq, hsum, hpq⟩ :=
        hybridModel_goldbach_ne S hx0 hxinf ⟨y + c, by ring⟩ hcS
      have hp2 := hybrid_two_le S hp0 hp
      have hq2 := hybrid_two_le S hq0 hq
      have hsum' : 2 * (y : ℝ*) + 2 * (c : ℝ*) = (p : ℝ*) + (q : ℝ*) := by
        rw [← hxr, hsum]; rfl
      have hne : (p : ℝ*) ≠ (q : ℝ*) := fun h => hpq (Subtype.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨q, ⟨hq0, hq⟩, ?_, ?_⟩
        · change (y : ℝ*) < (q : ℝ*); linarith
        · change (q : ℝ*) ≤ ((2 * y : hybridModel S) : ℝ*); push_cast; linarith
      · refine ⟨p, ⟨hp0, hp⟩, ?_, ?_⟩
        · change (y : ℝ*) < (p : ℝ*); linarith
        · change (p : ℝ*) ≤ ((2 * y : hybridModel S) : ℝ*); push_cast; linarith
    by_cases h2y : ((2 * y : hybridModel S) : ℝ*) ∈ S
    · refine key 1 (Or.inr rfl) fun h => hS (y : ℝ*) ?_ ?_
      · simpa using h2y
      · simpa using h
    · exact key 0 (Or.inl rfl) (by simpa using h2y)

/-! ### Chen with a standard threshold -/

/-- **Chen's theorem with threshold `c` in a hybrid model**, given the theorem in `ℕ`. -/
theorem hybridModel_chenFrom {c : ℕ} (hc : ChenNat c)
    (hS : ∀ x ∈ S, ∀ q : ℕ, q.Prime → q ≠ 2 → ((1 / (q : ℚ) : ℚ) : ℝ*) * x ∉ S) :
    hybridModel S ⊨ chenFrom c := by
  rw [realize_chenFrom]
  intro x hx heven
  have hx' : (c : ℝ*) < (x : ℝ*) := by
    have : ((c : hybridModel S) : ℝ*) < (x : ℝ*) := hx
    simpa using this
  have hx0 : 0 < x := by
    change (0 : ℝ*) < (x : ℝ*)
    exact lt_of_le_of_lt (by exact_mod_cast Nat.zero_le c) hx'
  by_cases hb : Bdd (x : ℝ*)
  · obtain ⟨z, rfl⟩ := hybrid_bdd_int S hb
    have hev := hybrid_even_int S heven
    have hz : (c : ℤ) < z := by exact_mod_cast (show ((c : ℤ) : ℝ*) < (z : ℝ*) by simpa using hx')
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
    have hn : c < n := by exact_mod_cast hz
    have hevn : Even n := by exact_mod_cast hev
    obtain ⟨p, q, r, hp, hq, h⟩ := hc n hn hevn
    have pos : ∀ {t : ℕ}, t.Prime → (0 : hybridModel S) < (t : hybridModel S) := by
      intro t ht
      change (0 : ℝ*) < ((t : hybridModel S) : ℝ*); push_cast; exact_mod_cast ht.pos
    rcases h with h | ⟨hr, h⟩
    · refine ⟨p, q, q, ⟨pos hp, hybrid_natPrime S hp⟩, ⟨pos hq, hybrid_natPrime S hq⟩, Or.inl ?_⟩
      simp [h]
    · refine ⟨p, q, r, ⟨pos hp, hybrid_natPrime S hp⟩, ⟨pos hq, hybrid_natPrime S hq⟩,
        Or.inr ⟨pos hr, hybrid_natPrime S hr, ?_⟩⟩
      simp [h]
  · by_cases hxS : (x : ℝ*) ∈ S
    · obtain ⟨p, q, r, hp, hq, hr0, hr, hsum⟩ :=
        hybridModel_chen S hx0 hb heven (fun q hq hq2 => hS _ hxS q hq hq2)
      exact ⟨p, q, r, hp, hq, Or.inr ⟨hr0, hr, hsum⟩⟩
    · obtain ⟨p, q, hp0, hp, hq0, hq, hsum⟩ := hybridModel_goldbach S hx0 hb heven hxS
      exact ⟨p, q, q, ⟨hp0, hp⟩, ⟨hq0, hq⟩, Or.inl hsum⟩

/-! ### Dirichlet -/

/-- **Dirichlet's theorem in every hybrid model.** -/
theorem hybridModel_dirichlet : hybridModel S ⊨ dirichletAxioms := by
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨m, b, hm, hb, rfl⟩ := hφ
  rw [realize_dirichlet]
  intro y
  obtain ⟨p, k, hp, hyp, hp0, hpk⟩ := Failing.Pid.hybrid_dirichlet S hm hb ((hybridEquiv S).symm y)
  refine ⟨hybridEquiv S p, hybridEquiv S k, ⟨?_, (hybrid_prime_iff S p).2 hp⟩, ?_, ?_⟩
  · change (0 : ℝ*) < ((p : D) : ℝ*)
    exact hp0
  · change (y : ℝ*) < ((p : D) : ℝ*)
    rw [coe_hybridEquiv_symm] at hyp
    exact hyp
  · subst hpk
    apply Subtype.ext
    rw [coe_hybridEquiv]
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, Subalgebra.coe_add,
      Subalgebra.coe_mul, coe_hybridEquiv]
    norm_cast

/-! ### Prime `k`-tuples -/

/-- **The prime `k`-tuples conjecture in every hybrid model**: the shifts `x + h` form an eligible
linear system. -/
theorem hybridModel_patterns : hybridModel S ⊨ patternAxioms := by
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨H, h0, hH, rfl⟩ := hφ
  rw [realize_primePattern]
  intro c
  have hel : LEligible (H.map fun h : ℕ => ((1 : ℕ), (h : ℤ))) := by
    refine ⟨List.mem_map.2 ⟨0, h0, rfl⟩, ?_, fun ℓ hℓ => ?_⟩
    · intro f hf
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hf
      exact one_pos
    · obtain ⟨b, hb⟩ := hH ℓ hℓ
      refine ⟨b, fun f hf => ?_⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hf
      simpa using hb h hh
  obtain ⟨p, hcp, hp⟩ := Failing.Pid.hybrid_linear S hel ((hybridEquiv S).symm c)
  refine ⟨hybridEquiv S p, ?_, fun h hh => ?_⟩
  · change (c : ℝ*) < ((p : D) : ℝ*)
    rw [coe_hybridEquiv_symm] at hcp
    exact hcp
  · obtain ⟨hpr, hpos⟩ := hp (1, h) (List.mem_map.2 ⟨h, hh, rfl⟩)
    have e1 : (((1 : ℕ) : MH S) * p + ((h : ℤ) : MH S)) = p + (h : MH S) := by
      rw [Nat.cast_one, one_mul, Int.cast_natCast]
    rw [e1] at hpr hpos
    have e : hybridEquiv S p + (h : hybridModel S) = hybridEquiv S (p + (h : MH S)) := by
      apply Subtype.ext
      rw [Subring.coe_add, coe_hybridEquiv, coe_hybridEquiv]
      simp only [Subring.coe_add, Subalgebra.coe_add, Subring.coe_natCast]
      norm_cast
    rw [e]
    refine ⟨?_, (hybrid_prime_iff S _).2 hpr⟩
    change (0 : ℝ*) < (((p + (h : MH S) : MH S) : D) : ℝ*)
    exact hpos

/-- The hybrid model satisfies the prime-distribution axioms when `2 y` and `2 y + 2` are never
both in `S`. -/
theorem hybridModel_primeAxioms (hS : ∀ y : ℝ*, 2 * y ∈ S → 2 * y + 2 ∈ S → False) :
    hybridModel S ⊨ primeAxioms :=
  Theory.model_insert_iff.2 ⟨hybridModel_bertrand S hS,
    Theory.model_union_iff.2 ⟨hybridModel_dirichlet S, hybridModel_patterns S⟩⟩

/-- The hybrid model satisfies `theoryT` and the prime-distribution axioms. -/
theorem hybridModel_T_prime (hS : ∀ y : ℝ*, 2 * y ∈ S → 2 * y + 2 ∈ S → False) :
    hybridModel S ⊨ theoryT ∪ primeAxioms :=
  Theory.model_union_iff.2 ⟨hybridModel_T S, hybridModel_primeAxioms S hS⟩

end Hybrid

/-! ### `S = {2 ω^d : d ≥ 1}` -/

lemma powSet_not_both (y : ℝ*) (h1 : 2 * y ∈ powSet) (h2 : 2 * y + 2 ∈ powSet) : False := by
  obtain ⟨d, hd, hd'⟩ := h1
  obtain ⟨e, he, he'⟩ := h2
  have key : ω ^ e = ω ^ d + 1 := by linarith
  rcases lt_trichotomy d e with hde | rfl | hde
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hde
    have hω2 : (2 : ℝ*) < ω := by simpa using natCast_lt_omega 2
    have hk : ω ≤ ω ^ (k + 1) := by simpa using omega_pow_mono (show 1 ≤ k + 1 by omega)
    have hpd := omega_pow_pos d
    have he' : ω ^ (d + k + 1) = ω ^ d * ω ^ (k + 1) := by rw [← pow_add]; ring_nf
    rw [he'] at key
    have h1d : (1 : ℝ*) ≤ ω ^ d := by simpa using omega_pow_mono (Nat.zero_le d)
    have hm := mul_lt_mul_of_pos_left (show (2 : ℝ*) < ω ^ (k + 1) by linarith) hpd
    linarith
  · linarith
  · have := omega_pow_mono (le_of_lt hde)
    linarith

lemma powSet_div' (x : ℝ*) (hx : x ∈ powSet) (q : ℕ) (hq : q.Prime) (_ : q ≠ 2) :
    ((1 / (q : ℚ) : ℚ) : ℝ*) * x ∉ powSet :=
  powSet_div hq.two_le x hx

theorem pow_chenFrom {c : ℕ} (hc : ChenNat c) : hybridModel powSet ⊨ chenFrom c :=
  hybridModel_chenFrom powSet hc powSet_div'

/-- **`theoryT + Bertrand + Dirichlet + prime k-tuples + eventual Chen ⊬ eventual Goldbach`.** -/
theorem prime_chen_not_entails_eventualGoldbach :
    ¬ (insert eventualChen (theoryT ∪ primeAxioms) ⊨ᵇ eventualGoldbach) := by
  intro h
  let _ : hybridModel powSet ⊨ insert eventualChen (theoryT ∪ primeAxioms) :=
    Theory.model_insert_iff.2 ⟨pow_eventualChen, hybridModel_T_prime powSet powSet_not_both⟩
  exact pow_not_eventualGoldbach (h.realize_sentence (hybridModel powSet))

/-- **`theoryT + Bertrand + Dirichlet + prime k-tuples + Chen with threshold c ⊬ eventual
Goldbach`**, whenever
Chen's theorem holds in `ℕ` above `c`. -/
theorem prime_chenFrom_not_entails_eventualGoldbach {c : ℕ} (hc : ChenNat c) :
    ¬ (insert (chenFrom c) (theoryT ∪ primeAxioms) ⊨ᵇ eventualGoldbach) := by
  intro h
  let _ : hybridModel powSet ⊨ insert (chenFrom c) (theoryT ∪ primeAxioms) :=
    Theory.model_insert_iff.2 ⟨pow_chenFrom hc, hybridModel_T_prime powSet powSet_not_both⟩
  exact pow_not_eventualGoldbach (h.realize_sentence (hybridModel powSet))

/-! ### `S = {2 ω}` -/

lemma oneSet_not_both (y : ℝ*) (h1 : 2 * y ∈ oneSet) (h2 : 2 * y + 2 ∈ oneSet) : False := by
  simp only [oneSet, Set.mem_singleton_iff] at h1 h2
  rw [h1] at h2
  linarith

/-- **`theoryT + Bertrand + Dirichlet + prime k-tuples + eventual Goldbach ⊬ Goldbach`.** -/
theorem prime_eventualGoldbach_not_entails_goldbach :
    ¬ (insert eventualGoldbach (theoryT ∪ primeAxioms) ⊨ᵇ goldbach) := by
  intro h
  let _ : hybridModel oneSet ⊨ insert eventualGoldbach (theoryT ∪ primeAxioms) :=
    Theory.model_insert_iff.2 ⟨one_eventualGoldbach, hybridModel_T_prime oneSet oneSet_not_both⟩
  exact one_not_goldbach (h.realize_sentence (hybridModel oneSet))

/-- If Goldbach holds in `ℕ`, then in the model for `{2 ω}` the only exception is `2 ω`. -/
theorem one_atMostOneException (hG : GoldbachNat) :
    hybridModel oneSet ⊨ atMostOneException := by
  rw [realize_atMostOneException]
  -- every exception is `2 ω`
  have exc : ∀ x : hybridModel oneSet, 2 < x → 2 ∣ x → ¬ IsGoldbachSum x → (x : ℝ*) = 2 * ω := by
    intro x hx heven hno
    have hx' : (2 : ℝ*) < (x : ℝ*) := by
      have : ((2 : hybridModel oneSet) : ℝ*) < (x : ℝ*) := hx
      rwa [hybrid_coe_ofNat] at this
    have hx0 : 0 < x := by change (0 : ℝ*) < (x : ℝ*); linarith
    by_cases hb : Bdd (x : ℝ*)
    · exfalso
      obtain ⟨z, rfl⟩ := hybrid_bdd_int oneSet hb
      have hev := hybrid_even_int oneSet heven
      have hz : (2 : ℤ) < z := by exact_mod_cast (show ((2 : ℤ) : ℝ*) < (z : ℝ*) by simpa using hx')
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
      obtain ⟨p, q, hp, hq, h⟩ := hG n (by exact_mod_cast hz) (by exact_mod_cast hev)
      have pos : ∀ {t : ℕ}, t.Prime → (0 : hybridModel oneSet) < (t : hybridModel oneSet) := by
        intro t ht
        change (0 : ℝ*) < ((t : hybridModel oneSet) : ℝ*); push_cast; exact_mod_cast ht.pos
      exact hno ⟨p, q, ⟨pos hp, hybrid_natPrime oneSet hp⟩, ⟨pos hq, hybrid_natPrime oneSet hq⟩,
        by simp [h]⟩
    · by_contra hne
      obtain ⟨p, q, hp0, hp, hq0, hq, hsum⟩ := one_goldbach hx0 hb heven hne
      exact hno ⟨p, q, ⟨hp0, hp⟩, ⟨hq0, hq⟩, hsum⟩
  intro x y hx hxe hxn hy hye hyn
  exact Subtype.ext ((exc x hx hxe hxn).trans (exc y hy hye hyn).symm)

/-- **If Goldbach holds in `ℕ`, then `theoryT + Bertrand + Dirichlet + prime k-tuples + eventual
Goldbach +
"Goldbach has at most one exception" ⊬ Goldbach`.** No proof over the theory passes from one
exception to none. -/
theorem atMostOne_not_entails_goldbach (hG : GoldbachNat) :
    ¬ (insert atMostOneException (insert eventualGoldbach (theoryT ∪ primeAxioms)) ⊨ᵇ
      goldbach) := by
  intro h
  let _ : hybridModel oneSet ⊨
      insert atMostOneException (insert eventualGoldbach (theoryT ∪ primeAxioms)) :=
    Theory.model_insert_iff.2 ⟨one_atMostOneException hG, Theory.model_insert_iff.2
      ⟨one_eventualGoldbach, hybridModel_T_prime oneSet oneSet_not_both⟩⟩
  exact one_not_goldbach (h.realize_sentence (hybridModel oneSet))

end

end Failing.FirstOrder
