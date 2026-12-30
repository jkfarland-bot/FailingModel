module

public import Failing.HybridMore
public import Failing.Linear
public import Failing.StandardModel

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Hybrid models: Dickson's conjecture and ternary Goldbach

The hybrid models of `Failing/Hybrid.lean` satisfy two more families of statements.

* **Dickson's conjecture** for every admissible system of linear forms with positive leading
  coefficients (`hybridModel_dickson`): above every element there is an `x` at which every form
  `a x + c` of the system is a positive prime. This covers prime `k`-tuples, `k`-tuples in a fixed
  residue class (such as twin primes `4 x + 1, 4 x + 3`), Dirichlet's theorem, Sophie Germain
  primes and Cunningham chains. The linear stages of `Pid/HybridLift.lean` give the systems that
  contain the form `x` (`hybridModel_linear`). The substitution `x = ℓ y + r`, one small prime
  `ℓ` at a time, reduces every admissible system to one of those (`exists_good`,
  `eligible_of_good`).
* **Ternary Goldbach** (`hybridModel_eventualTernary`): an infinite odd `x` has `x - 3` or `x - 5`
  outside `S`, and that even element is a sum of two primes. With the theorem in `ℕ` as a
  hypothesis (Helfgott), the full sentence with threshold `5` holds (`hybridModel_ternary`).

Results:

* `dickson_not_entails_eventualGoldbach`: `theoryT` with Bertrand, Dirichlet, Dickson's conjecture,
  eventual Chen and eventual ternary Goldbach does not prove eventual Goldbach.
* `dickson_std_not_entails_eventualGoldbach`: the same with Chen's threshold `c` and the full
  ternary sentence, given both theorems in `ℕ`.
* `dickson_eventualGoldbach_not_entails_goldbach`: with eventual Goldbach added, Goldbach itself
  is still not proved (unconditional), and `dickson_atMostOne_not_entails_goldbach` adds the
  ternary sentence and "at most one exception" given the theorems in `ℕ`.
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

/-! ### Dickson's conjecture as axioms -/

/-- Dickson's conjecture for every admissible system of forms with positive leading coefficients. -/
def dicksonAxioms : Lor.Theory :=
  {φ | ∃ Ψ : List (ℕ × ℤ), (∀ f ∈ Ψ, 0 < f.1) ∧ LinAdmissible Ψ ∧ φ = linearPattern Ψ}

/-- Goldbach's exceptions are `k`-lacunary: if `x < y` are even elements above `2` that are not
sums of two positive primes, then `k x < y`. -/
def lacunary (k : ℕ) : Lor.Sentence :=
  ∀' ∀' ((((two : Lor.Term _).lt &0) ⊓ divides two &0 ⊓
      ∼(∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ (&0 =' (&2 + &3))))) ⟹
    ((((two : Lor.Term _).lt &1) ⊓ divides two &1 ⊓
      ∼(∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ (&1 =' (&2 + &3))))) ⟹
      ((&0).lt &1 ⟹ ((numeralTerm k : Lor.Term (Empty ⊕ Fin 2)) * &0).lt &1)))

/-- Goldbach's exceptions are `k`-lacunary for every standard `k`. -/
def lacunaryAxioms : Lor.Theory := Set.range lacunary

section Realization

variable {α : Type} {R : Type*} [Ring R] [LE R]

@[local simp] private theorem realize_one' (v : α → R) : (1 : Lor.Term α).realize v = 1 := rfl
@[local simp] private theorem realize_add' (v : α → R) (a b : Lor.Term α) :
    (a + b).realize v = a.realize v + b.realize v := rfl
@[local simp] private theorem realize_mul' (v : α → R) (a b : Lor.Term α) :
    (a * b).realize v = a.realize v * b.realize v := rfl

variable (R : Type*) [CommRing R] [LinearOrder R]

theorem realize_lacunary (k : ℕ) :
    R ⊨ lacunary k ↔ ∀ x y : R, 2 < x → 2 ∣ x → ¬ IsGoldbachSum x →
      2 < y → 2 ∣ y → ¬ IsGoldbachSum y → x < y → (k : R) * x < y := by
  simp [lacunary, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    and_assoc, and_imp, realize_divides, realize_positivePrimeFormula, IsGoldbachSum,
    realize_numeralTerm]

end Realization

/-- In `ℤ` the lacunary axioms leave at most one exception, so they give eventual Goldbach. -/
theorem int_lacunary_eventualGoldbach (h : ℤ ⊨ lacunaryAxioms) : ℤ ⊨ eventualGoldbach := by
  rw [realize_eventualGoldbach]
  by_cases hex : ∃ e : ℤ, 2 < e ∧ 2 ∣ e ∧ ¬ IsGoldbachSum e
  · obtain ⟨e, he2, hee, hen⟩ := hex
    refine ⟨e, fun x hx hxe => ?_⟩
    by_contra hno
    have hx' : ¬ IsGoldbachSum x := fun ⟨p, q, hp, hq, hs⟩ => hno ⟨p, q, hp.1, hp.2, hq.1, hq.2, hs⟩
    have hk := (realize_lacunary ℤ x.toNat).1 (h.realize_of_mem _ ⟨x.toNat, rfl⟩) e x he2 hee hen
      (by omega) hxe hx' hx
    rw [Int.toNat_of_nonneg (by omega)] at hk
    nlinarith
  · push Not at hex
    refine ⟨2, fun x hx hxe => ?_⟩
    obtain ⟨p, q, hp, hq, hs⟩ := hex x hx hxe
    exact ⟨p, q, hp.1, hp.2, hq.1, hq.2, hs⟩

/-! ### Substitution `x = q y + r` -/

/-- Substitute `x = q y + r` in every form `a x + c`. -/
def substForms (q : ℕ) (r : ℤ) (Ψ : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  Ψ.map fun f => (f.1 * q, (f.1 : ℤ) * r + f.2)

/-- Every residue class mod `ℓ` keeps every form of `Ψ` nonzero. -/
def GoodAt (ℓ : ℕ) (Ψ : List (ℕ × ℤ)) : Prop :=
  ∀ y : ZMod ℓ, ∀ f ∈ Ψ, (f.1 : ZMod ℓ) * y + (f.2 : ZMod ℓ) ≠ 0

/-- The pattern of `Ψ'` gives the pattern of `Ψ` in every ordered commutative ring. -/
def PatImp (Ψ' Ψ : List (ℕ × ℤ)) : Prop :=
  ∀ (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R],
    R ⊨ linearPattern Ψ' → R ⊨ linearPattern Ψ

lemma patImp_refl (Ψ : List (ℕ × ℤ)) : PatImp Ψ Ψ := fun _ _ _ _ h => h

lemma patImp_trans {Ψ Ψ' Ψ'' : List (ℕ × ℤ)} (h1 : PatImp Ψ'' Ψ') (h2 : PatImp Ψ' Ψ) :
    PatImp Ψ'' Ψ :=
  fun R _ _ _ h => h2 R (h1 R h)

/-- A larger system gives a smaller one. -/
lemma patImp_subset {Ψ Ψ' : List (ℕ × ℤ)} (h : ∀ f ∈ Ψ, f ∈ Ψ') : PatImp Ψ' Ψ := by
  intro R _ _ _ hR
  rw [realize_linearPattern] at hR ⊢
  intro b
  obtain ⟨x, hx, hf⟩ := hR b
  exact ⟨x, hx, fun f hfΨ => hf f (h f hfΨ)⟩

/-- The substituted system gives the original one: take `x = q y + r` for `y` above `|b|`. -/
lemma patImp_subst {q : ℕ} (hq : 0 < q) {r : ℤ} (hr : 0 ≤ r) (Ψ : List (ℕ × ℤ)) :
    PatImp (substForms q r Ψ) Ψ := by
  intro R _ _ _ h
  rw [realize_linearPattern] at h ⊢
  intro b
  obtain ⟨y, hy, hf⟩ := h |b|
  refine ⟨(q : R) * y + r, ?_, fun f hfΨ => ?_⟩
  · have hy0 : 0 ≤ y := (abs_nonneg b).trans hy.le
    have hq1 : (1 : R) ≤ q := by exact_mod_cast hq
    have hr0 : (0 : R) ≤ r := by exact_mod_cast hr
    calc b ≤ |b| := le_abs_self b
      _ < y := hy
      _ ≤ q * y := le_mul_of_one_le_left hy0 hq1
      _ ≤ q * y + r := le_add_of_nonneg_right hr0
  · have h1 := hf (f.1 * q, (f.1 : ℤ) * r + f.2) (List.mem_map.2 ⟨f, hfΨ, rfl⟩)
    have e : ((f.1 * q : ℕ) : R) * y + (((f.1 : ℤ) * r + f.2 : ℤ) : R) =
        (f.1 : R) * ((q : R) * y + r) + f.2 := by
      push_cast; ring
    rw [e] at h1
    exact h1

lemma substForms_pos {q : ℕ} (hq : 0 < q) (r : ℤ) {Ψ : List (ℕ × ℤ)} (h : ∀ f ∈ Ψ, 0 < f.1) :
    ∀ f ∈ substForms q r Ψ, 0 < f.1 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  exact Nat.mul_pos (h g hg) hq

lemma goodAt_subst {ℓ : ℕ} {Ψ : List (ℕ × ℤ)} (h : GoodAt ℓ Ψ) (q : ℕ) (r : ℤ) :
    GoodAt ℓ (substForms q r Ψ) := by
  intro y f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have := h ((q : ZMod ℓ) * y + (r : ZMod ℓ)) g hg
  push_cast
  convert this using 1
  ring

/-- Substituting with a good residue `r` at a prime `q` keeps admissibility and makes the system
good at `q`. -/
lemma subst_admissible {q : ℕ} (hq : q.Prime) {r : ℤ} {Ψ : List (ℕ × ℤ)}
    (hadm : LinAdmissible Ψ) (hr : ∀ f ∈ Ψ, (f.1 : ZMod q) * (r : ZMod q) + (f.2 : ZMod q) ≠ 0) :
    LinAdmissible (substForms q r Ψ) ∧ GoodAt q (substForms q r Ψ) := by
  have hgood : GoodAt q (substForms q r Ψ) := by
    intro y f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    have := hr g hg
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_mul, zero_add]
    exact this
  refine ⟨fun ℓ hℓ => ?_, hgood⟩
  by_cases hℓq : ℓ = q
  · subst hℓq
    exact ⟨0, hgood 0⟩
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨t, ht⟩ := hadm ℓ hℓ
    have hq0 : (q : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hℓq ((Nat.prime_dvd_prime_iff_eq hℓ hq).1 hd)
    refine ⟨(t - r) * (q : ZMod ℓ)⁻¹, fun f hf => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    have e : ((g.1 * q : ℕ) : ZMod ℓ) * ((t - r) * (q : ZMod ℓ)⁻¹) +
        (((g.1 : ℤ) * r + g.2 : ℤ) : ZMod ℓ) = (g.1 : ZMod ℓ) * t + (g.2 : ZMod ℓ) := by
      push_cast
      field_simp
      ring
    simp only
    rw [e]
    exact ht g hg

/-- Substitutions at the primes of a list make an admissible system good at each of them. -/
lemma exists_good (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) {Ψ : List (ℕ × ℤ)}
    (hpos : ∀ f ∈ Ψ, 0 < f.1) (hadm : LinAdmissible Ψ) :
    ∃ Ψ' : List (ℕ × ℤ), Ψ'.length = Ψ.length ∧ (∀ f ∈ Ψ', 0 < f.1) ∧ LinAdmissible Ψ' ∧
      (∀ ℓ ∈ ps, GoodAt ℓ Ψ') ∧ PatImp Ψ' Ψ := by
  induction ps with
  | nil => exact ⟨Ψ, rfl, hpos, hadm, by simp, patImp_refl Ψ⟩
  | cons p ps ih =>
    obtain ⟨Ψ1, hlen, hpos1, hadm1, hgood1, himp1⟩ :=
      ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    have hp : p.Prime := hps p List.mem_cons_self
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨t, ht⟩ := hadm1 p hp
    set r : ℤ := (t.val : ℤ) with hrdef
    have hrt : (r : ZMod p) = t := by simp [hrdef]
    obtain ⟨hadm2, hgood2⟩ := subst_admissible hp hadm1 (r := r) (by rw [hrt]; exact ht)
    refine ⟨substForms p r Ψ1, by simp [substForms, hlen],
      substForms_pos hp.pos r hpos1, hadm2, fun ℓ hℓ => ?_,
      patImp_trans (patImp_subst hp.pos (by rw [hrdef]; exact Int.natCast_nonneg _) Ψ1) himp1⟩
    rcases List.mem_cons.1 hℓ with rfl | hℓ
    · exact hgood2
    · exact goodAt_subst (hgood1 ℓ hℓ) p r

/-- A system good at every prime up to its length plus one, with the form `x` added, can be
carried by a linear stage. -/
lemma eligible_of_good {Ψ : List (ℕ × ℤ)} (hpos : ∀ f ∈ Ψ, 0 < f.1) (hadm : LinAdmissible Ψ)
    (hgood : ∀ ℓ, ℓ.Prime → ℓ ≤ Ψ.length + 1 → GoodAt ℓ Ψ) :
    LEligible ((1, 0) :: Ψ) := by
  classical
  refine ⟨List.mem_cons_self, ?_, fun ℓ hℓ => ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact one_pos
    · exact hpos f hf
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hL : ℓ ≤ Ψ.length + 1
  · refine ⟨1, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · simp
    · exact hgood ℓ hℓ hL 1 f hf
  · push Not at hL
    set bad : Finset (ZMod ℓ) :=
      insert 0 ((Ψ.map fun f => -(f.2 : ZMod ℓ) / (f.1 : ZMod ℓ)).toFinset) with hbad
    have hcard : bad.card < (Finset.univ : Finset (ZMod ℓ)).card := by
      rw [Finset.card_univ, ZMod.card]
      calc bad.card ≤ (Ψ.map fun f => -(f.2 : ZMod ℓ) / (f.1 : ZMod ℓ)).toFinset.card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ Ψ.length + 1 := by
            gcongr
            exact (List.toFinset_card_le _).trans (by simp)
        _ < ℓ := hL
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hy0 : y ≠ 0 := fun h => hy (by rw [hbad, h]; exact Finset.mem_insert_self _ _)
    refine ⟨y, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · simpa using hy0
    · by_cases ha : (f.1 : ZMod ℓ) = 0
      · obtain ⟨s, hs⟩ := hadm ℓ hℓ
        have := hs f hf
        rw [ha, zero_mul, zero_add] at this ⊢
        exact this
      · intro h0
        apply hy
        refine Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨f, hf, ?_⟩))
        show -(f.2 : ZMod ℓ) / (f.1 : ZMod ℓ) = y
        rw [div_eq_iff ha]
        linear_combination -h0

/-! ### Dickson's conjecture in the hybrid models -/

section Hybrid

variable (S : Set ℝ*)

/-- **Linear patterns in a hybrid model**, for systems that contain the form `x`. -/
theorem hybridModel_linear {Ψ : List (ℕ × ℤ)} (hΨ : LEligible Ψ) :
    hybridModel S ⊨ linearPattern Ψ := by
  rw [realize_linearPattern]
  intro c
  obtain ⟨p, hcp, hp⟩ := Failing.Pid.hybrid_linear S hΨ ((hybridEquiv S).symm c)
  refine ⟨hybridEquiv S p, ?_, fun f hf => ?_⟩
  · change (c : ℝ*) < ((p : D) : ℝ*)
    rw [coe_hybridEquiv_symm] at hcp
    exact hcp
  · obtain ⟨hpr, hpos⟩ := hp f hf
    have e : (f.1 : hybridModel S) * hybridEquiv S p + (f.2 : hybridModel S) =
        hybridEquiv S ((f.1 : MH S) * p + (f.2 : MH S)) := by
      apply Subtype.ext
      rw [Subring.coe_add, Subring.coe_mul, coe_hybridEquiv, coe_hybridEquiv]
      simp only [Subring.coe_add, Subring.coe_mul, Subalgebra.coe_add, Subalgebra.coe_mul,
        Subring.coe_natCast, Subring.coe_intCast]
      norm_cast
    rw [e]
    refine ⟨?_, (hybrid_prime_iff S _).2 hpr⟩
    change (0 : ℝ*) < ((((f.1 : MH S) * p + (f.2 : MH S) : MH S) : D) : ℝ*)
    exact hpos

/-- **Dickson's conjecture in every hybrid model.** -/
theorem hybridModel_dickson : hybridModel S ⊨ dicksonAxioms := by
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨Ψ, hpos, hadm, rfl⟩ := hφ
  set ps := (List.range (Ψ.length + 2)).filter Nat.Prime with hps
  obtain ⟨Ψ', hlen, hpos', hadm', hgood, himp⟩ :=
    exists_good ps (fun p hp => by simpa [hps] using (List.mem_filter.1 hp).2) hpos hadm
  have hel : LEligible ((1, 0) :: Ψ') := by
    refine eligible_of_good hpos' hadm' fun ℓ hℓ hle => hgood ℓ ?_
    rw [hps, List.mem_filter, List.mem_range]
    exact ⟨by omega, by simpa using hℓ⟩
  exact himp _ (patImp_subset (fun f hf => List.mem_cons_of_mem _ hf) _
    (hybridModel_linear S hel))

/-! ### Ternary Goldbach -/

/-- A standard odd element of a hybrid model is an odd integer. -/
lemma hybrid_odd_int {z : ℤ} (h : Odd (z : hybridModel S)) : Odd z := by
  obtain ⟨k, hk⟩ := h
  have h2 : (2 : hybridModel S) ∣ ((z - 1 : ℤ) : hybridModel S) :=
    ⟨k, by push_cast; rw [hk]; ring⟩
  obtain ⟨m, hm⟩ := hybrid_even_int S h2
  exact ⟨m, by omega⟩

/-- An infinite positive element lies above every standard integer. -/
lemma hybrid_natCast_lt {x : hybridModel S} (hx : 0 < x) (hinf : ¬ Bdd (x : ℝ*)) (c : ℕ) :
    ((c : hybridModel S) : ℝ*) < (x : ℝ*) := by
  by_contra h
  push Not at h
  apply hinf
  refine bdd_iff.mpr ⟨c, ?_⟩
  have hx' : (0 : ℝ*) < (x : ℝ*) := hx
  rw [abs_of_pos hx']
  simpa using h

/-- **Ternary Goldbach for infinite elements**: an infinite odd `x` is `3` or `5` plus a sum of
two primes, when `2 y` and `2 y + 2` are never both in `S`. -/
theorem hybridModel_ternary_inf (hS : ∀ y : ℝ*, 2 * y ∈ S → 2 * y + 2 ∈ S → False)
    {x : hybridModel S} (hx : 0 < x) (hinf : ¬ Bdd (x : ℝ*)) (hodd : Odd x) :
    ∃ p q r : hybridModel S, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ 0 < r ∧ Prime r ∧
      x = p + q + r := by
  obtain ⟨k, hk⟩ := hodd
  have hxk : (x : ℝ*) = 2 * (k : ℝ*) + 1 := by rw [hk]; push_cast; rfl
  have key : ∀ c : ℕ, c.Prime → (c : ℤ) ≤ 5 → Odd c →
      ((x - (c : hybridModel S) : hybridModel S) : ℝ*) ∉ S →
      ∃ p q r : hybridModel S, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ 0 < r ∧ Prime r ∧
        x = p + q + r := by
    intro c hc _ hco hcS
    have hxr : ((x - (c : hybridModel S) : hybridModel S) : ℝ*) = (x : ℝ*) - c := by
      push_cast; rfl
    have hx0 : 0 < x - (c : hybridModel S) := by
      change (0 : ℝ*) < ((x - (c : hybridModel S) : hybridModel S) : ℝ*)
      rw [hxr]
      have := hybrid_natCast_lt S hx hinf c
      push_cast at this
      linarith
    have hxinf : ¬ Bdd ((x - (c : hybridModel S) : hybridModel S) : ℝ*) := by
      intro hb
      apply hinf
      have := bdd_add hb (bdd_rat (c : ℚ))
      rw [hxr] at this
      simpa using this
    obtain ⟨j, hj⟩ := hco
    have hev : (2 : hybridModel S) ∣ x - (c : hybridModel S) :=
      ⟨k - (j : hybridModel S), by rw [hk, hj]; push_cast; ring⟩
    obtain ⟨p, q, hp0, hp, hq0, hq, hsum⟩ := hybridModel_goldbach S hx0 hxinf hev hcS
    have hc0 : (0 : hybridModel S) < (c : hybridModel S) := by
      change (0 : ℝ*) < ((c : hybridModel S) : ℝ*); push_cast; exact_mod_cast hc.pos
    refine ⟨p, q, c, hp0, hp, hq0, hq, hc0, hybrid_natPrime S hc, ?_⟩
    rw [← hsum]; ring
  by_cases h5 : ((x - ((5 : ℕ) : hybridModel S) : hybridModel S) : ℝ*) ∈ S
  · refine key 3 Nat.prime_three (by norm_num) ⟨1, by norm_num⟩ fun h3 => hS ((k : ℝ*) - 2) ?_ ?_
    · convert h5 using 1; push_cast; rw [hxk]; ring
    · convert h3 using 1; push_cast; rw [hxk]; ring
  · exact key 5 Nat.prime_five le_rfl ⟨2, by norm_num⟩ h5

/-- **Eventual ternary Goldbach in a hybrid model**, when `2 y` and `2 y + 2` are never both
in `S`. -/
theorem hybridModel_eventualTernary (hS : ∀ y : ℝ*, 2 * y ∈ S → 2 * y + 2 ∈ S → False) :
    hybridModel S ⊨ eventualTernaryGoldbach := by
  rw [realize_eventualTernaryGoldbach]
  refine ⟨hybridOfDZ0 S (by simpa using two_omega_pow_mem 1), fun x hx hodd => ?_⟩
  have hx' : 2 * ω < (x : ℝ*) := hx
  have hωx : ω ≤ (x : ℝ*) := by have := omega_pos'; linarith
  have hx0 : 0 < x := by change (0 : ℝ*) < (x : ℝ*); linarith [omega_pos']
  exact hybridModel_ternary_inf S hS hx0 (not_bdd_of_omega_le hωx) hodd

/-- **Ternary Goldbach in a hybrid model**, given the theorem in `ℕ` (Helfgott). -/
theorem hybridModel_ternary (ht : NatTernaryGoldbach)
    (hS : ∀ y : ℝ*, 2 * y ∈ S → 2 * y + 2 ∈ S → False) :
    hybridModel S ⊨ ternaryGoldbach := by
  rw [realize_ternaryGoldbach]
  intro x hx hodd
  have hx5 : ((5 : hybridModel S) : ℝ*) < (x : ℝ*) := hx
  rw [hybrid_coe_ofNat] at hx5
  have hx0 : 0 < x := by change (0 : ℝ*) < (x : ℝ*); linarith
  by_cases hb : Bdd (x : ℝ*)
  · obtain ⟨z, rfl⟩ := hybrid_bdd_int S hb
    have hoz := hybrid_odd_int S hodd
    have hz : (5 : ℤ) < z := by exact_mod_cast (show ((5 : ℤ) : ℝ*) < (z : ℝ*) by simpa using hx5)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
    have hn : 5 < n := by exact_mod_cast hz
    have hon : Odd n := by
      obtain ⟨m, hm⟩ := hoz
      exact ⟨m.toNat, by omega⟩
    obtain ⟨p, q, r, hp, hq, hr, h⟩ := ht n hon hn
    have pos : ∀ {t : ℕ}, t.Prime → (0 : hybridModel S) < (t : hybridModel S) := by
      intro t htp
      change (0 : ℝ*) < ((t : hybridModel S) : ℝ*); push_cast; exact_mod_cast htp.pos
    refine ⟨p, q, r, pos hp, hybrid_natPrime S hp, pos hq, hybrid_natPrime S hq, pos hr,
      hybrid_natPrime S hr, ?_⟩
    rw [← h]; push_cast; rfl
  · exact hybridModel_ternary_inf S hS hx0 hb hodd

end Hybrid

/-! ### The theories -/

/-- `theoryT` with Bertrand, Dirichlet, prime `k`-tuples and Dickson's conjecture. -/
def dicksonTheory : Lor.Theory := theoryT ∪ primeAxioms ∪ dicksonAxioms

/-- Every hybrid model with `2 y`, `2 y + 2` never both in `S` satisfies `dicksonTheory`. -/
theorem hybridModel_dicksonTheory (S : Set ℝ*)
    (hS : ∀ y : ℝ*, 2 * y ∈ S → 2 * y + 2 ∈ S → False) :
    hybridModel S ⊨ dicksonTheory :=
  Theory.model_union_iff.2 ⟨hybridModel_T_prime S hS, hybridModel_dickson S⟩

/-- If Goldbach holds in `ℕ`, every exception in the model for `S = {2 ω^d}` is in `S`. -/
lemma pow_exception (hG : GoldbachNat) {x : hybridModel powSet} (hx : 2 < x) (heven : 2 ∣ x)
    (hno : ¬ IsGoldbachSum x) : (x : ℝ*) ∈ powSet := by
  have hx' : (2 : ℝ*) < (x : ℝ*) := by
    have : ((2 : hybridModel powSet) : ℝ*) < (x : ℝ*) := hx
    rwa [hybrid_coe_ofNat] at this
  have hx0 : 0 < x := by change (0 : ℝ*) < (x : ℝ*); linarith
  by_cases hb : Bdd (x : ℝ*)
  · exfalso
    obtain ⟨z, rfl⟩ := hybrid_bdd_int powSet hb
    have hev := hybrid_even_int powSet heven
    have hz : (2 : ℤ) < z := by exact_mod_cast (show ((2 : ℤ) : ℝ*) < (z : ℝ*) by simpa using hx')
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
    obtain ⟨p, q, hp, hq, h⟩ := hG n (by exact_mod_cast hz) (by exact_mod_cast hev)
    have pos : ∀ {t : ℕ}, t.Prime → (0 : hybridModel powSet) < (t : hybridModel powSet) := by
      intro t ht
      change (0 : ℝ*) < ((t : hybridModel powSet) : ℝ*); push_cast; exact_mod_cast ht.pos
    exact hno ⟨p, q, ⟨pos hp, hybrid_natPrime powSet hp⟩, ⟨pos hq, hybrid_natPrime powSet hq⟩,
      by simp [h]⟩
  · by_contra hS
    obtain ⟨p, q, hp0, hp, hq0, hq, hsum⟩ := hybridModel_goldbach powSet hx0 hb heven hS
    exact hno ⟨p, q, ⟨hp0, hp⟩, ⟨hq0, hq⟩, hsum⟩

/-- If Goldbach holds in `ℕ`, the exceptions `2 ω^d` of the model for `S = {2 ω^d}` are
`k`-lacunary for every `k`. -/
theorem pow_lacunary (hG : GoldbachNat) : hybridModel powSet ⊨ lacunaryAxioms := by
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨k, rfl⟩ := hφ
  rw [realize_lacunary]
  intro x y hx hxe hxn hy hye hyn hxy
  obtain ⟨d, hd, hdx⟩ := pow_exception hG hx hxe hxn
  obtain ⟨e, he, hey⟩ := pow_exception hG hy hye hyn
  have hxy' : (x : ℝ*) < (y : ℝ*) := hxy
  rw [hdx, hey] at hxy'
  have hde : d < e := by
    by_contra h
    push Not at h
    have := omega_pow_mono (k := e) (l := d) h
    linarith
  change ((k : hybridModel powSet) : ℝ*) * (x : ℝ*) < (y : ℝ*)
  rw [hdx, hey]
  push_cast
  have hk : (k : ℝ*) < ω := natCast_lt_omega k
  have h1 : ω ^ (d + 1) ≤ ω ^ e := omega_pow_mono hde
  have hp := omega_pow_pos d
  calc (k : ℝ*) * (2 * ω ^ d) = 2 * ((k : ℝ*) * ω ^ d) := by ring
    _ < 2 * (ω * ω ^ d) := by gcongr
    _ = 2 * ω ^ (d + 1) := by ring
    _ ≤ 2 * ω ^ e := by gcongr

/-- Goldbach in `ℕ` gives Chen's theorem in `ℕ` from `2` on. -/
lemma chenNat_of_goldbach (hG : GoldbachNat) : ChenNat 2 := by
  intro n hn hev
  obtain ⟨p, q, hp, hq, h⟩ := hG n hn hev
  exact ⟨p, q, q, hp, hq, Or.inl h⟩

/-- Goldbach in `ℕ` gives ternary Goldbach in `ℕ`. -/
lemma natTernary_of_goldbach (hG : GoldbachNat) : NatTernaryGoldbach := by
  intro n hn h5
  obtain ⟨p, q, hp, hq, h⟩ := hG (n - 3) (by omega) (by
    obtain ⟨m, hm⟩ := hn
    exact ⟨m - 1, by omega⟩)
  exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩

/-- **Eventual Goldbach is not a consequence of `theoryT`, Bertrand, Dirichlet, Dickson's
conjecture, eventual Chen and eventual ternary Goldbach.** -/
theorem dickson_not_entails_eventualGoldbach :
    ¬ (insert eventualTernaryGoldbach (insert eventualChen dicksonTheory) ⊨ᵇ eventualGoldbach) := by
  intro h
  let _ : hybridModel powSet ⊨ insert eventualTernaryGoldbach (insert eventualChen dicksonTheory) :=
    Theory.model_insert_iff.2 ⟨hybridModel_eventualTernary powSet powSet_not_both,
      Theory.model_insert_iff.2 ⟨pow_eventualChen,
        hybridModel_dicksonTheory powSet powSet_not_both⟩⟩
  exact pow_not_eventualGoldbach (h.realize_sentence (hybridModel powSet))

/-- The same with Chen's standard threshold `c` and the full ternary sentence, given both theorems
in `ℕ`. -/
theorem dickson_std_not_entails_eventualGoldbach {c : ℕ} (hc : ChenNat c)
    (ht : NatTernaryGoldbach) :
    ¬ (insert ternaryGoldbach (insert (chenFrom c) dicksonTheory) ⊨ᵇ eventualGoldbach) := by
  intro h
  let _ : hybridModel powSet ⊨ insert ternaryGoldbach (insert (chenFrom c) dicksonTheory) :=
    Theory.model_insert_iff.2 ⟨hybridModel_ternary powSet ht powSet_not_both,
      Theory.model_insert_iff.2 ⟨pow_chenFrom hc,
        hybridModel_dicksonTheory powSet powSet_not_both⟩⟩
  exact pow_not_eventualGoldbach (h.realize_sentence (hybridModel powSet))

/-- **Goldbach is not a consequence of `dicksonTheory`, eventual ternary Goldbach and eventual
Goldbach** (unconditional). -/
theorem dickson_eventualGoldbach_not_entails_goldbach :
    ¬ (insert eventualTernaryGoldbach (insert eventualGoldbach dicksonTheory) ⊨ᵇ goldbach) := by
  intro h
  let _ : hybridModel oneSet ⊨
      insert eventualTernaryGoldbach (insert eventualGoldbach dicksonTheory) :=
    Theory.model_insert_iff.2 ⟨hybridModel_eventualTernary oneSet oneSet_not_both,
      Theory.model_insert_iff.2 ⟨one_eventualGoldbach,
        hybridModel_dicksonTheory oneSet oneSet_not_both⟩⟩
  exact one_not_goldbach (h.realize_sentence (hybridModel oneSet))

/-- If Goldbach holds in `ℕ`, then Goldbach is still not a consequence of `dicksonTheory`, ternary
Goldbach, eventual Goldbach and "at most one exception". -/
theorem dickson_atMostOne_not_entails_goldbach (hG : GoldbachNat) :
    ¬ (insert ternaryGoldbach (insert atMostOneException (insert eventualGoldbach dicksonTheory)) ⊨ᵇ
      goldbach) := by
  intro h
  let _ : hybridModel oneSet ⊨
      insert ternaryGoldbach (insert atMostOneException (insert eventualGoldbach dicksonTheory)) :=
    Theory.model_insert_iff.2 ⟨hybridModel_ternary oneSet (natTernary_of_goldbach hG)
      oneSet_not_both, Theory.model_insert_iff.2 ⟨one_atMostOneException hG,
        Theory.model_insert_iff.2 ⟨one_eventualGoldbach,
          hybridModel_dicksonTheory oneSet oneSet_not_both⟩⟩⟩
  exact one_not_goldbach (h.realize_sentence (hybridModel oneSet))

/-- **Lacunary exceptions.** If Goldbach holds in `ℕ`, then eventual Goldbach is not a
consequence of `dicksonTheory`, ternary Goldbach, Chen's theorem from `2` on, and the statement
that Goldbach's exceptions are `k`-lacunary for every `k`. In `ℤ` those lacunary axioms already
give eventual Goldbach (`int_lacunary_eventualGoldbach`). -/
theorem lacunary_not_entails_eventualGoldbach (hG : GoldbachNat) :
    ¬ (insert ternaryGoldbach (insert (chenFrom 2) (dicksonTheory ∪ lacunaryAxioms)) ⊨ᵇ
      eventualGoldbach) := by
  intro h
  let _ : hybridModel powSet ⊨
      insert ternaryGoldbach (insert (chenFrom 2) (dicksonTheory ∪ lacunaryAxioms)) :=
    Theory.model_insert_iff.2 ⟨hybridModel_ternary powSet (natTernary_of_goldbach hG)
      powSet_not_both, Theory.model_insert_iff.2 ⟨pow_chenFrom (chenNat_of_goldbach hG),
        Theory.model_union_iff.2 ⟨hybridModel_dicksonTheory powSet powSet_not_both,
          pow_lacunary hG⟩⟩⟩
  exact pow_not_eventualGoldbach (h.realize_sentence (hybridModel powSet))

end

end Failing.FirstOrder
