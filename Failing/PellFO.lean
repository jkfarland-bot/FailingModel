module

public import Failing.PellTower

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The library's residue models are not models of `IE₁` (first-order form)

**Two theories.** (Labelling repair, v22A review PR-3 s.C(1) / PR-4 request `ie1Theory2`.)

* `IsBoundedEx`: formulas `∃x₁ ≤ t₁ … ∃xₖ ≤ tₖ ψ` (`ψ` open, `tᵢ` a term in the parameters, the
  induction variable and `x₁, …, x_{i-1}`) with an **upper bound only**. In a ring the quantified
  variable ranges over `(-∞, t]`, which is unbounded, so with `-` in `Lor` every existential formula
  `∃x⃗ ψ` with `ψ` open is equivalent to one of them (`∃x ψ(x) ↔ ∃a ≤ 0 ∃b ≤ 0 (ψ(a) ∨ ψ(-b))`).
  Hence `ie1Theory` = discretely ordered rings + these induction axioms is **existential
  induction `I∃₁`** (stronger than `IE₁`), not `IE₁`. The name `ie1Theory` is kept so that the
  earlier statements still compile; read it as `I∃₁`.
* `IsBoundedEx2`: **two-sided** bounded existential formulas, the honest `E₁` of a discretely
  ordered ring: open formulas and `∃x (0 ≤ x ∧ x ≤ t ∧ φ)` with `φ ∈ IsBoundedEx2`.
  `ie1Theory2` = discretely ordered rings + their induction axioms is **`IE₁`** (Kaye's `IE₁`,
  written for discretely ordered rings).

`pellFormula` is the bounded existential formula
`∃x ≤ 6c + 6 ∃y ≤ x (0 ≤ y ∧ ¬ x ≤ c ∧ x·x = 2·y·y + 1)` in the induction variable `c`;
it realizes `PellPhi c` in every linearly ordered commutative ring (`realize_pellFormula`).
Its induction axiom fails in every residue model over the tower with `StarR` residues, so
`hybridModel S` (every `S`), `Mω`, `positiveModel`, `patternModel H β`, `linearModel Ψ β` are not
models of `ie1Theory = I∃₁` (`hybridModel_not_models_ie1` etc.).

`pellFormula2 = ∃x (0 ≤ x ∧ x ≤ 6c + 6 ∧ ∃y (0 ≤ y ∧ y ≤ x ∧ 0 ≤ y ∧ ¬ x ≤ c ∧ x·x = 2·y·y + 1))`
is two-sided bounded existential (`pellFormula2_isBoundedEx2`) and realizes the same `PellPhi c`
(`realize_pellFormula2`, `realize_pellFormula2_iff`). So the same models are **not models of
`IE₁ = ie1Theory2`** either (`hybridModel_not_models_ie1'` etc.), which is the stronger statement
(mathematically `I∃₁ ⊢ IE₁`; that inclusion is not formalised here).
-/

open FirstOrder FirstOrder.Language Failing.Shep Failing.FirstOrder
open scoped FirstOrder

namespace Failing.Pell

noncomputable section

attribute [local instance] orderedRingStructure

local instance (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

local instance {α : Type} : Zero (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.zeroFunc)⟩
local instance {α : Type} : One (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.oneFunc)⟩
local instance {α : Type} : Add (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.addFunc)⟩
local instance {α : Type} : Mul (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.mulFunc)⟩

variable {α : Type}

section TermRealize

variable {R : Type*} [Ring R] [LE R] {β : Type}

@[local simp] private theorem realize_zero' (v : β → R) : (0 : Lor.Term β).realize v = 0 := rfl
@[local simp] private theorem realize_one' (v : β → R) : (1 : Lor.Term β).realize v = 1 := rfl
@[local simp] private theorem realize_add' (v : β → R) (a b : Lor.Term β) :
    (a + b).realize v = a.realize v + b.realize v := rfl
@[local simp] private theorem realize_mul' (v : β → R) (a b : Lor.Term β) :
    (a * b).realize v = a.realize v * b.realize v := rfl

end TermRealize

/-- Upper-bounded existential formulas: an open formula, or `∃x (x ≤ t ∧ φ)` with `φ` in the class
and `t` a term in the earlier variables. **Only an upper bound**: in a ring `x` ranges over
`(-∞, t]`, so this class is (up to equivalence) all existential formulas; see the module doc. -/
inductive IsBoundedEx : ∀ {n : ℕ}, Lor.BoundedFormula α n → Prop
  | of_isQF {n : ℕ} {φ : Lor.BoundedFormula α n} (h : φ.IsQF) : IsBoundedEx φ
  | bex {n : ℕ} (t : Lor.Term (α ⊕ Fin n)) {φ : Lor.BoundedFormula α (n + 1)}
      (h : IsBoundedEx φ) :
      IsBoundedEx (∃' (Term.le (&(Fin.last n)) (liftTerm t) ⊓ φ))

/-- The induction axioms of all upper-bounded existential formulas with parameters (in effect the
existential induction scheme `I∃₁`). -/
def e1InductionTheory : Lor.Theory :=
  {ψ | ∃ (n : ℕ) (φ : Lor.Formula (Option (Fin n))), IsBoundedEx φ ∧ ψ = inductionAxiom φ}

/-- **Existential induction `I∃₁`** (historical name `ie1Theory`): discretely ordered commutative
rings with induction for upper-bounded existential formulas. Since the bound is one-sided this is
NOT `IE₁`; the honest `IE₁` is `ie1Theory2`. Every theorem `¬ M ⊨ ie1Theory` below is a statement
about `I∃₁`; the corresponding `¬ M ⊨ ie1Theory2` (`IE₁`) is proved after it. -/
def ie1Theory : Lor.Theory := discreteOrderedRingTheory ∪ e1InductionTheory

/-- The induction variable `c`, among `k` bound variables. -/
def cVar (k : ℕ) : Lor.Term (Option (Fin 0) ⊕ Fin k) := Term.var (Sum.inl none)

/-- `6c + 6`. -/
def pellBound : Lor.Term (Option (Fin 0) ⊕ Fin 0) :=
  (five + 1) * cVar 0 + (five + 1)

/-- The open matrix `0 ≤ y ∧ ¬ x ≤ c ∧ x·x = 2·y·y + 1` (`x = &0`, `y = &1`). -/
def pellMatrix : Lor.BoundedFormula (Option (Fin 0)) 2 :=
  Term.le 0 (&1) ⊓ ∼(Term.le (&0) (cVar 2)) ⊓ ((&0 * &0) =' (two * &1 * &1 + 1))

/-- **The Pell formula** `∃x ≤ 6c + 6 ∃y ≤ x (0 ≤ y ∧ ¬ x ≤ c ∧ x·x = 2·y·y + 1)`. -/
def pellFormula : Lor.Formula (Option (Fin 0)) :=
  ∃' (Term.le (&(Fin.last 0)) (liftTerm pellBound) ⊓
    ∃' (Term.le (&(Fin.last 1)) (liftTerm (&0)) ⊓ pellMatrix))

theorem pellMatrix_isQF : pellMatrix.IsQF :=
  (((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF.not).inf
    (BoundedFormula.IsAtomic.equal _ _).isQF)

/-- `pellFormula` is bounded existential. -/
theorem pellFormula_isBoundedEx : IsBoundedEx pellFormula :=
  .bex _ (.bex _ (.of_isQF pellMatrix_isQF))

/-- Its induction axiom is an axiom of `ie1Theory` (`I∃₁`). -/
theorem pellInduction_mem_ie1 : inductionAxiom pellFormula ∈ ie1Theory :=
  Or.inr ⟨0, pellFormula, pellFormula_isBoundedEx, rfl⟩

section Realize

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `pellFormula` says `PellPhi c`. -/
theorem realize_pellFormula (c : R) (v : Fin 0 → R) :
    pellFormula.Realize (fun i => i.elim c v) ↔ PellPhi c := by
  have e6 : ((1 + 1 + (1 + 1) + 1 + 1 : R)) = 6 := by norm_num
  have e2 : ((1 + 1 : R)) = 2 := by norm_num
  simp only [pellFormula, pellMatrix, pellBound, cVar, liftTerm, two, five, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.realize_le, BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var]
  simp [Fin.snoc, realize_zero', realize_one', realize_add', realize_mul']
  rw [e6, e2]
  constructor
  · rintro ⟨x, hx, y, hy, ⟨hy0, hcx⟩, hxy⟩
    exact ⟨x, y, hy0, hy, hx, hcx, hxy⟩
  · rintro ⟨x, y, hy0, hy, hx, hcx, hxy⟩
    exact ⟨x, hx, y, hy, ⟨hy0, hcx⟩, hxy⟩

/-- **If both hypotheses of `I_Pell` hold and its conclusion fails, `R` does not realize the
induction axiom of `pellFormula`.** -/
theorem not_models_pellInduction (hfail : ¬ ∀ c : R, 0 ≤ c → PellPhi c)
    (h0 : PellPhi (0 : R)) (hs : ∀ c : R, 0 ≤ c → PellPhi c → PellPhi (c + 1)) :
    ¬ R ⊨ inductionAxiom pellFormula := by
  intro hR
  apply hfail
  have key := induction_of_realize hR Fin.elim0 ((realize_pellFormula 0 _).2 h0)
    (fun x hx hpx => (realize_pellFormula (x + 1) _).2 (hs x hx ((realize_pellFormula x _).1 hpx)))
  exact fun c hc => (realize_pellFormula c _).1 (key c hc)

/-- Such an `R` is not a model of `ie1Theory` (`I∃₁`). -/
theorem not_models_ie1 (hfail : ¬ ∀ c : R, 0 ≤ c → PellPhi c)
    (h0 : PellPhi (0 : R)) (hs : ∀ c : R, 0 ≤ c → PellPhi c → PellPhi (c + 1)) :
    ¬ R ⊨ ie1Theory := by
  intro hR
  exact not_models_pellInduction hfail h0 hs
    (Theory.realize_sentence_of_mem ie1Theory pellInduction_mem_ie1)

/-- In `ℤ` the conclusion of `I_Pell` holds (so the instance is true in the standard model). -/
theorem int_forall_pellPhi : ∀ c : ℤ, 0 ≤ c → PellPhi c := by
  have hs := pell_step (R := ℤ) (by intro z hz; omega)
  have hall : ∀ k : ℕ, PellPhi (k : ℤ) := by
    intro k
    induction k with
    | zero => exact hs.1
    | succ k ih => simpa only [Nat.cast_succ] using hs.2 k (Int.natCast_nonneg k) ih
  intro c hc
  simpa only [Int.toNat_of_nonneg hc] using hall c.toNat

end Realize

/-! ### The library's models -/

open Failing.Pid

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- **No residue model with `StarR` residues is a model of `ie1Theory` (`I∃₁`).** -/
theorem residueModel_not_models_ie1 (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) (he : FailingR.StarR e) :
    ¬ residueModel e ⊨ ie1Theory := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := residueModel_IPell_fails e he
  exact not_models_ie1 hf h0 hs

/-- **`hybridModel S` is not a model of `ie1Theory` (`I∃₁`), for every `S`.** -/
theorem hybridModel_not_models_ie1 (S : Set ℝ*) : ¬ hybridModel S ⊨ ie1Theory := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := hybridModel_IPell_fails S
  exact not_models_ie1 hf h0 hs

/-- **The PID failing model `Mω` is not a model of `ie1Theory` (`I∃₁`).** -/
theorem Mω_not_models_ie1 : ¬ Mω ⊨ ie1Theory := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := Mω_IPell_fails
  exact not_models_ie1 hf h0 hs

/-- **The positive model is not a model of `ie1Theory` (`I∃₁`).** -/
theorem positiveModel_not_models_ie1 : ¬ positiveModel ⊨ ie1Theory := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := positiveModel_IPell_fails
  exact not_models_ie1 hf h0 hs

/-- **No prime-pattern model is a model of `ie1Theory` (`I∃₁`).** -/
theorem patternModel_not_models_ie1 (H : List ℕ) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) :
    ¬ patternModel H β ⊨ ie1Theory := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := patternModel_IPell_fails H β
  exact not_models_ie1 hf h0 hs

/-- **No linear-pattern model is a model of `ie1Theory` (`I∃₁`).** -/
theorem linearModel_not_models_ie1 (Ψ : List (ℕ × ℤ)) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) :
    ¬ linearModel Ψ β ⊨ ie1Theory := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := linearModel_IPell_fails Ψ β
  exact not_models_ie1 hf h0 hs

/-! ### The honest `IE₁`: two-sided bounded existential induction -/

/-- **Two-sided bounded existential formulas**: an open formula, or `∃x (0 ≤ x ∧ x ≤ t ∧ φ)` with
`φ`
in the class and `t` a term in the earlier variables (not containing `x`). This is `E₁` of a
discretely ordered ring (the quantified variable ranges over the interval `[0, t]`). -/
inductive IsBoundedEx2 : ∀ {n : ℕ}, Lor.BoundedFormula α n → Prop
  | of_isQF {n : ℕ} {φ : Lor.BoundedFormula α n} (h : φ.IsQF) : IsBoundedEx2 φ
  | bex {n : ℕ} (t : Lor.Term (α ⊕ Fin n)) {φ : Lor.BoundedFormula α (n + 1)}
      (h : IsBoundedEx2 φ) :
      IsBoundedEx2 (∃' (Term.le 0 (&(Fin.last n)) ⊓ Term.le (&(Fin.last n)) (liftTerm t) ⊓ φ))

/-- The induction axioms of all two-sided bounded existential formulas with parameters. -/
def e1InductionTheory2 : Lor.Theory :=
  {ψ | ∃ (n : ℕ) (φ : Lor.Formula (Option (Fin n))), IsBoundedEx2 φ ∧ ψ = inductionAxiom φ}

/-- **`IE₁`**: discretely ordered commutative rings with induction for two-sided bounded existential
formulas (with parameters). -/
def ie1Theory2 : Lor.Theory := discreteOrderedRingTheory ∪ e1InductionTheory2

/-- **The two-sided Pell formula**
`∃x (0 ≤ x ∧ x ≤ 6c + 6 ∧ ∃y (0 ≤ y ∧ y ≤ x ∧ (0 ≤ y ∧ ¬ x ≤ c ∧ x·x = 2·y·y + 1)))`. -/
def pellFormula2 : Lor.Formula (Option (Fin 0)) :=
  ∃' (Term.le 0 (&(Fin.last 0)) ⊓ Term.le (&(Fin.last 0)) (liftTerm pellBound) ⊓
    ∃' (Term.le 0 (&(Fin.last 1)) ⊓ Term.le (&(Fin.last 1)) (liftTerm (&0)) ⊓ pellMatrix))

/-- `pellFormula2` is two-sided bounded existential. -/
theorem pellFormula2_isBoundedEx2 : IsBoundedEx2 pellFormula2 :=
  .bex _ (.bex _ (.of_isQF pellMatrix_isQF))

/-- Its induction axiom is an axiom of `IE₁ = ie1Theory2`. -/
theorem pellInduction2_mem_ie1Theory2 : inductionAxiom pellFormula2 ∈ ie1Theory2 :=
  Or.inr ⟨0, pellFormula2, pellFormula2_isBoundedEx2, rfl⟩

section Realize2

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `pellFormula2` says `PellPhi c` (the lower bounds are implied by `0 ≤ y ≤ x`). -/
theorem realize_pellFormula2 (c : R) (v : Fin 0 → R) :
    pellFormula2.Realize (fun i => i.elim c v) ↔ PellPhi c := by
  have e6 : ((1 + 1 + (1 + 1) + 1 + 1 : R)) = 6 := by norm_num
  have e2 : ((1 + 1 : R)) = 2 := by norm_num
  simp only [pellFormula2, pellMatrix, pellBound, cVar, liftTerm, two, five, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.realize_le, BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var]
  simp [Fin.snoc, realize_zero', realize_one', realize_add', realize_mul']
  rw [e6, e2]
  constructor
  · rintro ⟨x, ⟨-, hx⟩, y, ⟨-, hy⟩, ⟨hy0, hcx⟩, hxy⟩
    exact ⟨x, y, hy0, hy, hx, hcx, hxy⟩
  · rintro ⟨x, y, hy0, hy, hx, hcx, hxy⟩
    exact ⟨x, ⟨hy0.trans hy, hx⟩, y, ⟨hy0, hy⟩, ⟨hy0, hcx⟩, hxy⟩

/-- The two Pell formulas are equivalent in every linearly ordered commutative ring. -/
theorem realize_pellFormula2_iff (c : R) (v : Fin 0 → R) :
    pellFormula2.Realize (fun i => i.elim c v) ↔ pellFormula.Realize (fun i => i.elim c v) := by
  rw [realize_pellFormula2, realize_pellFormula]

/-- If both hypotheses of `I_Pell` hold and its conclusion fails, `R` does not realize the
induction axiom of `pellFormula2`. -/
theorem not_models_pellInduction2 (hfail : ¬ ∀ c : R, 0 ≤ c → PellPhi c)
    (h0 : PellPhi (0 : R)) (hs : ∀ c : R, 0 ≤ c → PellPhi c → PellPhi (c + 1)) :
    ¬ R ⊨ inductionAxiom pellFormula2 := by
  intro hR
  apply hfail
  have key := induction_of_realize hR Fin.elim0 ((realize_pellFormula2 0 _).2 h0)
    (fun x hx hpx =>
      (realize_pellFormula2 (x + 1) _).2 (hs x hx ((realize_pellFormula2 x _).1 hpx)))
  exact fun c hc => (realize_pellFormula2 c _).1 (key c hc)

/-- **Such an `R` is not a model of `IE₁ = ie1Theory2`.** -/
theorem not_models_ie1' (hfail : ¬ ∀ c : R, 0 ≤ c → PellPhi c)
    (h0 : PellPhi (0 : R)) (hs : ∀ c : R, 0 ≤ c → PellPhi c → PellPhi (c + 1)) :
    ¬ R ⊨ ie1Theory2 := by
  intro hR
  exact not_models_pellInduction2 hfail h0 hs
    (Theory.realize_sentence_of_mem ie1Theory2 pellInduction2_mem_ie1Theory2)

end Realize2

/-- **No residue model with `StarR` residues is a model of `IE₁ = ie1Theory2`.** -/
theorem residueModel_not_models_ie1' (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ])
    (he : FailingR.StarR e) : ¬ residueModel e ⊨ ie1Theory2 := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := residueModel_IPell_fails e he
  exact not_models_ie1' hf h0 hs

/-- **`hybridModel S` is not a model of `IE₁ = ie1Theory2`, for every `S`.** -/
theorem hybridModel_not_models_ie1' (S : Set ℝ*) : ¬ hybridModel S ⊨ ie1Theory2 := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := hybridModel_IPell_fails S
  exact not_models_ie1' hf h0 hs

/-- **The PID failing model `Mω` is not a model of `IE₁ = ie1Theory2`.** -/
theorem Mω_not_models_ie1' : ¬ Mω ⊨ ie1Theory2 := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := Mω_IPell_fails
  exact not_models_ie1' hf h0 hs

/-- **The positive model is not a model of `IE₁ = ie1Theory2`.** -/
theorem positiveModel_not_models_ie1' : ¬ positiveModel ⊨ ie1Theory2 := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := positiveModel_IPell_fails
  exact not_models_ie1' hf h0 hs

/-- **No prime-pattern model is a model of `IE₁ = ie1Theory2`.** -/
theorem patternModel_not_models_ie1' (H : List ℕ) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) :
    ¬ patternModel H β ⊨ ie1Theory2 := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := patternModel_IPell_fails H β
  exact not_models_ie1' hf h0 hs

/-- **No linear-pattern model is a model of `IE₁ = ie1Theory2`.** -/
theorem linearModel_not_models_ie1' (Ψ : List (ℕ × ℤ)) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) :
    ¬ linearModel Ψ β ⊨ ie1Theory2 := by
  obtain ⟨⟨h0, hs⟩, hf⟩ := linearModel_IPell_fails Ψ β
  exact not_models_ie1' hf h0 hs

end

end Failing.Pell
