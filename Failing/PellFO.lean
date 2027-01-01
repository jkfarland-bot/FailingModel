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
(`I∃₁ ⊢ IE₁` semantically, `models_ie1Theory2_of_ie1Theory_struct` / `ie1Theory_models_ie1Theory2`,
LB-6; and `ℤ ⊨ ie1Theory2`, `int_models_ie1Theory2`, so the theory is the honest one with standard
model `ℤ`).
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

/-! ### `ℤ` is a model of both theories; `I∃₁ ⊢ IE₁` (v22A LB-6)

PR-6 (review/PR-6/VERDICTS.md s.C(1)) asked for `ℤ ⊨ inductionAxiom pellFormula2` as a Lean theorem,
so that the `*_not_models_ie1'` results are visibly non-vacuous: the one instance they use is true
in the standard model (`int_models_pellInduction2`), and `ℤ ⊨ ie1Theory2` (`int_models_ie1Theory2`).
PR-4's part (2), "every model of `ie1Theory` is a model of `ie1Theory2`", is
`models_ie1Theory2_of_ie1Theory`: every two-sided bounded existential formula is equivalent, in
every `Lor`-structure, to an upper-bounded one (`IsBoundedEx2.exists_isBoundedEx`, prenex step
`IsBoundedEx.exists_inf`), and realizing an induction axiom depends only on what the formula says
(`models_inductionAxiom_congr`). Hence `¬ M ⊨ ie1Theory2` implies `¬ M ⊨ ie1Theory`
(`not_models_ie1_of_not_models_ie1'`): the `IE₁` statements are the stronger ones. -/

section IndAx

variable {R : Type*} [Ring R] [LE R]

private theorem realize_bindInductionVar' {β : Type} {φ : Lor.Formula (Option β)} {v : β → R} :
    (bindInductionVar φ).Realize v ↔ ∀ x : R, φ.Realize (fun i => i.elim x v) := by
  simp only [bindInductionVar, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h x
    convert h (fun _ => x) using 1
    funext i
    cases i <;> rfl
  · intro h w
    convert h (w ()) using 1
    funext i
    cases i <;> rfl

private theorem realize_nonnegative' {β : Type} {v : Option β → R} :
    (nonnegative : Lor.Formula (Option β)).Realize v ↔ 0 ≤ v none := by
  simp [nonnegative]
  rfl

private theorem realize_formula_subst' {β γ : Type} {φ : Lor.Formula β}
    {f : β → Lor.Term γ} {v : γ → R} :
    Formula.Realize (φ.subst f) v ↔ φ.Realize (fun i => (f i).realize v) :=
  BoundedFormula.realize_subst

/-- **Sufficient condition for an induction axiom** (a public copy of `FirstOrder`'s private
`realizes_inductionAxiom`): if the induction principle holds for `φ` at every parameter value,
`R` realizes `inductionAxiom φ`. -/
theorem models_inductionAxiom_of {n : ℕ} {φ : Lor.Formula (Option (Fin n))}
    (hInd : ∀ v : Fin n → R,
      φ.Realize (fun i => i.elim 0 v) →
      (∀ x : R, 0 ≤ x → φ.Realize (fun i => i.elim x v) →
        φ.Realize (fun i => i.elim (x + 1) v)) →
      ∀ x : R, 0 ≤ x → φ.Realize (fun i => i.elim x v)) : R ⊨ inductionAxiom φ := by
  rw [inductionAxiom, Sentence.Realize, Formula.realize_iAlls]
  intro v
  rw [Formula.realize_relabel]
  have hv : (Sum.elim (default : Empty → R) v ∘ Sum.inr) = v := rfl
  rw [hv]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_bindInductionVar',
    realize_nonnegative', realize_formula_subst']
  intro h x hx
  refine hInd v ?_ ?_ x hx
  · convert h.1 using 1
    funext i
    cases i <;> rfl
  · intro y hy hpy
    have hstep := h.2 y hy hpy
    convert hstep using 1
    funext i
    cases i <;> rfl

/-- **Realizing an induction axiom depends only on what the formula says.** -/
theorem models_inductionAxiom_congr {n : ℕ} {φ ψ : Lor.Formula (Option (Fin n))}
    (h : ∀ w : Option (Fin n) → R, φ.Realize w ↔ ψ.Realize w) :
    R ⊨ inductionAxiom φ → R ⊨ inductionAxiom ψ := by
  intro hφ
  apply models_inductionAxiom_of
  intro v h0 hs x hx
  rw [← h]
  exact induction_of_realize hφ v ((h _).2 h0)
    (fun y hy hpy => (h _).2 (hs y hy ((h _).1 hpy))) x hx

end IndAx

/-- **PR-6's request: the Pell instance of `IE₁` is true in `ℤ`** (from `int_forall_pellPhi` and
`realize_pellFormula2`). -/
theorem int_models_pellInduction2 : ℤ ⊨ inductionAxiom pellFormula2 :=
  models_inductionAxiom_of fun v _ _ c hc => (realize_pellFormula2 c v).2 (int_forall_pellPhi c hc)

/-- The same for the upper-bounded `pellFormula` (`I∃₁`). -/
theorem int_models_pellInduction : ℤ ⊨ inductionAxiom pellFormula :=
  models_inductionAxiom_of fun v _ _ c hc => (realize_pellFormula c v).2 (int_forall_pellPhi c hc)

/-- Every induction axiom (any formula, any parameters) is true in `ℤ`. -/
theorem int_models_inductionAxiom {n : ℕ} (φ : Lor.Formula (Option (Fin n))) :
    ℤ ⊨ inductionAxiom φ := by
  apply models_inductionAxiom_of
  intro v hzero hsucc x hx
  have hall (k : ℕ) : φ.Realize (fun i => i.elim (k : ℤ) v) := by
    induction k with
    | zero => exact hzero
    | succ k hk => simpa only [Int.natCast_succ] using hsucc (k : ℤ) (Int.natCast_nonneg k) hk
  simpa only [Int.toNat_of_nonneg hx] using hall x.toNat

/-- `ℤ` is a discretely ordered commutative ring (first-order form). -/
theorem int_models_discreteOrderedRingTheory : ℤ ⊨ discreteOrderedRingTheory :=
  int_model_T.mono (Set.subset_union_left.trans Set.subset_union_left)

/-- **`ℤ ⊨ IE₁`** (`ie1Theory2`): the `*_not_models_ie1'` theorems are about a consistent theory
whose standard model is `ℤ`. -/
theorem int_models_ie1Theory2 : ℤ ⊨ ie1Theory2 := by
  refine Theory.model_union_iff.2 ⟨int_models_discreteOrderedRingTheory, ⟨?_⟩⟩
  rintro _ ⟨n, φ, -, rfl⟩
  exact int_models_inductionAxiom φ

/-- **`ℤ ⊨ I∃₁`** (`ie1Theory`). -/
theorem int_models_ie1Theory : ℤ ⊨ ie1Theory := by
  refine Theory.model_union_iff.2 ⟨int_models_discreteOrderedRingTheory, ⟨?_⟩⟩
  rintro _ ⟨n, φ, -, rfl⟩
  exact int_models_inductionAxiom φ

/-- **Prenex step.** An open formula `θ` conjoined with an upper-bounded existential formula `φ` is
equivalent, in every `Lor`-structure, to an upper-bounded existential formula (move `θ` under the
quantifiers with `liftAt`). -/
theorem IsBoundedEx.exists_inf {n : ℕ} {φ : Lor.BoundedFormula α n} (hφ : IsBoundedEx φ) :
    ∀ θ : Lor.BoundedFormula α n, θ.IsQF → ∃ ψ : Lor.BoundedFormula α n, IsBoundedEx ψ ∧
      ∀ (M : Type*) [Lor.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ θ.Realize v xs ∧ φ.Realize v xs := by
  induction hφ with
  | of_isQF h =>
    intro θ hθ
    exact ⟨θ ⊓ _, .of_isQF (hθ.inf h), fun M _ v xs => BoundedFormula.realize_inf⟩
  | @bex m t φ' h ih =>
    intro θ hθ
    obtain ⟨ψ, hψ, hr⟩ := ih (θ.liftAt 1 m) hθ.liftAt
    refine ⟨∃' (Term.le (&(Fin.last m)) (liftTerm t) ⊓ ψ), .bex t hψ, fun M _ v xs => ?_⟩
    have e : ∀ ys, ψ.Realize v ys ↔ (θ.liftAt 1 m).Realize v ys ∧ φ'.Realize v ys :=
      fun ys => hr M v ys
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, e,
      BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc]
    constructor
    · rintro ⟨x, hx, hθx, hφx⟩
      exact ⟨hθx, x, hx, hφx⟩
    · rintro ⟨hθx, x, hx, hφx⟩
      exact ⟨x, hx, hθx, hφx⟩

/-- **Every two-sided bounded existential formula is equivalent to an upper-bounded one**, in every
`Lor`-structure: move each lower bound `0 ≤ x` under the later quantifiers. -/
theorem IsBoundedEx2.exists_isBoundedEx {n : ℕ} {φ : Lor.BoundedFormula α n}
    (hφ : IsBoundedEx2 φ) :
    ∃ ψ : Lor.BoundedFormula α n, IsBoundedEx ψ ∧
      ∀ (M : Type*) [Lor.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ φ.Realize v xs := by
  induction hφ with
  | of_isQF h => exact ⟨_, .of_isQF h, fun _ _ _ _ => Iff.rfl⟩
  | @bex m t φ' h ih =>
    obtain ⟨ψ, hψ, hr⟩ := ih
    obtain ⟨χ, hχ, hχr⟩ :=
      hψ.exists_inf (Term.le 0 (&(Fin.last m))) (BoundedFormula.IsAtomic.rel _ _).isQF
    refine ⟨∃' (Term.le (&(Fin.last m)) (liftTerm t) ⊓ χ), .bex t hχ, fun M _ v xs => ?_⟩
    have e1 : ∀ ys, χ.Realize v ys ↔
        (Term.le 0 (&(Fin.last m)) : Lor.BoundedFormula α (m + 1)).Realize v ys ∧
          ψ.Realize v ys := fun ys => hχr M v ys
    have e2 : ∀ ys, ψ.Realize v ys ↔ φ'.Realize v ys := fun ys => hr M v ys
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, e1, e2]
    constructor
    · rintro ⟨x, hx, h0, hφx⟩
      exact ⟨x, ⟨h0, hx⟩, hφx⟩
    · rintro ⟨x, ⟨h0, hx⟩, hφx⟩
      exact ⟨x, hx, h0, hφx⟩

/-- **`I∃₁ ⊢ IE₁` (semantic form): every model of `ie1Theory` is a model of `ie1Theory2`.**
(PR-4's request part (2).) -/
theorem models_ie1Theory2_of_ie1Theory {R : Type*} [Ring R] [LE R] (h : R ⊨ ie1Theory) :
    R ⊨ ie1Theory2 := by
  rw [ie1Theory, Theory.model_union_iff] at h
  refine Theory.model_union_iff.2 ⟨h.1, ⟨?_⟩⟩
  rintro _ ⟨n, φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, hr⟩ := hφ.exists_isBoundedEx
  exact models_inductionAxiom_congr (fun w => hr R w default)
    (h.2.realize_of_mem _ ⟨n, ψ, hψ, rfl⟩)

/-- So each `¬ M ⊨ ie1Theory2` (`IE₁`) gives the older `¬ M ⊨ ie1Theory` (`I∃₁`). -/
theorem not_models_ie1_of_not_models_ie1' {R : Type*} [Ring R] [LE R]
    (h : ¬ R ⊨ ie1Theory2) : ¬ R ⊨ ie1Theory :=
  fun h' => h (models_ie1Theory2_of_ie1Theory h')

section AnyStructure

variable {M : Type*} [Lor.Structure M]

private theorem realize_formula_subst_gen {β γ : Type} {φ : Lor.Formula β}
    {f : β → Lor.Term γ} {v : γ → M} :
    Formula.Realize (φ.subst f) v ↔ φ.Realize (fun i => (f i).realize v) :=
  BoundedFormula.realize_subst

/-- In **any** `Lor`-structure, realizing an induction axiom depends only on what the formula
says. -/
theorem models_inductionAxiom_iff_of_equiv {n : ℕ} {φ ψ : Lor.Formula (Option (Fin n))}
    (h : ∀ w : Option (Fin n) → M, φ.Realize w ↔ ψ.Realize w) :
    M ⊨ inductionAxiom φ ↔ M ⊨ inductionAxiom ψ := by
  simp only [inductionAxiom, bindInductionVar, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel, Formula.realize_imp, Formula.realize_inf,
    realize_formula_subst_gen, h]

/-- **`I∃₁ ⊢ IE₁` in every `Lor`-structure**: every model of `ie1Theory` is a model of
`ie1Theory2` (no ring structure assumed). -/
theorem models_ie1Theory2_of_ie1Theory_struct (h : M ⊨ ie1Theory) : M ⊨ ie1Theory2 := by
  rw [ie1Theory, Theory.model_union_iff] at h
  refine Theory.model_union_iff.2 ⟨h.1, ⟨?_⟩⟩
  rintro _ ⟨n, φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, hr⟩ := hφ.exists_isBoundedEx
  exact (models_inductionAxiom_iff_of_equiv (fun w => hr M w default)).1
    (h.2.realize_of_mem _ ⟨n, ψ, hψ, rfl⟩)

end AnyStructure

/-- **`ie1Theory` semantically entails every axiom of `ie1Theory2`** (Mathlib's `⊨ᵇ`: true in every
model of `ie1Theory`). -/
theorem ie1Theory_models_ie1Theory2 : ∀ ψ ∈ ie1Theory2, ie1Theory ⊨ᵇ ψ := by
  intro ψ hψ M v xs
  have hM : (M : Type _) ⊨ ie1Theory2 := models_ie1Theory2_of_ie1Theory_struct M.is_model
  rw [Subsingleton.elim v default, Subsingleton.elim xs default]
  exact hM.realize_of_mem ψ hψ

/-! ### The Pell sentence `σ_Pell` (v22A M-7 M7-3)

`σ_Pell := ∀c (0 ≤ c → ∃x (0 ≤ x ≤ 6c + 6 ∧ ∃y (0 ≤ y ≤ x ∧ c < x ∧ x² = 2y² + 1))))`, the universal
closure of `pellFormula2` over `c ≥ 0` (a `∀E₁` sentence true in `ℕ`). It is true in `ℤ` and false
in every library model: M-7's "every FailingModel ring fails σ_Pell" as one Lean sentence. -/

/-- **The Pell sentence** `∀c ≥ 0, pellFormula2(c)`. -/
def pellSentence : Lor.Sentence :=
  (bindInductionVar (nonnegative.imp pellFormula2)).relabel (Fin.elim0 : Fin 0 → Empty)

/-- `R ⊨ σ_Pell` iff `∀ c ≥ 0, PellPhi c`, in every linearly ordered commutative ring. -/
theorem realize_pellSentence {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    R ⊨ pellSentence ↔ ∀ c : R, 0 ≤ c → PellPhi c := by
  rw [pellSentence, Sentence.Realize, Formula.realize_relabel, realize_bindInductionVar']
  refine forall_congr' fun c => ?_
  rw [Formula.realize_imp, realize_nonnegative', realize_pellFormula2]
  rfl

/-- **`ℤ ⊨ σ_Pell`.** -/
theorem int_models_pellSentence : ℤ ⊨ pellSentence :=
  realize_pellSentence.2 int_forall_pellPhi

/-- **The UFD rung fails `σ_Pell`** (every skeleton, every `τ`). -/
theorem ufdRung_not_models_pellSentence {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ι : P →+* K} (τ : ∀ ℓ : Nat.Primes, ℕ → ℤ_[ℓ]) (S : Skeleton K ι) :
    ¬ ufdRung τ ι ⊨ pellSentence := fun h =>
  ufdRung_not_forall_pellPhi τ S (realize_pellSentence.1 h)

/-- **No residue model with `StarR` residues satisfies `σ_Pell`.** -/
theorem residueModel_not_models_pellSentence (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ])
    (he : FailingR.StarR e) : ¬ residueModel e ⊨ pellSentence := fun h =>
  (residueModel_IPell_fails e he).2 (realize_pellSentence.1 h)

/-- **`hybridModel S` fails `σ_Pell`, for every `S`.** -/
theorem hybridModel_not_models_pellSentence (S : Set ℝ*) : ¬ hybridModel S ⊨ pellSentence :=
  fun h => (hybridModel_IPell_fails S).2 (realize_pellSentence.1 h)

/-- **`Mω` fails `σ_Pell`.** -/
theorem Mω_not_models_pellSentence : ¬ Mω ⊨ pellSentence :=
  fun h => Mω_IPell_fails.2 (realize_pellSentence.1 h)

/-- **The positive model fails `σ_Pell`.** -/
theorem positiveModel_not_models_pellSentence : ¬ positiveModel ⊨ pellSentence :=
  fun h => positiveModel_IPell_fails.2 (realize_pellSentence.1 h)

/-- **Every prime-pattern model fails `σ_Pell`.** -/
theorem patternModel_not_models_pellSentence (H : List ℕ) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) :
    ¬ patternModel H β ⊨ pellSentence :=
  fun h => (patternModel_IPell_fails H β).2 (realize_pellSentence.1 h)

/-- **Every linear-pattern model fails `σ_Pell`.** -/
theorem linearModel_not_models_pellSentence (Ψ : List (ℕ × ℤ))
    (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) : ¬ linearModel Ψ β ⊨ pellSentence :=
  fun h => (linearModel_IPell_fails Ψ β).2 (realize_pellSentence.1 h)

end

end Failing.Pell
