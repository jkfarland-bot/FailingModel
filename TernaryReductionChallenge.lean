module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section

/-!
# Countermodel and standard-model reduction for full ternary Goldbach

The theory and full ternary sentence are the ones in FailingModel's unconditional
candidate. The theory consists of discretely ordered commutative rings with open
induction, the Bézout property, a prime divisor for each nonzero nonunit, and
cofinal positive primes. The sentence asks for three positive prime summands
for each odd element greater than five.

The countermodel proves that the theory does not entail the sentence. The
standard-model reduction shows that ternary Goldbach over the natural numbers
implies that the theory does not entail the negation. The reduction takes that
natural-number theorem as an explicit hypothesis.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace PalomarFullTernary
noncomputable section

abbrev Lor : Language := Language.ring.sum Language.order
variable {α : Type}

local instance {α : Type} : Zero (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.zeroFunc)⟩
local instance {α : Type} : One (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.oneFunc)⟩
local instance {α : Type} : Add (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.addFunc)⟩
local instance {α : Type} : Mul (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.mulFunc)⟩

def two : Lor.Term α := 1 + 1

def five : Lor.Term α := two + two + 1

/-- Keep the old variable indices when adding one bound variable. -/
def liftTerm {n : ℕ} (t : Lor.Term (α ⊕ Fin n)) : Lor.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

/-- The first-order divisibility formula for two terms. -/
def divides {n : ℕ} (a b : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  ∃' (liftTerm b =' (liftTerm a * &(Fin.last n)))

def primeFormula {n : ℕ} (p : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  let q := liftTerm (liftTerm p)
  let a : Lor.Term (α ⊕ Fin (n + 2)) := &((Fin.last n).castSucc)
  let b : Lor.Term (α ⊕ Fin (n + 2)) := &(Fin.last (n + 1))
  ∼(p =' 0) ⊓ ∼(divides p 1) ⊓
    (∀' ∀' ((divides q (a * b)) ⟹ ((divides q a) ⊔ (divides q b))))

/-- The first-order formula that a term denotes a positive prime. -/
def positivePrimeFormula {n : ℕ} (p : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  (0 : Lor.Term _).lt p ⊓ primeFormula p

/-! ### The sentences about primes -/

/-- Every two elements have a common divisor which is a linear combination of them. This
divisor is a gcd, since every common divisor divides the linear combination. -/
def bezoutAxiom : Lor.Sentence :=
  ∀' ∀' ∃' ∃' ∃' (divides &2 &0 ⊓ divides &2 &1 ⊓ (&2 =' (&3 * &0 + &4 * &1)))

/-- Every nonzero nonunit has a prime divisor. -/
def primeDivisorAxiom : Lor.Sentence :=
  ∀' ((∼(&0 =' 0) ⊓ ∼(divides &0 1)) ⟹ (∃' (primeFormula &1 ⊓ divides &1 &0)))

/-- Above every element there is a positive prime. -/
def cofinalPrimeAxiom : Lor.Sentence :=
  ∀' ∃' ((&0).lt &1 ⊓ positivePrimeFormula &1)


def oddFormula {n : ℕ} (t : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  ∃' (liftTerm t =' (two * &(Fin.last n) + 1))

/-- Every odd element greater than five is a sum of three positive primes. -/
def ternaryGoldbach : Lor.Sentence :=
  ∀' (((five : Lor.Term _).lt &0 ⊓ oddFormula &0) ⟹
    (∃' ∃' ∃' (positivePrimeFormula &1 ⊓ positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓
      (&0 =' (&1 + &2 + &3)))))

def ringInclusion : Language.ring →ᴸ Lor := LHom.sumInl

/-- The commutative ring axioms, taken from the ring part of Mathlib's field axioms. -/
def commRingTheory : Lor.Theory :=
  {φ | ∃ a : Field.FieldAxiom, a ≠ .existsInv ∧ φ = ringInclusion.onSentence a.toSentence}

def addOrderAxiom : Lor.Sentence :=
  ∀' ∀' ∀' ((&0).le &1 ⟹ Term.le (&0 + &2) (&1 + &2))

def mulOrderAxiom : Lor.Sentence :=
  ∀' ∀' (((0 : Lor.Term _).lt &0 ⊓ (0 : Lor.Term _).lt &1) ⟹ (0 : Lor.Term _).lt (&0 * &1))

def zeroLtOneAxiom : Lor.Sentence := (0 : Lor.Term _).lt 1

def discretenessAxiom : Lor.Sentence :=
  ∀' ∼((0 : Lor.Term _).lt &0 ⊓ (&0).lt 1)

/-- The first-order axioms of discretely ordered commutative rings. -/
def discreteOrderedRingTheory : Lor.Theory :=
  commRingTheory ∪ Lor.linearOrderTheory ∪
    {addOrderAxiom, mulOrderAxiom, zeroLtOneAxiom, discretenessAxiom}

/-- Universally bind just the distinguished variable `none` of an open formula. -/
def bindInductionVar (φ : Lor.Formula (Option α)) : Lor.Formula α :=
  (φ.relabel (fun | none => Sum.inr () | some a => Sum.inl a)).iAlls Unit

def nonnegative : Lor.Formula (Option α) :=
  (leSymb : Lor.Relations 2).formula₂ 0 (Term.var none)

/-- The universal closure of one instance of the open-induction scheme. -/
def inductionAxiom {n : ℕ} (φ : Lor.Formula (Option (Fin n))) : Lor.Sentence :=
  let zeroCase : Lor.Formula (Fin n) := φ.subst (fun | none => 0 | some a => Term.var a)
  let successor : Lor.Formula (Option (Fin n)) :=
    φ.subst (fun | none => Term.var none + 1 | some a => Term.var (some a))
  let induction := (zeroCase ⊓ bindInductionVar (nonnegative.imp (φ.imp successor))).imp
    (bindInductionVar (nonnegative.imp φ))
  (induction.relabel (fun a => Sum.inr a)).iAlls (Fin n)

/-- Open induction for every quantifier-free formula with finitely many parameters. -/
def openInductionTheory : Lor.Theory :=
  {ψ | ∃ (n : ℕ) (φ : Lor.Formula (Option (Fin n))), φ.IsQF ∧ ψ = inductionAxiom φ}

/-- The first-order theory of the comparison. -/
def theoryT : Lor.Theory :=
  discreteOrderedRingTheory ∪ openInductionTheory ∪ {bezoutAxiom, primeDivisorAxiom, cofinalPrimeAxiom}

/-- The standard natural-number form of the ternary Goldbach theorem. -/
def NatTernaryGoldbach : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- The failing principal ideal domain refutes the semantic entailment of full ternary Goldbach. -/
theorem ternaryCountermodel : ¬ (theoryT ⊨ᵇ ternaryGoldbach) :=
  sorry

/-- The standard natural-number theorem supplies the other direction of non-entailment. -/
theorem standardModelReduction :
    NatTernaryGoldbach → ¬ (theoryT ⊨ᵇ ∼ternaryGoldbach) :=
  sorry

end
end PalomarFullTernary
