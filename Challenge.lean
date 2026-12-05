module

public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section

/-!
# Eventual Goldbach independence over open induction

The ordered-ring theory `theoryT` includes discreteness, induction for quantifier-free
formulas with parameters, the Bézout property, and the existence of prime divisors and
cofinally many positive primes. The eventual binary and ternary sentences quantify over
a threshold in the model. They ask for two positive prime summands for every even element
above the threshold, or three for every odd element above it, respectively. Repetitions
among the summands are allowed.

The two theorems assert semantic independence over this theory. One nonstandard PID
refutes both sentences by cofinal failures of bounded prime sums. Another nonstandard
PID represents every positive infinite even element by a pair of positive primes.
In the latter model a threshold for eventual binary Goldbach yields one for eventual
ternary Goldbach by adding the standard prime 3 to a representation of the even element
three below the target.
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace PalomarFailingModel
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


/-- There is a threshold above which every even element is a sum of two positive primes. -/
def eventualGoldbach : Lor.Sentence :=
  ∃' ∀' (((&0).lt &1 ⊓ divides two &1) ⟹
    (∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ (&1 =' (&2 + &3)))))

def oddFormula {n : ℕ} (t : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  ∃' (liftTerm t =' (two * &(Fin.last n) + 1))

/-- There is a threshold above which every odd element is a sum of three positive primes. -/
def eventualTernaryGoldbach : Lor.Sentence :=
  ∃' ∀' (((&0).lt &1 ⊓ oddFormula &1) ⟹
    (∃' ∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ positivePrimeFormula &4 ⊓
      (&1 =' (&2 + &3 + &4)))))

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

/-- `theoryT` entails neither eventual binary Goldbach nor its negation. -/
theorem eventualBinaryIndependent :
    ¬ (theoryT ⊨ᵇ eventualGoldbach) ∧ ¬ (theoryT ⊨ᵇ ∼eventualGoldbach) :=
  sorry

/-- `theoryT` entails neither eventual ternary Goldbach nor its negation. -/
theorem eventualTernaryIndependent :
    ¬ (theoryT ⊨ᵇ eventualTernaryGoldbach) ∧ ¬ (theoryT ⊨ᵇ ∼eventualTernaryGoldbach) :=
  sorry

end
end PalomarFailingModel
