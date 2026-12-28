module

public import Failing.Shep.Syntax
public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section

/-!
# First-order Goldbach sentences for the PID model

The theory `theoryT` consists of the axioms for discretely ordered commutative rings, the
open-induction scheme with parameters, and the Bézout, prime-divisor and prime-cofinality
sentences. The positive-prime formulas use the usual divisibility definition of a prime element.
-/

open FirstOrder FirstOrder.Language Failing.Shep
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

variable {α β : Type}

/-- Interpret the language of ordered rings by the given ring operations and order. -/
@[instance_reducible]
def orderedRingStructure (R : Type*) [Ring R] [LE R] : Lor.Structure R :=
  @Language.sumStructure _ _ R (Ring.compatibleRingOfRing R).toStructure (orderStructure R)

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

def two : Lor.Term α := 1 + 1
def five : Lor.Term α := two + two + 1

variable {R : Type*} [Ring R] [LE R]

@[local simp] private theorem realize_zero (v : α → R) : (0 : Lor.Term α).realize v = 0 := rfl
@[local simp] private theorem realize_one (v : α → R) : (1 : Lor.Term α).realize v = 1 := rfl
@[local simp] private theorem realize_add (v : α → R) (a b : Lor.Term α) :
    (a + b).realize v = a.realize v + b.realize v := rfl
@[local simp] private theorem realize_mul (v : α → R) (a b : Lor.Term α) :
    (a * b).realize v = a.realize v * b.realize v := rfl

/-! ### Divisibility and primes -/

/-- Keep the old variable indices when adding one bound variable. -/
def liftTerm {n : ℕ} (t : Lor.Term (α ⊕ Fin n)) : Lor.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

@[local simp] private theorem realize_liftTerm {n : ℕ} {t : Lor.Term (α ⊕ Fin n)}
    {v : α → R} {xs : Fin n → R} {x : R} :
    (liftTerm t).realize (Sum.elim v (Fin.snoc xs x)) = t.realize (Sum.elim v xs) := by
  rw [liftTerm, Term.realize_relabel]
  congr 1
  funext i
  cases i <;> simp

/-- The first-order divisibility formula for two terms. -/
def divides {n : ℕ} (a b : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  ∃' (liftTerm b =' (liftTerm a * &(Fin.last n)))

@[local simp] theorem realize_divides {n : ℕ} {a b : Lor.Term (α ⊕ Fin n)}
    {v : α → R} {xs : Fin n → R} :
    (divides a b).Realize v xs ↔ a.realize (Sum.elim v xs) ∣ b.realize (Sum.elim v xs) := by
  simp [divides, dvd_def]

def primeFormula {n : ℕ} (p : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  let q := liftTerm (liftTerm p)
  let a : Lor.Term (α ⊕ Fin (n + 2)) := &((Fin.last n).castSucc)
  let b : Lor.Term (α ⊕ Fin (n + 2)) := &(Fin.last (n + 1))
  ∼(p =' 0) ⊓ ∼(divides p 1) ⊓
    (∀' ∀' ((divides q (a * b)) ⟹ ((divides q a) ⊔ (divides q b))))

@[local simp] private theorem realize_primeFormula {R : Type*} [CommRing R] [LE R]
    {n : ℕ} {p : Lor.Term (α ⊕ Fin n)} {v : α → R} {xs : Fin n → R} :
    (primeFormula p).Realize v xs ↔ Prime (p.realize (Sum.elim v xs)) := by
  simp [primeFormula, Prime, ← isUnit_iff_dvd_one, and_assoc]

/-- The first-order formula that a term denotes a positive prime. -/
def positivePrimeFormula {n : ℕ} (p : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  (0 : Lor.Term _).lt p ⊓ primeFormula p

@[local simp] theorem realize_positivePrimeFormula {R : Type*} [CommRing R] [LinearOrder R]
    {n : ℕ} {p : Lor.Term (α ⊕ Fin n)} {v : α → R} {xs : Fin n → R} :
    (positivePrimeFormula p).Realize v xs ↔
      0 < p.realize (Sum.elim v xs) ∧ Prime (p.realize (Sum.elim v xs)) := by
  simp [positivePrimeFormula]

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

/-- Every even element greater than two is a sum of two positive primes. -/
def goldbach : Lor.Sentence :=
  ∀' (((two : Lor.Term _).lt &0 ⊓ divides two &0) ⟹
    (∃' ∃' (positivePrimeFormula &1 ⊓ positivePrimeFormula &2 ⊓ (&0 =' (&1 + &2)))))

/-- There is a threshold above which every even element is a sum of two positive primes. -/
def eventualGoldbach : Lor.Sentence :=
  ∃' ∀' (((&0).lt &1 ⊓ divides two &1) ⟹
    (∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ (&1 =' (&2 + &3)))))

def oddFormula {n : ℕ} (t : Lor.Term (α ⊕ Fin n)) : Lor.BoundedFormula α n :=
  ∃' (liftTerm t =' (two * &(Fin.last n) + 1))

@[local simp] private theorem realize_oddFormula {n : ℕ} {t : Lor.Term (α ⊕ Fin n)}
    {v : α → R} {xs : Fin n → R} : (oddFormula t).Realize v xs ↔ Odd (t.realize (Sum.elim v xs)) := by
  simp [oddFormula, Odd, two, one_add_one_eq_two]

/-- Every odd element greater than five is a sum of three positive primes. -/
def ternaryGoldbach : Lor.Sentence :=
  ∀' (((five : Lor.Term _).lt &0 ⊓ oddFormula &0) ⟹
    (∃' ∃' ∃' (positivePrimeFormula &1 ⊓ positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓
      (&0 =' (&1 + &2 + &3)))))

/-- There is a threshold above which every odd element is a sum of three positive primes. -/
def eventualTernaryGoldbach : Lor.Sentence :=
  ∃' ∀' (((&0).lt &1 ⊓ oddFormula &1) ⟹
    (∃' ∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓ positivePrimeFormula &4 ⊓
      (&1 =' (&2 + &3 + &4)))))

section Realization

variable (R : Type*) [CommRing R] [LinearOrder R]

theorem realize_bezoutAxiom :
    R ⊨ bezoutAxiom ↔ ∀ a b : R, ∃ d u v, d ∣ a ∧ d ∣ b ∧ d = u * a + v * b := by
  simp [bezoutAxiom, Sentence.Realize, Formula.Realize, Fin.snoc, and_assoc]

theorem realize_primeDivisorAxiom :
    R ⊨ primeDivisorAxiom ↔ ∀ a : R, a ≠ 0 → ¬ IsUnit a → ∃ p, Prime p ∧ p ∣ a := by
  simp [primeDivisorAxiom, Sentence.Realize, Formula.Realize, Fin.snoc, ← isUnit_iff_dvd_one,
    and_imp]

theorem realize_cofinalPrimeAxiom :
    R ⊨ cofinalPrimeAxiom ↔ ∀ a : R, ∃ p, a < p ∧ 0 < p ∧ Prime p := by
  simp [cofinalPrimeAxiom, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem realize_goldbach :
    R ⊨ goldbach ↔ ∀ x : R, 2 < x → 2 ∣ x →
      ∃ p q, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q := by
  simp [goldbach, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    and_assoc, and_imp]

theorem realize_eventualGoldbach :
    R ⊨ eventualGoldbach ↔ ∃ b : R, ∀ x : R, b < x → 2 ∣ x →
      ∃ p q, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q := by
  simp [eventualGoldbach, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    and_assoc, and_imp]

theorem realize_ternaryGoldbach :
    R ⊨ ternaryGoldbach ↔ ∀ x : R, 5 < x → Odd x →
      ∃ p q r, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ 0 < r ∧ Prime r ∧ x = p + q + r := by
  norm_num [ternaryGoldbach, Sentence.Realize, Formula.Realize, Fin.snoc, five, two,
    and_assoc, and_imp]

theorem realize_eventualTernaryGoldbach :
    R ⊨ eventualTernaryGoldbach ↔ ∃ b : R, ∀ x : R, b < x → Odd x →
      ∃ p q r, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ 0 < r ∧ Prime r ∧ x = p + q + r := by
  simp [eventualTernaryGoldbach, Sentence.Realize, Formula.Realize, Fin.snoc, and_assoc, and_imp]

end Realization

/-! ### Discretely ordered rings and open induction -/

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

@[local simp] private theorem realize_bindInductionVar {φ : Lor.Formula (Option α)} {v : α → R} :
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

@[local simp] private theorem realize_formula_subst {φ : Lor.Formula α}
    {f : α → Lor.Term β} {v : β → R} :
    Formula.Realize (φ.subst f) v ↔ φ.Realize (fun i => (f i).realize v) :=
  BoundedFormula.realize_subst

def nonnegative : Lor.Formula (Option α) :=
  (leSymb : Lor.Relations 2).formula₂ 0 (Term.var none)

@[local simp] private theorem realize_nonnegative {v : Option α → R} :
    (nonnegative : Lor.Formula (Option α)).Realize v ↔ 0 ≤ v none := by
  simp [nonnegative]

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

private theorem model_commRingTheory (R : Type*) [CommRing R] [LE R] [Nontrivial R] :
    R ⊨ commRingTheory := by
  let _ := Ring.compatibleRingOfRing R
  let _ : Language.order.Structure R := orderStructure R
  refine ⟨?_⟩
  rintro ψ ⟨axiomName, h, rfl⟩
  rw [ringInclusion, LHom.realize_onSentence, axiomName.realize_toSentence_iff_toProp]
  cases axiomName with
  | addAssoc => exact add_assoc
  | zeroAdd => exact zero_add
  | negAddCancel => exact neg_add_cancel
  | mulAssoc => exact mul_assoc
  | mulComm => exact mul_comm
  | oneMul => exact one_mul
  | existsInv => exact (h rfl).elim
  | leftDistrib => exact mul_add
  | existsPairNE => exact exists_pair_ne R

private theorem model_discreteOrderedRingTheory (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hdiscrete : ∀ x : R, ¬ (0 < x ∧ x < 1)) :
    R ⊨ discreteOrderedRingTheory := by
  have hadd : R ⊨ addOrderAxiom := by
    simp [addOrderAxiom, Sentence.Realize, Formula.Realize, Fin.snoc]
  have hmul : R ⊨ mulOrderAxiom := by
    simpa [mulOrderAxiom, Sentence.Realize, Formula.Realize, Fin.snoc] using
      (fun (a b : R) (h : 0 < a ∧ 0 < b) => mul_pos h.1 h.2)
  have h01 : R ⊨ zeroLtOneAxiom := by simp [zeroLtOneAxiom, Sentence.Realize, Formula.Realize]
  have hd : R ⊨ discretenessAxiom := by
    simpa [discretenessAxiom, Sentence.Realize, Formula.Realize, Fin.snoc] using hdiscrete
  have horder : R ⊨ Lor.linearOrderTheory := inferInstance
  simp only [discreteOrderedRingTheory, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff]
  exact ⟨⟨model_commRingTheory R, horder⟩, hadd, hmul, h01, hd⟩

section AxiomRealization

variable (R : Type*) [CommRing R] [LinearOrder R]

theorem realize_addOrderAxiom :
    R ⊨ addOrderAxiom ↔ ∀ a b c : R, a ≤ b → a + c ≤ b + c := by
  simp [addOrderAxiom, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem realize_mulOrderAxiom :
    R ⊨ mulOrderAxiom ↔ ∀ a b : R, 0 < a ∧ 0 < b → 0 < a * b := by
  simp [mulOrderAxiom, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem realize_zeroLtOneAxiom : R ⊨ zeroLtOneAxiom ↔ (0 : R) < 1 := by
  simp [zeroLtOneAxiom, Sentence.Realize, Formula.Realize]

theorem realize_discretenessAxiom :
    R ⊨ discretenessAxiom ↔ ∀ x : R, ¬ (0 < x ∧ x < 1) := by
  simp [discretenessAxiom, Sentence.Realize, Formula.Realize, Fin.snoc]

end AxiomRealization

/-! ### Models of `theoryT` -/

private theorem realizes_inductionAxiom {n : ℕ} {φ : Lor.Formula (Option (Fin n))}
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
  simp only [Formula.realize_imp, Formula.realize_inf, realize_bindInductionVar, realize_nonnegative,
    realize_formula_subst]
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

/-- In a model of one open-induction axiom, the induction principle holds for that formula. -/
theorem induction_of_realize {n : ℕ} {φ : Lor.Formula (Option (Fin n))} (h : R ⊨ inductionAxiom φ)
    (v : Fin n → R) (hzero : φ.Realize (fun i => i.elim 0 v))
    (hsucc : ∀ x : R, 0 ≤ x → φ.Realize (fun i => i.elim x v) →
      φ.Realize (fun i => i.elim (x + 1) v)) :
    ∀ x : R, 0 ≤ x → φ.Realize (fun i => i.elim x v) := by
  rw [inductionAxiom, Sentence.Realize, Formula.realize_iAlls] at h
  have h := h v
  rw [Formula.realize_relabel] at h
  have hv : (Sum.elim (default : Empty → R) v ∘ Sum.inr) = v := rfl
  rw [hv] at h
  simp only [Formula.realize_imp, Formula.realize_inf, realize_bindInductionVar, realize_nonnegative,
    realize_formula_subst] at h
  intro x hx
  have key := h ⟨?_, ?_⟩ x hx
  · convert key using 1
  · convert hzero using 1
    funext i
    cases i <;> rfl
  · intro y hy hpy
    have hstep := hsucc y hy (by convert hpy using 1)
    convert hstep using 1
    funext i
    cases i <;> rfl

private theorem models_openInductionTheory {S : Subring ℝ*} (hD : Discrete S) (hF : RootFloors S) :
    S ⊨ openInductionTheory := by
  refine ⟨?_⟩
  rintro ψ ⟨n, φ, hφ, rfl⟩
  exact realizes_inductionAxiom (fun v => iopen_syntactic hD hF φ hφ v)

private theorem realizes_bezout (R : Type*) [CommRing R] [LinearOrder R] [IsPrincipalIdealRing R] :
    R ⊨ bezoutAxiom := by
  apply (realize_bezoutAxiom R).2
  intro a b
  obtain ⟨u, v, h⟩ := IsBezout.gcd_eq_sum a b
  exact ⟨_, u, v, IsBezout.gcd_dvd_left a b, IsBezout.gcd_dvd_right a b, h.symm⟩

private theorem realizes_primeDivisor (R : Type*) [CommRing R] [LinearOrder R] [IsDomain R]
    [IsPrincipalIdealRing R] : R ⊨ primeDivisorAxiom := by
  apply (realize_primeDivisorAxiom R).2
  intro a ha hu
  obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
  exact ⟨p, UniqueFactorizationMonoid.irreducible_iff_prime.mp hp, hd⟩

private theorem int_models_openInductionTheory : ℤ ⊨ openInductionTheory := by
  refine ⟨?_⟩
  rintro _ ⟨n, φ, _, rfl⟩
  apply realizes_inductionAxiom
  intro v hzero hsucc x hx
  have hall (k : ℕ) : φ.Realize (fun i => i.elim (k : ℤ) v) := by
    induction k with
    | zero => exact hzero
    | succ k hk => simpa only [Int.natCast_succ] using hsucc (k : ℤ) (Int.natCast_nonneg k) hk
  simpa only [Int.toNat_of_nonneg hx] using hall x.toNat

/-- The standard ordered ring of integers realizes every axiom of `theoryT`. -/
theorem int_model_T : ℤ ⊨ theoryT := by
  have hord : ℤ ⊨ discreteOrderedRingTheory := model_discreteOrderedRingTheory ℤ (by intro x; omega)
  have hcofinal : ℤ ⊨ cofinalPrimeAxiom := by
    apply (realize_cofinalPrimeAxiom ℤ).2
    intro b
    obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b.toNat + 2)
    exact ⟨(p : ℤ), by omega, by omega, Int.prime_iff_natAbs_prime.mpr (by simpa using hp)⟩
  simp only [theoryT, Theory.model_union_iff, Theory.model_insert_iff, Theory.model_singleton_iff]
  exact ⟨⟨hord, int_models_openInductionTheory⟩, realizes_bezout ℤ, realizes_primeDivisor ℤ, hcofinal⟩

/-- A PID subring with root floors, discrete order and cofinal positive primes models `theoryT`. -/
theorem models_theoryT_of (S : Subring ℝ*) [IsPrincipalIdealRing S]
    (hD : Discrete S) (hF : RootFloors S)
    (hP : ∀ b : S, ∃ p : S, b < p ∧ 0 < p ∧ Prime p) : S ⊨ theoryT := by
  have hord : S ⊨ discreteOrderedRingTheory := model_discreteOrderedRingTheory S
    (fun x h => hD x x.2 h)
  simp only [theoryT, Theory.model_union_iff, Theory.model_insert_iff, Theory.model_singleton_iff]
  exact ⟨⟨hord, models_openInductionTheory hD hF⟩, realizes_bezout S, realizes_primeDivisor S,
    (realize_cofinalPrimeAxiom S).2 hP⟩

open Failing.Pid Failing.Skel Hyperreal

/-- Identify the PID with its copy inside the hyperreals used for open induction. -/
def pidEquiv : MD ≃+* Mω :=
  MD.equivMapOfInjective (D.val : D →ₐ[ℚ] ℝ*).toRingHom Subtype.val_injective

@[simp] theorem coe_pidEquiv (m : MD) : (pidEquiv m : ℝ*) = ((m : D) : ℝ*) := rfl

@[simp] theorem coe_pidEquiv_symm (m : Mω) : ((pidEquiv.symm m : D) : ℝ*) = (m : ℝ*) := by
  rw [← coe_pidEquiv, RingEquiv.apply_symm_apply]

local instance : IsPrincipalIdealRing MD := M_isPID

local instance : IsPrincipalIdealRing Mω :=
  IsPrincipalIdealRing.of_surjective pidEquiv.toRingHom pidEquiv.surjective

/-- Farland's PID, as an ordered-ring structure, realizes all sentences of `theoryT`. -/
theorem pid_model_T : Mω ⊨ theoryT := by
  refine models_theoryT_of Mω discrete_Mω rootFloors_Mω (fun a => ?_)
  obtain ⟨p, hp, hlt⟩ := cofinalD (pidEquiv.symm (max a 0))
  have hmax : max a 0 < pidEquiv p := by
    change ((max a 0 : Mω) : ℝ*) < (pidEquiv p : ℝ*)
    simpa using hlt
  exact ⟨pidEquiv p, (le_max_left a 0).trans_lt hmax, (le_max_right a 0).trans_lt hmax,
    (MulEquiv.prime_iff pidEquiv.toMulEquiv).2 hp⟩

/-- The PID model falsifies the ordinary first-order Goldbach sentence. -/
theorem pid_not_goldbach : ¬ Mω ⊨ goldbach := by
  intro hg
  let ωM : Mω := ⟨ω, mem_Mω.2 ⟨⟨⟨ω, omega_mem_D⟩, mem_M_of_DZ0 omega_mem_DZ0⟩, rfl⟩⟩
  have hω : (1 : Mω) < ωM := by
    change (1 : ℝ*) < ω
    simpa using natCast_lt_omega 1
  have hgt : (2 : Mω) < 2 * ωM := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hω (by norm_num : (0 : Mω) < 2)
  obtain ⟨p, q, -, hp, -, hq, hsum⟩ := (realize_goldbach Mω).1 hg (2 * ωM) hgt ⟨ωM, rfl⟩
  have he := congrArg (fun m : Mω => (m : ℝ*)) hsum
  apply Failing.Pid.goldbach_fails 0 ((MulEquiv.prime_iff pidEquiv.symm.toMulEquiv).2 hp)
    ((MulEquiv.prime_iff pidEquiv.symm.toMulEquiv).2 hq)
  change (2 : ℝ*) * ω = (p : ℝ*) + (q : ℝ*) at he
  simpa using he.symm

/-- `theoryT` does not semantically entail the first-order Goldbach sentence. -/
theorem not_entails_goldbach : ¬ (theoryT ⊨ᵇ goldbach) := by
  intro h
  let _ : Mω ⊨ theoryT := pid_model_T
  exact pid_not_goldbach (h.realize_sentence Mω)

end

end Failing.FirstOrder
