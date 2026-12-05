import Failing.Positive

/-!
# First-order independence with several disjoint Goldbach representations

For each standard `k` the sentence quantifies `2 * k` distinct positive primes, so the resulting
unordered pairs are disjoint. The positive model uses the same threshold for every `k`. For `k > 0`
the failing model falsifies the sentence, since one pair would already give eventual Goldbach.
-/

open FirstOrder FirstOrder.Language Failing.Shep
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

private abbrev PairIndex (k : ℕ) := Fin k × Bool

private def addTerm {α : Type} (a b : Lor.Term α) : Lor.Term α :=
  Functions.apply₂ (L := Lor) (.inl Ring.addFunc) a b

private def twoTerm {α : Type} : Lor.Term α :=
  let one : Lor.Term α := Constants.term (.inl Ring.oneFunc)
  addTerm one one

@[local simp] private theorem realize_addTerm {R : Type*} [Ring R] [LE R] {α : Type}
    (a b : Lor.Term α) (v : α → R) :
    (addTerm a b).realize v = a.realize v + b.realize v := rfl

@[local simp] private theorem realize_twoTerm {R : Type*} [Ring R] [LE R] {α : Type}
    (v : α → R) : (twoTerm : Lor.Term α).realize v = (2 : R) := by
  change (1 : R) + 1 = 2
  exact one_add_one_eq_two

@[local simp] private theorem realize_primeTerm {R : Type*} [CommRing R] [LinearOrder R]
    {α : Type} (p : Lor.Term α) (v : α → R) :
    Formula.Realize (positivePrimeFormula (p.relabel Sum.inl)) v ↔
      0 < p.realize v ∧ Prime (p.realize v) := by
  simp [Formula.Realize, realize_positivePrimeFormula, Term.realize_relabel, Function.comp_def]

private def familyMatrix (k : ℕ) : Lor.Formula (Unit ⊕ PairIndex k) :=
  let p (i : PairIndex k) : Lor.Term (Unit ⊕ PairIndex k) := Term.var (Sum.inr i)
  let x : Lor.Term (Unit ⊕ PairIndex k) := Term.var (Sum.inl ())
  (Formula.iInf fun ij : {v : PairIndex k × PairIndex k // v.1 ≠ v.2} =>
    (Term.equal (p ij.1.1) (p ij.1.2)).not) ⊓
  (Formula.iInf fun i : PairIndex k => positivePrimeFormula ((p i).relabel Sum.inl)) ⊓
  (Formula.iInf fun i : Fin k => Term.equal x (addTerm (p (i, false)) (p (i, true))))

private def familyFormula (k : ℕ) : Lor.Formula Unit := (familyMatrix k).iExs (PairIndex k)

private theorem realize_familyFormula (R : Type*) [CommRing R] [LinearOrder R] (k : ℕ)
    (v : Unit → R) :
    (familyFormula k).Realize v ↔ ∃ f : PairIndex k → R, Function.Injective f ∧
      (∀ i, 0 < f i ∧ Prime (f i)) ∧ (∀ i : Fin k, v () = f (i, false) + f (i, true)) := by
  simp only [familyFormula, Formula.realize_iExs, familyMatrix, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_not, Formula.realize_equal, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, realize_addTerm, realize_primeTerm, and_assoc]
  apply exists_congr
  intro f
  have hd : (∀ ij : {v : PairIndex k × PairIndex k // v.1 ≠ v.2}, f ij.1.1 ≠ f ij.1.2) ↔
      Function.Injective f := by
    constructor
    · intro h i j hij
      by_contra hne
      exact h ⟨(i, j), hne⟩ hij
    · intro h ij he
      exact ij.2 (h he)
  rw [hd]

private def thresholdBody (k : ℕ) : Lor.Formula (Unit ⊕ Unit) :=
  let b : Lor.Term ((Unit ⊕ Unit) ⊕ Fin 0) := Term.var (.inl (.inl ()))
  let x : Lor.Term ((Unit ⊕ Unit) ⊕ Fin 0) := Term.var (.inl (.inr ()))
  (Term.lt b x ⊓ divides twoTerm x).imp ((familyFormula k).relabel (fun _ => Sum.inr ()))

/-- Every even element above some threshold has `k` pairwise disjoint positive prime pairs. -/
def eventualDisjointPrimePairs (k : ℕ) : Lor.Sentence :=
  (((thresholdBody k).iAlls Unit).relabel (fun _ => Sum.inr ())).iExs Unit

/-- Realization of the fixed-`k` sentence in an ordered commutative ring. -/
theorem realize_eventualDisjointPrimePairs (R : Type*) [CommRing R] [LinearOrder R] (k : ℕ) :
    R ⊨ eventualDisjointPrimePairs k ↔ ∃ b : R, ∀ x : R, b < x → 2 ∣ x →
      ∃ f : Fin k × Bool → R, Function.Injective f ∧
        (∀ i, 0 < f i ∧ Prime (f i)) ∧ (∀ i : Fin k, x = f (i, false) + f (i, true)) := by
  simp only [eventualDisjointPrimePairs, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_relabel, Formula.realize_iAlls, thresholdBody, Formula.realize_imp,
    Formula.realize_inf, realize_familyFormula, Function.comp_apply, Sum.elim_inr,
    and_imp]
  change (∃ b : Unit → R, ∀ x : Unit → R, _ → _ → _) ↔ _
  simp only [Formula.Realize, Term.realize_lt, realize_divides, realize_twoTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b (), fun x => hb (fun _ => x)⟩
  · rintro ⟨b, hb⟩
    exact ⟨fun _ => b, fun x => hb (x ())⟩

/-- The positive PID satisfies every sentence in the fixed-`k` family. -/
theorem positive_eventualDisjointPrimePairs (k : ℕ) : positiveModel ⊨ eventualDisjointPrimePairs k := by
  obtain ⟨b, hb⟩ := positive_eventual_disjoint_pairs
  exact (realize_eventualDisjointPrimePairs positiveModel k).2 ⟨b, hb k⟩

/-- Any positive number of disjoint pairs would imply ordinary eventual Goldbach. -/
theorem pid_not_eventualDisjointPrimePairs {k : ℕ} (hk : 0 < k) :
    ¬ Mω ⊨ eventualDisjointPrimePairs k := by
  intro h
  obtain ⟨b, hb⟩ := (realize_eventualDisjointPrimePairs Mω k).1 h
  apply pid_not_eventualGoldbach
  apply (realize_eventualGoldbach Mω).2
  refine ⟨b, fun x hx heven => ?_⟩
  obtain ⟨f, -, hprime, hsum⟩ := hb x hx heven
  let i : Fin k := ⟨0, hk⟩
  exact ⟨f (i, false), f (i, true), (hprime (i, false)).1, (hprime (i, false)).2,
    (hprime (i, true)).1, (hprime (i, true)).2, hsum i⟩

/-- For each standard `k > 0`, the fixed-`k` eventual sentence is independent of `theoryT`. -/
theorem eventualDisjointPrimePairs_independent {k : ℕ} (hk : 0 < k) :
    ¬ (theoryT ⊨ᵇ eventualDisjointPrimePairs k) ∧ ¬ (theoryT ⊨ᵇ ∼(eventualDisjointPrimePairs k)) := by
  constructor
  · intro h
    let _ : Mω ⊨ theoryT := pid_model_T
    exact pid_not_eventualDisjointPrimePairs hk (h.realize_sentence Mω)
  · intro h
    let _ : positiveModel ⊨ theoryT := positive_model_T
    exact ((Sentence.realize_not positiveModel).1 (h.realize_sentence positiveModel))
      (positive_eventualDisjointPrimePairs k)

end

end Failing.FirstOrder
