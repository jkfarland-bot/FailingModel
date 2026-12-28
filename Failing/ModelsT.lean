module

public import Failing.Pattern

@[expose] public section

/-!
# Working inside an arbitrary model of `theoryT`

Every `Lor`-structure that models `theoryT` carries a commutative ring and a linear order read off
its symbols, and its structure is then the ordered-ring structure of that ring
(`structure_eq_of_T`). So a sentence holds in every model of `theoryT` as soon as it holds in every
commutative linearly ordered ring that models `theoryT` (`models_of_rings`).

In such a ring the order axioms give a strict ordered ring with no element strictly between `0`
and `1`. One instance of open induction, for the open formula `n * y ≤ x`, gives division with
remainder by every positive standard integer (`div_of_T`). A positive prime divisible by a standard
`ℓ ≥ 2` is then at most `ℓ` (`le_of_natCast_dvd_prime`).
-/

open FirstOrder FirstOrder.Language Failing.Shep
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

/-! ### Membership in `theoryT` -/

lemma mem_theoryT_of_dor {φ : Lor.Sentence} (h : φ ∈ discreteOrderedRingTheory) : φ ∈ theoryT :=
  Set.mem_union_left _ (Set.mem_union_left _ h)

lemma commRing_sub_theoryT : commRingTheory ⊆ theoryT := fun _ h =>
  mem_theoryT_of_dor (Set.mem_union_left _ (Set.mem_union_left _ h))

lemma linearOrder_sub_theoryT : Lor.linearOrderTheory ⊆ theoryT := fun _ h =>
  mem_theoryT_of_dor (Set.mem_union_left _ (Set.mem_union_right _ h))

lemma openInduction_sub_theoryT : openInductionTheory ⊆ theoryT := fun _ h =>
  Set.mem_union_left _ (Set.mem_union_right _ h)

lemma addOrder_mem_theoryT : addOrderAxiom ∈ theoryT :=
  mem_theoryT_of_dor (Set.mem_union_right _ (by simp))

lemma mulOrder_mem_theoryT : mulOrderAxiom ∈ theoryT :=
  mem_theoryT_of_dor (Set.mem_union_right _ (by simp))

lemma zeroLtOne_mem_theoryT : zeroLtOneAxiom ∈ theoryT :=
  mem_theoryT_of_dor (Set.mem_union_right _ (by simp))

lemma discreteness_mem_theoryT : discretenessAxiom ∈ theoryT :=
  mem_theoryT_of_dor (Set.mem_union_right _ (by simp))

lemma cofinalPrime_mem_theoryT : cofinalPrimeAxiom ∈ theoryT :=
  Set.mem_union_right _ (by simp)

/-! ### The ring and the order of a model -/

section Bridge

universe w

variable (M : Type w) [S : Lor.Structure M]

/-- The commutative ring read off a model of `theoryT`. -/
@[instance_reducible]
def commRingOfT [h : M ⊨ theoryT] : CommRing M :=
  letI := ringInclusion.reduct M
  letI := Ring.addOfRingStructure M
  letI := Ring.mulOfRingStructure M
  letI := Ring.negOfRingStructure M
  letI := Ring.zeroOfRingStructure M
  letI := Ring.oneOfRingStructure M
  letI := Ring.compatibleRingOfRingStructure M
  have hax : ∀ a : Field.FieldAxiom, a ≠ .existsInv → a.toProp M := fun a ha =>
    (a.realize_toSentence_iff_toProp).1 ((LHom.realize_onSentence M ringInclusion _).1
      (Theory.realize_sentence_of_mem theoryT (commRing_sub_theoryT ⟨a, ha, rfl⟩)))
  CommRing.ofMinimalAxioms (hax .addAssoc (by intro e; cases e)) (hax .zeroAdd (by intro e; cases e))
    (hax .negAddCancel (by intro e; cases e)) (hax .mulAssoc (by intro e; cases e)) (hax .mulComm (by intro e; cases e))
    (hax .oneMul (by intro e; cases e)) (hax .leftDistrib (by intro e; cases e))

/-- The linear order read off a model of `theoryT`. -/
@[instance_reducible]
def linearOrderOfT [h : M ⊨ theoryT] : LinearOrder M :=
  letI : M ⊨ Lor.linearOrderTheory := Theory.Model.mono h linearOrder_sub_theoryT
  letI := Classical.decRel (fun a b : M => Structure.RelMap (leSymb : Lor.Relations 2) ![a, b])
  Lor.linearOrderOfModels M

/-- The structure of a model of `theoryT` is the ordered-ring structure of its ring and order. -/
theorem structure_eq_of_T [h : M ⊨ theoryT] :
    letI := commRingOfT M
    letI := linearOrderOfT M
    S = orderedRingStructure M := by
  let _ := commRingOfT M
  let _ := linearOrderOfT M
  have hf : ∀ {n} (f : Lor.Functions n) (x : Fin n → M),
      S.funMap f x = (orderedRingStructure M).funMap f x := by
    intro n f x
    rcases f with f | f
    · cases f with
      | add =>
        change S.funMap _ x = S.funMap _ ![x 0, x 1]
        congr 1; funext i; fin_cases i <;> rfl
      | mul =>
        change S.funMap _ x = S.funMap _ ![x 0, x 1]
        congr 1; funext i; fin_cases i <;> rfl
      | neg =>
        change S.funMap _ x = S.funMap _ ![x 0]
        congr 1; funext i; fin_cases i; rfl
      | zero =>
        change S.funMap _ x = S.funMap _ ![]
        congr 1; funext i; exact i.elim0
      | one =>
        change S.funMap _ x = S.funMap _ ![]
        congr 1; funext i; exact i.elim0
    · exact f.elim
  have hr : ∀ {n} (r : Lor.Relations n) (x : Fin n → M),
      S.RelMap r x = (orderedRingStructure M).RelMap r x := by
    intro n r x
    rcases r with r | r
    · exact r.elim
    · cases r
      change S.RelMap _ x = S.RelMap _ ![x 0, x 1]
      congr 1; funext i; fin_cases i <;> rfl
  rcases S with ⟨F, R⟩
  congr
  · funext n f x; exact hf f x
  · funext n r x; exact hr r x

/-- **Transfer.** A sentence holds in every model of `theoryT` once it holds in every commutative
linearly ordered ring that models `theoryT`. -/
theorem models_of_rings {φ : Lor.Sentence}
    (hφ : ∀ (R : Type) [CommRing R] [LinearOrder R], R ⊨ theoryT → R ⊨ φ) :
    theoryT ⊨ᵇ φ := by
  intro N v xs
  obtain rfl : v = default := Subsingleton.elim _ _
  obtain rfl : xs = default := Subsingleton.elim _ _
  let _ := commRingOfT N
  let _ := linearOrderOfT N
  have he := structure_eq_of_T N
  have hT : @Theory.Model Lor N (orderedRingStructure N) theoryT := he ▸ N.is_model
  have := hφ N hT
  change @BoundedFormula.Realize Lor N N.struc _ _ φ default default
  rw [he]
  exact this

end Bridge

/-! ### Discretely ordered rings with open induction -/

section Arithmetic

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- A commutative linearly ordered ring modelling `theoryT` is a strict ordered ring. -/
theorem isStrictOrderedRing_of_T (h : R ⊨ theoryT) : IsStrictOrderedRing R := by
  have hadd := (realize_addOrderAxiom R).1 (Theory.realize_sentence_of_mem theoryT addOrder_mem_theoryT)
  have hmul := (realize_mulOrderAxiom R).1 (Theory.realize_sentence_of_mem theoryT mulOrder_mem_theoryT)
  have h01 := (realize_zeroLtOneAxiom R).1
    (Theory.realize_sentence_of_mem theoryT zeroLtOne_mem_theoryT)
  have : IsOrderedAddMonoid R := ⟨fun a b hab c => hadd a b c hab, fun a b hab c => by
    simpa only [add_comm c] using hadd a b c hab⟩
  have : ZeroLEOneClass R := ⟨h01.le⟩
  have : Nontrivial R := ⟨⟨0, 1, h01.ne⟩⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb => hmul a b ⟨ha, hb⟩

theorem discrete_of_T (h : R ⊨ theoryT) : ∀ x : R, ¬ (0 < x ∧ x < 1) :=
  (realize_discretenessAxiom R).1 (Theory.realize_sentence_of_mem theoryT discreteness_mem_theoryT)

theorem cofinal_of_T (h : R ⊨ theoryT) : ∀ a : R, ∃ p, a < p ∧ 0 < p ∧ Prime p :=
  (realize_cofinalPrimeAxiom R).1 (Theory.realize_sentence_of_mem theoryT cofinalPrime_mem_theoryT)

variable [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
/-- A positive element is at least `1`. -/
lemma one_le_of_pos_T (hd : ∀ x : R, ¬ (0 < x ∧ x < 1)) {x : R} (hx : 0 < x) : 1 ≤ x :=
  le_of_not_gt fun h => hd x ⟨hx, h⟩

/-- An element strictly between `0` and a standard `n` is a standard integer below `n`. -/
lemma exists_nat_of_lt_T (hd : ∀ x : R, ¬ (0 < x ∧ x < 1)) :
    ∀ (n : ℕ) (z : R), 0 ≤ z → z < n → ∃ r : ℕ, r < n ∧ z = r := by
  intro n
  induction n with
  | zero => intro z hz hlt; exact absurd hlt (by simpa using hz)
  | succ n ih =>
    intro z hz hlt
    by_cases hzn : z < n
    · obtain ⟨r, hr, rfl⟩ := ih z hz hzn
      exact ⟨r, by omega, rfl⟩
    · push Not at hzn
      refine ⟨n, by omega, ?_⟩
      by_contra hne
      have hpos : 0 < z - n := sub_pos.2 (lt_of_le_of_ne hzn (Ne.symm hne))
      have hlt1 : z - n < 1 := by push_cast at hlt; linarith
      exact hd _ ⟨hpos, hlt1⟩

/-- The open formula `n * y ≤ x`, with `y` the induction variable and `x` the parameter. -/
def divFormula (n : ℕ) : Lor.Formula (Option (Fin 1)) :=
  (leSymb : Lor.Relations 2).formula₂
    (Functions.apply₂ (L := Lor) (.inl Ring.mulFunc) (numeralTerm n) (Term.var none))
    (Term.var (some 0))

lemma divFormula_isQF (n : ℕ) : (divFormula n).IsQF :=
  BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.rel _ _)

omit [IsStrictOrderedRing R] in
lemma realize_divFormula (n : ℕ) (y : R) (v : Fin 1 → R) :
    (divFormula n).Realize (fun i => i.elim y v) ↔ (n : R) * y ≤ v 0 := by
  rw [divFormula, Formula.realize_rel₂, relMap_leSymb]
  change (numeralTerm n : Lor.Term (Option (Fin 1))).realize (fun i => i.elim y v) * y ≤ v 0 ↔ _
  rw [realize_numeralTerm]

/-- **Division by a standard integer.** Every nonnegative element of a model of `theoryT` has a
remainder below each positive standard `n`. -/
theorem div_of_T (h : R ⊨ theoryT) {n : ℕ} (hn : 0 < n) {x : R} (hx : 0 ≤ x) :
    ∃ q : R, ∃ r : ℕ, r < n ∧ x = n * q + r := by
  have hd := discrete_of_T h
  by_contra hne
  push Not at hne
  have hind : R ⊨ inductionAxiom (divFormula n) :=
    Theory.realize_sentence_of_mem theoryT
      (openInduction_sub_theoryT ⟨1, divFormula n, divFormula_isQF n, rfl⟩)
  have hall := induction_of_realize hind (fun _ => x)
    ((realize_divFormula n 0 _).2 (by simpa using hx))
    (fun y hy hpy => by
      rw [realize_divFormula] at hpy ⊢
      by_contra hlt
      push Not at hlt
      have h0 : 0 ≤ x - n * y := sub_nonneg.2 hpy
      have h1 : x - n * y < n := by linarith
      obtain ⟨r, hr, hre⟩ := exists_nat_of_lt_T hd n _ h0 h1
      exact hne y r hr (by linarith))
  have hlast := (realize_divFormula n (x + 1) _).1 (hall (x + 1) (by linarith))
  have hn1 : (1 : R) ≤ n := by exact_mod_cast hn
  have : x + 1 ≤ (n : R) * (x + 1) := le_mul_of_one_le_left (by linarith) hn1
  change (n : R) * (x + 1) ≤ x at hlast
  linarith

/-- A positive prime divisible by a standard `ℓ ≥ 2` is at most `ℓ`. -/
theorem le_of_natCast_dvd_prime (hd : ∀ x : R, ¬ (0 < x ∧ x < 1)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : R}
    (hp : Prime p) (hpos : 0 < p) (hdvd : (ℓ : R) ∣ p) : p ≤ ℓ := by
  have hℓpos : (0 : R) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ2 : (2 : R) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨c, hc⟩ := hdvd
  rcases hp.dvd_or_dvd (show p ∣ (ℓ : R) * c from hc ▸ dvd_rfl) with h | h
  · obtain ⟨e, he⟩ := h
    have he0 : 0 < e := by
      by_contra hle
      push Not at hle
      have : p * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hle
      linarith
    have := one_le_of_pos_T hd he0
    nlinarith
  · obtain ⟨d, hd'⟩ := h
    have h1 : p * (1 - (ℓ : R) * d) = 0 := by
      have : p = p * ((ℓ : R) * d) := by
        calc p = (ℓ : R) * c := hc
          _ = (ℓ : R) * (p * d) := by rw [hd']
          _ = p * ((ℓ : R) * d) := by ring
      linear_combination this
    have h2 : (ℓ : R) * d = 1 := by
      have := (mul_eq_zero.1 h1).resolve_left hpos.ne'
      linarith
    have hd0 : 0 < d := by
      by_contra hle
      push Not at hle
      have : (ℓ : R) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hℓpos.le hle
      linarith
    have := one_le_of_pos_T hd hd0
    nlinarith

end Arithmetic

end

end Failing.FirstOrder
