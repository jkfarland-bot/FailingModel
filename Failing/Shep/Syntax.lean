module

public import Failing.Shep.PidIOpen
public import Failing.Shep.UfdIOpen
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Complexity

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Shepherdson route, stage S4: open induction in first-order syntax

`Lor = Language.ring ⊕ Language.order`, the language of ordered rings in Mathlib's model theory.
A subring `M ⊆ ℝ*` carries its own `+, ·, -, 0, 1, ≤` (`strM`).

`iopen_syntactic`: if `M` is discretely ordered and has floors for roots of polynomials over it,
then for every quantifier-free `Lor`-formula `φ(x, ȳ)` (free variables `Option α`, with
`none` the induction variable) and every choice of parameters `ȳ ∈ M`,
`φ(0, ȳ) ∧ ∀ x ≥ 0, (φ(x, ȳ) → φ(x + 1, ȳ))` implies `∀ x ≥ 0, φ(x, ȳ)`.
This is the textbook axiom scheme IOpen, with the induction carried over the nonnegative part.

Proof: terms are polynomials in `x` over `M` (`term_poly`); a quantifier-free formula is then an
`OForm M` (`qf_oform`), and `open_induction` applies. Corollaries for the PID and UFD models.
-/

open Polynomial FirstOrder FirstOrder.Language

namespace Failing.Shep

/-- The language of ordered rings. -/
abbrev Lor : Language := Language.ring.sum Language.order

/-- The ordered-ring structure of a subring of `ℝ*`. -/
@[instance_reducible]
noncomputable def strM (M : Subring ℝ*) : Lor.Structure M :=
  @Language.sumStructure _ _ M (Ring.compatibleRingOfRing M).toStructure (orderStructure M)

variable {M : Subring ℝ*}

section

attribute [local instance] strM

/-- Valuation: the induction variable `none ↦ x`, parameters `some i ↦ v i`. -/
def val {α : Type} (v : α → M) (x : M) : Option α → M := fun o => Option.elim o x v

/-- Every term is a polynomial in the induction variable. -/
lemma term_poly {β : Type} (w : M → β → M)
    (hw : ∀ b, (∀ x, w x b = x) ∨ ∃ c, ∀ x, w x b = c) (t : Lor.Term β) :
    ∃ p : M[X], ∀ x, t.realize (w x) = p.eval x := by
  induction t with
  | var b =>
    rcases hw b with h | ⟨c, h⟩
    · exact ⟨X, fun x => by simp [Term.realize_var, h]⟩
    · exact ⟨Polynomial.C c, fun x => by simp [Term.realize_var, h]⟩
  | func f ts ih =>
    choose p hp using ih
    rcases f with g | g
    · cases g with
      | add => exact ⟨p 0 + p 1, fun x => by
          rw [eval_add, ← hp 0 x, ← hp 1 x]; rfl⟩
      | mul => exact ⟨p 0 * p 1, fun x => by
          rw [eval_mul, ← hp 0 x, ← hp 1 x]; rfl⟩
      | neg => exact ⟨-p 0, fun x => by
          rw [eval_neg, ← hp 0 x]; rfl⟩
      | zero => exact ⟨0, fun x => by rw [eval_zero]; rfl⟩
      | one => exact ⟨1, fun x => by rw [eval_one]; rfl⟩
    · exact g.elim

lemma ev (p : M[X]) (x : M) : (p.map M.subtype).eval (x : ℝ*) = ((p.eval x : M) : ℝ*) := by
  rw [eval_map]; exact eval₂_at_apply M.subtype x

/-- A quantifier-free formula is an `OForm`. -/
lemma qf_oform {β : Type} (w : M → β → M)
    (hw : ∀ b, (∀ x, w x b = x) ∨ ∃ c, ∀ x, w x b = c)
    {φ : Lor.BoundedFormula β 0} (hφ : φ.IsQF) :
    ∃ ψ : OForm M, ∀ x : M, ψ.Holds (x : ℝ*) ↔ φ.Realize (w x) default := by
  have hw' : ∀ b : β ⊕ Fin 0, (∀ x, Sum.elim (w x) default b = x) ∨
      ∃ c, ∀ x, Sum.elim (w x) default b = c := by
    rintro (b | i)
    · exact hw b
    · exact i.elim0
  induction hφ with
  | falsum =>
    exact ⟨.not (.eq 0), fun x => ⟨fun h => (h (by simp [OForm.Holds])).elim, fun h => False.elim h⟩⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨p, hp⟩ := term_poly _ hw' t₁
      obtain ⟨q, hq⟩ := term_poly _ hw' t₂
      refine ⟨.eq (p - q), fun x => ?_⟩
      rw [OForm.Holds, ev, BoundedFormula.realize_bdEqual, hp, hq, eval_sub]
      simp [sub_eq_zero]
    | rel R ts =>
      rcases R with R | R
      · exact R.elim
      · cases R
        obtain ⟨p, hp⟩ := term_poly _ hw' (ts 0)
        obtain ⟨q, hq⟩ := term_poly _ hw' (ts 1)
        refine ⟨.or (.lt (p - q)) (.eq (p - q)), fun x => ?_⟩
        change _ ↔ ((ts 0).realize (Sum.elim (w x) default) : M) ≤ (ts 1).realize (Sum.elim (w x) default)
        rw [hp, hq]
        simp only [OForm.Holds, ev, eval_sub]
        rw [le_iff_lt_or_eq]
        constructor
        · rintro (h | h)
          · left; exact sub_neg.1 (by exact_mod_cast h)
          · right; exact sub_eq_zero.1 (by exact_mod_cast h)
        · rintro (h | h)
          · left; exact_mod_cast sub_neg.2 h
          · right; rw [h, sub_self]; rfl
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁⟩ := ih₁
    obtain ⟨ψ₂, h₂⟩ := ih₂
    refine ⟨.or (.not ψ₁) ψ₂, fun x => ?_⟩
    rw [BoundedFormula.realize_imp, ← h₁, ← h₂]
    simp only [OForm.Holds]
    tauto

/-- **IOpen in first-order syntax.** -/
theorem iopen_syntactic (hD : Discrete M) (hF : RootFloors M) {α : Type}
    (φ : Lor.Formula (Option α)) (hφ : φ.IsQF) (v : α → M)
    (h0 : φ.Realize (val v 0))
    (hstep : ∀ x : M, 0 ≤ x → φ.Realize (val v x) → φ.Realize (val v (x + 1))) :
    ∀ x : M, 0 ≤ x → φ.Realize (val v x) := by
  have hw : ∀ b : Option α, (∀ x, val v x b = x) ∨ ∃ c, ∀ x, val v x b = c := by
    rintro (_ | i)
    · exact Or.inl fun _ => rfl
    · exact Or.inr ⟨v i, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := qf_oform (val v) hw hφ
  have key := open_induction hD hF ψ (by simpa using (hψ 0).2 h0) (by
    rintro y hy hy0 hψy
    have h1 : φ.Realize (val v ⟨y, hy⟩) := (hψ ⟨y, hy⟩).1 hψy
    have h2 := (hψ ((⟨y, hy⟩ : M) + 1)).2 (hstep ⟨y, hy⟩ (by exact_mod_cast hy0) h1)
    simpa using h2)
  intro x hx
  exact (hψ x).1 (key x x.2 (by exact_mod_cast hx))

/-- The PID model satisfies IOpen (first-order form). -/
theorem pid_model_IOpen {α : Type} (φ : Lor.Formula (Option α)) (hφ : φ.IsQF) (v : α → Mω)
    (h0 : φ.Realize (val v 0))
    (hstep : ∀ x : Mω, 0 ≤ x → φ.Realize (val v x) → φ.Realize (val v (x + 1))) :
    ∀ x : Mω, 0 ≤ x → φ.Realize (val v x) :=
  iopen_syntactic discrete_Mω rootFloors_Mω φ hφ v h0 hstep

/-- The UFD model satisfies IOpen (first-order form). -/
theorem ufd_model_IOpen {α : Type} (φ : Lor.Formula (Option α)) (hφ : φ.IsQF) (v : α → Mu)
    (h0 : φ.Realize (val v 0))
    (hstep : ∀ x : Mu, 0 ≤ x → φ.Realize (val v x) → φ.Realize (val v (x + 1))) :
    ∀ x : Mu, 0 ≤ x → φ.Realize (val v x) :=
  iopen_syntactic discrete_Mu rootFloors_Mu φ hφ v h0 hstep

end

end Failing.Shep
