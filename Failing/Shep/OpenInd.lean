module

public import Failing.Shep.IVT

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Shepherdson route, stage S3: open induction for an integer part inside `ℝ*`

`M ⊆ ℝ*` is a subring that is discretely ordered, and every root in `ℝ*` of a nonzero polynomial
over `M` has an `M`-floor (stage S2 supplies this for our models: such roots lie in `K`, and `M`
is an integer part of `K`). Then `M` satisfies induction for every open formula in one variable
with parameters in `M` (`open_induction`).

Open formulas are Boolean combinations of `p(x) = 0` and `p(x) < 0` with `p ∈ M[x]`; this is
what a quantifier-free formula of the language of ordered rings becomes once its parameters are
fixed. The link to first-order syntax is stage S4.

Proof. The truth value of `φ` is constant on any interval free of the roots `Z φ` of its atoms
(`holds_iff_of_no_root`, from `sign_const`). Let `C` be the floors of the points of `Z φ`. Between
consecutive points of `C`, the induction step and constancy carry `φ` forward (`gap`); an
induction over the finite set `C` (`Finset.induction_on_max`) finishes.
-/

open Polynomial

namespace Failing.Shep

/-- One-variable open formulas with coefficients in `M`. -/
inductive OForm (M : Subring ℝ*) : Type
  | eq : M[X] → OForm M
  | lt : M[X] → OForm M
  | not : OForm M → OForm M
  | and : OForm M → OForm M → OForm M
  | or : OForm M → OForm M → OForm M

variable {M : Subring ℝ*}

namespace OForm

/-- Truth at `x ∈ ℝ*`. -/
def Holds : OForm M → ℝ* → Prop
  | eq p, x => (p.map M.subtype).eval x = 0
  | lt p, x => (p.map M.subtype).eval x < 0
  | not φ, x => ¬ φ.Holds x
  | and φ ψ, x => φ.Holds x ∧ ψ.Holds x
  | or φ ψ, x => φ.Holds x ∨ ψ.Holds x

open Classical in
/-- The roots of the atoms. -/
noncomputable def Z : OForm M → Finset ℝ*
  | eq p => (p.map M.subtype).roots.toFinset
  | lt p => (p.map M.subtype).roots.toFinset
  | not φ => φ.Z
  | and φ ψ => φ.Z ∪ ψ.Z
  | or φ ψ => φ.Z ∪ ψ.Z

/-- Away from its roots, an atom's truth value is constant. -/
lemma atom_const (p : ℝ*[X]) {x y : ℝ*} (hxy : x ≤ y)
    (hno : ∀ z ∈ p.roots.toFinset, ¬ (x ≤ z ∧ z ≤ y)) :
    (p.eval x = 0 ↔ p.eval y = 0) ∧ (p.eval x < 0 ↔ p.eval y < 0) := by
  by_cases hp : p = 0
  · subst hp; simp
  have hno' : ∀ c, x ≤ c → c ≤ y → p.eval c ≠ 0 := fun c h1 h2 h0 =>
    hno c (Multiset.mem_toFinset.2 ((mem_roots hp).2 h0)) ⟨h1, h2⟩
  rcases Failing.Skel.sign_const p hxy hno' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨fun h => absurd h h1.ne', fun h => absurd h h2.ne'⟩,
      ⟨fun h => absurd h (not_lt.2 h1.le), fun h => absurd h (not_lt.2 h2.le)⟩⟩
  · exact ⟨⟨fun h => absurd h h1.ne, fun h => absurd h h2.ne⟩, ⟨fun _ => h2, fun _ => h1⟩⟩

lemma holds_iff_of_no_root (φ : OForm M) {x y : ℝ*} (hxy : x ≤ y)
    (hno : ∀ z ∈ φ.Z, ¬ (x ≤ z ∧ z ≤ y)) : φ.Holds x ↔ φ.Holds y := by
  induction φ with
  | eq p => exact (atom_const _ hxy hno).1
  | lt p => exact (atom_const _ hxy hno).2
  | not φ ih => exact not_congr (ih hno)
  | and φ ψ ih1 ih2 =>
    exact and_congr (ih1 fun z hz => hno z (Finset.mem_union_left _ hz))
      (ih2 fun z hz => hno z (Finset.mem_union_right _ hz))
  | or φ ψ ih1 ih2 =>
    exact or_congr (ih1 fun z hz => hno z (Finset.mem_union_left _ hz))
      (ih2 fun z hz => hno z (Finset.mem_union_right _ hz))

lemma mem_Z_root (φ : OForm M) {z : ℝ*} (hz : z ∈ φ.Z) :
    ∃ p : M[X], p ≠ 0 ∧ (p.map M.subtype).eval z = 0 := by
  have key : ∀ p : M[X], z ∈ (p.map M.subtype).roots.toFinset →
      ∃ p : M[X], p ≠ 0 ∧ (p.map M.subtype).eval z = 0 := by
    intro p hp
    rw [Multiset.mem_toFinset] at hp
    have hp0 : p.map M.subtype ≠ 0 := fun h => by rw [h, roots_zero] at hp; simp at hp
    exact ⟨p, fun h => hp0 (by rw [h, Polynomial.map_zero]), (mem_roots hp0).1 hp⟩
  induction φ with
  | eq p => exact key p hz
  | lt p => exact key p hz
  | not φ ih => exact ih hz
  | and φ ψ ih1 ih2 => rcases Finset.mem_union.1 hz with h | h; exacts [ih1 h, ih2 h]
  | or φ ψ ih1 ih2 => rcases Finset.mem_union.1 hz with h | h; exacts [ih1 h, ih2 h]

end OForm

/-- `M` is discretely ordered. -/
def Discrete (M : Subring ℝ*) : Prop := ∀ m ∈ M, ¬ (0 < m ∧ m < 1)

/-- Roots of nonzero polynomials over `M` have `M`-floors. -/
def RootFloors (M : Subring ℝ*) : Prop :=
  ∀ z : ℝ*, (∃ p : M[X], p ≠ 0 ∧ (p.map M.subtype).eval z = 0) →
    ∃ m ∈ M, m ≤ z ∧ z < m + 1

lemma succ_le (hD : Discrete M) {m y : ℝ*} (hm : m ∈ M) (hy : y ∈ M) (h : m < y) : m + 1 ≤ y := by
  by_contra h1
  exact hD (y - m) (sub_mem hy hm) ⟨by linarith, by linarith⟩

open Classical in
/-- A floor of `z`, when there is one. -/
noncomputable def flr (z : ℝ*) : ℝ* :=
  if h : ∃ m ∈ M, m ≤ z ∧ z < m + 1 then h.choose else 0

lemma flr_mem (z : ℝ*) : flr (M := M) z ∈ M := by
  unfold flr; split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

lemma flr_spec {z : ℝ*} (h : ∃ m ∈ M, m ≤ z ∧ z < m + 1) :
    flr (M := M) z ≤ z ∧ z < flr (M := M) z + 1 := by
  unfold flr; rw [dif_pos h]; exact h.choose_spec.2

/-- **Open induction** for an integer part inside `ℝ*`. -/
theorem open_induction (hD : Discrete M) (hF : RootFloors M) (φ : OForm M)
    (h0 : φ.Holds 0) (hstep : ∀ x ∈ M, 0 ≤ x → φ.Holds x → φ.Holds (x + 1)) :
    ∀ x ∈ M, 0 ≤ x → φ.Holds x := by
  classical
  set C : Finset ℝ* := φ.Z.image (flr (M := M))
  have hCM : ∀ c ∈ C, c ∈ M := by
    intro c hc; obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc; exact flr_mem z
  -- the gap step
  have gap : ∀ m ∈ M, ∀ y ∈ M, 0 ≤ m → m ≤ y → φ.Holds m →
      (∀ c ∈ C, m < c → c ≤ y → False) → φ.Holds y := by
    intro m hm y hy hm0 hmy hφ hC
    rcases eq_or_lt_of_le hmy with rfl | hlt
    · exact hφ
    have h1 := succ_le hD hm hy hlt
    have hφ1 := hstep m hm hm0 hφ
    refine (φ.holds_iff_of_no_root h1 fun z hz hzr => ?_).1 hφ1
    obtain ⟨hf1, hf2⟩ := flr_spec (hF z (φ.mem_Z_root hz))
    exact hC _ (Finset.mem_image_of_mem _ hz) (by linarith [hzr.1]) (hf1.trans hzr.2)
  -- induction over the finite set of floors
  have key : ∀ T : Finset ℝ*, T ⊆ C → ∀ y ∈ M, 0 ≤ y →
      (∀ c ∈ C, 0 < c → c ≤ y → c ∈ T) → φ.Holds y := by
    intro T
    induction T using Finset.induction_on_max with
    | empty =>
      intro _ y hy hy0 hT
      exact gap 0 (zero_mem _) y hy le_rfl hy0 h0 fun c hc h1 h2 => by
        simpa using hT c hc h1 h2
    | insert a s hs ih =>
      intro hT y hy hy0 hTy
      have hs' : s ⊆ C := (Finset.subset_insert _ _).trans hT
      by_cases ha : 0 < a ∧ a ≤ y
      · have haM := hCM a (hT (Finset.mem_insert_self _ _))
        have ha1 : (1 : ℝ*) ≤ a := by
          simpa using succ_le hD (zero_mem _) haM ha.1
        have hφa1 : φ.Holds (a - 1) := by
          refine ih hs' (a - 1) (sub_mem haM (one_mem _)) (by linarith) fun c hc h1 h2 => ?_
          rcases Finset.mem_insert.1 (hTy c hc h1 (by linarith)) with rfl | h
          · linarith
          · exact h
        have hφa : φ.Holds a := by
          have := hstep (a - 1) (sub_mem haM (one_mem _)) (by linarith) hφa1
          simpa using this
        refine gap a haM y hy (by linarith) ha.2 hφa fun c hc h1 h2 => ?_
        rcases Finset.mem_insert.1 (hTy c hc (by linarith) h2) with rfl | h
        · exact lt_irrefl _ h1
        · exact absurd (hs c h) (not_lt.2 h1.le)
      · refine ih hs' y hy hy0 fun c hc h1 h2 => ?_
        rcases Finset.mem_insert.1 (hTy c hc h1 h2) with rfl | h
        · exact absurd ⟨h1, h2⟩ ha
        · exact h
  intro x hx hx0
  exact key C subset_rfl x hx hx0 fun c hc _ _ => hc

end Failing.Shep
