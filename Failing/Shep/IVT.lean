module

public import Failing.Skel.Hyper

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Shepherdson route, stage S1: polynomial sign structure in `ℝ*`

* `hyper_ivt`: a polynomial over `ℝ*` that is `≤ 0` at `a` and `≥ 0` at `b ≥ a` has a root in
  `[a, b]`. Proof coordinatewise: `p` is a germ of real polynomials, and the real intermediate
  value theorem applies in each coordinate.
* `hyper_ivt'`: the same with the signs reversed.
* `sign_const`: a polynomial with no root on `[a, b]` has the same strict sign at `a` and at `b`.
-/

open Filter Polynomial Hyperreal

namespace Failing.Skel

/-- A polynomial over `ℝ*`, evaluated at `ofSeq x`, is the germ of real evaluations. -/
lemma eval_ofSeq (p : ℝ*[X]) :
    ∃ q : ℕ → ℝ[X], ∀ x : ℕ → ℝ, p.eval (ofSeq x) = ofSeq (fun n => (q n).eval (x n)) := by
  set d := p.natDegree
  choose a ha using fun i => ofSeq_surjective (p.coeff i)
  refine ⟨fun n => ∑ i ∈ Finset.range (d + 1), C (a i n) * X ^ i, fun x => ?_⟩
  rw [eval_eq_sum_range]
  simp only [← ha, ofSeq_eq_coeRingHom, ← map_pow, ← map_mul, ← map_sum]
  congr 1
  funext n
  simp [eval_finsetSum, Finset.sum_apply, d]

/-- **Intermediate values for polynomials over `ℝ*`.** -/
theorem hyper_ivt (p : ℝ*[X]) {a b : ℝ*} (hab : a ≤ b) (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ p.eval c = 0 := by
  obtain ⟨q, hq⟩ := eval_ofSeq p
  obtain ⟨x, rfl⟩ := ofSeq_surjective a
  obtain ⟨y, rfl⟩ := ofSeq_surjective b
  rw [hq] at ha hb
  have hxy : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ≤ y n := ofSeq_le_ofSeq.1 hab
  have hx : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (q n).eval (x n) ≤ 0 :=
    ofSeq_le_ofSeq.1 (show ofSeq _ ≤ ofSeq (fun _ => (0 : ℝ)) from ha)
  have hy : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 0 ≤ (q n).eval (y n) :=
    ofSeq_le_ofSeq.1 (show ofSeq (fun _ => (0 : ℝ)) ≤ ofSeq _ from hb)
  have hroot : ∀ n, ∃ r : ℝ, (x n ≤ y n ∧ (q n).eval (x n) ≤ 0 ∧ 0 ≤ (q n).eval (y n)) →
      x n ≤ r ∧ r ≤ y n ∧ (q n).eval r = 0 := by
    intro n
    by_cases h : x n ≤ y n ∧ (q n).eval (x n) ≤ 0 ∧ 0 ≤ (q n).eval (y n)
    · obtain ⟨h1, h2, h3⟩ := h
      have := intermediate_value_Icc h1 (q n).continuous.continuousOn ⟨h2, h3⟩
      obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := this
      exact ⟨r, fun _ => ⟨hr1, hr2, hr⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using hroot
  have hall := (hxy.and (hx.and hy)).mono fun n hn => hr n hn
  refine ⟨ofSeq r, ofSeq_le_ofSeq.2 (hall.mono fun n hn => hn.1),
    ofSeq_le_ofSeq.2 (hall.mono fun n hn => hn.2.1), ?_⟩
  rw [hq, ofSeq_eq_zero]
  exact hall.mono fun n hn => hn.2.2

/-- Intermediate values, signs reversed. -/
theorem hyper_ivt' (p : ℝ*[X]) {a b : ℝ*} (hab : a ≤ b) (ha : 0 ≤ p.eval a) (hb : p.eval b ≤ 0) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ p.eval c = 0 := by
  obtain ⟨c, h1, h2, h3⟩ := hyper_ivt (-p) hab (by simpa using ha) (by simpa using hb)
  exact ⟨c, h1, h2, by simpa using h3⟩

/-- **Constant sign between roots.** With no root on `[a, b]`, `p` has the same strict sign at the
two ends. -/
theorem sign_const (p : ℝ*[X]) {a b : ℝ*} (hab : a ≤ b)
    (hno : ∀ c, a ≤ c → c ≤ b → p.eval c ≠ 0) :
    (0 < p.eval a ∧ 0 < p.eval b) ∨ (p.eval a < 0 ∧ p.eval b < 0) := by
  have ha0 := hno a le_rfl hab
  have hb0 := hno b hab le_rfl
  rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
  · exact Or.inr ⟨ha, hb⟩
  · obtain ⟨c, h1, h2, h3⟩ := hyper_ivt p hab ha.le hb.le
    exact absurd h3 (hno c h1 h2)
  · obtain ⟨c, h1, h2, h3⟩ := hyper_ivt' p hab ha.le hb.le
    exact absurd h3 (hno c h1 h2)
  · exact Or.inl ⟨ha, hb⟩

end Failing.Skel
