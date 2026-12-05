module

public import Failing.PortImports

@[expose] public section

/-!
# The hyperreals are real closed (square roots and odd-degree roots)

Coordinatewise: a polynomial over `ℝ* = ℝ^ℕ / U` is a germ of real polynomials of the same degree.
-/

open Filter Polynomial Hyperreal

namespace Failing.Skel

/-- `ofSeq` as a ring homomorphism. -/
noncomputable def ofSeqHom : (ℕ → ℝ) →+* ℝ* := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)

lemma ofSeq_eq_coeRingHom (f : ℕ → ℝ) : ofSeq f = ofSeqHom f := rfl

lemma ofSeq_eq_zero {f : ℕ → ℝ} : ofSeq f = 0 ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = 0 :=
  Germ.coe_eq

lemma eventually_ne_of_ofSeq_ne {f : ℕ → ℝ} (h : ofSeq f ≠ 0) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≠ 0 :=
  Ultrafilter.eventually_not.2 (fun h' => h (ofSeq_eq_zero.2 h'))

/-- Square roots of nonnegative hyperreals. -/
theorem hyper_sqrt (x : ℝ*) (hx : 0 ≤ x) : ∃ y : ℝ*, y * y = x := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective x
  have h0 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 0 ≤ f n := by
    have : ofSeq (fun _ => (0 : ℝ)) ≤ ofSeq f := hx
    exact ofSeq_le_ofSeq.1 this
  refine ⟨ofSeq (fun n => Real.sqrt (f n)), ?_⟩
  rw [ofSeq_eq_coeRingHom, ofSeq_eq_coeRingHom, ← map_mul]
  exact Germ.coe_eq.2 (h0.mono fun n hn => by simp [Real.mul_self_sqrt hn])

-- Lean 4.35's Mathlib has the polynomial sign lemmas but no instance
-- `IsRealClosed ℝ`. Use the argument from Mathlib's later
-- `Mathlib.FieldTheory.IsRealClosed.Real` (Angus Joshi), adapted to negOnePow.
private theorem real_odd_isRoot {f : ℝ[X]} (hf : Odd f.natDegree) : ∃ x, f.IsRoot x := by
  wlog h : 0 ≤ f.leadingCoeff
  · simpa using this (f := -f) (by simpa) (by simp; linarith)
  by_contra! noRoot
  have hr : 0 < f.eval 0 :=
    f.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun x hx => (noRoot x hx).elim) h
  have hl := f.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
    (x := 0) (fun x hx => (noRoot x hx).elim) h
  rw [Int.negOnePow_odd] at hl
  · push_cast at hl
    linarith
  · exact_mod_cast hf

/-- Odd-degree polynomials over `ℝ*` have roots. -/
theorem hyper_odd_root (p : ℝ*[X]) (hp : Odd p.natDegree) : ∃ x : ℝ*, p.eval x = 0 := by
  set d := p.natDegree
  choose a ha using fun i => ofSeq_surjective (p.coeff i)
  set q : ℕ → ℝ[X] := fun n => ∑ i ∈ Finset.range (d + 1), C (a i n) * X ^ i
  have hqc : ∀ n i, (q n).coeff i = if i < d + 1 then a i n else 0 := by
    intro n i
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  have hlead : ofSeq (a d) ≠ 0 := by
    rw [ha d]; exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hp.pos)
  have hdeg : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (q n).natDegree = d := by
    refine (eventually_ne_of_ofSeq_ne hlead).mono fun n hn => ?_
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hqc, if_neg (by omega)]
    · rw [hqc]; simpa using hn
  have hroot : ∀ n, ∃ r : ℝ, (q n).natDegree = d → (q n).eval r = 0 := by
    intro n
    by_cases h : (q n).natDegree = d
    · obtain ⟨r, hr⟩ := real_odd_isRoot (f := q n) (h ▸ hp)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using hroot
  refine ⟨ofSeq r, ?_⟩
  rw [eval_eq_sum_range]
  have : ∑ i ∈ Finset.range (d + 1), p.coeff i * ofSeq r ^ i =
      ofSeq (fun n => (q n).eval (r n)) := by
    simp only [← ha, ofSeq_eq_coeRingHom, ← map_pow, ← map_mul, ← map_sum]
    congr 1
    funext n
    simp [q, eval_finsetSum, Finset.sum_apply]
  rw [this, ofSeq_eq_zero]
  exact hdeg.mono fun n hn => hr n hn

end Failing.Skel
