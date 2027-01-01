module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Lemma D (diagonal reduction, v22A SK-E3 `skunk/K-e/SK-E3/SITTING3.md`)

For `F ∈ ℤ[x, u]` and `y = x + k`: `y ∣ F(x, u) - F(-k, u)`, so `F(x, u) ≡ F(-k, u) (mod y)`.

* `dvd_eval_sub_eval`: in any commutative ring, if `d ∣ v i - w i` for every variable `i`, then
  `d ∣ F(v) - F(w)` for every `F ∈ R[x⃗]`.
* `lemmaD`: `(x + k) ∣ F(x, u) - F(-k, u)` for `F : MvPolynomial (Fin 2) ℤ` (variables `![x, u]`).
* `lemmaD_filter`: hence `∃u ∈ [0, y): y ∣ F(x, u)` iff `∃u ∈ [0, y): y ∣ F(-k, u)` for `y = x + k`.
* `lemmaD_poly`: the identity form in `R[X][U]`: `C (X - C a) ∣ F - F(a, U)` (coefficientwise
  `X - a ∣ c(X) - c(a)`); with `a = -k` this is `X + k ∣ F(X, U) - F(-k, U)` in `ℤ[X][U]`.
-/

namespace Failing.Recipes

section MvPoly

open MvPolynomial

/-- Values at componentwise congruent points are congruent. -/
theorem dvd_eval_sub_eval {σ R : Type*} [CommRing R] (F : MvPolynomial σ R) (d : R) (v w : σ → R)
    (h : ∀ i, d ∣ v i - w i) : d ∣ eval v F - eval w F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    rw [map_add, map_add,
      show eval v f + eval v g - (eval w f + eval w g) =
        (eval v f - eval w f) + (eval v g - eval w g) by ring]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, eval_X, eval_X,
      show eval v f * v i - eval w f * w i = (eval v f - eval w f) * v i + eval w f * (v i - w i)
        by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (h i) _)

/-- **Lemma D.** `(x + k) ∣ F(x, u) - F(-k, u)` for every `F ∈ ℤ[x, u]`. -/
theorem lemmaD (F : MvPolynomial (Fin 2) ℤ) (x k u : ℤ) :
    (x + k) ∣ eval ![x, u] F - eval ![-k, u] F :=
  dvd_eval_sub_eval F _ _ _ (by intro i; fin_cases i <;> simp)

/-- **Lemma D, filter form.** For `y = x + k` the `x`-dependent filter `∃u < y, y ∣ F(x, u)` is the
fixed filter `∃u < y, y ∣ F(-k, u)`. -/
theorem lemmaD_filter (F : MvPolynomial (Fin 2) ℤ) (x k : ℤ) :
    (∃ u, 0 ≤ u ∧ u < x + k ∧ (x + k) ∣ eval ![x, u] F) ↔
      (∃ u, 0 ≤ u ∧ u < x + k ∧ (x + k) ∣ eval ![-k, u] F) := by
  constructor
  · rintro ⟨u, h0, h1, h2⟩
    exact ⟨u, h0, h1, (dvd_iff_dvd_of_dvd_sub (lemmaD F x k u)).mp h2⟩
  · rintro ⟨u, h0, h1, h2⟩
    exact ⟨u, h0, h1, (dvd_iff_dvd_of_dvd_sub (lemmaD F x k u)).mpr h2⟩

end MvPoly

section Poly

open Polynomial

/-- **Lemma D, identity form in `R[X][U]`.** `X - a` divides `F(X, U) - F(a, U)` (as an element of
`R[X][U]`, the outer variable being `U`). -/
theorem lemmaD_poly {R : Type*} [CommRing R] (F : Polynomial (Polynomial R)) (a : R) :
    C (X - C a) ∣ F - (F.map (evalRingHom a)).map C := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_sub, coeff_map, coeff_map, coe_evalRingHom]
  exact X_sub_C_dvd_sub_C_eval

/-- `lemmaD_poly` at `a = -k` over `ℤ`: `X + k ∣ F(X, U) - F(-k, U)` in `ℤ[X][U]`. -/
theorem lemmaD_poly_int (F : Polynomial (Polynomial ℤ)) (k : ℤ) :
    C (X + C k) ∣ F - (F.map (evalRingHom (-k))).map C := by
  simpa [map_neg, sub_neg_eq_add] using lemmaD_poly F (-k)

end Poly

end Failing.Recipes
