module

public import Mathlib

@[expose] public section

/-!
# The algebraic core of Theorem C (Lemma S)

Ford's sharpness construction reduces the divisor conditions of `R(ν)` and `H(α)` to linear systems
whose product solutions `e_ρ = ∏ f(ρ_j)` collapse to the power series `e^{±F}`, `F = ∑ f(d) z^d`.
Lemma S chooses `F = log P` with `P(z) = ∏_{ζ ∈ G} (1 - ζ z)` for a conjugation-closed set `G` of
`n`-th roots of unity (`n = M + 1`), so that `e^F = P` is a polynomial of degree `a = |G|` and
`e^{-F} = 1/P` agrees with the complementary product `S` below degree `n`.

Here `e^F` is `(exp ℂ).subst F`, Mathlib's substitution of `F` into the exponential series.
-/

open Finset

namespace Failing.Ford.Sharp

noncomputable section

/-- `Q_T(z) = ∏_{ζ ∈ T} (1 - ζ z)` as a power series. -/
def Q (T : Finset ℂ) : PowerSeries ℂ := ∏ ζ ∈ T, (1 - PowerSeries.C ζ * PowerSeries.X)

/-- `f(d) = -d⁻¹ ∑_{ζ ∈ G} ζ^d`, the coefficients of `F = log P`. -/
def fS (G : Finset ℂ) (d : ℕ) : ℂ := if d = 0 then 0 else -((d : ℂ)⁻¹ * ∑ ζ ∈ G, ζ ^ d)

/-- `F(z) = ∑_d f(d) z^d`. -/
def FS (G : Finset ℂ) : PowerSeries ℂ := PowerSeries.mk (fS G)

/-- The geometric series `∑_{k ≥ 0} ζ^{k+1} z^k = ζ / (1 - ζ z)`. -/
def geom (ζ : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => ζ ^ (k + 1)

theorem coeff_one_sub_mul (w : ℂ) (A : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff (m + 1) ((1 - PowerSeries.C w * PowerSeries.X) * A) =
      PowerSeries.coeff (m + 1) A - w * PowerSeries.coeff m A := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

theorem coeff_zero_one_sub_mul (w : ℂ) (A : PowerSeries ℂ) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C w * PowerSeries.X) * A) = PowerSeries.coeff 0 A := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    mul_zero, sub_zero]

theorem geom_mul (ζ : ℂ) : geom ζ * (1 - PowerSeries.C ζ * PowerSeries.X) = PowerSeries.C ζ := by
  rw [mul_comm]
  ext m
  rcases m with _ | m
  · rw [coeff_zero_one_sub_mul]; simp [geom]
  · rw [coeff_one_sub_mul]; simp [geom]; ring

theorem constantCoeff_Q (T : Finset ℂ) : PowerSeries.constantCoeff (Q T) = 1 := by
  unfold Q; rw [map_prod]; simp

/-- The coefficients of `Q_T` at and above `|T|`, and just below `|T|`. -/
theorem coeff_Q (T : Finset ℂ) (hT : ∀ ζ ∈ T, ζ ≠ 0) :
    (∀ m, T.card < m → PowerSeries.coeff m (Q T) = 0) ∧
    PowerSeries.coeff T.card (Q T) = ∏ ζ ∈ T, (-ζ) ∧
    (T.Nonempty → PowerSeries.coeff (T.card - 1) (Q T) = (∏ ζ ∈ T, (-ζ)) * -∑ ζ ∈ T, ζ⁻¹) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm => ?_, ?_, fun h => absurd h (by simp)⟩
    · simp only [Q, prod_empty]
      rw [PowerSeries.coeff_one, ite_eq_right (by simp at hm; omega)]
    · simp [Q]
  | insert w T hw ih =>
    have hT' : ∀ ζ ∈ T, ζ ≠ 0 := fun ζ hζ => hT ζ (mem_insert_of_mem hζ)
    have hw0 : w ≠ 0 := hT w (mem_insert_self w T)
    obtain ⟨h1, h2, h3⟩ := ih hT'
    have hQ : Q (insert w T) = (1 - PowerSeries.C w * PowerSeries.X) * Q T := by
      unfold Q; rw [prod_insert hw]
    rw [card_insert_of_notMem hw, hQ, prod_insert hw, sum_insert hw]
    refine ⟨fun m hm => ?_, ?_, fun _ => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [coeff_one_sub_mul, h1 (m + 1) (by omega), h1 m (by omega)]; ring
    · rw [coeff_one_sub_mul, h1 (T.card + 1) (by omega), h2]; ring
    · rw [Nat.add_sub_cancel]
      rcases T.eq_empty_or_nonempty with rfl | hne
      · simp [Q, hw0]
      · obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by
          have := hne.card_pos; omega⟩
        rw [hk, coeff_one_sub_mul, ← hk, h2]
        rw [show k = T.card - 1 by omega, h3 hne]
        field_simp
        ring

/-- `Q_T' = (-∑_{ζ ∈ T} geom ζ) Q_T`: the logarithmic derivative of `Q_T`. -/
theorem derivative_Q (T : Finset ℂ) :
    PowerSeries.derivative (Q T) = (-∑ ζ ∈ T, geom ζ) * Q T := by
  induction T using Finset.induction_on with
  | empty => simp [Q]
  | insert w T hw ih =>
    have hQ : Q (insert w T) = (1 - PowerSeries.C w * PowerSeries.X) * Q T := by
      unfold Q; rw [prod_insert hw]
    rw [hQ, Derivation.leibniz, ih, sum_insert hw, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_C_mul_X, smul_eq_mul, smul_eq_mul]
    have hg := geom_mul w
    linear_combination (Q T) * hg

theorem derivative_FS (G : Finset ℂ) :
    PowerSeries.derivative (FS G) = -∑ ζ ∈ G, geom ζ := by
  ext k
  rw [PowerSeries.coeff_derivative, map_neg, map_sum]
  simp only [FS, geom, PowerSeries.coeff_mk, fS, Nat.succ_ne_zero, ite_false]
  push_cast
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

theorem constantCoeff_FS (G : Finset ℂ) : PowerSeries.constantCoeff (FS G) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [FS, fS]

/-- **Uniqueness for `E' = F' E`.** If `F(0) = 0`, `E(0) = 1` and `E' = F' E`, then `E = e^F`. -/
theorem exp_subst_eq_of_ode (F E : PowerSeries ℂ) (hF : PowerSeries.constantCoeff F = 0)
    (hE0 : PowerSeries.constantCoeff E = 1)
    (hE : PowerSeries.derivative E = PowerSeries.derivative F * E) :
    (PowerSeries.exp ℂ).subst F = E := by
  set Y := (PowerSeries.exp ℂ).subst F with hYdef
  have hsub : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF
  have hY0 : PowerSeries.constantCoeff Y = 1 := by
    have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := ℂ) hF (PowerSeries.exp ℂ)
    simp at this
    exact this
  have hY : PowerSeries.derivative Y = PowerSeries.derivative F * Y := by
    rw [hYdef, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, mul_comm]
  have hYinv : Y⁻¹ * Y = 1 := PowerSeries.inv_mul_cancel _ (by rw [hY0]; exact one_ne_zero)
  have hkey : E * Y⁻¹ = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, PowerSeries.derivative_inv', hE, PowerSeries.derivative_one,
        smul_eq_mul, smul_eq_mul, hY]
      linear_combination (-(E * Y⁻¹ * PowerSeries.derivative F)) * hYinv
    · rw [map_mul, PowerSeries.constantCoeff_inv, hE0, hY0]; simp
  calc Y = (E * Y⁻¹) * Y := by rw [hkey, one_mul]
    _ = E * (Y⁻¹ * Y) := by ring
    _ = E := by rw [hYinv, mul_one]

/-- `e^F = P`. -/
theorem exp_FS (G : Finset ℂ) : (PowerSeries.exp ℂ).subst (FS G) = Q G :=
  exp_subst_eq_of_ode _ _ (constantCoeff_FS G) (constantCoeff_Q G) (by
    rw [derivative_Q, derivative_FS])

/-- `e^{-F} = 1 / P`. -/
theorem exp_neg_FS (G : Finset ℂ) : (PowerSeries.exp ℂ).subst (-FS G) = (Q G)⁻¹ := by
  have hQinv : (Q G)⁻¹ * Q G = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_Q]; exact one_ne_zero)
  refine exp_subst_eq_of_ode _ _ (by rw [map_neg, constantCoeff_FS, neg_zero]) ?_ ?_
  · rw [PowerSeries.constantCoeff_inv, constantCoeff_Q, inv_one]
  · rw [PowerSeries.derivative_inv', derivative_Q, map_neg, derivative_FS]
    linear_combination ((∑ ζ ∈ G, geom ζ) * (Q G)⁻¹) * hQinv

/-! ### Roots of unity -/

open ComplexConjugate

/-- The `n`-th roots of unity in `ℂ`. -/
abbrev Rt (n : ℕ) : Finset ℂ := Polynomial.nthRootsFinset n (1 : ℂ)

theorem mem_Rt {n : ℕ} (hn : 0 < n) {ζ : ℂ} : ζ ∈ Rt n ↔ ζ ^ n = 1 :=
  Polynomial.mem_nthRootsFinset hn 1

theorem card_Rt {n : ℕ} (hn : 0 < n) : (Rt n).card = n :=
  (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

theorem ne_zero_of_pow_eq_one {n : ℕ} (hn : 0 < n) {ζ : ℂ} (h : ζ ^ n = 1) : ζ ≠ 0 := by
  rintro rfl; rw [zero_pow hn.ne'] at h; exact zero_ne_one h

theorem inv_eq_conj_of_pow {n : ℕ} (hn : 0 < n) {ζ : ℂ} (h : ζ ^ n = 1) : ζ⁻¹ = conj ζ :=
  Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h hn.ne')

/-- The polynomial identity `∏_{ζ^n = 1} (1 - ζ X) = 1 - X^n`. -/
theorem prod_Rt_poly {n : ℕ} (hn : 0 < n) :
    ∏ ζ ∈ Rt n, (1 - Polynomial.C ζ * Polynomial.X) = 1 - Polynomial.X ^ n := by
  have hprim := Complex.isPrimitiveRoot_exp n hn.ne'
  have hX := Polynomial.X_pow_sub_one_eq_prod hn hprim
  have hnz : ∀ ζ ∈ Rt n, ζ ≠ 0 := fun ζ hζ => ne_zero_of_pow_eq_one hn ((mem_Rt hn).mp hζ)
  have h1 : ∏ ζ ∈ Rt n, (1 - Polynomial.C ζ * Polynomial.X) =
      ∏ ζ ∈ Rt n, (1 - Polynomial.C ζ⁻¹ * Polynomial.X) := by
    refine prod_nbij' (fun ζ => ζ⁻¹) (fun ζ => ζ⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro ζ hζ; simp only [mem_Rt hn] at hζ ⊢; rw [inv_pow, hζ, inv_one]
    · intro ζ hζ; simp only [mem_Rt hn] at hζ ⊢; rw [inv_pow, hζ, inv_one]
    · intro ζ _; simp
    · intro ζ _; simp
    · intro ζ _; simp
  have h2 : ∀ ζ ∈ Rt n, (1 - Polynomial.C ζ⁻¹ * Polynomial.X) =
      Polynomial.C (-ζ⁻¹) * (Polynomial.X - Polynomial.C ζ) := by
    intro ζ hζ
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ (hnz ζ hζ), map_neg, map_neg,
      map_one]
    ring
  set c := ∏ ζ ∈ Rt n, (-ζ⁻¹)
  have key : ∏ ζ ∈ Rt n, (1 - Polynomial.C ζ * Polynomial.X) =
      Polynomial.C c * (Polynomial.X ^ n - 1) := by
    rw [h1, prod_congr rfl h2, prod_mul_distrib, ← map_prod, ← hX]
  have hc : c = -1 := by
    have e := congrArg (Polynomial.eval 0) key
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero, prod_const_one,
      Polynomial.eval_pow, zero_pow hn.ne', zero_sub] at e
    linear_combination e
  rw [key, hc]; simp

/-- `Q_{μ_n} = 1 - X^n` as a power series. -/
theorem Q_Rt {n : ℕ} (hn : 0 < n) : Q (Rt n) = 1 - PowerSeries.X ^ n := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) (prod_Rt_poly hn)
  rw [map_prod, map_sub, map_one, map_pow] at h
  have hX : Polynomial.coeToPowerSeries.ringHom (R := ℂ) Polynomial.X = PowerSeries.X :=
    Polynomial.coe_X
  rw [hX] at h
  rw [← h]
  unfold Q
  refine prod_congr rfl fun ζ _ => ?_
  rw [map_sub, map_one, map_mul, hX]
  congr 2
  exact (Polynomial.coe_C ζ).symm

theorem sum_inv_Rt {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ) :
    ∑ ζ ∈ Rt n, f ζ⁻¹ = ∑ ζ ∈ Rt n, f ζ := by
  refine sum_nbij' (fun ζ => ζ⁻¹) (fun ζ => ζ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro ζ hζ; simp only [mem_Rt hn] at hζ ⊢; rw [inv_pow, hζ, inv_one]
  · intro ζ hζ; simp only [mem_Rt hn] at hζ ⊢; rw [inv_pow, hζ, inv_one]
  · intro ζ _; simp
  · intro ζ _; simp
  · intro ζ _; rfl

/-- The `n`-th roots of unity sum to `0` for `n ≥ 2`. -/
theorem sum_Rt {n : ℕ} (hn : 2 ≤ n) : ∑ ζ ∈ Rt n, ζ = 0 := by
  have hn0 : 0 < n := by omega
  have hnz : ∀ ζ ∈ Rt n, ζ ≠ 0 := fun ζ hζ => ne_zero_of_pow_eq_one hn0 ((mem_Rt hn0).mp hζ)
  have hne : (Rt n).Nonempty := card_pos.mp (by rw [card_Rt hn0]; omega)
  obtain ⟨-, -, h3⟩ := coeff_Q (Rt n) hnz
  have h := h3 hne
  rw [Q_Rt hn0, card_Rt hn0, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_zero] at h
  have hp : ∏ ζ ∈ Rt n, (-ζ) ≠ 0 := prod_ne_zero_iff.mpr fun ζ hζ => neg_ne_zero.mpr (hnz ζ hζ)
  have hs : ∑ ζ ∈ Rt n, ζ⁻¹ = 0 := by
    have := h.symm
    rw [mul_neg, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hp
  rwa [sum_inv_Rt hn0 (fun z => z)] at hs

/-! ### Lemma S -/

/-- The coefficient `c_N = [z^N] e^F · [z^{M-N}] e^{-F}` with `M = n - 1`. -/
def cN (G : Finset ℂ) (n N : ℕ) : ℂ :=
  PowerSeries.coeff N ((PowerSeries.exp ℂ).subst (FS G)) *
    PowerSeries.coeff (n - 1 - N) ((PowerSeries.exp ℂ).subst (-FS G))

/-- **Lemma S.** Let `n = M + 1 ≥ 2` and let `G` be a set of `a` roots of `ζ^n = 1`, closed under
complex conjugation, with `∑_{ζ ∈ G} ζ ≠ 0` and `1 ≤ a < n`. With `F = log ∏_{ζ ∈ G} (1 - ζ z)`,
i.e. `f(d) = -d⁻¹ ∑_{ζ ∈ G} ζ^d`, and `S = ∏_{ζ^n = 1, ζ ∉ G} (1 - ζ z)`:
* every `f(d)` is real;
* (i) `[z^m] e^F = 0` for `m > a`;
* (ii) `[z^m] e^{-F} = [z^m] S` for `m < n`, hence `[z^m] e^{-F} = 0` for `n - a < m < n`;
* (iii) `c_N = 0` for `N ≤ M`, `N ∉ {a - 1, a}`, and `c_a = -c_{a-1} ≠ 0`. -/
theorem lemmaS (n : ℕ) (hn : 2 ≤ n) (G : Finset ℂ) (hGR : ∀ ζ ∈ G, ζ ^ n = 1)
    (hconj : ∀ ζ ∈ G, conj ζ ∈ G) (hsum : ∑ ζ ∈ G, ζ ≠ 0) (ha1 : 1 ≤ G.card)
    (han : G.card < n) :
    (∀ d, conj (fS G d) = fS G d) ∧
    (∀ m, G.card < m → PowerSeries.coeff m ((PowerSeries.exp ℂ).subst (FS G)) = 0) ∧
    (∀ m, m < n → PowerSeries.coeff m ((PowerSeries.exp ℂ).subst (-FS G)) =
      PowerSeries.coeff m (Q (Rt n \ G))) ∧
    (∀ m, n - G.card < m → m < n → PowerSeries.coeff m ((PowerSeries.exp ℂ).subst (-FS G)) = 0) ∧
    (∀ N, N ≤ n - 1 → N ≠ G.card - 1 → N ≠ G.card → cN G n N = 0) ∧
    cN G n G.card = -cN G n (G.card - 1) ∧ cN G n G.card ≠ 0 := by
  have hn0 : 0 < n := by omega
  have hGsub : G ⊆ Rt n := fun ζ hζ => (mem_Rt hn0).mpr (hGR ζ hζ)
  have hnzG : ∀ ζ ∈ G, ζ ≠ 0 := fun ζ hζ => ne_zero_of_pow_eq_one hn0 (hGR ζ hζ)
  set Sc := Rt n \ G with hSc
  have hScR : ∀ ζ ∈ Sc, ζ ^ n = 1 := fun ζ hζ => (mem_Rt hn0).mp (mem_sdiff.mp hζ).1
  have hnzS : ∀ ζ ∈ Sc, ζ ≠ 0 := fun ζ hζ => ne_zero_of_pow_eq_one hn0 (hScR ζ hζ)
  have hcardS : Sc.card = n - G.card := by rw [hSc, card_sdiff_of_subset hGsub, card_Rt hn0]
  -- `Q_G Q_S = 1 - X^n`
  have hprod : Q G * Q Sc = 1 - PowerSeries.X ^ n := by
    rw [← Q_Rt hn0]; unfold Q; rw [mul_comm, prod_sdiff hGsub]
  have hQinv : (Q G)⁻¹ * Q G = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_Q]; exact one_ne_zero)
  have hS : Q Sc = (Q G)⁻¹ * (1 - PowerSeries.X ^ n) := by
    rw [← hprod, ← mul_assoc, hQinv, one_mul]
  have hii : ∀ m, m < n → PowerSeries.coeff m ((PowerSeries.exp ℂ).subst (-FS G)) =
      PowerSeries.coeff m (Q Sc) := by
    intro m hm
    rw [exp_neg_FS, hS, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega),
      sub_zero]
  obtain ⟨hG1, hG2, -⟩ := coeff_Q G hnzG
  obtain ⟨hS1, hS2, hS3⟩ := coeff_Q Sc hnzS
  -- inverse-closedness of `G` and of its complement
  have hinvG : ∀ ζ ∈ G, ζ⁻¹ ∈ G := fun ζ hζ => by
    rw [inv_eq_conj_of_pow hn0 (hGR ζ hζ)]; exact hconj ζ hζ
  have hsumS : ∑ ζ ∈ Sc, ζ = -∑ ζ ∈ G, ζ := by
    have := sum_sdiff hGsub (f := fun ζ => ζ)
    rw [sum_Rt hn] at this; linear_combination this
  have hsumSinv : ∑ ζ ∈ Sc, ζ⁻¹ = ∑ ζ ∈ Sc, ζ := by
    refine sum_nbij' (fun ζ => ζ⁻¹) (fun ζ => ζ⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro ζ hζ
      simp only [hSc, mem_sdiff, mem_Rt hn0] at hζ ⊢
      refine ⟨by rw [inv_pow, hζ.1, inv_one], fun h => hζ.2 ?_⟩
      simpa using hinvG _ h
    · intro ζ hζ
      simp only [hSc, mem_sdiff, mem_Rt hn0] at hζ ⊢
      refine ⟨by rw [inv_pow, hζ.1, inv_one], fun h => hζ.2 ?_⟩
      simpa using hinvG _ h
    · intro ζ _; simp
    · intro ζ _; simp
    · intro ζ _; rfl
  have hScne : Sc.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    rw [h, sum_empty] at hsumS; exact hsum (by linear_combination hsumS)
  have hcN : ∀ N, N ≤ n - 1 → cN G n N = PowerSeries.coeff N (Q G) * PowerSeries.coeff (n - 1 - N) (Q Sc) := by
    intro N hN
    unfold cN; rw [exp_FS, hii _ (by omega)]
  refine ⟨?_, ?_, hii, ?_, ?_, ?_, ?_⟩
  · -- realness
    intro d
    unfold fS
    split_ifs
    · simp
    · rw [map_neg, map_mul, map_inv₀, map_natCast, map_sum]
      congr 2
      refine sum_nbij' (fun ζ => conj ζ) (fun ζ => conj ζ) ?_ ?_ ?_ ?_ ?_
      · intro ζ hζ; exact hconj ζ hζ
      · intro ζ hζ; exact hconj ζ hζ
      · intro ζ _; simp
      · intro ζ _; simp
      · intro ζ _; simp [map_pow]
  · intro m hm; rw [exp_FS]; exact hG1 m hm
  · intro m hm1 hm2; rw [hii m hm2]; exact hS1 m (by omega)
  · intro N hN h1 h2
    rw [hcN N hN]
    rcases lt_or_gt_of_ne h2 with h | h
    · rw [hS1 (n - 1 - N) (by omega), mul_zero]
    · rw [hG1 N h, zero_mul]
  · -- the sum of all `c_N` is `[z^M] (P S) = 0`
    have hsumc : ∑ N ∈ range n, cN G n N = 0 := by
      have e : ∑ N ∈ range n, cN G n N =
          PowerSeries.coeff (n - 1) (Q G * Q Sc) := by
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
        refine sum_congr rfl fun N hN => ?_
        rw [hcN N (by simp at hN; omega)]
      rw [e, hprod, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, ite_eq_right (by omega),
        ite_eq_right (by omega), sub_zero]
    have hpair := sum_eq_add_of_mem (s := range n) (G.card - 1) G.card (f := fun N => cN G n N)
      (by simp; omega) (by simp; omega) (by omega) (fun N hN h => by
        simp at hN
        exact (show cN G n N = 0 from by
          rw [hcN N (by omega)]
          rcases lt_or_gt_of_ne h.2 with h' | h'
          · rw [hS1 (n - 1 - N) (by omega), mul_zero]
          · rw [hG1 N h', zero_mul]))
    rw [hsumc] at hpair
    linear_combination -hpair
  · rw [hcN _ (by omega)]
    have e : n - 1 - G.card = Sc.card - 1 := by rw [hcardS]; omega
    rw [e, hS3 hScne, hG2, hsumSinv, hsumS]
    have hpG : ∏ ζ ∈ G, (-ζ) ≠ 0 := prod_ne_zero_iff.mpr fun ζ hζ => neg_ne_zero.mpr (hnzG ζ hζ)
    have hpS : ∏ ζ ∈ Sc, (-ζ) ≠ 0 := prod_ne_zero_iff.mpr fun ζ hζ => neg_ne_zero.mpr (hnzS ζ hζ)
    simp only [neg_neg]
    exact mul_ne_zero hpG (mul_ne_zero hpS hsum)

/-! ### A conjugation-closed set with nonzero sum -/

/-- `ω^j (ω - 1) ∑_{k=1}^{j} (ω^k + ω^{-k}) = (ω^j - 1)(ω^{j+1} + 1)`. -/
theorem pairs_sum_identity (ω : ℂ) (hω : ω ≠ 0) (j : ℕ) :
    ω ^ j * (ω - 1) * ∑ k ∈ range j, (ω ^ (k + 1) + (ω ^ (k + 1))⁻¹) =
      (ω ^ j - 1) * (ω ^ (j + 1) + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : ω ^ (j + 1) ≠ 0 := pow_ne_zero _ hω
    rw [sum_range_succ]
    calc ω ^ (j + 1) * (ω - 1) * (∑ k ∈ range j, (ω ^ (k + 1) + (ω ^ (k + 1))⁻¹) +
          (ω ^ (j + 1) + (ω ^ (j + 1))⁻¹))
        = ω * (ω ^ j * (ω - 1) * ∑ k ∈ range j, (ω ^ (k + 1) + (ω ^ (k + 1))⁻¹)) +
          (ω - 1) * (ω ^ (j + 1) * ω ^ (j + 1) + ω ^ (j + 1) * (ω ^ (j + 1))⁻¹) := by ring
      _ = ω * ((ω ^ j - 1) * (ω ^ (j + 1) + 1)) +
          (ω - 1) * (ω ^ (j + 1) * ω ^ (j + 1) + 1) := by rw [ih, mul_inv_cancel₀ hj]
      _ = (ω ^ (j + 1) - 1) * (ω ^ (j + 1 + 1) + 1) := by ring

/-- The pairs `{ω^k, ω^{-k}}`, `1 ≤ k ≤ j`. -/
def pairs (ω : ℂ) (j : ℕ) : Finset ℂ :=
  (range j).image (fun k => ω ^ (k + 1)) ∪ (range j).image (fun k => (ω ^ (k + 1))⁻¹)

theorem pairs_facts {n : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω n) (hn : 2 ≤ n) {j : ℕ}
    (hj : 2 * j < n) :
    (pairs ω j).card = 2 * j ∧ (1 : ℂ) ∉ pairs ω j ∧
      ∑ ζ ∈ pairs ω j, ζ = ∑ k ∈ range j, (ω ^ (k + 1) + (ω ^ (k + 1))⁻¹) := by
  have hn0 : 0 < n := by omega
  have hω0 : ω ≠ 0 := hω.ne_zero hn0.ne'
  have hinj1 : Set.InjOn (fun k => ω ^ (k + 1)) (range j) := by
    intro a ha b hb h
    simp only [coe_range, Set.mem_Iio] at ha hb
    have := hω.pow_inj (by omega) (by omega) h
    omega
  have hinj2 : Set.InjOn (fun k => (ω ^ (k + 1))⁻¹) (range j) := by
    intro a ha b hb h
    simp only [inv_inj] at h
    exact hinj1 ha hb h
  have hdisj : Disjoint ((range j).image (fun k => ω ^ (k + 1)))
      ((range j).image (fun k => (ω ^ (k + 1))⁻¹)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    simp only [mem_image, mem_range] at hz1 hz2
    obtain ⟨a, ha, rfl⟩ := hz1
    obtain ⟨b, hb, hab⟩ := hz2
    have h1 : ω ^ (a + 1 + (b + 1)) = 1 := by
      rw [pow_add, ← hab, inv_mul_cancel₀ (pow_ne_zero _ hω0)]
    have := hω.dvd_of_pow_eq_one _ h1
    have := Nat.le_of_dvd (by omega) this
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [pairs, card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2,
      card_range]; ring
  · intro h
    simp only [pairs, mem_union, mem_image, mem_range] at h
    rcases h with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one _ h); omega
    · rw [inv_eq_one] at h
      have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one _ h); omega
  · rw [pairs, sum_union hdisj, sum_image hinj1, sum_image hinj2, ← sum_add_distrib]

theorem pairs_closed {n : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω n) (hn : 2 ≤ n) (j : ℕ) :
    (∀ ζ ∈ pairs ω j, ζ ^ n = 1) ∧ (∀ ζ ∈ pairs ω j, conj ζ ∈ pairs ω j) := by
  have hn0 : 0 < n := by omega
  have hpow : ∀ k : ℕ, (ω ^ k) ^ n = 1 := fun k => by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hconj : ∀ k : ℕ, conj (ω ^ k) = (ω ^ k)⁻¹ := fun k =>
    (inv_eq_conj_of_pow hn0 (hpow k)).symm
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · simp only [pairs, mem_union, mem_image, mem_range] at hζ
    rcases hζ with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
    · exact hpow _
    · rw [inv_pow, hpow, inv_one]
  · simp only [pairs, mem_union, mem_image, mem_range] at hζ ⊢
    rcases hζ with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, (hconj _).symm⟩
    · refine Or.inl ⟨a, ha, ?_⟩
      rw [map_inv₀, hconj, inv_inv]

/-- **A conjugation-closed set of size `a` with nonzero sum** exists for `n ≥ 5`, `2 ≤ a ≤ n - 2`. -/
theorem exists_good_set (n : ℕ) (hn : 5 ≤ n) (a : ℕ) (ha2 : 2 ≤ a) (ha : a ≤ n - 2) :
    ∃ G : Finset ℂ, (∀ ζ ∈ G, ζ ^ n = 1) ∧ (∀ ζ ∈ G, conj ζ ∈ G) ∧ G.card = a ∧
      ∑ ζ ∈ G, ζ ≠ 0 := by
  have hn0 : 0 < n := by omega
  set ω := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hω0 : ω ≠ 0 := hω.ne_zero hn0.ne'
  have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by omega))
  rcases Nat.even_or_odd a with ⟨j, hj⟩ | ⟨j, hj⟩
  · rcases lt_or_eq_of_le ha with ha' | ha'
    · -- `a = 2j ≤ n - 3`: the pairs `1 ≤ k ≤ j`
      have hj2 : 2 * j < n := by omega
      obtain ⟨hc, -, hs⟩ := pairs_facts hω (by omega) hj2
      obtain ⟨hR, hC⟩ := pairs_closed hω (by omega) j
      refine ⟨pairs ω j, hR, hC, by rw [hc]; omega, ?_⟩
      rw [hs]
      intro h0
      have e := pairs_sum_identity ω hω0 j
      rw [h0, mul_zero] at e
      rcases mul_eq_zero.mp e.symm with h | h
      · have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one _ (sub_eq_zero.mp h)); omega
      · have h2 : ω ^ (2 * (j + 1)) = 1 := by
          rw [pow_mul', eq_neg_of_add_eq_zero_left h]; norm_num
        have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one _ h2); omega
    · -- `a = n - 2`: all roots but `ω, ω⁻¹`
      have hωR : ω ∈ Rt n := (mem_Rt hn0).mpr hω.pow_eq_one
      have hωiR : ω⁻¹ ∈ Rt n := (mem_Rt hn0).mpr (by rw [inv_pow, hω.pow_eq_one, inv_one])
      have hne : ω ≠ ω⁻¹ := by
        intro h
        have h2 : ω ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [h]; exact mul_inv_cancel₀ hω0
        have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one _ h2); omega
      refine ⟨Rt n \ {ω, ω⁻¹}, fun ζ hζ => (mem_Rt hn0).mp (mem_sdiff.mp hζ).1, ?_, ?_, ?_⟩
      · intro ζ hζ
        rw [mem_sdiff, mem_Rt hn0] at hζ
        rw [mem_sdiff, mem_Rt hn0, ← inv_eq_conj_of_pow hn0 hζ.1]
        refine ⟨by rw [inv_pow, hζ.1, inv_one], fun h => hζ.2 ?_⟩
        simp only [mem_insert, mem_singleton] at h ⊢
        rcases h with h | h
        · right; rw [← h, inv_inv]
        · left; rw [← inv_inj, h]
      · rw [card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
          card_Rt hn0, card_pair hne]; omega
      · have := sum_sdiff (f := fun z => z) (show ({ω, ω⁻¹} : Finset ℂ) ⊆ Rt n by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        rw [sum_Rt (by omega), sum_pair hne] at this
        intro h0
        rw [h0, zero_add] at this
        have h4 : ω ^ 4 = 1 := by
          have h2 : ω ^ 2 = -1 := by
            have : ω * (ω + ω⁻¹) = 0 := by rw [this, mul_zero]
            rw [mul_add, mul_inv_cancel₀ hω0] at this
            linear_combination this
          rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num
        have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one _ h4); omega
  · -- `a = 2j + 1`: `1` and the pairs `1 ≤ k ≤ j`
    have hj2 : 2 * j < n := by omega
    obtain ⟨hc, h1, hs⟩ := pairs_facts hω (by omega) hj2
    obtain ⟨hR, hC⟩ := pairs_closed hω (by omega) j
    refine ⟨insert 1 (pairs ω j), ?_, ?_, ?_, ?_⟩
    · intro ζ hζ; rw [mem_insert] at hζ; rcases hζ with rfl | h; · exact one_pow _
      exact hR ζ h
    · intro ζ hζ; rw [mem_insert] at hζ ⊢; rcases hζ with rfl | h; · left; simp
      exact Or.inr (hC ζ h)
    · rw [card_insert_of_notMem h1, hc]; omega
    · rw [sum_insert h1, hs]
      intro h0
      have e := pairs_sum_identity ω hω0 j
      have e2 : ω ^ j * (ω - 1) * (1 + ∑ k ∈ range j, (ω ^ (k + 1) + (ω ^ (k + 1))⁻¹)) =
          ω ^ (2 * j + 1) - 1 := by
        rw [mul_add, e]; ring
      rw [h0, mul_zero] at e2
      have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one _ (sub_eq_zero.mp e2.symm)); omega

/-- **Lemma S in the paper's parameters.** For `M ≥ 4` and `ν' + α' ≤ M - 3`, with `a = M - ν' - 1`,
there is a conjugation-closed set `G` of `a` roots of `ζ^{M+1} = 1` such that `f` is real,
`[z^m] e^F = 0` for `m ≥ M - ν'`, `[z^m] e^{-F} = 0` for `M - α' ≤ m ≤ M`, and `c_N` vanishes
except at `N ∈ {a - 1, a}`, where `c_a = -c_{a-1} ≠ 0`. -/
theorem lemmaS_params (M ν' α' : ℕ) (hM : 4 ≤ M) (h : ν' + α' ≤ M - 3) :
    ∃ G : Finset ℂ, (∀ ζ ∈ G, ζ ^ (M + 1) = 1) ∧ (∀ ζ ∈ G, conj ζ ∈ G) ∧
      G.card = M - ν' - 1 ∧
      (∀ d, conj (fS G d) = fS G d) ∧
      (∀ m, M - ν' ≤ m → PowerSeries.coeff m ((PowerSeries.exp ℂ).subst (FS G)) = 0) ∧
      (∀ m, M - α' ≤ m → m ≤ M →
        PowerSeries.coeff m ((PowerSeries.exp ℂ).subst (-FS G)) = 0) ∧
      (∀ N, N ≤ M → N ≠ G.card - 1 → N ≠ G.card → cN G (M + 1) N = 0) ∧
      cN G (M + 1) G.card = -cN G (M + 1) (G.card - 1) ∧ cN G (M + 1) G.card ≠ 0 := by
  obtain ⟨G, hR, hC, hcard, hsum⟩ := exists_good_set (M + 1) (by omega) (M - ν' - 1) (by omega)
    (by omega)
  obtain ⟨h0, h1, -, h2, h3, h4, h5⟩ := lemmaS (M + 1) (by omega) G hR hC hsum (by omega)
    (by omega)
  refine ⟨G, hR, hC, hcard, h0, fun m hm => h1 m (by omega), fun m hm1 hm2 => h2 m (by omega)
    (by omega), fun N hN => h3 N (by omega), h4, h5⟩

end

end Failing.Ford.Sharp
