module

public import Failing.PortImports

@[expose] public section

/-!
# The fresh-point lemma (formerly Axiom 2)

For `T ∈ ℤ[x⃗]` irreducible in `ℚ[x⃗]` and `g ∈ ℤ[x⃗]` with `T ∤ g` in `ℚ[x⃗]`, there are
arbitrarily large primes `ℓ` and integer points `a` with `ℓ ∣ T(a)` and `ℓ ∤ g(a)`.

Proof.  Isolate a variable `x_j` that occurs in `T`, so `T, g ∈ A[Y]` with `A = ℚ[other vars]`.
By Gauss's lemma `T` stays irreducible over `Frac A` and does not divide `g` there, so
`u T + v g = 1` over `Frac A`; clearing denominators, `U T + V g = D` with `0 ≠ D ∈ A`.
Specialise the other variables to an integer point `s` with `D(s) ≠ 0` and with the leading
coefficient of `T` nonzero.  Then `F(y) = T(s, y)` is a nonconstant integer polynomial, and by
Schur's theorem it has prime divisors `ℓ` of `F(k)` beyond any bound; for `ℓ` beyond the bound
`|N·D(s)|` (with `N` a common denominator of `U(s, ·), V(s, ·)`), `ℓ ∣ g(s, k)` is impossible.
-/

namespace Failing.Fresh

section Univariate

open Polynomial

/-! ### Schur's theorem -/

/-- **Schur.** A nonconstant integer polynomial has prime divisors of its values beyond any bound. -/
theorem schur (F : ℤ[X]) (hF : 0 < F.natDegree) (B : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ k : ℤ, (ℓ : ℤ) ∣ F.eval k := by
  set a0 := F.coeff 0 with ha0
  by_cases h0 : a0 = 0
  · obtain ⟨ℓ, hBℓ, hℓ⟩ := Nat.exists_infinite_primes (B + 1)
    refine ⟨ℓ, hℓ, hBℓ, 0, ?_⟩
    rw [← coeff_zero_eq_eval_zero, ← ha0, h0]; exact dvd_zero _
  set fd := F.divX
  have hfd : fd ≠ 0 := by
    intro h
    have := F.natDegree_divX_eq_natDegree_tsub_one
    rw [← show fd = F.divX from rfl, h, natDegree_zero] at this
    have h1 : F.natDegree ≤ 1 := by omega
    have hF1 : F.natDegree = 1 := by omega
    have : F.divX.coeff 0 = F.coeff 1 := by simp [coeff_divX]
    rw [← show fd = F.divX from rfl, h, coeff_zero] at this
    have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hF)
    rw [leadingCoeff, hF1, ← this] at hlc
    exact hlc rfl
  set M : ℤ := (B.factorial : ℤ)
  have hM : M ≠ 0 := by simp [M, Nat.factorial_ne_zero]
  set c : ℤ := a0 * M
  have hc : c ≠ 0 := mul_ne_zero h0 hM
  -- choose `k` with `|k| ≥ 3` and `fd (c k) ≠ 0`
  have hfin : {k : ℤ | fd.eval (c * k) = 0}.Finite := by
    apply ((fd.rootSet_finite ℤ) |>.preimage (f := fun k => c * k) ?_).subset
    · intro k hk
      simp only [Set.mem_ofPred_eq] at hk
      simp [mem_rootSet, hfd, hk]
    · intro x _ y _ h; exact mul_left_cancel₀ hc h
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, k ∉ {k : ℤ | fd.eval (c * k) = 0} ∧ k ∉ Set.Icc (-2) 2 := by
    have := (hfin.union (Set.finite_Icc (-2 : ℤ) 2)).infinite_compl.nonempty
    obtain ⟨k, hk⟩ := this
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hk
    exact ⟨k, hk⟩
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hk1 hk2
  set m : ℤ := 1 + M * k * fd.eval (c * k)
  have hval : F.eval (c * k) = a0 * m := by
    have := F.X_mul_divX_add
    conv_lhs => rw [← this]
    simp only [eval_add, eval_mul, eval_X, eval_C, m, c, fd, ← ha0]
    ring
  have hm : 1 < m.natAbs := by
    have h3 : 3 ≤ |k| := by
      rcases hk2 with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hM1 : 1 ≤ |M| := Int.one_le_abs hM
    have hf1 : 1 ≤ |fd.eval (c * k)| := Int.one_le_abs hk1
    have : 3 ≤ |M * k * fd.eval (c * k)| := by
      rw [abs_mul, abs_mul]
      have hMk : 3 ≤ |M| * |k| := by nlinarith [abs_nonneg M, abs_nonneg k]
      nlinarith [abs_nonneg (fd.eval (c * k))]
    have : 2 ≤ |m| := by
      have := abs_sub_abs_le_abs_sub (M * k * fd.eval (c * k)) (-1)
      simp only [sub_neg_eq_add, abs_neg, abs_one] at this
      have hm' : m = M * k * fd.eval (c * k) + 1 := by simp [m]; ring
      rw [hm']; linarith
    have := Int.natCast_natAbs m
    omega
  set ℓ := m.natAbs.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓm : (ℓ : ℤ) ∣ m := Int.natCast_dvd.2 (Nat.minFac_dvd _)
  refine ⟨ℓ, hℓ, ?_, c * k, ?_⟩
  · by_contra hle
    push Not at hle
    have h1 : (ℓ : ℤ) ∣ M := Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hℓ.pos hle)
    have h2 : (ℓ : ℤ) ∣ M * k * fd.eval (c * k) := (h1.mul_right _).mul_right _
    have : (ℓ : ℤ) ∣ 1 := by
      have := dvd_sub hℓm h2
      simpa [m] using this
    exact hℓ.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  · rw [hval]; exact hℓm.mul_left _

/-! ### Bounded denominators -/

/-- A rational polynomial takes values in `(1/N)ℤ` on the integers, for a fixed `N`. -/
lemma bounded_den (p : ℚ[X]) : ∃ N : ℕ, N ≠ 0 ∧ ∀ k : ℤ, ∃ z : ℤ, (N : ℚ) * p.eval (k : ℚ) = z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N1, h1, hp⟩ := hp
    obtain ⟨N2, h2, hq⟩ := hq
    refine ⟨N1 * N2, mul_ne_zero h1 h2, fun k => ?_⟩
    obtain ⟨z1, hz1⟩ := hp k
    obtain ⟨z2, hz2⟩ := hq k
    refine ⟨N2 * z1 + N1 * z2, ?_⟩
    rw [eval_add]; push_cast
    linear_combination (N2 : ℚ) * hz1 + (N1 : ℚ) * hz2
  | monomial n a =>
    refine ⟨a.den, a.den_nz, fun k => ⟨a.num * k ^ n, ?_⟩⟩
    rw [eval_monomial]; push_cast
    rw [← Rat.mul_den_eq_num a]; ring

/-! ### Elimination over the fraction field (Gauss) -/

section Elim

variable {A : Type*} [CommRing A] [IsDomain A] [IsGCDMonoid A]

/-- If `p` is irreducible of positive degree in `A[X]` and `p ∤ q`, then `U p + V q = C a` with
`a ≠ 0`. -/
theorem elim {p q : A[X]} (hp : Irreducible p) (hdeg : p.natDegree ≠ 0) (hq : ¬ p ∣ q) :
    ∃ U V : A[X], ∃ a : A, a ≠ 0 ∧ U * p + V * q = C a := by
  let K := FractionRing A
  have hprim : p.IsPrimitive := hp.isPrimitive hdeg
  have hK : Irreducible (p.map (algebraMap A K)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.1 hp
  have hnd : ¬ p.map (algebraMap A K) ∣ q.map (algebraMap A K) :=
    fun h => hq (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  obtain ⟨u, v, huv⟩ := (hK.coprime_iff_not_dvd).2 hnd
  obtain ⟨c, hc, hcu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) u
  obtain ⟨d, hd, hdv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) v
  refine ⟨C d * IsLocalization.integerNormalization (nonZeroDivisors A) u,
    C c * IsLocalization.integerNormalization (nonZeroDivisors A) v, c * d,
    mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd), ?_⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  have hs : ∀ (a : A) (w : K[X]), a • w = C (algebraMap A K a) * w := fun a w => by
    rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hcu, hdv, hs]
  rw [map_mul, C_mul]
  linear_combination (C (algebraMap A K c) * C (algebraMap A K d)) * huv

end Elim

end Univariate


/-! ### Integer points avoiding a hypersurface -/

open MvPolynomial
open scoped Polynomial

/-- A nonzero rational polynomial in countably many variables is nonzero at some integer point. -/
lemma int_point {W : MvPolynomial ℕ ℚ} (hW : W ≠ 0) :
    ∃ s : ℕ → ℤ, eval (fun i => (s i : ℚ)) W ≠ 0 := by
  have hint : ∀ f : MvPolynomial ℕ ℚ, ∃ d : ℕ, d ≠ 0 ∧
      C (d : ℚ) * f ∈ Set.range (MvPolynomial.map (Int.castRingHom ℚ) :
        MvPolynomial ℕ ℤ → MvPolynomial ℕ ℚ) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨a.den, a.den_nz, C a.num, ?_⟩
      rw [map_C, ← C_mul]; congr 1
      simp only [eq_intCast]
      rw [mul_comm]; exact (Rat.mul_den_eq_num a).symm
    | add f g hf hg =>
      obtain ⟨d1, h1, F1, hF1⟩ := hf
      obtain ⟨d2, h2, F2, hF2⟩ := hg
      refine ⟨d1 * d2, mul_ne_zero h1 h2, C (d2 : ℤ) * F1 + C (d1 : ℤ) * F2, ?_⟩
      simp only [map_add, map_mul, hF1, hF2, map_natCast, Nat.cast_mul]
      ring
    | mul_X f i hf =>
      obtain ⟨d, h, F, hF⟩ := hf
      exact ⟨d, h, F * X i, by simp [hF, mul_assoc]⟩
  obtain ⟨d, hd, F, hF⟩ := hint W
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hF
    exact hW ((mul_eq_zero.1 hF.symm).resolve_left (by simpa using hd))
  by_contra hall
  push Not at hall
  apply hF0
  apply MvPolynomial.funext
  intro s
  have h := congrArg (eval fun i => (s i : ℚ)) hF
  rw [map_mul, eval_C, hall s, mul_zero, eval_map] at h
  rw [map_zero]
  have : ((eval s F : ℤ) : ℚ) = 0 := by
    have h2 := eval₂_comp (Int.castRingHom ℚ) s F
    simp only [eq_intCast] at h2
    rw [h2]; exact h
  exact_mod_cast this

/-! ### The fresh-point lemma -/

/-- `ℕ ≃ Option ℕ`, sending `0` to `none`. -/
def e0 : ℕ ≃ Option ℕ where
  toFun n := Nat.casesOn n none some
  invFun o := o.elim 0 Nat.succ
  left_inv n := by cases n <;> rfl
  right_inv o := by cases o <;> rfl

/-- **Fresh point (formerly Axiom 2).** -/
theorem fresh_point (T g : MvPolynomial ℕ ℤ)
    (hT : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) T))
    (hg : ¬ MvPolynomial.map (Int.castRingHom ℚ) T ∣ MvPolynomial.map (Int.castRingHom ℚ) g)
    (B : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ a : ℕ → ℤ, (ℓ : ℤ) ∣ eval a T ∧ ¬ (ℓ : ℤ) ∣ eval a g := by
  set toQ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  -- a variable occurring in `T`
  obtain ⟨j, hj⟩ : ∃ j, degreeOf j (toQ T) ≠ 0 := by
    by_contra h
    push Not at h
    have hv : (toQ T).vars = ∅ := by
      ext i; simp [mem_vars_iff_degreeOf_ne_zero, h i]
    rw [vars_eq_empty_iff_eq_C] at hv
    rw [hv] at hT
    by_cases h0 : (toQ T).coeff 0 = 0
    · rw [h0, C_0] at hT; exact not_irreducible_zero hT
    · exact hT.not_isUnit ((Ne.isUnit h0).map C)
  set e : ℕ ≃ Option ℕ := (Equiv.swap j 0).trans e0
  have hej : e j = none := by simp [e, e0]
  set Φ : MvPolynomial ℕ ℚ ≃ₐ[ℚ] (MvPolynomial ℕ ℚ)[X] :=
    (renameEquiv ℚ e).trans (optionEquivLeft ℚ ℕ)
  set p := Φ (toQ T)
  set q := Φ (toQ g)
  have hp : Irreducible p := (MulEquiv.irreducible_iff Φ).2 hT
  have hdeg : p.natDegree = degreeOf j (toQ T) := by
    simp only [p, Φ, AlgEquiv.trans_apply, renameEquiv_apply, natDegree_optionEquivLeft]
    rw [← hej, degreeOf_rename_of_injective e.injective]
  have hpq : ¬ p ∣ q := by
    intro h; apply hg
    simpa [p, q] using (map_dvd_iff Φ).1 h
  obtain ⟨U, V, a, ha, hUV⟩ := elim hp (hdeg ▸ hj) hpq
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp.ne_zero
  obtain ⟨s, hs⟩ := int_point (mul_ne_zero ha hlc)
  set sQ : ℕ → ℚ := fun i => (s i : ℚ)
  rw [map_mul] at hs
  have hsa : eval sQ a ≠ 0 := left_ne_zero_of_mul hs
  have hsl : eval sQ p.leadingCoeff ≠ 0 := right_ne_zero_of_mul hs
  set f : ℚ[X] := p.map (eval sQ)
  have hfdeg : f.natDegree = p.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hsl
  -- the integer line through `s` in direction `x_j`
  set pt : ℤ → ℕ → ℤ := fun y i => Option.elim (e i) y s
  have key : ∀ (G : MvPolynomial ℕ ℤ) (y : ℤ),
      ((Φ (toQ G)).map (eval sQ)).eval (y : ℚ) = ((eval (pt y) G : ℤ) : ℚ) := by
    intro G y
    simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [← optionEquivLeft_elim_eval, eval_rename,
      show ((eval (pt y) G : ℤ) : ℚ) = Int.castRingHom ℚ (eval (pt y) G) from rfl,
      eval₂_comp, ← eval_map]
    have hfun : ((fun x : Option ℕ => Option.elim x (y : ℚ) sQ) ∘ e) =
        ((Int.castRingHom ℚ) ∘ pt y) := by
      funext i
      simp only [Function.comp_apply, pt, sQ]
      cases e i <;> simp
    rw [hfun]
  -- an integer polynomial agreeing with `f` on the integers
  set F : ℤ[X] := (optionEquivLeft ℤ ℕ (rename e T)).map (eval s)
  have hFint : ∀ y : ℤ, F.eval y = eval (pt y) T := by
    intro y
    simp only [F]
    rw [← optionEquivLeft_elim_eval, eval_rename]
    rfl
  have hFf : F.map (Int.castRingHom ℚ) = f := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun y : ℤ => (y : ℚ)) Int.cast_injective
    intro y
    simp only [Set.mem_ofPred_eq]
    rw [Polynomial.eval_intCast_map, hFint]
    show _ = ((p.map (eval sQ)).eval (y : ℚ))
    rw [key T y]
    rfl
  have hFdeg : 0 < F.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) F]
    erw [hFf]
    rw [hfdeg, hdeg]; exact Nat.pos_of_ne_zero hj
  -- bounded denominators of the cofactors along the line
  obtain ⟨N1, hN1, hz1⟩ := bounded_den (U.map (eval sQ))
  obtain ⟨N2, hN2, hz2⟩ := bounded_den (V.map (eval sQ))
  set d : ℚ := eval sQ a
  set m : ℤ := (N1 : ℤ) * N2 * d.num
  have hm : m ≠ 0 := by
    simp only [m]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hN1) (by exact_mod_cast hN2))
      (Rat.num_ne_zero.2 hsa)
  obtain ⟨ℓ, hℓ, hBℓ, k, hk⟩ := schur F hFdeg (max B m.natAbs)
  refine ⟨ℓ, hℓ, lt_of_le_of_lt (le_max_left _ _) hBℓ, pt k, by rwa [← hFint], ?_⟩
  intro hdiv
  -- evaluate `U p + V q = a` on the line at `k`
  have hid := congrArg (fun r => (r.map (eval sQ)).eval (k : ℚ)) hUV
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C] at hid
  rw [key T k, key g k] at hid
  obtain ⟨z1, hz1⟩ := hz1 k
  obtain ⟨z2, hz2⟩ := hz2 k
  have hq : ((m : ℤ) : ℚ) = ((d.den * (N2 * z1 * eval (pt k) T + N1 * z2 * eval (pt k) g) : ℤ) : ℚ) := by
    have hd : (d.num : ℚ) = d * d.den := (Rat.mul_den_eq_num d).symm
    have hid' : (U.map (eval sQ)).eval (k : ℚ) * ((eval (pt k) T : ℤ) : ℚ) +
        (V.map (eval sQ)).eval (k : ℚ) * ((eval (pt k) g : ℤ) : ℚ) = d := hid
    push_cast [m]
    rw [hd]
    linear_combination (-(d.den : ℚ) * N1 * N2) * hid'
      + ((d.den : ℚ) * N2 * ((eval (pt k) T : ℤ) : ℚ)) * hz1
      + ((d.den : ℚ) * N1 * ((eval (pt k) g : ℤ) : ℚ)) * hz2
  have hmeq := Int.cast_injective hq
  have hℓm : (ℓ : ℤ) ∣ m := by
    rw [hmeq]
    exact Dvd.dvd.mul_left (dvd_add ((by rwa [← hFint] : (ℓ : ℤ) ∣ eval (pt k) T).mul_left _)
      (hdiv.mul_left _)) _
  have := Int.natAbs_dvd_natAbs.2 hℓm
  simp only [Int.natAbs_natCast] at this
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hm) this
  have := lt_of_le_of_lt (le_max_right B m.natAbs) hBℓ
  omega

end Failing.Fresh
