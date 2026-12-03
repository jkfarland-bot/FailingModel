import Failing.Construct

/-!
# The order layer: `R_τ` is an integer part of a real closed field (B4 Lemmas A, B)

**Axiom 3 (`skeleton`, B4 Lemma A; Wilkie-style chain, cold-read C5 §2).**  There is a real closed
ordered field `K` and an embedding `ι : ℚ[x⃗] → K`, with `K` algebraic over `ι(P)`, such that
(a) the finite elements of `ι(P)` are the rationals, (b) every element of `K` is at finite distance
from `ι(P)`, `x₀` is infinite, and every element of `P` is bounded by a power of `x₀`.

We then prove, for any `τ` (with values in `ℤ_ℓ`):
* `M = R_τ` is discretely ordered by `ι`;
* `M` is an *integer part* of `K`: every `a ∈ K` has `m ∈ M` with `m ≤ a < m + 1`.

By **Shepherdson's criterion** (1964: a discretely ordered ring is a model of open induction iff it
is an integer part of the real closure of its fraction field), this says `M ⊨ IOpen`.  Shepherdson's
theorem is cited, not formalised: "IOpen" below is its semantic form.

For `τ₀` we also prove that the primes of `M` are cofinal, and that `2x₀ + 2k` is nonstandard.
-/

open MvPolynomial

namespace Failing

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- Semantic real closedness of an ordered field. -/
structure RealClosedData (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop where
  sqrt : ∀ x : K, 0 ≤ x → ∃ y, y * y = x
  odd_root : ∀ p : Polynomial K, Odd p.natDegree → ∃ x, p.eval x = 0

/-- The skeleton data of B4 Lemma A. -/
structure Skeleton (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ι : P →+* K) :
    Prop where
  inj : Function.Injective ι
  rc : RealClosedData K
  algebraic : ∀ a : K, ∃ p : Polynomial P, p ≠ 0 ∧ (p.map ι).eval a = 0
  fin_rat : ∀ f : P, (∃ n : ℕ, |ι f| ≤ n) → ∃ q : ℚ, f = C q
  dense : ∀ a : K, ∃ f : P, ∃ n : ℕ, |a - ι f| ≤ n
  x0_inf : ∀ n : ℕ, (n : K) < ι (X 0)
  bound : ∀ f : P, ∃ k : ℕ, |ι f| ≤ ι (X 0) ^ k

/-- **Axiom 3 (B4 Lemma A).** -/
axiom skeleton : ∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
  (ι : P →+* K), Skeleton K ι

variable (τ : ∀ ℓ : Nat.Primes, ℕ → ℤ_[ℓ])

/-! ### Every element of `P` is a rational translate of an element of `M` -/

lemma shift_prime (p : Nat.Primes) {f : P} (hf : C ((p : ℕ) : ℚ) * f ∈ M τ) :
    ∃ c : ℚ, f - C c ∈ M τ := by
  set h := C ((p : ℕ) : ℚ) * f
  have hn : ‖ev τ p h‖ ≤ 1 := hf p
  set x : ℤ_[p] := ⟨ev τ p h, hn⟩
  set j : ℤ := -((x.zmodRepr : ℕ) : ℤ)
  have hhj : h + C (j : ℚ) ∈ M τ := add_mem hf ((rat_mem_iff_int τ _).mpr ⟨j, rfl⟩)
  have hlt : ‖ev τ p (h + C (j : ℚ))‖ < 1 := by
    have : ev τ p (h + C (j : ℚ)) = ((x - (x.zmodRepr : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      rw [map_add, ev_C]; simp only [j]; push_cast; rw [sub_eq_add_neg]
    rw [this, ← PadicInt.norm_def]
    exact PadicInt.norm_sub_zmodRepr_lt_one x
  refine ⟨-(j : ℚ) / (p : ℕ), ?_⟩
  have hp0 : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have heq : f - C (-(j : ℚ) / (p : ℕ)) = C (((p : ℕ) : ℚ))⁻¹ * (h + C (j : ℚ)) := by
    simp only [h]
    rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul, ← map_mul,
      neg_div, map_neg, sub_neg_eq_add, div_eq_inv_mul]
  rw [heq]
  exact (div_p_mem_iff τ p hhj).mpr hlt

lemma shift_nat (d : ℕ) (hd : d ≠ 0) : ∀ f : P, C (d : ℚ) * f ∈ M τ → ∃ c : ℚ, f - C c ∈ M τ := by
  induction d using Nat.recOnMul with
  | zero => exact absurd rfl hd
  | one => intro f hf; exact ⟨0, by simpa using hf⟩
  | prime p hp => intro f hf; exact shift_prime τ ⟨p, hp⟩ hf
  | mul a b iha ihb =>
    intro f hf
    have ha : a ≠ 0 := left_ne_zero_of_mul hd
    have hb : b ≠ 0 := right_ne_zero_of_mul hd
    obtain ⟨c', hc'⟩ := iha ha (C (b : ℚ) * f) (by rw [← mul_assoc, ← map_mul, ← Nat.cast_mul]; exact hf)
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    obtain ⟨c'', hc''⟩ := ihb hb (f - C (c' / b)) (by
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hb0]; exact hc')
    exact ⟨c' / b + c'', by rw [map_add, ← sub_sub]; exact hc''⟩

lemma shift (f : P) : ∃ c : ℚ, f - C c ∈ M τ := by
  obtain ⟨d, hd, F, hF⟩ := exists_int_multiple f
  exact shift_nat τ d hd f (hF ▸ intPoly_mem τ ⟨F, rfl⟩)

/-! ### Floors of finite elements -/

lemma exists_floor {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (t : K) (N : ℕ)
    (ht : |t| ≤ N) : ∃ z : ℤ, (z : K) ≤ t ∧ t < z + 1 := by
  classical
  have hex : ∃ k : ℕ, t < (-(N : ℤ) + k : ℤ) + 1 := by
    refine ⟨2 * N, ?_⟩
    push_cast
    have := (abs_le.mp ht).2
    linarith
  refine ⟨-(N : ℤ) + Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hk | hk
  · rw [hk]; push_cast; have := (abs_le.mp ht).1; linarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := Nat.find_min hex (show j < Nat.find hex by omega)
    push Not at this
    rw [hj]
    push_cast at this ⊢
    linarith

/-! ### Discrete order and integer part -/

section Skel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : P →+* K}
  (S : Skeleton K ι)
include S

omit S in
lemma ι_intCast (z : ℤ) : ι (C (z : ℚ)) = (z : K) := map_intCast (ι.comp C) z

omit S in
lemma ι_ratCast (q : ℚ) : ι (C q) = (q : K) := eq_ratCast (ι.comp C) q

/-- `M` is discretely ordered: no element lies strictly between `0` and `1`. -/
theorem discrete {m : P} (hm : m ∈ M τ) : ¬ (0 < ι m ∧ ι m < 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨q, rfl⟩ := S.fin_rat m ⟨1, by rw [abs_of_pos h0]; exact_mod_cast h1.le⟩
  obtain ⟨z, rfl⟩ := (rat_mem_iff_int τ q).mp hm
  rw [ι_intCast] at h0 h1
  have h0' : (0 : ℤ) < z := by exact_mod_cast h0
  have h1' : z < 1 := by exact_mod_cast h1
  omega

/-- **`M` is an integer part of `K`** (B4 Lemma B). -/
theorem integer_part (a : K) : ∃ m ∈ M τ, ι m ≤ a ∧ a < ι m + 1 := by
  obtain ⟨f, n, hn⟩ := S.dense a
  obtain ⟨c, hc⟩ := shift τ f
  set t := a - ι (f - C c)
  have ht : |t| ≤ ((n + ⌈|c|⌉₊ : ℕ) : K) := by
    have : t = (a - ι f) + (c : K) := by simp only [t, map_sub, ι_ratCast]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    push_cast
    have : |(c : K)| ≤ (⌈|c|⌉₊ : K) := by
      rw [← Rat.cast_abs]
      exact_mod_cast Nat.le_ceil _
    linarith
  obtain ⟨z, hz1, hz2⟩ := exists_floor t _ ht
  refine ⟨(f - C c) + C (z : ℚ), add_mem hc ((rat_mem_iff_int τ _).mpr ⟨z, rfl⟩), ?_, ?_⟩
  · rw [map_add, ι_intCast]; simp only [t] at hz1; linarith
  · rw [map_add, ι_intCast]; simp only [t] at hz2; linarith

end Skel

/-! ### Cofinal primes -/

/-- The shear `x₁ ↦ x₁ + s·x₀^N`, an automorphism of `P`. -/
noncomputable def shearHom (N : ℕ) (s : ℚ) : P →ₐ[ℚ] P :=
  aeval (Function.update X 1 (X 1 + C s * X 0 ^ N))

lemma shearHom_X (N : ℕ) (s : ℚ) (i : ℕ) :
    shearHom N s (X i) = if i = 1 then X 1 + C s * X 0 ^ N else X i := by
  simp only [shearHom, aeval_X]
  split_ifs with h
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma shear_comp (N : ℕ) (s : ℚ) : (shearHom N (-s)).comp (shearHom N s) = AlgHom.id ℚ P := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, shearHom_X]
  split_ifs with h
  · subst h
    simp only [map_add, map_mul, map_pow, shearHom_X, if_true, if_neg (by norm_num : (0 : ℕ) ≠ 1),
      MvPolynomial.algHom_C, algebraMap_eq, map_neg]
    ring
  · rw [shearHom_X, if_neg h]

noncomputable def shear (N : ℕ) : P ≃ₐ[ℚ] P :=
  AlgEquiv.ofAlgHom (shearHom N (-1)) (shearHom N 1) (by simpa using shear_comp N 1)
    (by simpa using shear_comp N (-1))

lemma prime_X1_sub (N : ℕ) : Prime (X 1 - X 0 ^ N : P) := by
  have h : shear N (X 1) = X 1 - X 0 ^ N := by
    show shearHom N (-1) (X 1) = _
    rw [shearHom_X, if_pos rfl]; simp [sub_eq_add_neg]
  rw [← h]
  exact (MulEquiv.prime_iff (shear N).toMulEquiv).mpr (X_prime)

section Skel2

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : P →+* K}
  (S : Skeleton K ι)
include S

lemma x0_pos : 0 < ι (X 0) := lt_of_le_of_lt (by simp) (S.x0_inf 0)

/-- **The primes of `M` are cofinal.** -/
theorem cofinal (hS : Star τ) {m : P} (hm : m ∈ M τ) : ∃ A : M τ, Prime A ∧ ι m < ι A.1 := by
  set x := ι (X 0)
  have hx2 : (2 : K) < x := by exact_mod_cast S.x0_inf 2
  have hx1 : (1 : K) ≤ x := by linarith
  obtain ⟨K1, hK1⟩ := S.bound m
  obtain ⟨M1, hM1⟩ := S.bound (X 1)
  set N1 := K1 + M1 + 1
  set N := N1 + 1
  set f : P := X 1 - X 0 ^ N
  have hfp : Prime f := prime_X1_sub N
  have hf0 : f ≠ 0 := hfp.ne_zero
  obtain ⟨q, hq0, hU⟩ := exists_unitVal τ hS hf0
  set u := C q * f
  have hirr : Irreducible u := by
    have : Associated f u := ⟨(isUnit_P.mpr ⟨q, hq0, rfl⟩).unit, by simp [u, mul_comm]⟩
    exact this.irreducible hfp.irreducible
  have hA0 := unitVal_prime τ hU hirr
  -- `q⁻¹` is an integer `c`
  have hfM : f ∈ M τ := intPoly_mem τ ⟨X 1 - X 0 ^ N, by simp [f]⟩
  have hcM : C q⁻¹ ∈ M τ := by
    intro ℓ
    have h1 := hU ℓ
    rw [ev_C_mul] at h1
    rw [ev_C, Rat.cast_inv, norm_inv]
    have hf1 := hfM ℓ
    have hqpos : 0 < ‖((q : ℚ) : ℚ_[ℓ])‖ := by
      rw [norm_pos_iff]; exact_mod_cast hq0
    rw [inv_le_one₀ hqpos]
    nlinarith [norm_nonneg (ev τ ℓ f)]
  obtain ⟨c, hc⟩ := (rat_mem_iff_int τ _).mp hcM
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hq0 hc
  have hcK : (|(c : K)|) < x := by
    have := S.x0_inf c.natAbs
    have e : (c.natAbs : K) = |(c : K)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← e]; exact this
  have hιu : ι u = ι f / c := by
    simp only [u, map_mul, ι_ratCast]
    rw [show q = (q⁻¹)⁻¹ by simp, hc]; push_cast; ring
  -- the size estimate
  have hxK : 0 < x ^ K1 := pow_pos (by linarith) _
  have hpow1 : x ^ M1 ≤ x ^ N1 := pow_le_pow_right₀ hx1 (by omega)
  have hpowN : x ^ N = x ^ N1 * x := pow_succ x N1
  have hpowN1 : x ^ N1 = x ^ K1 * x ^ (M1 + 1) := by
    rw [← pow_add]; simp only [N1, Nat.add_assoc]
  have hpowM : x ≤ x ^ (M1 + 1) := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ (M1 + 1) := pow_le_pow_right₀ hx1 (by omega)
  have hιf : ι f = ι (X 1) - x ^ N := by simp [f, x]
  have hxN1 : 0 ≤ x ^ N1 := pow_nonneg (by linarith) _
  have hbig : |(c : K)| * x ^ K1 < |ι f| := by
    have h1 : x ^ N - x ^ M1 ≤ |ι f| := by
      rw [hιf]
      have ha := le_abs_self (x ^ N - ι (X 1))
      rw [abs_sub_comm] at ha
      have hb := (le_abs_self (ι (X 1))).trans hM1
      linarith
    have h2 : x ^ N1 ≤ x ^ N - x ^ M1 := by
      have : x ^ N1 * 2 ≤ x ^ N1 * x := mul_le_mul_of_nonneg_left hx2.le hxN1
      rw [hpowN]; linarith
    have h3 : |(c : K)| * x ^ K1 < x ^ N1 := by
      rw [hpowN1]
      have := mul_lt_mul_of_pos_right hcK hxK
      have := mul_le_mul_of_nonneg_right hpowM hxK.le
      linarith [mul_comm (x ^ (M1 + 1)) (x ^ K1)]
    linarith
  have hcpos : (0 : K) < |(c : K)| := by rw [abs_pos]; exact_mod_cast hc0
  have hu_big : x ^ K1 < |ι u| := by
    rw [hιu, abs_div, lt_div_iff₀ hcpos]; linarith
  have hm_le : ι m ≤ x ^ K1 := (le_abs_self _).trans hK1
  rcases lt_or_ge 0 (ι u) with hpos | hneg
  · refine ⟨⟨u, fun ℓ => (hU ℓ).le⟩, hA0, ?_⟩
    show ι m < ι u
    rw [abs_of_pos hpos] at hu_big
    linarith
  · set A0 : M τ := ⟨u, fun ℓ => (hU ℓ).le⟩
    refine ⟨-A0, hA0.neg, ?_⟩
    rw [abs_of_nonpos hneg] at hu_big
    have : ((-A0 : M τ) : P) = -u := rfl
    rw [this, map_neg]; linarith

lemma target_nonstandard (k : ℤ) (n : ℕ) : (n : K) < ι (target k) := by
  have hx := S.x0_inf (n + k.natAbs)
  have hk : -(k.natAbs : K) ≤ (k : K) := by
    have := neg_abs_le (k : K); rw [← Int.cast_abs, Int.abs_eq_natAbs] at this; exact_mod_cast this
  simp only [target, map_add, map_mul, map_ofNat, ι_ratCast]
  push_cast at hx ⊢
  linarith

end Skel2

/-- **Main theorem (UFD rung, failing half).** Assuming Axioms 1–3, there is a real closed field
`K ⊇ ℚ[x⃗]` and residues `τ` such that `M = R_τ` is a discretely ordered ring that is an integer
part of `K` (so `M ⊨ IOpen`, by Shepherdson's criterion), the primes of `M` are cofinal, and for every
`k ∈ ℤ` the nonstandard even element `2x₀ + 2k` of `M` is not a sum of two primes of `M`. -/
theorem iopen_failing_model : ∃ (K : Type) (_ : Field K) (_ : LinearOrder K)
    (_ : IsStrictOrderedRing K) (ι : P →+* K), Skeleton K ι ∧
    ∃ τ : ∀ ℓ : Nat.Primes, ℕ → ℤ_[ℓ], Star τ ∧
      (∀ m ∈ M τ, ¬ (0 < ι m ∧ ι m < 1)) ∧
      (∀ a : K, ∃ m ∈ M τ, ι m ≤ a ∧ a < ι m + 1) ∧
      (∀ m ∈ M τ, ∃ A : M τ, Prime A ∧ ι m < ι A.1) ∧
      (∀ k : ℤ, (∀ n : ℕ, (n : K) < ι (target k)) ∧
        ∀ A B : M τ, Prime A → Prime B → A + B ≠ ⟨target k, target_mem τ k⟩) := by
  obtain ⟨K, i1, i2, i3, ι, S⟩ := skeleton
  exact ⟨K, i1, i2, i3, ι, S, τ₀, star, fun m hm => discrete τ₀ S hm,
    fun a => integer_part τ₀ S a, fun m hm => cofinal τ₀ S star hm,
    fun k => ⟨target_nonstandard S k, fun A B hA hB => M_goldbach_fails τ₀ star schedule k hA hB⟩⟩

end Failing
