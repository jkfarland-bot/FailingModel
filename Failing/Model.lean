module

public import Failing.NoSum

@[expose] public section

/-!
# The ring `R_τ` and its primes (UFD rung, B4 Lemma C, cold read C5 §3)

Given residues `τ ℓ n ∈ ℤ_ℓ` (one family of `ℓ`-adic points per prime `ℓ`), every `f ∈ P = ℚ[x⃗]` has an
`ℓ`-adic value `ev ℓ f ∈ ℚ_ℓ`.  The model is

  `M = R_τ = { f ∈ P : ‖ev ℓ f‖ ≤ 1 for every prime ℓ }`.

Under hypothesis `(*)` (`Star`: every nonzero `f` has nonzero values, which are units at all but
finitely many `ℓ`), we prove:

* the standard primes `p` are prime in `M`;
* a "unit-valued" irreducible `u` of `P` (`‖ev ℓ u‖ = 1` for all `ℓ`) is prime in `M`;
* **classification:** every prime of `M` is `±p` or a unit-valued irreducible of `P`.

Combined with the freezing schedule (`Schedule`), this gives the no-sum theorem for *all* primes of `M`.
-/

open MvPolynomial

namespace Failing

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

variable (τ : ∀ ℓ : Nat.Primes, ℕ → ℤ_[ℓ])

/-- The `ℓ`-adic value of `f ∈ ℚ[x⃗]` at the point `τ ℓ`. -/
noncomputable def ev (ℓ : Nat.Primes) : P →+* ℚ_[ℓ] :=
  eval₂Hom (Rat.castHom ℚ_[ℓ]) (fun n => ((τ ℓ n : ℤ_[ℓ]) : ℚ_[ℓ]))

lemma ev_C (ℓ : Nat.Primes) (q : ℚ) : ev τ ℓ (C q) = (q : ℚ_[ℓ]) := by
  simp [ev]

lemma ev_X (ℓ : Nat.Primes) (n : ℕ) : ev τ ℓ (X n) = ((τ ℓ n : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  simp [ev]

/-- The model `M = R_τ`. -/
noncomputable def M : Subring P where
  carrier := {f | ∀ ℓ, ‖ev τ ℓ f‖ ≤ 1}
  one_mem' := by intro ℓ; simp
  mul_mem' := by
    intro f g hf hg ℓ
    rw [map_mul, norm_mul]
    exact mul_le_one₀ (hf ℓ) (norm_nonneg _) (hg ℓ)
  zero_mem' := by intro ℓ; simp
  add_mem' := by
    intro f g hf hg ℓ
    rw [map_add]
    exact (Padic.nonarchimedean _ _).trans (max_le (hf ℓ) (hg ℓ))
  neg_mem' := by
    intro f hf ℓ
    rw [map_neg, norm_neg]
    exact hf ℓ

lemma mem_M {f : P} : f ∈ M τ ↔ ∀ ℓ, ‖ev τ ℓ f‖ ≤ 1 := Iff.rfl

lemma X_mem (n : ℕ) : X n ∈ M τ := by
  intro ℓ
  rw [ev_X]
  exact PadicInt.norm_le_one _

lemma intPoly_mem {f : P} (hf : f ∈ IntPoly) : f ∈ M τ := by
  obtain ⟨g, rfl⟩ := hf
  induction g using MvPolynomial.induction_on with
  | C a =>
    intro ℓ
    rw [map_C, show (Int.castRingHom ℚ) a = ((a : ℚ)) from rfl, ev_C]
    exact_mod_cast Padic.norm_int_le_one a
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul_X f n hf => rw [map_mul, map_X]; exact mul_mem hf (X_mem τ n)

/-- Hypothesis `(*)`. -/
structure Star : Prop where
  ne_zero : ∀ f : P, f ≠ 0 → ∀ ℓ, ev τ ℓ f ≠ 0
  finite : ∀ f : P, f ≠ 0 → {ℓ | ‖ev τ ℓ f‖ ≠ 1}.Finite

/-- `u` has unit value at every prime. -/
def UnitVal (u : P) : Prop := ∀ ℓ, ‖ev τ ℓ u‖ = 1

/-! ### Rational elements -/

lemma padicNorm_gt_one {ℓ : ℕ} [Fact ℓ.Prime] {q : ℚ} (hdvd : ℓ ∣ q.den) : 1 < padicNorm ℓ q := by
  have hq : q = (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by push_cast; exact (Rat.num_div_den q).symm
  have hnum : padicNorm ℓ (q.num : ℚ) = 1 := by
    refine le_antisymm (padicNorm.of_int _) (not_lt.mp fun h => ?_)
    rw [padicNorm.int_lt_one_iff] at h
    have h1 : ℓ ∣ Nat.gcd q.num.natAbs q.den :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h) hdvd
    rw [q.reduced] at h1
    exact (Fact.out : ℓ.Prime).one_lt.ne' (Nat.dvd_one.mp h1)
  have hden : padicNorm ℓ ((q.den : ℤ) : ℚ) < 1 := by
    rw [padicNorm.int_lt_one_iff]; exact_mod_cast hdvd
  have hden0 : padicNorm ℓ ((q.den : ℤ) : ℚ) ≠ 0 := by
    intro h0; have := padicNorm.zero_of_padicNorm_eq_zero h0; exact_mod_cast q.den_nz (by exact_mod_cast this)
  rw [hq, padicNorm.div, hnum]
  exact one_lt_one_div (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden0)) hden

lemma rat_norm_gt_one (ℓ : Nat.Primes) {q : ℚ} (hdvd : (ℓ : ℕ) ∣ q.den) :
    1 < ‖((q : ℚ) : ℚ_[ℓ])‖ := by
  rw [Padic.eq_padicNorm]; exact_mod_cast padicNorm_gt_one hdvd

lemma rat_mem_iff_int (q : ℚ) : C q ∈ M τ ↔ ∃ z : ℤ, q = z := by
  constructor
  · intro h
    refine ⟨q.num, ?_⟩
    by_contra hne
    have hden : q.den ≠ 1 := fun h1 => hne (by rw [← Rat.num_div_den q, h1]; simp)
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hden
    have hle := h ⟨ℓ, hℓ⟩
    erw [ev_C] at hle
    exact absurd hle (not_le.mpr (rat_norm_gt_one ⟨ℓ, hℓ⟩ hdvd))
  · rintro ⟨z, rfl⟩
    intro ℓ
    rw [ev_C]
    exact_mod_cast Padic.norm_int_le_one z

/-! ### Norms of rational constants -/

lemma norm_prime_cast (ℓ p : Nat.Primes) :
    ‖(((p : ℕ) : ℚ) : ℚ_[ℓ])‖ = if ℓ = p then ((ℓ : ℕ) : ℝ)⁻¹ else 1 := by
  split_ifs with h
  · subst h; push_cast; exact Padic.norm_p
  · push_cast
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes ℓ.property p.property).mpr (fun h' => h (Subtype.ext h'))

lemma ev_C_mul (ℓ : Nat.Primes) (q : ℚ) (f : P) :
    ‖ev τ ℓ (C q * f)‖ = ‖((q : ℚ) : ℚ_[ℓ])‖ * ‖ev τ ℓ f‖ := by
  rw [map_mul, norm_mul, ev_C]

/-- Multiplying by `1/p` keeps an element of `M` in `M` iff its `p`-adic value is a non-unit. -/
lemma div_p_mem_iff (p : Nat.Primes) {f : P} (hf : f ∈ M τ) :
    C ((p : ℚ)⁻¹) * f ∈ M τ ↔ ‖ev τ p f‖ < 1 := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  constructor
  · intro h
    have h1 := h p
    rw [ev_C_mul, show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl, Rat.cast_inv, norm_inv,
      norm_prime_cast, if_pos rfl, inv_inv] at h1
    have : ‖ev τ p f‖ ≤ ((p : ℕ) : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀' hp0]; exact h1
    exact this.trans_lt (inv_lt_one_of_one_lt₀ hp1)
  · intro h ℓ
    rw [ev_C_mul, show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl, Rat.cast_inv, norm_inv,
      norm_prime_cast]
    split_ifs with hℓ
    · subst hℓ
      rw [inv_inv]
      have : ‖ev τ ℓ f‖ ≤ ((ℓ : ℕ) : ℝ) ^ (-1 : ℤ) := by
        rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simpa using h
      rw [zpow_neg_one] at this
      calc ((ℓ : ℕ) : ℝ) * ‖ev τ ℓ f‖ ≤ ((ℓ : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left this hp0.le
        _ = 1 := mul_inv_cancel₀ hp0.ne'
    · rw [inv_one, one_mul]; exact hf ℓ

lemma natCast_P (n : ℕ) : ((n : ℕ) : P) = C (n : ℚ) := (map_natCast C n).symm

lemma natPrime_mem (p : Nat.Primes) : ((p : ℕ) : P) ∈ M τ :=
  intPoly_mem τ ⟨((p : ℕ) : MvPolynomial ℕ ℤ), by simp⟩

lemma norm_ev_natPrime (p : Nat.Primes) : ‖ev τ p ((p : ℕ) : P)‖ = ((p : ℕ) : ℝ)⁻¹ := by
  rw [natCast_P, ev_C]
  have := norm_prime_cast p p
  rw [if_pos rfl] at this
  exact this

/-- `p` divides `f` in `M` iff the `p`-adic value of `f` is a non-unit. -/
lemma p_dvd_iff (p : Nat.Primes) {f : P} (hf : f ∈ M τ) :
    (∃ k ∈ M τ, f = (p : ℕ) * k) ↔ ‖ev τ p f‖ < 1 := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [map_mul, norm_mul, norm_ev_natPrime]
    calc ((p : ℕ) : ℝ)⁻¹ * ‖ev τ p k‖ ≤ ((p : ℕ) : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hk p) (by positivity)
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hp1
  · intro h
    refine ⟨C ((p : ℚ)⁻¹) * f, (div_p_mem_iff τ p hf).mpr h, ?_⟩
    have hp0 : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    rw [natCast_P, ← mul_assoc, ← C_mul, show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl,
      mul_inv_cancel₀ hp0, C_1, one_mul]

/-- The standard primes are prime in `M`. -/
theorem std_prime (p : Nat.Primes) : Prime (⟨(p : ℕ), natPrime_mem τ p⟩ : M τ) := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at h'
    rw [natCast_P, C_eq_zero] at h'
    exact p.property.ne_zero (by exact_mod_cast h')
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 := congrArg Subtype.val hv
    simp only [Subring.coe_mul, OneMemClass.coe_one] at h1
    have := (p_dvd_iff τ p (one_mem (M τ))).mp ⟨v.1, v.2, h1.symm⟩
    simp at this
  · rintro a b ⟨k, hk⟩
    have hk' := congrArg Subtype.val hk
    simp only [Subring.coe_mul] at hk'
    have hab : ‖ev τ p (a.1 * b.1)‖ < 1 :=
      (p_dvd_iff τ p (mul_mem a.2 b.2)).mp ⟨k.1, k.2, hk'⟩
    rw [map_mul, norm_mul] at hab
    have ha := a.2 p
    have hb := b.2 p
    by_cases ha1 : ‖ev τ p a.1‖ < 1
    · left
      obtain ⟨c, hc, hac⟩ := (p_dvd_iff τ p a.2).mpr ha1
      exact ⟨⟨c, hc⟩, Subtype.ext hac⟩
    · right
      have ha1' : ‖ev τ p a.1‖ = 1 := le_antisymm ha (not_lt.mp ha1)
      rw [ha1', one_mul] at hab
      obtain ⟨c, hc, hbc⟩ := (p_dvd_iff τ p b.2).mpr hab
      exact ⟨⟨c, hc⟩, Subtype.ext hbc⟩

/-- A unit-valued irreducible of `P` is prime in `M`. -/
theorem unitVal_prime {u : P} (hu : UnitVal τ u) (hirr : Irreducible u) :
    Prime (⟨u, fun ℓ => (hu ℓ).le⟩ : M τ) := by
  have hpr : Prime u := hirr.prime
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact hirr.ne_zero (congrArg Subtype.val h)
  · intro hU
    obtain ⟨v, hv⟩ := hU.exists_right_inv
    exact hirr.not_isUnit (IsUnit.of_mul_eq_one v.1 (congrArg Subtype.val hv))
  · rintro a b ⟨k, hk⟩
    have hk' := congrArg Subtype.val hk
    simp only [Subring.coe_mul] at hk'
    rcases hpr.dvd_or_dvd ⟨k.1, hk'⟩ with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      refine ⟨⟨c, fun ℓ => ?_⟩, Subtype.ext hc⟩
      have := a.2 ℓ
      rwa [hc, map_mul, norm_mul, hu ℓ, one_mul] at this
    · right
      refine ⟨⟨c, fun ℓ => ?_⟩, Subtype.ext hc⟩
      have := b.2 ℓ
      rwa [hc, map_mul, norm_mul, hu ℓ, one_mul] at this

lemma norm_rat_prod (ℓ : Nat.Primes) (S : Finset Nat.Primes) (e : Nat.Primes → ℤ) :
    ‖(((∏ p ∈ S, ((p : ℕ) : ℚ) ^ e p : ℚ)) : ℚ_[ℓ])‖ =
      if ℓ ∈ S then (((ℓ : ℕ) : ℝ)⁻¹) ^ e ℓ else 1 := by
  rw [Rat.cast_prod, norm_prod]
  simp_rw [Rat.cast_zpow, norm_zpow]
  have : ∀ p ∈ S, ‖(((p : ℕ) : ℚ) : ℚ_[ℓ])‖ ^ e p = if ℓ = p then (((ℓ : ℕ) : ℝ)⁻¹) ^ e ℓ else 1 := by
    intro p _
    rw [norm_prime_cast]
    split_ifs with h
    · subst h; rfl
    · exact one_zpow _
  rw [Finset.prod_congr rfl this, Finset.prod_ite_eq]

/-- Every nonzero element has a unit-valued rational multiple. -/
lemma exists_unitVal (hS : Star τ) {f : P} (hf : f ≠ 0) : ∃ q : ℚ, q ≠ 0 ∧ UnitVal τ (C q * f) := by
  set S := (hS.finite f hf).toFinset
  refine ⟨∏ p ∈ S, ((p : ℕ) : ℚ) ^ (-(ev τ p f).valuation), ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ ?_
    exact_mod_cast p.property.ne_zero
  · intro ℓ
    rw [ev_C_mul, norm_rat_prod]
    have hne := hS.ne_zero f hf ℓ
    have hℓ0 : ((ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ℓ.property.ne_zero
    split_ifs with hmem
    · rw [Padic.norm_eq_zpow_neg_valuation hne, inv_zpow', neg_neg, ← zpow_add₀ hℓ0, add_neg_cancel,
        zpow_zero]
    · rw [one_mul]
      have : ℓ ∉ {ℓ | ‖ev τ ℓ f‖ ≠ 1} := by simpa [S] using hmem
      simpa using this

/-! ### Classification of the primes of `M` -/

lemma C_mem_of_norm {r : ℚ} (h : ∀ ℓ : Nat.Primes, ‖((r : ℚ) : ℚ_[ℓ])‖ ≤ 1) : C r ∈ M τ := by
  intro ℓ; rw [ev_C]; exact h ℓ

lemma int_unit {c q : ℤ} (h : (c : ℚ) * q = 1) : c = 1 ∨ c = -1 := by
  have : c * q = 1 := by exact_mod_cast h
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one q this)

lemma isUnit_P {f : P} : IsUnit f ↔ ∃ q : ℚ, q ≠ 0 ∧ f = C q := by
  rw [isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero]

lemma val_ne_zero {A : M τ} (hA : Prime A) : A.1 ≠ 0 := fun h => hA.ne_zero (Subtype.ext h)

lemma dvd_M_val {A B : M τ} (h : A ∣ B) : ∃ k ∈ M τ, B.1 = A.1 * k := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k.1, k.2, congrArg Subtype.val hk⟩

/-- A prime of `M` that is not a unit of `P` is irreducible in `P`. -/
lemma irreducible_of_prime (hS : Star τ) {A : M τ} (hA : Prime A) (hnu : ¬ IsUnit A.1) :
    Irreducible A.1 := by
  refine ⟨hnu, fun a b hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hau, hbu⟩ := hcon
  have hA0 := val_ne_zero τ hA
  have ha0 : a ≠ 0 := by rintro rfl; exact hA0 (by rw [hab, zero_mul])
  have hb0 : b ≠ 0 := by rintro rfl; exact hA0 (by rw [hab, mul_zero])
  obtain ⟨qa, hqa, ua⟩ := exists_unitVal τ hS ha0
  obtain ⟨qb, hqb, ub⟩ := exists_unitVal τ hS hb0
  set a' := C qa * a
  set b' := C qb * b
  set r : ℚ := (qa * qb)⁻¹
  have hr0 : r ≠ 0 := inv_ne_zero (mul_ne_zero hqa hqb)
  have hAeq : A.1 = C r * (a' * b') := by
    rw [hab]
    simp only [a', b', r]
    have : C (qa * qb)⁻¹ * (C qa * a * (C qb * b)) = (C (qa * qb)⁻¹ * C (qa * qb)) * (a * b) := by
      rw [map_mul C qa qb]; ring
    rw [this, ← map_mul, inv_mul_cancel₀ (mul_ne_zero hqa hqb), map_one, one_mul]
  have hrM : C r ∈ M τ := by
    intro ℓ
    have h := A.2 ℓ
    rw [hAeq, map_mul, norm_mul, map_mul, norm_mul, ua ℓ, ub ℓ, mul_one, mul_one] at h
    exact h
  have ha'M : a' ∈ M τ := fun ℓ => (ua ℓ).le
  have hb'M : b' ∈ M τ := fun ℓ => (ub ℓ).le
  have hdiv : A ∣ (⟨C r, hrM⟩ : M τ) * ((⟨a', ha'M⟩ : M τ) * ⟨b', hb'M⟩) :=
    ⟨1, by rw [mul_one]; exact Subtype.ext hAeq.symm⟩
  rcases hA.dvd_or_dvd hdiv with h1 | h1
  · obtain ⟨k, -, hk⟩ := dvd_M_val τ h1
    exact hnu (isUnit_of_dvd_unit ⟨k, hk⟩ ((isUnit_P).mpr ⟨r, hr0, rfl⟩))
  · rcases hA.dvd_or_dvd h1 with h2 | h2
    · obtain ⟨k, -, hk⟩ := dvd_M_val τ h2
      have ha'0 : a' ≠ 0 := mul_ne_zero (C_ne_zero.mpr hqa) ha0
      have : a' * 1 = a' * (C r * b' * k) := by
        rw [mul_one]; conv_lhs => rw [show a' = A.1 * k from hk, hAeq]
        ring
      have hu : IsUnit b' := IsUnit.of_mul_eq_one (C r * k)
        (by have := (mul_left_cancel₀ ha'0 this).symm; rw [← this]; ring)
      exact hbu (isUnit_of_mul_isUnit_right hu)
    · obtain ⟨k, -, hk⟩ := dvd_M_val τ h2
      have hb'0 : b' ≠ 0 := mul_ne_zero (C_ne_zero.mpr hqb) hb0
      have : b' * 1 = b' * (C r * a' * k) := by
        rw [mul_one]; conv_lhs => rw [show b' = A.1 * k from hk, hAeq]
        ring
      have hu : IsUnit a' := IsUnit.of_mul_eq_one (C r * k)
        (by have := (mul_left_cancel₀ hb'0 this).symm; rw [← this]; ring)
      exact hau (isUnit_of_mul_isUnit_right hu)

lemma C_cofactor {a z : ℚ} (hz : z ≠ 0) {k : P} (h : C a = C z * k) : k = C (a / z) := by
  have : k = C z⁻¹ * (C z * k) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul]
  rw [this, ← h, ← map_mul, div_eq_inv_mul]

lemma intC_mem (m : ℤ) : C (m : ℚ) ∈ M τ := (rat_mem_iff_int τ _).mpr ⟨m, rfl⟩

/-- A prime of `M` that is a constant is a standard prime `±p`. -/
lemma std_of_const {A : M τ} (hA : Prime A) {z : ℤ} (hz : A.1 = C (z : ℚ)) : StdPrime A.1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl; exact val_ne_zero τ hA (by rw [hz]; simp)
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz0
  set n := z.natAbs
  have hn1 : n ≠ 1 := by
    intro h1
    apply hA.not_isUnit
    refine IsUnit.of_mul_eq_one A (Subtype.ext ?_)
    simp only [Subring.coe_mul, OneMemClass.coe_one, hz, ← map_mul]
    have : z * z = 1 := by
      rcases Int.natAbs_eq z with h | h <;> rw [h, show z.natAbs = 1 from h1] <;> norm_num
    rw [show (z : ℚ) * z = ((z * z : ℤ) : ℚ) by push_cast; ring, this]; simp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpz : (p : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.minFac_dvd n)
  obtain ⟨m, hm⟩ := hpz
  have hpM := natPrime_mem τ ⟨p, hp⟩
  have hfac : A = (⟨(p : ℕ), hpM⟩ : M τ) * ⟨C (m : ℚ), intC_mem τ m⟩ := by
    apply Subtype.ext
    simp only [Subring.coe_mul, hz, natCast_P, ← map_mul, hm]
    push_cast; ring_nf
  rcases hA.dvd_or_dvd (dvd_of_eq hfac) with h | h
  · obtain ⟨k, hk, hk'⟩ := dvd_M_val τ h
    have hk'' : C ((p : ℕ) : ℚ) = C (z : ℚ) * k := by
      rw [← natCast_P, ← hz]; exact hk'
    have hk2 := C_cofactor hzq hk''
    obtain ⟨w, hw⟩ := (rat_mem_iff_int τ _).mp (hk2 ▸ hk)
    have hpw : (p : ℚ) = z * w := by
      field_simp at hw; linarith [hw]
    have hdiv : n ∣ p := by
      have : (p : ℤ) = z * w := by exact_mod_cast hpw
      have := congrArg Int.natAbs this
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact ⟨w.natAbs, this⟩
    have hnp : n = p := by
      rcases (Nat.Prime.eq_one_or_self_of_dvd hp n hdiv) with h | h
      · exact absurd h hn1
      · exact h
    refine ⟨p, hp, ?_⟩
    rw [hz, natCast_P]
    rcases Int.natAbs_eq z with h | h
    · left; rw [h]; simp [n, hnp]
    · right; rw [h]; simp [n, hnp]
  · obtain ⟨k, hk, hk'⟩ := dvd_M_val τ h
    have hk'' : C (m : ℚ) = C (z : ℚ) * k := by
      rw [← hz]; exact hk'
    have hk2 := C_cofactor hzq hk''
    obtain ⟨w, hw⟩ := (rat_mem_iff_int τ _).mp (hk2 ▸ hk)
    have hmw : (m : ℚ) = z * w := by
      field_simp at hw; linarith [hw]
    have : (z : ℚ) = p * (z * w) := by rw [← hmw]; exact_mod_cast hm
    have h1 : (1 : ℚ) = p * w := by
      have := this
      field_simp at this ⊢
      nlinarith [this]
    have h1' : (1 : ℤ) = p * w := by exact_mod_cast h1
    have : (p : ℤ) ∣ 1 := ⟨w, h1'⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    exact absurd (by exact_mod_cast this : p = 1) hp.one_lt.ne'

/-- **Classification (B4 Lemma C).** Every prime of `M` is a standard prime `±p`, or `±u` for a
unit-valued irreducible `u` of `P`. -/
theorem prime_classify (hS : Star τ) {A : M τ} (hA : Prime A) :
    StdPrime A.1 ∨ ∃ u, UnitVal τ u ∧ Irreducible u ∧ (A.1 = u ∨ A.1 = -u) := by
  by_cases hu : IsUnit A.1
  · left
    obtain ⟨q, -, hq⟩ := isUnit_P.mp hu
    obtain ⟨z, rfl⟩ := (rat_mem_iff_int τ q).mp (hq ▸ A.2)
    exact std_of_const τ hA hq
  · right
    have hirr := irreducible_of_prime τ hS hA hu
    have hA0 := val_ne_zero τ hA
    obtain ⟨q, hq0, hU⟩ := exists_unitVal τ hS hA0
    set u := C q * A.1
    have hAu : A.1 = C q⁻¹ * u := by
      simp only [u]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
    have hcM : C q⁻¹ ∈ M τ := by
      intro ℓ
      have h := A.2 ℓ
      rw [hAu, map_mul, norm_mul, hU ℓ, mul_one] at h
      exact h
    have huM : u ∈ M τ := fun ℓ => (hU ℓ).le
    have hfac : A = (⟨C q⁻¹, hcM⟩ : M τ) * ⟨u, huM⟩ := Subtype.ext hAu
    rcases hA.dvd_or_dvd (dvd_of_eq hfac) with h | h
    · obtain ⟨k, -, hk⟩ := dvd_M_val τ h
      exact absurd (isUnit_of_dvd_unit ⟨k, hk⟩ (isUnit_P.mpr ⟨q⁻¹, inv_ne_zero hq0, rfl⟩)) hu
    · obtain ⟨k, hk, hk'⟩ := dvd_M_val τ h
      -- u = A * k and u = C q * A, so k = C q
      have hkq : k = C q := by
        have : A.1 * k = A.1 * C q := by
          have h2 : (⟨u, huM⟩ : M τ).1 = u := rfl
          rw [← hk', h2, mul_comm]
        exact mul_left_cancel₀ hA0 this
      obtain ⟨w, hw⟩ := (rat_mem_iff_int τ q).mp (hkq ▸ hk)
      obtain ⟨v, hv⟩ := (rat_mem_iff_int τ q⁻¹).mp hcM
      have hvw : (v : ℚ) * w = 1 := by rw [← hv, ← hw, inv_mul_cancel₀ hq0]
      rcases int_unit hvw with h1 | h1
      · -- v = 1, so q = 1
        have hq1 : q = 1 := by
          have : q⁻¹ = 1 := by rw [hv, h1]; simp
          exact inv_eq_one.mp this
        refine ⟨u, hU, ?_, Or.inl ?_⟩
        · simp only [u, hq1, map_one, one_mul]; exact hirr
        · simp only [u, hq1, map_one, one_mul]
      · have hq1 : q = -1 := by
          have : q⁻¹ = -1 := by rw [hv, h1]; simp
          rw [← inv_inv q, this, inv_neg, inv_one]
        refine ⟨u, hU, ?_, Or.inr ?_⟩
        · simp only [u, hq1, map_neg, map_one, neg_mul, one_mul]; exact Associated.irreducible ⟨-1, by simp⟩ hirr
        · simp only [u, hq1, map_neg, map_one, neg_mul, one_mul, neg_neg]

/-! ### The freezing schedule, and the failure of Goldbach in `M` -/

/-- What the freezing construction delivers: the normalised primes `π n` with fresh primes `ℓ n`
(as in `FreezeData`), and every unit-valued irreducible is some `±π n`. -/
structure Schedule where
  D : FreezeData
  covers : ∀ u : P, UnitVal τ u → Irreducible u → ∃ n, u = D.π n ∨ u = -D.π n

lemma modelPrime_of_prime (hS : Star τ) (Sch : Schedule τ) {A : M τ} (hA : Prime A) :
    ModelPrime Sch.D A.1 := by
  rcases prime_classify τ hS hA with h | ⟨u, hU, hirr, hAu⟩
  · exact Or.inl h
  · obtain ⟨n, hn⟩ := Sch.covers u hU hirr
    right; refine ⟨n, ?_⟩
    rcases hAu with h1 | h1 <;> rcases hn with h | h <;> rw [h1, h]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

lemma target_mem (k : ℤ) : target k ∈ M τ := intPoly_mem τ (target_intPoly k)

/-- **Theorem (B4 Thm 2.4, ring-theoretic part).** Given `(*)` and a freezing schedule, if `A, B` are
primes of `M = R_τ` and `A + B` is an integer polynomial, then both are standard or `B = -A`.
In particular no `2x₀ + 2k` is a sum of two primes of `M`. -/
theorem M_no_sum (hS : Star τ) (Sch : Schedule τ) {A B : M τ} (hA : Prime A) (hB : Prime B)
    (hAB : A.1 + B.1 ∈ IntPoly) : (StdPrime A.1 ∧ StdPrime B.1) ∨ B = -A := by
  rcases no_sum Sch.D (modelPrime_of_prime τ hS Sch hA) (modelPrime_of_prime τ hS Sch hB) hAB with
    h | h
  · exact Or.inl h
  · exact Or.inr (Subtype.ext h)

theorem M_goldbach_fails (hS : Star τ) (Sch : Schedule τ) (k : ℤ) {A B : M τ}
    (hA : Prime A) (hB : Prime B) : A + B ≠ ⟨target k, target_mem τ k⟩ := by
  intro h
  exact goldbach_fails Sch.D k (modelPrime_of_prime τ hS Sch hA) (modelPrime_of_prime τ hS Sch hB)
    (congrArg Subtype.val h)

end Failing
