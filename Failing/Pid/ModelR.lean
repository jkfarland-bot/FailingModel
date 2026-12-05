module

public import Failing.Pid.Union
public import Failing.Model

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false

/-!
# Lemma R (B5 §2.3) for a general skeleton

`R` is a `ℚ`-algebra domain whose units are the nonzero rationals, with `ℓ`-adic values
`ev ℓ : R →+* ℚ_ℓ`. The model is `M = { f ∈ R : ‖ev ℓ f‖ ≤ 1 for all ℓ }`. Under `(*)` we classify
the primes of `M` (as in the UFD rung), and when `R` is a Bézout UFD in which every element has a
nonzero integer multiple in `M`, we prove that `M` is a UFD and a Bézout domain, hence a PID.
-/

namespace FailingR

open Failing

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-! ### Bézout UFDs are PIDs -/

theorem isBezout_of_relPrime {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h : ∀ a b : R, IsRelPrime a b → IsCoprime a b) : IsBezout R := by
  classical
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  obtain ⟨x', y', hx, hy, hg⟩ := extract_gcd x y
  set g := gcd x y
  obtain ⟨u, v, huv⟩ := h x' y' (gcd_isUnit_iff_isRelPrime.1 hg)
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.mem_span_singleton'.2 ⟨x', by rw [hx, mul_comm]⟩
    · exact Ideal.mem_span_singleton'.2 ⟨y', by rw [hy, mul_comm]⟩
  · have hgxy : g = u * x + v * y := by
      calc g = g * (u * x' + v * y') := by rw [huv, mul_one]
        _ = u * (g * x') + v * (g * y') := by ring
        _ = u * x + v * y := by rw [← hx, ← hy]
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
    rw [hgxy]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem pid_of_relPrime {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h : ∀ a b : R, IsRelPrime a b → IsCoprime a b) : IsPrincipalIdealRing R := by
  haveI := isBezout_of_relPrime h
  exact ((IsBezout.TFAE (R := R)).out 2 3).2 ‹_›

/-- **Lemma S(b): the skeleton `D` is a PID.** -/
theorem D_pid : IsPrincipalIdealRing Failing.Pid.D := by
  haveI := Failing.Pid.D_ufd
  exact pid_of_relPrime Failing.Pid.D_bezout

/-! ### The model -/

section Model

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
variable (ev : ∀ ℓ : Nat.Primes, R →+* ℚ_[ℓ])

local notation "CR" => algebraMap ℚ R

lemma evC (ℓ : Nat.Primes) (q : ℚ) : ev ℓ (CR q) = (q : ℚ_[ℓ]) :=
  eq_ratCast ((ev ℓ).comp (algebraMap ℚ R)) q

/-- The model `M`. -/
noncomputable def MR : Subring R where
  carrier := {f | ∀ ℓ, ‖ev ℓ f‖ ≤ 1}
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

lemma mem_MR {f : R} : f ∈ MR ev ↔ ∀ ℓ, ‖ev ℓ f‖ ≤ 1 := Iff.rfl

/-- Hypothesis `(*)`. -/
structure StarR : Prop where
  ne_zero : ∀ f : R, f ≠ 0 → ∀ ℓ, ev ℓ f ≠ 0
  finite : ∀ f : R, f ≠ 0 → {ℓ | ‖ev ℓ f‖ ≠ 1}.Finite

/-- `u` has unit value at every prime. -/
def UnitValR (u : R) : Prop := ∀ ℓ, ‖ev ℓ u‖ = 1

variable (R) in
/-- The units of `R` are the nonzero rationals. -/
def RatUnits : Prop := ∀ f : R, IsUnit f → ∃ q : ℚ, q ≠ 0 ∧ f = algebraMap ℚ R q

def StdPrimeR (A : R) : Prop := ∃ p : ℕ, p.Prime ∧ (A = p ∨ A = -p)

lemma isUnit_R (hU : RatUnits R) {f : R} : IsUnit f ↔ ∃ q : ℚ, q ≠ 0 ∧ f = CR q := by
  refine ⟨hU f, ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact (isUnit_iff_ne_zero.2 hq).map _

lemma rat_mem_iff_int (q : ℚ) : CR q ∈ MR ev ↔ ∃ z : ℤ, q = z := by
  constructor
  · intro h
    refine ⟨q.num, ?_⟩
    by_contra hne
    have hden : q.den ≠ 1 := fun h1 => hne (by rw [← Rat.num_div_den q, h1]; simp)
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hden
    have hle := h ⟨ℓ, hℓ⟩
    erw [evC] at hle
    exact absurd hle (not_le.mpr (rat_norm_gt_one ⟨ℓ, hℓ⟩ hdvd))
  · rintro ⟨z, rfl⟩
    intro ℓ
    rw [evC]
    exact_mod_cast Padic.norm_int_le_one z

lemma evC_mul (ℓ : Nat.Primes) (q : ℚ) (f : R) :
    ‖ev ℓ (CR q * f)‖ = ‖((q : ℚ) : ℚ_[ℓ])‖ * ‖ev ℓ f‖ := by
  rw [map_mul, norm_mul, evC]

/-- Multiplying by `1/p` keeps an element of `M` in `M` iff its `p`-adic value is a non-unit. -/
lemma div_p_mem_iff (p : Nat.Primes) {f : R} (hf : f ∈ MR ev) :
    CR ((p : ℚ)⁻¹) * f ∈ MR ev ↔ ‖ev p f‖ < 1 := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  constructor
  · intro h
    have h1 := h p
    rw [evC_mul, show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl, Rat.cast_inv, norm_inv,
      norm_prime_cast, if_pos rfl, inv_inv] at h1
    have : ‖ev p f‖ ≤ ((p : ℕ) : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀' hp0]; exact h1
    exact this.trans_lt (inv_lt_one_of_one_lt₀ hp1)
  · intro h ℓ
    rw [evC_mul, show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl, Rat.cast_inv, norm_inv,
      norm_prime_cast]
    split_ifs with hℓ
    · subst hℓ
      rw [inv_inv]
      have : ‖ev ℓ f‖ ≤ ((ℓ : ℕ) : ℝ) ^ (-1 : ℤ) := by
        rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simpa using h
      rw [zpow_neg_one] at this
      calc ((ℓ : ℕ) : ℝ) * ‖ev ℓ f‖ ≤ ((ℓ : ℕ) : ℝ) * ((ℓ : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left this hp0.le
        _ = 1 := mul_inv_cancel₀ hp0.ne'
    · rw [inv_one, one_mul]; exact hf ℓ

lemma natCast_R (n : ℕ) : ((n : ℕ) : R) = CR (n : ℚ) := (map_natCast CR n).symm

lemma natPrime_mem (p : Nat.Primes) : ((p : ℕ) : R) ∈ MR ev :=
  by rw [natCast_R]; exact (rat_mem_iff_int ev _).2 ⟨p, by simp⟩

lemma norm_ev_natPrime (p : Nat.Primes) : ‖ev p ((p : ℕ) : R)‖ = ((p : ℕ) : ℝ)⁻¹ := by
  rw [natCast_R, evC]
  have := norm_prime_cast p p
  rw [if_pos rfl] at this
  exact this

/-- `p` divides `f` in `M` iff the `p`-adic value of `f` is a non-unit. -/
lemma p_dvd_iff (p : Nat.Primes) {f : R} (hf : f ∈ MR ev) :
    (∃ k ∈ MR ev, f = (p : ℕ) * k) ↔ ‖ev p f‖ < 1 := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [map_mul, norm_mul, norm_ev_natPrime]
    calc ((p : ℕ) : ℝ)⁻¹ * ‖ev p k‖ ≤ ((p : ℕ) : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hk p) (by positivity)
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hp1
  · intro h
    refine ⟨CR ((p : ℚ)⁻¹) * f, (div_p_mem_iff ev p hf).mpr h, ?_⟩
    have hp0 : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    rw [natCast_R, ← mul_assoc, ← map_mul, show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl,
      mul_inv_cancel₀ hp0, map_one, one_mul]

/-- The standard primes are prime in `M`. -/
theorem std_prime (p : Nat.Primes) : Prime (⟨(p : ℕ), natPrime_mem ev p⟩ : MR ev) := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at h'
    rw [natCast_R] at h'
    have h'' : ((p : ℕ) : ℚ) = 0 := (algebraMap ℚ R).injective (h'.trans (map_zero _).symm)
    exact p.property.ne_zero (by exact_mod_cast h'')
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 := congrArg Subtype.val hv
    simp only [Subring.coe_mul, OneMemClass.coe_one] at h1
    have := (p_dvd_iff ev p (one_mem (MR ev))).mp ⟨v.1, v.2, h1.symm⟩
    simp at this
  · rintro a b ⟨k, hk⟩
    have hk' := congrArg Subtype.val hk
    simp only [Subring.coe_mul] at hk'
    have hab : ‖ev p (a.1 * b.1)‖ < 1 :=
      (p_dvd_iff ev p (mul_mem a.2 b.2)).mp ⟨k.1, k.2, hk'⟩
    rw [map_mul, norm_mul] at hab
    have ha := a.2 p
    have hb := b.2 p
    by_cases ha1 : ‖ev p a.1‖ < 1
    · left
      obtain ⟨c, hc, hac⟩ := (p_dvd_iff ev p a.2).mpr ha1
      exact ⟨⟨c, hc⟩, Subtype.ext hac⟩
    · right
      have ha1' : ‖ev p a.1‖ = 1 := le_antisymm ha (not_lt.mp ha1)
      rw [ha1', one_mul] at hab
      obtain ⟨c, hc, hbc⟩ := (p_dvd_iff ev p b.2).mpr hab
      exact ⟨⟨c, hc⟩, Subtype.ext hbc⟩

/-- A unit-valued irreducible of `R` is prime in `M`. -/
theorem unitVal_prime {u : R} (hu : UnitValR ev u) (hpr : Prime u) :
    Prime (⟨u, fun ℓ => (hu ℓ).le⟩ : MR ev) := by
  have hirr : Irreducible u := hpr.irreducible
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

/-- Every nonzero element has a unit-valued rational multiple. -/
lemma exists_unitVal (hS : StarR ev) {f : R} (hf : f ≠ 0) : ∃ q : ℚ, q ≠ 0 ∧ UnitValR ev (CR q * f) := by
  set S := (hS.finite f hf).toFinset
  refine ⟨∏ p ∈ S, ((p : ℕ) : ℚ) ^ (-(ev p f).valuation), ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ ?_
    exact_mod_cast p.property.ne_zero
  · intro ℓ
    rw [evC_mul, norm_rat_prod]
    have hne := hS.ne_zero f hf ℓ
    have hℓ0 : ((ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ℓ.property.ne_zero
    split_ifs with hmem
    · rw [Padic.norm_eq_zpow_neg_valuation hne, inv_zpow', neg_neg, ← zpow_add₀ hℓ0, add_neg_cancel,
        zpow_zero]
    · rw [one_mul]
      have : ℓ ∉ {ℓ | ‖ev ℓ f‖ ≠ 1} := by simpa [S] using hmem
      simpa using this

/-! ### Classification of the primes of `M` -/

/-- A positive standard denominator suffices to bring an element into the residue model. -/
lemma exists_nat_mul_mem (hS : StarR ev) (y : R) :
    ∃ d : ℕ, d ≠ 0 ∧ (d : R) * y ∈ MR ev := by
  by_cases hy : y = 0
  · exact ⟨1, one_ne_zero, by rw [hy, mul_zero]; exact zero_mem _⟩
  obtain ⟨q, hq, hu⟩ := exists_unitVal ev hS hy
  have hm : CR q * y ∈ MR ev := fun ℓ => (hu ℓ).le
  have key : ((q.num : ℤ) : R) * y ∈ MR ev := by
    have e : ((q.num : ℤ) : R) * y = ((q.den : ℕ) : R) * (CR q * y) := by
      rw [← mul_assoc]; congr 1
      rw [show ((q.num : ℤ) : R) = CR (q.num : ℚ) by simp,
        show ((q.den : ℕ) : R) = CR (q.den : ℚ) by simp, ← map_mul,
        mul_comm (q.den : ℚ), Rat.mul_den_eq_num]
    rw [e]
    exact mul_mem (natCast_mem _ _) hm
  refine ⟨q.num.natAbs, Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq), ?_⟩
  have hc : ((q.num.natAbs : ℕ) : R) = (((q.num.natAbs : ℕ) : ℤ) : R) := by simp
  rw [hc, Int.natCast_natAbs]
  rcases abs_choice q.num with h | h
  · rw [h]; exact key
  · rw [h, Int.cast_neg, neg_mul]; exact neg_mem key

lemma C_mem_of_norm {r : ℚ} (h : ∀ ℓ : Nat.Primes, ‖((r : ℚ) : ℚ_[ℓ])‖ ≤ 1) : CR r ∈ MR ev := by
  intro ℓ; rw [evC]; exact h ℓ

lemma val_ne_zero {A : MR ev} (hA : Prime A) : A.1 ≠ 0 := fun h => hA.ne_zero (Subtype.ext h)

lemma dvd_M_val {A B : MR ev} (h : A ∣ B) : ∃ k ∈ MR ev, B.1 = A.1 * k := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k.1, k.2, congrArg Subtype.val hk⟩

/-- A prime of `M` that is not a unit of `R` is irreducible in `R`. -/
lemma irreducible_of_prime (hU : RatUnits R) (hS : StarR ev) {A : MR ev} (hA : Prime A) (hnu : ¬ IsUnit A.1) :
    Irreducible A.1 := by
  refine ⟨hnu, fun a b hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hau, hbu⟩ := hcon
  have hA0 := val_ne_zero ev hA
  have ha0 : a ≠ 0 := by rintro rfl; exact hA0 (by rw [hab, zero_mul])
  have hb0 : b ≠ 0 := by rintro rfl; exact hA0 (by rw [hab, mul_zero])
  obtain ⟨qa, hqa, ua⟩ := exists_unitVal ev hS ha0
  obtain ⟨qb, hqb, ub⟩ := exists_unitVal ev hS hb0
  set a' := CR qa * a
  set b' := CR qb * b
  set r : ℚ := (qa * qb)⁻¹
  have hr0 : r ≠ 0 := inv_ne_zero (mul_ne_zero hqa hqb)
  have hAeq : A.1 = CR r * (a' * b') := by
    rw [hab]
    simp only [a', b', r]
    have : CR (qa * qb)⁻¹ * (CR qa * a * (CR qb * b)) = (CR (qa * qb)⁻¹ * CR (qa * qb)) * (a * b) := by
      rw [map_mul CR qa qb]; ring
    rw [this, ← map_mul, inv_mul_cancel₀ (mul_ne_zero hqa hqb), map_one, one_mul]
  have hrM : CR r ∈ MR ev := by
    intro ℓ
    have h := A.2 ℓ
    rw [hAeq, map_mul, norm_mul, map_mul, norm_mul, ua ℓ, ub ℓ, mul_one, mul_one] at h
    exact h
  have ha'M : a' ∈ MR ev := fun ℓ => (ua ℓ).le
  have hb'M : b' ∈ MR ev := fun ℓ => (ub ℓ).le
  have hdiv : A ∣ (⟨CR r, hrM⟩ : MR ev) * ((⟨a', ha'M⟩ : MR ev) * ⟨b', hb'M⟩) :=
    ⟨1, by rw [mul_one]; exact Subtype.ext hAeq.symm⟩
  rcases hA.dvd_or_dvd hdiv with h1 | h1
  · obtain ⟨k, -, hk⟩ := dvd_M_val ev h1
    exact hnu (isUnit_of_dvd_unit ⟨k, hk⟩ ((isUnit_R hU).mpr ⟨r, hr0, rfl⟩))
  · rcases hA.dvd_or_dvd h1 with h2 | h2
    · obtain ⟨k, -, hk⟩ := dvd_M_val ev h2
      have ha'0 : a' ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hqa) ha0
      have : a' * 1 = a' * (CR r * b' * k) := by
        rw [mul_one]; conv_lhs => rw [show a' = A.1 * k from hk, hAeq]
        ring
      have hu : IsUnit b' := IsUnit.of_mul_eq_one (CR r * k)
        (by have := (mul_left_cancel₀ ha'0 this).symm; rw [← this]; ring)
      exact hbu (isUnit_of_mul_isUnit_right hu)
    · obtain ⟨k, -, hk⟩ := dvd_M_val ev h2
      have hb'0 : b' ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hqb) hb0
      have : b' * 1 = b' * (CR r * a' * k) := by
        rw [mul_one]; conv_lhs => rw [show b' = A.1 * k from hk, hAeq]
        ring
      have hu : IsUnit a' := IsUnit.of_mul_eq_one (CR r * k)
        (by have := (mul_left_cancel₀ hb'0 this).symm; rw [← this]; ring)
      exact hau (isUnit_of_mul_isUnit_right hu)

lemma C_cofactor {a z : ℚ} (hz : z ≠ 0) {k : R} (h : CR a = CR z * k) : k = CR (a / z) := by
  have : k = CR z⁻¹ * (CR z * k) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul]
  rw [this, ← h, ← map_mul, div_eq_inv_mul]

lemma intC_mem (m : ℤ) : CR (m : ℚ) ∈ MR ev := (rat_mem_iff_int ev _).mpr ⟨m, rfl⟩

/-- A prime of `M` that is a constant is a standard prime `±p`. -/
lemma std_of_const {A : MR ev} (hA : Prime A) {z : ℤ} (hz : A.1 = CR (z : ℚ)) : StdPrimeR A.1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl; exact val_ne_zero ev hA (by rw [hz]; simp)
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
  have hpM := natPrime_mem ev ⟨p, hp⟩
  have hfac : A = (⟨(p : ℕ), hpM⟩ : MR ev) * ⟨CR (m : ℚ), intC_mem ev m⟩ := by
    apply Subtype.ext
    show A.1 = ((p : ℕ) : R) * CR (m : ℚ)
    rw [hz, natCast_R, ← map_mul, hm]
    congr 1; push_cast; ring
  rcases hA.dvd_or_dvd (dvd_of_eq hfac) with h | h
  · obtain ⟨k, hk, hk'⟩ := dvd_M_val ev h
    have hk'' : CR ((p : ℕ) : ℚ) = CR (z : ℚ) * k := by
      rw [← natCast_R, ← hz]; exact hk'
    have hk2 := C_cofactor hzq hk''
    obtain ⟨w, hw⟩ := (rat_mem_iff_int ev _).mp (hk2 ▸ hk)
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
    rw [hz, natCast_R]
    rcases Int.natAbs_eq z with h | h
    · left; rw [h]; simp [n, hnp]
    · right; rw [h]; simp [n, hnp]
  · obtain ⟨k, hk, hk'⟩ := dvd_M_val ev h
    have hk'' : CR (m : ℚ) = CR (z : ℚ) * k := by
      rw [← hz]; exact hk'
    have hk2 := C_cofactor hzq hk''
    obtain ⟨w, hw⟩ := (rat_mem_iff_int ev _).mp (hk2 ▸ hk)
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

/-- **Classification (B4 Lemma CR).** Every prime of `M` is a standard prime `±p`, or `±u` for a
unit-valued irreducible `u` of `R`. -/
theorem prime_classify (hRU : RatUnits R) (hS : StarR ev) {A : MR ev} (hA : Prime A) :
    StdPrimeR A.1 ∨ ∃ u, UnitValR ev u ∧ Irreducible u ∧ (A.1 = u ∨ A.1 = -u) := by
  by_cases hu : IsUnit A.1
  · left
    obtain ⟨q, -, hq⟩ := (isUnit_R hRU).mp hu
    obtain ⟨z, rfl⟩ := (rat_mem_iff_int ev q).mp (hq ▸ A.2)
    exact std_of_const ev hA hq
  · right
    have hirr := irreducible_of_prime ev hRU hS hA hu
    have hA0 := val_ne_zero ev hA
    obtain ⟨q, hq0, hU⟩ := exists_unitVal ev hS hA0
    set u := CR q * A.1
    have hAu : A.1 = CR q⁻¹ * u := by
      simp only [u]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
    have hcM : CR q⁻¹ ∈ MR ev := by
      intro ℓ
      have h := A.2 ℓ
      rw [hAu, map_mul, norm_mul, hU ℓ, mul_one] at h
      exact h
    have huM : u ∈ MR ev := fun ℓ => (hU ℓ).le
    have hfac : A = (⟨CR q⁻¹, hcM⟩ : MR ev) * ⟨u, huM⟩ := Subtype.ext hAu
    rcases hA.dvd_or_dvd (dvd_of_eq hfac) with h | h
    · obtain ⟨k, -, hk⟩ := dvd_M_val ev h
      exact absurd (isUnit_of_dvd_unit ⟨k, hk⟩ ((isUnit_R hRU).mpr ⟨q⁻¹, inv_ne_zero hq0, rfl⟩)) hu
    · obtain ⟨k, hk, hk'⟩ := dvd_M_val ev h
      -- u = A * k and u = CR q * A, so k = CR q
      have hkq : k = CR q := by
        have : A.1 * k = A.1 * CR q := by
          have h2 : (⟨u, huM⟩ : MR ev).1 = u := rfl
          rw [← hk', h2, mul_comm]
        exact mul_left_cancel₀ hA0 this
      obtain ⟨w, hw⟩ := (rat_mem_iff_int ev q).mp (hkq ▸ hk)
      obtain ⟨v, hv⟩ := (rat_mem_iff_int ev q⁻¹).mp hcM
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
/-! ### `M` is Bézout (Lemma R item 3) -/

lemma exists_inv_int {p : Nat.Primes} {α : ℚ_[p]} (hα : ‖α‖ = 1) :
    ∃ c : ℤ, ‖1 - (c : ℚ_[p]) * α‖ < 1 := by
  have hα0 : α ≠ 0 := by intro h; rw [h, norm_zero] at hα; exact zero_ne_one hα
  have hinv : ‖α⁻¹‖ ≤ 1 := by rw [norm_inv, hα, inv_one]
  set β : ℤ_[p] := ⟨α⁻¹, hinv⟩
  refine ⟨((β.zmodRepr : ℕ) : ℤ), ?_⟩
  have hb : ((β : ℤ_[p]) : ℚ_[p]) = α⁻¹ := rfl
  have h1 : 1 - ((((β.zmodRepr : ℕ) : ℤ)) : ℚ_[p]) * α =
      α * ((β - (β.zmodRepr : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    rw [PadicInt.coe_sub, hb, mul_sub, mul_inv_cancel₀ hα0]
    push_cast; ring
  rw [h1, norm_mul, hα, one_mul, ← PadicInt.norm_def]
  exact PadicInt.norm_sub_zmodRepr_lt_one β

lemma unitVal_mem {u : R} (hu : UnitValR ev u) : u ∈ MR ev := fun ℓ => (hu ℓ).le

lemma unitVal_cofactor {u x k : R} (hu : UnitValR ev u) (hx : x ∈ MR ev) (h : x = u * k) :
    k ∈ MR ev := by
  intro ℓ; have := hx ℓ; rwa [h, map_mul, norm_mul, hu ℓ, one_mul] at this

lemma lift_prime {a2 : R} (ha2 : UnitValR ev a2) (p : Nat.Primes) {y : R}
    (hy : ((p : ℕ) : R) * y ∈ MR ev) : ∃ z : R, y + a2 * z ∈ MR ev := by
  obtain ⟨c, hc⟩ := exists_inv_int (ha2 p)
  have hcM : CR (c : ℚ) ∈ MR ev := (rat_mem_iff_int ev _).2 ⟨c, rfl⟩
  set w := ((p : ℕ) : R) * y * (1 - CR (c : ℚ) * a2)
  have hw : w ∈ MR ev := mul_mem hy (sub_mem (one_mem _) (mul_mem hcM (unitVal_mem ev ha2)))
  have hval : ev p (1 - CR (c : ℚ) * a2) = 1 - (c : ℚ_[p]) * ev p a2 := by
    rw [map_sub, map_one, map_mul, evC]; push_cast; ring
  have hlt : ‖ev p w‖ < 1 := by
    simp only [w]
    rw [map_mul, norm_mul, hval]
    exact mul_lt_one_of_nonneg_of_lt_one_right (hy p) (norm_nonneg _) hc
  have hm := (div_p_mem_iff ev p hw).2 hlt
  refine ⟨-(CR (c : ℚ) * y), ?_⟩
  have hp0 : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hpp : CR ((p : ℚ)⁻¹) * ((p : ℕ) : R) = 1 := by
    rw [show ((p : ℕ) : R) = CR ((p : ℕ) : ℚ) from (map_natCast _ _).symm, ← map_mul,
      show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl, inv_mul_cancel₀ hp0, map_one]
  have heq : y + a2 * -(CR (c : ℚ) * y) = CR ((p : ℚ)⁻¹) * w := by
    simp only [w]; linear_combination (-(y * (1 - CR (c : ℚ) * a2))) * hpp
  rw [heq]; exact hm

lemma lift_nat {a2 : R} (ha2 : UnitValR ev a2) (d : ℕ) (hd : d ≠ 0) :
    ∀ y : R, (d : R) * y ∈ MR ev → ∃ z : R, y + a2 * z ∈ MR ev := by
  induction d using Nat.recOnMul with
  | zero => exact absurd rfl hd
  | one => intro y hy; exact ⟨0, by simpa using hy⟩
  | prime p hp => intro y hy; exact lift_prime ev ha2 ⟨p, hp⟩ hy
  | mul a b iha ihb =>
    intro y hy
    have ha : a ≠ 0 := left_ne_zero_of_mul hd
    have hb : b ≠ 0 := right_ne_zero_of_mul hd
    obtain ⟨z1, hz1⟩ := iha ha ((b : R) * y) (by rw [← mul_assoc, ← Nat.cast_mul]; exact hy)
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hbR : (b : R) * CR (b : ℚ)⁻¹ = 1 := by
      rw [natCast_R, ← map_mul, mul_inv_cancel₀ hb0, map_one]
    obtain ⟨z2, hz2⟩ := ihb hb (y + a2 * (CR (b : ℚ)⁻¹ * z1)) (by
      have : (b : R) * (y + a2 * (CR (b : ℚ)⁻¹ * z1)) = (b : R) * y + a2 * z1 := by
        linear_combination (a2 * z1) * hbR
      rw [this]; exact hz1)
    exact ⟨CR (b : ℚ)⁻¹ * z1 + z2, by rw [mul_add, ← add_assoc]; exact hz2⟩

lemma coprime_lift (hden : ∀ y : R, ∃ d : ℕ, d ≠ 0 ∧ (d : R) * y ∈ MR ev) {a2 b2 : R}
    (ha2 : UnitValR ev a2) (hb2 : b2 ∈ MR ev) (h : IsCoprime a2 b2) :
    IsCoprime (⟨a2, unitVal_mem ev ha2⟩ : MR ev) ⟨b2, hb2⟩ := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨d, hd, hdy⟩ := hden y
  obtain ⟨z, hz⟩ := lift_nat ev ha2 d hd y hdy
  have he : (x - b2 * z) * a2 + (y + a2 * z) * b2 = 1 := by linear_combination hxy
  have hx' : x - b2 * z ∈ MR ev := by
    have h1 : (x - b2 * z) * a2 ∈ MR ev := by
      rw [show (x - b2 * z) * a2 = 1 - (y + a2 * z) * b2 by linear_combination he]
      exact sub_mem (one_mem _) (mul_mem hz hb2)
    intro ℓ
    have := h1 ℓ
    rwa [map_mul, norm_mul, ha2 ℓ, mul_one] at this
  exact ⟨⟨_, hx'⟩, ⟨_, hz⟩, Subtype.ext (by simpa using he)⟩

lemma coprime_prime_std {a2 : R} (ha2 : UnitValR ev a2) (p : Nat.Primes) :
    IsCoprime (⟨a2, unitVal_mem ev ha2⟩ : MR ev) ((p : ℕ) : MR ev) := by
  obtain ⟨c, hc⟩ := exists_inv_int (ha2 p)
  have hcM : CR (c : ℚ) ∈ MR ev := (rat_mem_iff_int ev _).2 ⟨c, rfl⟩
  set w := 1 - CR (c : ℚ) * a2 with hwdef
  have hw : w ∈ MR ev := sub_mem (one_mem _) (mul_mem hcM (unitVal_mem ev ha2))
  have hlt : ‖ev p w‖ < 1 := by
    rw [hwdef, map_sub, map_one, map_mul, evC]; push_cast; exact hc
  have hm := (div_p_mem_iff ev p hw).2 hlt
  have hp0 : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hpp : CR ((p : ℚ)⁻¹) * ((p : ℕ) : R) = 1 := by
    rw [show ((p : ℕ) : R) = CR ((p : ℕ) : ℚ) from (map_natCast _ _).symm, ← map_mul,
      show ((p : ℚ)⁻¹ : ℚ) = (((p : ℕ) : ℚ))⁻¹ from rfl, inv_mul_cancel₀ hp0, map_one]
  refine ⟨⟨_, hcM⟩, ⟨_, hm⟩, Subtype.ext ?_⟩
  push_cast
  linear_combination w * hpp + hwdef

lemma coprime_nat {a2 : R} (ha2 : UnitValR ev a2) (n : ℕ) (hn : n ≠ 0) :
    IsCoprime (⟨a2, unitVal_mem ev ha2⟩ : MR ev) (n : MR ev) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simpa using isCoprime_one_right
  | prime p hp => exact coprime_prime_std ev ha2 ⟨p, hp⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul]
    exact (iha (left_ne_zero_of_mul hn)).mul_right (ihb (right_ne_zero_of_mul hn))

lemma coprime_int {a2 : R} (ha2 : UnitValR ev a2) (z : ℤ) (hz : z ≠ 0) :
    IsCoprime (⟨a2, unitVal_mem ev ha2⟩ : MR ev) (z : MR ev) := by
  have := coprime_nat ev ha2 z.natAbs (Int.natAbs_ne_zero.2 hz)
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]; exact this
  · rw [h, Int.cast_neg, Int.cast_natCast]; exact this.neg_right

lemma dvd_M_of_unitVal {π x : R} (hπ : UnitValR ev π) (hx : x ∈ MR ev) (h : π ∣ x) :
    (⟨π, unitVal_mem ev hπ⟩ : MR ev) ∣ ⟨x, hx⟩ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨⟨k, unitVal_cofactor ev hπ hx hk⟩, Subtype.ext hk⟩

/-- Every nonzero element of `M` is an integer times a unit-valued element. -/
lemma rat_part (hS : StarR ev) {a : MR ev} (ha : a ≠ 0) :
    ∃ (z : ℤ) (a2 : R) (h2 : UnitValR ev a2), z ≠ 0 ∧ a = (z : MR ev) * ⟨a2, unitVal_mem ev h2⟩ := by
  have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨q, hq0, hqU⟩ := exists_unitVal ev hS ha0
  have hAu : a.1 = CR q⁻¹ * (CR q * a.1) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
  have hcM : CR q⁻¹ ∈ MR ev := by
    intro ℓ; have h := a.2 ℓ; rw [hAu, map_mul, norm_mul, hqU ℓ, mul_one] at h; exact h
  obtain ⟨z, hz⟩ := (rat_mem_iff_int ev _).1 hcM
  refine ⟨z, _, hqU, ?_, Subtype.ext ?_⟩
  · rintro rfl; exact hq0 (inv_eq_zero.1 (by simpa using hz))
  · simp only [Subring.coe_mul]
    conv_lhs => rw [hAu]
    rw [hz]; simp

lemma shift_prime (p : Nat.Primes) {f : R} (hf : CR ((p : ℕ) : ℚ) * f ∈ MR ev) :
    ∃ c : ℚ, f - CR c ∈ MR ev := by
  set h := CR ((p : ℕ) : ℚ) * f
  have hn : ‖ev p h‖ ≤ 1 := hf p
  set x : ℤ_[p] := ⟨ev p h, hn⟩
  set j : ℤ := -((x.zmodRepr : ℕ) : ℤ)
  have hhj : h + CR (j : ℚ) ∈ MR ev := add_mem hf ((rat_mem_iff_int ev _).mpr ⟨j, rfl⟩)
  have hlt : ‖ev p (h + CR (j : ℚ))‖ < 1 := by
    have : ev p (h + CR (j : ℚ)) = ((x - (x.zmodRepr : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      rw [map_add, evC]; simp only [j]; push_cast; rw [sub_eq_add_neg]
    rw [this, ← PadicInt.norm_def]
    exact PadicInt.norm_sub_zmodRepr_lt_one x
  refine ⟨-(j : ℚ) / (p : ℕ), ?_⟩
  have hp0 : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have heq : f - CR (-(j : ℚ) / (p : ℕ)) = CR (((p : ℕ) : ℚ))⁻¹ * (h + CR (j : ℚ)) := by
    simp only [h]
    rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul, ← map_mul,
      neg_div, map_neg, sub_neg_eq_add, div_eq_inv_mul]
  rw [heq]
  exact (div_p_mem_iff ev p hhj).mpr hlt

lemma shift_nat (d : ℕ) (hd : d ≠ 0) : ∀ f : R, CR (d : ℚ) * f ∈ MR ev → ∃ c : ℚ, f - CR c ∈ MR ev := by
  induction d using Nat.recOnMul with
  | zero => exact absurd rfl hd
  | one => intro f hf; exact ⟨0, by simpa using hf⟩
  | prime p hp => intro f hf; exact shift_prime ev ⟨p, hp⟩ hf
  | mul a b iha ihb =>
    intro f hf
    have ha : a ≠ 0 := left_ne_zero_of_mul hd
    have hb : b ≠ 0 := right_ne_zero_of_mul hd
    obtain ⟨c', hc'⟩ := iha ha (CR (b : ℚ) * f) (by rw [← mul_assoc, ← map_mul, ← Nat.cast_mul]; exact hf)
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    obtain ⟨c'', hc''⟩ := ihb hb (f - CR (c' / b)) (by
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hb0]; exact hc')
    exact ⟨c' / b + c'', by rw [map_add, ← sub_sub]; exact hc''⟩

/-- **Lemma R item 1 (algebraic part):** every element of `R` is a rational translate of an element
of `M`. -/
lemma shift (hden : ∀ y : R, ∃ d : ℕ, d ≠ 0 ∧ (d : R) * y ∈ MR ev) (f : R) :
    ∃ c : ℚ, f - CR c ∈ MR ev := by
  obtain ⟨d, hd, hf⟩ := hden f
  exact shift_nat ev d hd f (by rw [natCast_R] at hf; exact hf)

variable [UniqueFactorizationMonoid R]

/-- **Lemma R item 3: `M` is Bézout.** -/
theorem M_bezout (hS : StarR ev) (hden : ∀ y : R, ∃ d : ℕ, d ≠ 0 ∧ (d : R) * y ∈ MR ev)
    (hbez : ∀ a b : R, IsRelPrime a b → IsCoprime a b) (a b : MR ev) (hab : IsRelPrime a b) :
    IsCoprime a b := by
  by_cases ha0 : a = 0
  · subst ha0; exact isCoprime_zero_left.2 (isRelPrime_zero_left.1 hab)
  by_cases hb0 : b = 0
  · subst hb0; exact isCoprime_zero_right.2 (isRelPrime_zero_right.1 hab)
  obtain ⟨zm, a2, ha2, hzm, rfl⟩ := rat_part ev hS ha0
  obtain ⟨zn, b2, hb2, hzn, rfl⟩ := rat_part ev hS hb0
  have hrel : IsRelPrime a2 b2 := by
    intro d hda hdb
    by_contra hdu
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := ha2 ⟨2, Nat.prime_two⟩
      rw [zero_dvd_iff.1 hda, map_zero, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨t, htirr, htd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0
    have ht : Prime t := htirr.prime
    obtain ⟨q, hq0, hqU⟩ := exists_unitVal ev hS ht.ne_zero
    have hCq : IsUnit (CR q) := (isUnit_iff_ne_zero.2 hq0).map _
    have hπt : Associated (CR q * t) t := associated_unit_mul_left t (CR q) hCq
    have hπ : Prime (CR q * t) := hπt.symm.prime ht
    have hπa := dvd_M_of_unitVal ev hqU (unitVal_mem ev ha2) (hπt.dvd.trans (htd.trans hda))
    have hπb := dvd_M_of_unitVal ev hqU (unitVal_mem ev hb2) (hπt.dvd.trans (htd.trans hdb))
    exact (unitVal_prime ev hqU hπ).not_isUnit (hab (hπa.mul_left _) (hπb.mul_left _))
  have h12 := coprime_lift ev hden ha2 (unitVal_mem ev hb2) (hbez _ _ hrel)
  have hmn : IsCoprime (zm : MR ev) (zn : MR ev) := by
    apply IsCoprime.intCast
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpm : (p : ℤ) ∣ zm := Int.natCast_dvd.2 (hpd.trans (Nat.gcd_dvd_left _ _))
    have hpn : (p : ℤ) ∣ zn := Int.natCast_dvd.2 (hpd.trans (Nat.gcd_dvd_right _ _))
    have hP := std_prime ev ⟨p, hp⟩
    have e : (⟨((p : ℕ) : R), natPrime_mem ev ⟨p, hp⟩⟩ : MR ev) = ((p : ℤ) : MR ev) :=
      Subtype.ext (by simp)
    rw [e] at hP
    have d1 : ((p : ℤ) : MR ev) ∣ (zm : MR ev) := by
      simpa using map_dvd (Int.castRingHom (MR ev)) hpm
    have d2 : ((p : ℤ) : MR ev) ∣ (zn : MR ev) := by
      simpa using map_dvd (Int.castRingHom (MR ev)) hpn
    exact hP.not_isUnit (hab (d1.mul_right _) (d2.mul_right _))
  have h1 := hmn.mul_right (coprime_int ev hb2 zm hzm).symm
  have h2 := (coprime_int ev ha2 zn hzn).mul_right h12
  exact h1.mul_left h2

/-! ### `M` is a UFD (Lemma R item 2), hence a PID -/

lemma int_factor (z : ℤ) (hz : z ≠ 0) :
    ∃ F : Multiset (MR ev), (∀ b ∈ F, Prime b) ∧ Associated F.prod (z : MR ev) := by
  obtain ⟨g, hg, hga⟩ := UniqueFactorizationMonoid.exists_prime_factors z hz
  let φ := Int.castRingHom (MR ev)
  refine ⟨g.map φ, fun b hb => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hb
    have hn : (q.natAbs).Prime := Int.prime_iff_natAbs_prime.1 (hg q hq)
    have hstd := std_prime ev ⟨_, hn⟩
    have heq : (⟨((q.natAbs : ℕ) : R), natPrime_mem ev ⟨_, hn⟩⟩ : MR ev) =
        φ ((q.natAbs : ℤ)) := Subtype.ext (by simp [φ])
    rw [heq] at hstd
    exact (Int.associated_natAbs q).symm.map φ |>.prime hstd
  · rw [Multiset.prod_hom]; exact hga.map φ

lemma factor_aux (hU : RatUnits R) (hS : StarR ev) : ∀ f : Multiset R, (∀ t ∈ f, Prime t) →
    ∀ a : MR ev, a ≠ 0 → Associated f.prod a.1 →
      ∃ F : Multiset (MR ev), (∀ b ∈ F, Prime b) ∧ Associated F.prod a := by
  intro f
  induction f using Multiset.induction_on with
  | empty =>
    intro _ a ha hfa
    rw [Multiset.prod_zero] at hfa
    obtain ⟨q, -, hq⟩ := (isUnit_R hU).1 (associated_one_iff_isUnit.1 hfa.symm)
    obtain ⟨z, rfl⟩ := (rat_mem_iff_int ev q).1 (hq ▸ a.2)
    have haz : a = (z : MR ev) := Subtype.ext (by rw [hq]; simp)
    have hz : z ≠ 0 := by rintro rfl; exact ha (by rw [haz]; simp)
    rw [haz]; exact int_factor ev z hz
  | cons t f ih =>
    intro hf a ha hfa
    have ht : Prime t := hf t (Multiset.mem_cons_self _ _)
    obtain ⟨q, hq0, hqU⟩ := exists_unitVal ev hS ht.ne_zero
    have hCq : IsUnit (CR q) := (isUnit_iff_ne_zero.2 hq0).map _
    have hu : Prime (CR q * t) := (associated_unit_mul_left t (CR q) hCq).symm.prime ht
    obtain ⟨w, hw⟩ := hfa
    rw [Multiset.prod_cons] at hw
    have hqq : CR q * CR q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq0, map_one]
    have hak : a.1 = CR q * t * (CR q⁻¹ * f.prod * (w : R)) := by
      rw [← hw]; linear_combination (-(t * f.prod * (w : R))) * hqq
    have hkM := unitVal_cofactor ev hqU a.2 hak
    have hk0 : CR q⁻¹ * f.prod * (w : R) ≠ 0 := by
      intro h0; exact ha (Subtype.ext (by rw [hak, h0, mul_zero]; simp))
    have hfk : Associated f.prod (CR q⁻¹ * f.prod * (w : R)) := by
      have hU' : IsUnit (CR q⁻¹ * (w : R)) :=
        ((isUnit_iff_ne_zero.2 (inv_ne_zero hq0)).map _).mul w.isUnit
      exact ⟨hU'.unit, by rw [IsUnit.unit_spec]; ring⟩
    obtain ⟨F, hF, hFk⟩ := ih (fun t' h' => hf t' (Multiset.mem_cons_of_mem h')) ⟨_, hkM⟩
      (fun h => hk0 (congrArg Subtype.val h)) hfk
    refine ⟨⟨_, unitVal_mem ev hqU⟩ ::ₘ F, ?_, ?_⟩
    · intro b hb
      rcases Multiset.mem_cons.1 hb with rfl | hb
      · exact unitVal_prime ev hqU hu
      · exact hF b hb
    · rw [Multiset.prod_cons]
      have : a = ⟨_, unitVal_mem ev hqU⟩ * ⟨_, hkM⟩ := Subtype.ext hak
      rw [this]; exact hFk.mul_left _

/-- **Lemma R item 2: `M` is a UFD.** -/
theorem M_ufd (hU : RatUnits R) (hS : StarR ev) : UniqueFactorizationMonoid (MR ev) := by
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha => ?_
  have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨f, hf, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors a.1 ha0
  exact factor_aux ev hU hS f hf a ha hfa

/-- **Lemma R item 3: `M` is a PID.** -/
theorem M_pid (hU : RatUnits R) (hS : StarR ev)
    (hden : ∀ y : R, ∃ d : ℕ, d ≠ 0 ∧ (d : R) * y ∈ MR ev)
    (hbez : ∀ a b : R, IsRelPrime a b → IsCoprime a b) : IsPrincipalIdealRing (MR ev) := by
  have := M_ufd ev hU hS
  exact pid_of_relPrime (M_bezout ev hS hden hbez)

end Model

end FailingR
