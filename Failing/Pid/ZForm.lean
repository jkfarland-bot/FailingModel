module

public import Failing.Pid.Lift

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# The `ℤ`-form of the union (B5 Lemma Z) and the units of `D`

* every rational prime `ℓ` is prime in `D_Z = ℤ[⋃ G n]`, and `D_Z(n) ∩ ℓ D_Z = ℓ D_Z(n)`;
* an integer is divisible by `ℓ` in `D_Z` only if it is in `ℤ`;
* every nonzero element of `D` has a primitive rational multiple in `D_Z`;
* the units of `D` are the nonzero rationals.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal

noncomputable section

lemma ell_div_up (ℓ : ℕ) (hℓ : ℓ.Prime) {n : ℕ} (z : DZ (G n)) :
    ∀ m, n ≤ m → ∀ w ∈ DZ (G m), (ℓ : ℝ*) * w = z → w ∈ DZ (G n) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun w hw _ => hw
  | succ m hnm ih =>
    intro w hw h
    have hz : (z : ℝ*) ∈ DZ (G m) := dzG_mono hnm z.2
    have hw' := (stepOK_all m).ell_div ℓ hℓ ⟨z, hz⟩ w hw h
    exact ih w hw' h

/-- `D_Z(n) ∩ ℓ D_Z = ℓ D_Z(n)`. -/
lemma ell_div_DZ (ℓ : ℕ) (hℓ : ℓ.Prime) {n : ℕ} {z w : ℝ*} (hz : z ∈ DZ (G n)) (hw : w ∈ DZω)
    (h : (ℓ : ℝ*) * w = z) : w ∈ DZ (G n) := by
  obtain ⟨m, hm⟩ := mem_DZ.1 hw
  by_cases hnm : n ≤ m
  · exact ell_div_up ℓ hℓ ⟨z, hz⟩ m hnm w hm h
  · exact dzG_mono (by omega) hm

/-- **`ℓ` is prime in `D_Z`.** -/
lemma ell_prime_DZ (ℓ : ℕ) (hℓ : ℓ.Prime) : Prime (algebraMap ℤ DZω ℓ) := by
  have hP0 := (linv_all 0).ell ℓ hℓ
  refine ⟨fun h => hP0.ne_zero (Subtype.ext (by simpa using congrArg Subtype.val h)), ?_, ?_⟩
  · rintro ⟨⟨u, u', huu', _⟩, hu⟩
    have hu0 : (u : ℝ*) = ℓ := by simpa using congrArg Subtype.val hu
    obtain ⟨m, hm⟩ := mem_DZ.1 u'.2
    have hPm := (linv_all m).ell ℓ hℓ
    apply hPm.not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨⟨u', hm⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val huu'
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, map_natCast]
    push_cast; rw [← hu0]; exact this
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨⟨w, hw⟩, hxy⟩
    have hxy' : x * y = ℓ * w := by simpa using congrArg Subtype.val hxy
    obtain ⟨m1, h1⟩ := mem_DZ.1 hx; obtain ⟨m2, h2⟩ := mem_DZ.1 hy; obtain ⟨m3, h3⟩ := mem_DZ.1 hw
    set M := max m1 (max m2 m3)
    have hP := (linv_all M).ell ℓ hℓ
    have hd : algebraMap ℤ (DZ (G M)) ℓ ∣
        ⟨x, dzG_mono (by omega) h1⟩ * ⟨y, dzG_mono (by omega) h2⟩ :=
      ⟨⟨w, dzG_mono (by omega) h3⟩, Subtype.ext (by simpa using hxy')⟩
    rcases hP.dvd_or_dvd hd with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨⟨z, dz_le_DZ M z.2⟩, Subtype.ext (by simpa using congrArg Subtype.val hz)⟩
    · exact Or.inr ⟨⟨z, dz_le_DZ M z.2⟩, Subtype.ext (by simpa using congrArg Subtype.val hz)⟩

/-- An integer divisible by `ℓ` in `D_Z` is divisible by `ℓ` in `ℤ`. -/
lemma int_dvd_of_DZ (ℓ : ℕ) (hℓ : ℓ.Prime) (a : ℤ) {w : ℝ*} (hw : w ∈ DZω)
    (h : (a : ℝ*) = ℓ * w) : (ℓ : ℤ) ∣ a := by
  by_contra hna
  have hcop : IsCoprime a (ℓ : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_dvd_right a (ℓ : ℤ)
    rcases (Nat.dvd_prime hℓ).1 (by exact_mod_cast this) with h1 | h1
    · exact h1
    · exfalso; apply hna
      have h2 : ((Int.gcd a ℓ : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left a ℓ
      rw [h1] at h2; exact h2
  obtain ⟨x, y, hxy⟩ := hcop
  apply (ell_prime_DZ ℓ hℓ).not_isUnit
  refine isUnit_of_dvd_one ⟨⟨(x : ℝ*) * w + y, add_mem (mul_mem (intCast_mem _ _) hw)
    (intCast_mem _ _)⟩, Subtype.ext ?_⟩
  have hxy' : (x : ℝ*) * a + y * ℓ = 1 := by exact_mod_cast hxy
  simp only [Subalgebra.coe_one, Subalgebra.coe_mul, map_natCast]
  push_cast
  rw [h] at hxy'
  linear_combination -hxy'

/-- `x ∈ D_Z` is primitive: no rational prime divides it in `D_Z`. -/
def Primitive (x : ℝ*) : Prop :=
  x ∈ DZω ∧ ∀ ℓ : ℕ, ℓ.Prime → ∀ w ∈ DZω, (ℓ : ℝ*) * w ≠ x

/-- Every nonzero element of `D` has a primitive rational multiple. -/
lemma exists_primitive {x : ℝ*} (hx : x ∈ D) (hx0 : x ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ Primitive ((c : ℝ*) * x) := by
  obtain ⟨n, hn⟩ := mem_D.1 hx
  obtain ⟨c, hc, hcx, hcy, hprim⟩ := primitive_scale (linv_all n) hx0 hn hn
  refine ⟨c, hc, dz_le_DZ n hcx, fun ℓ hℓ w hw h => ?_⟩
  have hwn := ell_div_DZ ℓ hℓ hcx hw h
  have hd : algebraMap ℤ (DZ (G n)) ℓ ∣ ⟨_, hcx⟩ :=
    ⟨⟨w, hwn⟩, Subtype.ext (by simpa using h.symm)⟩
  exact hprim ℓ hℓ ⟨hd, hd⟩

/-- **The units of `D` are the nonzero rationals.** -/
lemma D_ratUnits (u : D) (hu : IsUnit u) : ∃ q : ℚ, q ≠ 0 ∧ u = algebraMap ℚ D q := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have huv : (u : ℝ*) * v = 1 := by simpa using congrArg Subtype.val hv
  have hrat : ∀ y : D, |(y : ℝ*)| ≤ 1 → ∃ q : ℚ, (y : ℝ*) = q := fun y hy =>
    D_finRat y y.2 (bdd_of_abs_le (bdd_rat 1) (by simpa using hy))
  have hu0 : (u : ℝ*) ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact zero_ne_one huv
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (u : ℝ*) = q := by
    by_cases h1 : |(u : ℝ*)| ≤ 1
    · exact hrat u h1
    · push Not at h1
      have hv1 : |(v : ℝ*)| ≤ 1 := by
        have : (v : ℝ*) = (u : ℝ*)⁻¹ := eq_inv_of_mul_eq_one_right huv
        rw [this, abs_inv]; exact inv_le_one_of_one_le₀ h1.le
      obtain ⟨r, hr⟩ := hrat v hv1
      have hr0 : (r : ℝ*) ≠ 0 := by intro h; rw [hr, h, mul_zero] at huv; exact zero_ne_one huv
      refine ⟨r⁻¹, ?_⟩
      rw [Rat.cast_inv, ← hr]; exact eq_inv_of_mul_eq_one_left huv
  refine ⟨q, fun h => hu0 (by rw [hq, h, Rat.cast_zero]), Subtype.ext ?_⟩
  rw [hq]; simp

end

end Failing.Pid
