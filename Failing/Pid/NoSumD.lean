import Failing.Pid.Freeze

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# The model over `D` is a PID, and the no-sum theorem (B5 Theorem 2)

`M = {f ∈ D : ‖τ_ℓ f‖ ≤ 1 for all ℓ}` with the residue maps `ev` of `Freeze`.
* `M_isPID`: `M` is a principal ideal domain (Lemma R, with `(*)` from `Freeze.star`).
* Non-standard primes of `M` are `±r·T n` (`classify`).
* `W ℓ = {f : d f ∈ D_Z for some d prime to ℓ}`. The prime frozen at stage `n` is not in
  `W (ℓs n)`; primes frozen earlier are.
* `no_sum`: if `A + B ∈ D_Z` for primes `A, B` of `M`, both are standard or `B = -A`.
* `goldbach_fails`: no `2ω + 2k` is a sum of two primes of `M`.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal Polynomial

noncomputable section

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The model. -/
abbrev MD : Subring D := FailingR.MR ev

/-! ### `M` is a PID -/

lemma hden (y : D) : ∃ d : ℕ, d ≠ 0 ∧ (d : D) * y ∈ MD := by
  by_cases hy : y = 0
  · exact ⟨1, one_ne_zero, by rw [hy, mul_zero]; exact zero_mem _⟩
  obtain ⟨q, hq, hu⟩ := FailingR.exists_unitVal ev star hy
  have hm := FailingR.unitVal_mem ev hu
  have key : ((q.num : ℤ) : D) * y ∈ MD := by
    have e : ((q.num : ℤ) : D) * y = ((q.den : ℕ) : D) * (algebraMap ℚ D q * y) := by
      rw [← mul_assoc]; congr 1
      rw [show ((q.num : ℤ) : D) = algebraMap ℚ D (q.num : ℚ) by simp,
        show ((q.den : ℕ) : D) = algebraMap ℚ D (q.den : ℚ) by simp, ← map_mul,
        mul_comm (q.den : ℚ), Rat.mul_den_eq_num]
    rw [e]; exact mul_mem (natCast_mem _ _) hm
  refine ⟨q.num.natAbs, Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq), ?_⟩
  have hc : ((q.num.natAbs : ℕ) : D) = (((q.num.natAbs : ℕ) : ℤ) : D) := by simp
  rw [hc, Int.natCast_natAbs]
  rcases abs_choice q.num with h | h
  · rw [h]; exact key
  · rw [h, Int.cast_neg, neg_mul]; exact neg_mem key

/-- **`M` is a principal ideal domain.** -/
theorem M_isPID : IsPrincipalIdealRing MD := by
  haveI := D_ufd
  exact FailingR.M_pid ev D_ratUnits star hden D_bezout

/-! ### The groups `W ℓ` -/

/-- `W ℓ`: elements with a multiple in `D_Z` by an integer prime to `ℓ`. -/
def W (ℓ : ℕ) (hℓ : ℓ.Prime) : AddSubgroup ℝ* where
  carrier := {f | ∃ d : ℕ, ¬ ℓ ∣ d ∧ (d : ℝ*) * f ∈ DZω}
  zero_mem' := ⟨1, hℓ.not_dvd_one, by rw [mul_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro f g ⟨d1, h1, hf⟩ ⟨d2, h2, hg⟩
    refine ⟨d1 * d2, fun h => (hℓ.dvd_mul.1 h).elim h1 h2, ?_⟩
    have e : ((d1 * d2 : ℕ) : ℝ*) * (f + g) =
        (d2 : ℝ*) * ((d1 : ℝ*) * f) + (d1 : ℝ*) * ((d2 : ℝ*) * g) := by push_cast; ring
    rw [e]; exact add_mem (mul_mem (natCast_mem _ _) hf) (mul_mem (natCast_mem _ _) hg)
  neg_mem' := by
    rintro f ⟨d, h, hf⟩
    exact ⟨d, h, by rw [mul_neg]; exact neg_mem hf⟩

lemma dz_W {ℓ : ℕ} (hℓ : ℓ.Prime) {x : ℝ*} (hx : x ∈ DZω) : x ∈ W ℓ hℓ :=
  ⟨1, hℓ.not_dvd_one, by rw [Nat.cast_one, one_mul]; exact hx⟩

lemma W_two {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) {x : ℝ*} (h : x + x ∈ W ℓ hℓ) :
    x ∈ W ℓ hℓ := by
  obtain ⟨d, hd, hx⟩ := h
  refine ⟨2 * d, fun h2 => (hℓ.dvd_mul.1 h2).elim
    (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h)) hd, ?_⟩
  convert hx using 1; push_cast; ring

/-- A rational with `ℓ` in its denominator times a primitive element is not in `W ℓ`. -/
lemma not_W {ℓ : ℕ} (hℓ : ℓ.Prime) {c : ℚ} (hc : ℓ ∣ c.den) {x : ℝ*} (hx : Primitive x) :
    (c : ℝ*) * x ∉ W ℓ hℓ := by
  rintro ⟨d, hd, hw⟩
  obtain ⟨k, hk⟩ := hc
  set w := (d : ℝ*) * ((c : ℝ*) * x)
  have hcn : (c : ℝ*) * (c.den : ℝ*) = (c.num : ℝ*) := by exact_mod_cast Rat.mul_den_eq_num c
  have e : (((d : ℤ) * c.num : ℤ) : ℝ*) * x = (ℓ : ℝ*) * ((k : ℝ*) * w) := by
    have : (c.den : ℝ*) = (ℓ : ℝ*) * k := by exact_mod_cast hk
    simp only [w]; push_cast; rw [← hcn, this]; ring
  have hP := ell_prime_DZ ℓ hℓ
  have hdvd : algebraMap ℤ DZω ℓ ∣ ⟨(((d : ℤ) * c.num : ℤ) : ℝ*), intCast_mem _ _⟩ * ⟨x, hx.1⟩ :=
    ⟨⟨(k : ℝ*) * w, mul_mem (natCast_mem _ _) hw⟩, Subtype.ext (by simpa using e)⟩
  rcases hP.dvd_or_dvd hdvd with ⟨z, hz⟩ | ⟨z, hz⟩
  · have hz' : ((((d : ℤ) * c.num : ℤ)) : ℝ*) = ℓ * (z : ℝ*) := by
      simpa using congrArg Subtype.val hz
    have h1 := int_dvd_of_DZ ℓ hℓ _ z.2 hz'
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hℓ)).dvd_or_dvd h1 with h2 | h2
    · exact hd (by exact_mod_cast h2)
    · have h3 : ℓ ∣ c.num.natAbs := by
        have := Int.natAbs_dvd_natAbs.2 h2; simpa using this
      have hcop := c.reduced
      exact hℓ.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h3 (Dvd.intro k hk.symm))
  · exact hx.2 ℓ hℓ z z.2 (by simpa using (congrArg Subtype.val hz).symm)

lemma mem_W {ℓ : ℕ} (hℓ : ℓ.Prime) {c : ℚ} (hc : ¬ ℓ ∣ c.den) {x : ℝ*} (hx : x ∈ DZω) :
    (c : ℝ*) * x ∈ W ℓ hℓ := by
  refine ⟨c.den, hc, ?_⟩
  have hcn : (c : ℝ*) * (c.den : ℝ*) = (c.num : ℝ*) := by exact_mod_cast Rat.mul_den_eq_num c
  rw [← mul_assoc, mul_comm (c.den : ℝ*), hcn]
  exact mul_mem (intCast_mem _ _) hx

/-! ### Norms of rationals -/

lemma dvd_den_of_norm {ℓ : Nat.Primes} {q : ℚ} (h : 1 < ‖(q : ℚ_[ℓ])‖) : (ℓ : ℕ) ∣ q.den := by
  by_contra hd
  have h1 : ‖((q.den : ℕ) : ℚ_[ℓ])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd ℓ.2).2 hd)
  have h2 : ‖((q.num : ℤ) : ℚ_[ℓ])‖ ≤ 1 := Padic.norm_int_le_one _
  have e : (q : ℚ_[ℓ]) * (q.den : ℚ_[ℓ]) = (q.num : ℚ_[ℓ]) := by
    exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg norm e
  rw [norm_mul, h1, mul_one] at this
  linarith

lemma rat_pm_one {q : ℚ} (h : ∀ ℓ : Nat.Primes, ‖(q : ℚ_[ℓ])‖ = 1) : q = 1 ∨ q = -1 := by
  have hq0 : q ≠ 0 := by rintro rfl; have := h ⟨2, Nat.prime_two⟩; simp at this
  have hint : ∀ r : ℚ, (∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ = 1) → r = r.num := by
    intro r hr
    have : r.den = 1 := by
      by_contra hd
      obtain ⟨ℓ, hℓ, hdv⟩ := Nat.exists_prime_and_dvd hd
      have := Failing.rat_norm_gt_one ⟨ℓ, hℓ⟩ hdv
      rw [hr ⟨ℓ, hℓ⟩] at this; exact lt_irrefl _ this
    exact (Rat.coe_int_num_of_den_eq_one this).symm
  have h1 := hint q h
  have h2 := hint q⁻¹ (fun ℓ => by rw [Rat.cast_inv, norm_inv, h ℓ, inv_one])
  have hm : q.num * q⁻¹.num = 1 := by
    have : (q.num : ℚ) * (q⁻¹.num : ℚ) = 1 := by rw [← h1, ← h2, mul_inv_cancel₀ hq0]
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with e | e
  · left; rw [h1, e]; simp
  · right; rw [h1, e]; simp

/-! ### Classification of the primes of `M` -/

/-- Non-standard primes: `r · T n`, unit-valued at every prime. -/
def NonstdD (n : ℕ) (a : ℝ*) : Prop :=
  ∃ r : ℚ, HasT n ∧ (∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ * ‖ev ℓ ⟨T n, T_mem_D n⟩‖ = 1) ∧
    a = (r : ℝ*) * T n

lemma coe_rat_D (q : ℚ) : ((algebraMap ℚ D q : D) : ℝ*) = (q : ℝ*) := by
  simp [Subalgebra.coe_algebraMap]

theorem classify {A : MD} (hA : Prime A) :
    FailingR.StdPrimeR (A : D) ∨ ∃ n, NonstdD n ((A : D) : ℝ*) := by
  rcases FailingR.prime_classify ev D_ratUnits star hA with h | ⟨u, hu, hirr, hAu⟩
  · exact Or.inl h
  right
  haveI := D_ufd
  have hp : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
  obtain ⟨n, hn, v, hv⟩ := T_covers u hp
  obtain ⟨q, hq, hvq⟩ := D_ratUnits _ v.isUnit
  have hq' : (q : ℝ*) ≠ 0 := by exact_mod_cast hq
  have e : (u : ℝ*) * (q : ℝ*) = T n := by
    have := congrArg Subtype.val hv
    rw [Subalgebra.coe_mul, hvq, coe_rat_D] at this
    exact this
  have hu' : u = algebraMap ℚ D q⁻¹ * ⟨T n, T_mem_D n⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, coe_rat_D]
    show (u : ℝ*) = ((q⁻¹ : ℚ) : ℝ*) * T n
    rw [← e]; push_cast; field_simp
  have hnorm : ∀ ℓ : Nat.Primes, ‖((q⁻¹ : ℚ) : ℚ_[ℓ])‖ * ‖ev ℓ ⟨T n, T_mem_D n⟩‖ = 1 := by
    intro ℓ
    have := hu ℓ
    rw [hu', map_mul, norm_mul, ev_rat] at this
    exact this
  refine ⟨n, ?_⟩
  rcases hAu with h | h
  · refine ⟨q⁻¹, hn, hnorm, ?_⟩
    rw [h, hu', Subalgebra.coe_mul, coe_rat_D]
  · refine ⟨-q⁻¹, hn, fun ℓ => by rw [Rat.cast_neg, norm_neg]; exact hnorm ℓ, ?_⟩
    rw [h, hu', Subalgebra.coe_neg, Subalgebra.coe_mul, coe_rat_D]; push_cast; ring

lemma std_DZ {a : D} (h : FailingR.StdPrimeR a) : ∃ z : ℤ, (a : ℝ*) = z := by
  obtain ⟨p, -, rfl | rfl⟩ := h
  · exact ⟨p, by simp⟩
  · exact ⟨-p, by simp⟩

/-! ### Bad and good -/

lemma nonstd_bad {n : ℕ} {a : ℝ*} (h : NonstdD n a) : a ∉ W (ℓs n) (ℓs_prime n) := by
  obtain ⟨r, hT, hr, rfl⟩ := h
  apply not_W _ _ (T_primitive hT)
  apply dvd_den_of_norm (ℓ := ⟨ℓs n, ℓs_prime n⟩)
  have h1 := hr ⟨ℓs n, ℓs_prime n⟩
  have h2 := (ev_fresh n).1 hT
  by_contra hle
  push Not at hle
  have := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle) h2
  exact absurd h1 this.ne

lemma nonstd_good {m n : ℕ} (hmn : m < n) {a : ℝ*} (h : NonstdD m a) :
    a ∈ W (ℓs n) (ℓs_prime n) := by
  obtain ⟨r, -, hr, rfl⟩ := h
  apply mem_W _ _ (T_mem_DZ m)
  intro hd
  have h1 := hr ⟨ℓs n, ℓs_prime n⟩
  rw [(ev_fresh n).2 m hmn, mul_one] at h1
  have := Failing.rat_norm_gt_one ⟨ℓs n, ℓs_prime n⟩ hd
  exact absurd h1 this.ne'

lemma nonstd_same {n : ℕ} {a b : ℝ*} (ha : NonstdD n a) (hb : NonstdD n b) : b = a ∨ b = -a := by
  obtain ⟨r, hT, hr, rfl⟩ := ha
  obtain ⟨s, -, hs, rfl⟩ := hb
  have hT0 : ∀ ℓ : Nat.Primes, ‖ev ℓ ⟨T n, T_mem_D n⟩‖ ≠ 0 := fun ℓ h0 => by
    have := hr ℓ; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hr0 : r ≠ 0 := by rintro rfl; have := hr ⟨2, Nat.prime_two⟩; simp at this
  have hsr : ∀ ℓ : Nat.Primes, ‖((s / r : ℚ) : ℚ_[ℓ])‖ = 1 := by
    intro ℓ
    have e : ‖(s : ℚ_[ℓ])‖ = ‖(r : ℚ_[ℓ])‖ :=
      mul_right_cancel₀ (hT0 ℓ) ((hs ℓ).trans (hr ℓ).symm)
    have hrn : ‖(r : ℚ_[ℓ])‖ ≠ 0 := by
      intro h0; have := hr ℓ; rw [h0, zero_mul] at this; exact zero_ne_one this
    rw [Rat.cast_div, norm_div, e, div_self hrn]
  rcases rat_pm_one hsr with h | h
  · left; rw [(div_eq_one_iff_eq hr0).1 h]
  · right
    have : s = -r := by field_simp at h; linarith
    rw [this]; push_cast; ring

/-! ### The no-sum theorem -/

/-- **B5 Theorem 2 (no representation).** If `A + B ∈ D_Z` for primes `A, B` of `M`, then both
are standard or `B = -A`. -/
theorem no_sum {A B : MD} (hA : Prime A) (hB : Prime B)
    (hS : ((A : D) : ℝ*) + ((B : D) : ℝ*) ∈ DZω) :
    (FailingR.StdPrimeR (A : D) ∧ FailingR.StdPrimeR (B : D)) ∨ B = -A := by
  set a : ℝ* := ((A : D) : ℝ*)
  set b : ℝ* := ((B : D) : ℝ*)
  have stdW : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) {C : MD}, FailingR.StdPrimeR (C : D) →
      ((C : D) : ℝ*) ∈ W ℓ hℓ := fun hℓ _ h => by
    obtain ⟨z, hz⟩ := std_DZ h; rw [hz]; exact dz_W hℓ (intCast_mem _ _)
  -- `x + y ∈ W`, `x ∈ W` give `y ∈ W`
  have sub : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) {x y : ℝ*}, x + y ∈ W ℓ hℓ → x ∈ W ℓ hℓ → y ∈ W ℓ hℓ :=
    fun hℓ x y h1 h2 => by simpa using sub_mem h1 h2
  have hSW : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime), a + b ∈ W ℓ hℓ := fun hℓ => dz_W hℓ hS
  rcases classify hA with hA' | ⟨m, hm⟩ <;> rcases classify hB with hB' | ⟨n, hn⟩
  · exact Or.inl ⟨hA', hB'⟩
  · exact absurd (sub _ (hSW _) (stdW (ℓs_prime n) hA')) (nonstd_bad hn)
  · exact absurd (sub _ (by rw [add_comm]; exact hSW _) (stdW (ℓs_prime m) hB')) (nonstd_bad hm)
  · rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact absurd (sub _ (hSW _) (nonstd_good hmn hm)) (nonstd_bad hn)
    · rcases nonstd_same hm hn with h | h
      · exfalso
        apply nonstd_bad hm
        apply W_two _ (by have := ℓs_gt_two m; omega)
        have := hSW (ℓs_prime m)
        rwa [show b = a from h] at this
      · right
        apply Subtype.ext; apply Subtype.ext
        exact h
    · exact absurd (sub _ (by rw [add_comm]; exact hSW _) (nonstd_good hmn hn)) (nonstd_bad hm)

/-! ### Goldbach fails in `M` -/

lemma omega_mem_D : ω ∈ D :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨0, by rw [G_zero]; rfl⟩)

lemma omega_mem_DZ : ω ∈ DZω :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨0, by rw [G_zero]; rfl⟩)

lemma omega_not_rat (q : ℚ) : ω ≠ (q : ℝ*) := fun h =>
  omega_transc (by rw [h, ← eq_ratCast (algebraMap ℚ ℝ*)]; exact isAlgebraic_algebraMap q)

/-- **No `2ω + 2k` (`k ∈ ℤ`) is a sum of two primes of `M`.** -/
theorem goldbach_fails (k : ℤ) {A B : MD} (hA : Prime A) (hB : Prime B) :
    ((A : D) : ℝ*) + ((B : D) : ℝ*) ≠ 2 * ω + 2 * k := by
  intro hS
  have hDZ : ((A : D) : ℝ*) + ((B : D) : ℝ*) ∈ DZω := by
    rw [hS]
    have h2 : (2 : ℝ*) ∈ DZω := by simpa using natCast_mem DZω 2
    exact add_mem (mul_mem h2 omega_mem_DZ) (mul_mem h2 (intCast_mem _ _))
  rcases no_sum hA hB hDZ with ⟨hA', hB'⟩ | hBA
  · obtain ⟨z, hz⟩ := std_DZ hA'
    obtain ⟨z', hz'⟩ := std_DZ hB'
    apply omega_not_rat ((z + z' - 2 * k) / 2 : ℚ)
    rw [hz, hz'] at hS
    push_cast
    linear_combination -hS / 2
  · rw [hBA] at hS
    apply omega_not_rat (-k : ℚ)
    push_cast
    have : ((A : D) : ℝ*) + (((-A : MD) : D) : ℝ*) = 0 := by simp
    rw [this] at hS
    linear_combination -hS / 2

end

end Failing.Pid
