module

public import Failing.Pid.HybridFreeze
public import Failing.Pid.NoSumD

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# The hybrid model: primes, the no-sum lemma on `S`, Goldbach off `S`, and Chen on `S`

`MH S = {f ∈ D : ‖τ_ℓ f‖ ≤ 1 for all ℓ}` with the hybrid residue maps `hev S`.

* `MH_isPID`: `MH S` is a principal ideal domain.
* `classify_h`: a prime of `MH S` is standard, frozen (`r · T n`), or special (a rational multiple
  of a splitting generator, or of the partner of a plain stage whose target is outside `S`).
* `no_sum_S` (Lemma A): an element of `S ∩ ℤ[ω]` that is not an integer and is positive is not a
  sum of two primes of `MH S`, whatever their signs.
* `hybrid_pair` (Lemma B): a positive infinite even element outside `S` is a sum of two positive
  primes.
* `hybrid_chen` (Lemma C): a positive infinite even element `s`, and an odd prime `q` with
  `s` a unit at `q` and `s / q ∉ S`, give `s = p + q r` with `p, r` positive primes.
* `hybrid_cofinal`: positive primes are cofinal.
* `hybrid_dirichlet`: for `1 < m` and `b` prime to `m`, positive primes `≡ b` mod `m` are
  cofinal.
* `hybrid_linear`: for an eligible system `Ψ` of forms (it contains `x`, has positive leading
  coefficients and is admissible), cofinally many `p` have every `a p + c` (`(a, c) ∈ Ψ`) a
  positive prime.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal Polynomial

noncomputable section

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable (S : Set ℝ*)

/-- The hybrid model. -/
abbrev MH : Subring D := FailingR.MR (hev S)

lemma hden_h (y : D) : ∃ d : ℕ, d ≠ 0 ∧ (d : D) * y ∈ MH S :=
  FailingR.exists_nat_mul_mem (hev S) (hstar S) y

/-- **The hybrid model is a principal ideal domain.** -/
theorem MH_isPID : IsPrincipalIdealRing (MH S) := by
  have := D_ufd
  exact FailingR.M_pid (hev S) D_ratUnits (hstar S) (hden_h S) D_bezout

lemma mem_MH_of_DZ0 {x : ℝ*} (hx : x ∈ DZ (G 0)) :
    (⟨x, DZ_le_D x (dz_le_DZ 0 hx)⟩ : D) ∈ MH S := by
  intro ℓ
  obtain ⟨h, -⟩ := hybridTau_res (hdec S ℓ) x (dzG_mono (Nat.zero_le _) hx)
  exact h

/-! ### Classification -/

/-- Frozen nonstandard primes: `r · T n` with `n` frozen. -/
def FrozenP (n : ℕ) (a : ℝ*) : Prop :=
  ∃ r : ℚ, Frozen S n ∧ (∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ * ‖hev S ℓ ⟨T n, T_mem_D n⟩‖ = 1) ∧
    a = (r : ℝ*) * T n

/-- Special nonstandard primes: a rational multiple of a form `a u + c` (`(a, c) ∈ forms m`) of the
generator `u` of stage `m`, or of its partner when the stage is plain and the target is outside
`S`. -/
def SpecialP (m : ℕ) (a : ℝ*) : Prop :=
  ∃ hs : IsSplitStage m, ∃ r : ℚ, ∃ y : D,
    ((∃ f ∈ forms m, y = (f.1 : D) * splitGenD hs + (f.2 : D)) ∨
      (PartnerSp S m ∧ y = splitTargetD hs - splitGenD hs)) ∧
    (∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ * ‖hev S ℓ y‖ = 1) ∧ a = (r : ℝ*) * (y : ℝ*)

lemma assoc_rat {u y : D} (h : Associated u y) : ∃ q : ℚ, q ≠ 0 ∧ u = algebraMap ℚ D q * y := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨q, hq, hwq⟩ := D_ratUnits _ w.isUnit
  refine ⟨q⁻¹, inv_ne_zero hq, ?_⟩
  rw [← hw, hwq, mul_comm u, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]

theorem classify_h {A : MH S} (hA : Prime A) :
    FailingR.StdPrimeR (A : D) ∨ (∃ n, FrozenP S n ((A : D) : ℝ*)) ∨
      ∃ m, SpecialP S m ((A : D) : ℝ*) := by
  rcases FailingR.prime_classify (hev S) D_ratUnits (hstar S) hA with h | ⟨u, hu, hirr, hAu⟩
  · exact Or.inl h
  right
  obtain ⟨c, hc, hAc⟩ : ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ (A : D) = algebraMap ℚ D c * u := by
    rcases hAu with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, map_one, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, map_neg, map_one, neg_one_mul]⟩
  have hAn : ∀ ℓ : Nat.Primes, ‖hev S ℓ (A : D)‖ = 1 := by
    intro ℓ
    rw [hAc, map_mul, norm_mul, hev_rat, hu ℓ, mul_one]
    rcases hc with rfl | rfl <;> simp
  have gen : ∀ y : D, Associated u y → ∃ r : ℚ,
      (∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ * ‖hev S ℓ y‖ = 1) ∧
        ((A : D) : ℝ*) = (r : ℝ*) * (y : ℝ*) := by
    intro y hy
    obtain ⟨q, -, huq⟩ := assoc_rat hy
    have hA' : (A : D) = algebraMap ℚ D (c * q) * y := by rw [hAc, huq, ← mul_assoc, ← map_mul]
    refine ⟨c * q, fun ℓ => ?_, ?_⟩
    · have := hAn ℓ
      rwa [hA', map_mul, norm_mul, hev_rat] at this
    · rw [hA', Subalgebra.coe_mul, coe_rat_D]
  have := D_ufd
  have hp : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
  obtain ⟨n, hn, hv⟩ := T_covers u hp
  by_cases hF : Frozen S n
  · left
    obtain ⟨r, hr, hval⟩ := gen _ hv
    exact ⟨n, r, hF, hr, hval⟩
  · right
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hn
    have hsp : SpecialCls S s := by
      by_contra hns; exact hF ⟨s, hs, hns⟩
    obtain ⟨m, hsm, hsp⟩ := hsp
    have hus : Associated u (rep s) := hv.trans (T_assoc_rep hs).symm
    rcases hsp with ⟨k, hk, h⟩ | ⟨hS, h⟩
    · obtain ⟨r, hr, hval⟩ := gen _ (hus.trans h)
      exact ⟨m, hsm, r, _, Or.inl ⟨k, hk, rfl⟩, hr, hval⟩
    · obtain ⟨r, hr, hval⟩ := gen _ (hus.trans h)
      exact ⟨m, hsm, r, _, Or.inr ⟨hS, rfl⟩, hr, hval⟩

/-! ### Frozen primes -/

lemma frozen_bad {n : ℕ} {a : ℝ*} (h : FrozenP S n a) : a ∉ W (hℓs S n) (hℓs_prime S n) := by
  obtain ⟨r, hF, hr, rfl⟩ := h
  apply not_W _ _ (T_primitive hF.hasT)
  apply dvd_den_of_norm (ℓ := ⟨hℓs S n, hℓs_prime S n⟩)
  have h1 := hr ⟨hℓs S n, hℓs_prime S n⟩
  have h2 := (hev_fresh S n).1 hF
  by_contra hle
  push Not at hle
  have := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle) h2
  exact absurd h1 this.ne

lemma frozen_good {m n : ℕ} (hmn : m < n) {a : ℝ*} (h : FrozenP S m a) :
    a ∈ W (hℓs S n) (hℓs_prime S n) := by
  obtain ⟨r, -, hr, rfl⟩ := h
  apply mem_W _ _ (T_mem_DZ m)
  intro hd
  have h1 := hr ⟨hℓs S n, hℓs_prime S n⟩
  rw [(hev_fresh S n).2 m hmn, mul_one] at h1
  have := Failing.rat_norm_gt_one ⟨hℓs S n, hℓs_prime S n⟩ hd
  exact absurd h1 this.ne'

lemma frozen_same {n : ℕ} {a b : ℝ*} (ha : FrozenP S n a) (hb : FrozenP S n b) :
    b = a ∨ b = -a := by
  obtain ⟨r, -, hr, rfl⟩ := ha
  obtain ⟨s, -, hs, rfl⟩ := hb
  have hT0 : ∀ ℓ : Nat.Primes, ‖hev S ℓ ⟨T n, T_mem_D n⟩‖ ≠ 0 := fun ℓ h0 => by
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

lemma frozen_level {n : ℕ} {a : ℝ*} (h : FrozenP S n a) : a ∈ DQ (G (Nlev n)) := by
  obtain ⟨r, -, -, rfl⟩ := h
  have hr : (r : ℝ*) ∈ DQ (G (Nlev n)) := by
    rw [← eq_ratCast (algebraMap ℚ ℝ*)]; exact Subalgebra.algebraMap_mem _ r
  exact mul_mem hr (dz_le_dq _ _ (T_mem_lev le_rfl))

/-! ### Special primes -/

lemma rat_mem_DQ (k : ℕ) (r : ℚ) : (r : ℝ*) ∈ DQ (G k) := by
  rw [← eq_ratCast (algebraMap ℚ ℝ*)]; exact Subalgebra.algebraMap_mem _ r

lemma special_r_ne {m : ℕ} {a : ℝ*} (h : SpecialP S m a) :
    ∃ hs : IsSplitStage m, ∃ r : ℚ, ∃ y : D, r ≠ 0 ∧
      ((∃ f ∈ forms m, y = (f.1 : D) * splitGenD hs + (f.2 : D)) ∨
      (PartnerSp S m ∧ y = splitTargetD hs - splitGenD hs)) ∧
      (∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ * ‖hev S ℓ y‖ = 1) ∧ a = (r : ℝ*) * (y : ℝ*) := by
  obtain ⟨hs, r, y, hy, hr, ha⟩ := h
  refine ⟨hs, r, y, ?_, hy, hr, ha⟩
  rintro rfl; have := hr ⟨2, Nat.prime_two⟩; simp at this

lemma special_level {m : ℕ} {a : ℝ*} (h : SpecialP S m a) : a ∈ DQ (G (m + 1)) := by
  obtain ⟨hs, r, y, hy, -, rfl⟩ := h
  refine mul_mem (rat_mem_DQ _ r) ?_
  have hg := splitGen_mem_level hs
  rcases hy with ⟨f, -, rfl⟩ | ⟨-, rfl⟩
  · exact add_mem (mul_mem (natCast_mem _ _) hg) (intCast_mem _ _)
  · exact sub_mem (dqG_mono (Nat.le_succ m) (splitTarget_mem hs)) hg

lemma special_not_level {m : ℕ} {a : ℝ*} (h : SpecialP S m a) : a ∉ DQ (G m) := by
  obtain ⟨hs, r, y, hr0, hy, -, rfl⟩ := special_r_ne S h
  intro hmem
  have hy' : (y : ℝ*) ∈ DQ (G m) := by
    have := mul_mem (rat_mem_DQ m r⁻¹) hmem
    rwa [← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hr0, Rat.cast_one, one_mul] at this
  rcases hy with ⟨f, hf, rfl⟩ | ⟨-, rfl⟩
  · exact splitGen_form_not_mem_level hs (forms_pos hf).ne' f.2 (by simpa [splitGenD] using hy')
  · exact splitOther_not_mem_level hs hy'

lemma mem_W_mul {ℓ : ℕ} (hℓ : ℓ.Prime) {c : ℚ} (hc : ¬ ℓ ∣ c.den) {x : ℝ*} (hx : x ∈ W ℓ hℓ) :
    (c : ℝ*) * x ∈ W ℓ hℓ := by
  obtain ⟨d, hd, hdx⟩ := hx
  refine ⟨c.den * d, fun h => (hℓ.dvd_mul.1 h).elim hc hd, ?_⟩
  have hcn : (c : ℝ*) * (c.den : ℝ*) = (c.num : ℝ*) := by exact_mod_cast Rat.mul_den_eq_num c
  have e : ((c.den * d : ℕ) : ℝ*) * ((c : ℝ*) * x) = (c.num : ℝ*) * ((d : ℝ*) * x) := by
    rw [← hcn]; push_cast; ring
  rw [e]; exact mul_mem (intCast_mem _ _) hdx

/-- A special prime of a stage below the fresh level of `n` lies in `W (hℓs n)`. -/
lemma special_good {m n : ℕ} (hmn : m < Nlev n) {b : ℝ*} (h : SpecialP S m b) :
    b ∈ W (hℓs S n) (hℓs_prime S n) := by
  obtain ⟨hs, r, y, hy, hr, rfl⟩ := h
  have hyP : (y : ℝ*) ∈ protSet S (Nlev n) := by
    rcases hy with ⟨f, hf, rfl⟩ | ⟨hS, rfl⟩
    · simpa [splitGenD] using splitGenForm_mem_protSet S hs hmn hf
    · exact splitOther_mem_protSet S hs hmn hS
  have hyn : ‖hev S ⟨hℓs S n, hℓs_prime S n⟩ y‖ = 1 := by
    have := hev_fresh_prot S n hyP
    have e : y = ⟨(y : ℝ*), dq_le_D _ (protSet_level S hyP).1⟩ := rfl
    rwa [← e] at this
  have hrn : ¬ hℓs S n ∣ r.den := by
    intro hd
    have h1 := hr ⟨hℓs S n, hℓs_prime S n⟩
    rw [hyn, mul_one] at h1
    have := Failing.rat_norm_gt_one ⟨hℓs S n, hℓs_prime S n⟩ hd
    exact absurd h1 this.ne'
  apply mem_W_mul _ hrn
  obtain ⟨h0, hdz⟩ := protDen_spec (protSet_level S hyP).1
  refine ⟨protDen (Nlev n) y, fun hd => ?_, dz_le_DZ _ hdz⟩
  have hle := (protDen_le S hyP).trans_lt (hℓs_gt_protB S n)
  exact (Nat.not_le_of_lt hle) (Nat.le_of_dvd h0 hd)

/-- The generator coefficient of a special prime is `±1`. -/
lemma gen_coeff {m : ℕ} (hs : IsSplitStage m) {r : ℚ}
    (hr : ∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ * ‖hev S ℓ (splitGenD hs)‖ = 1) : r = 1 ∨ r = -1 :=
  rat_pm_one fun ℓ => by have := hr ℓ; rwa [hev_gen_unit, mul_one] at this

/-! ### Lemma A: no sum of two primes on `S` -/

lemma int_level {a : ℝ*} (ha : ∃ z : ℤ, a = z) (k : ℕ) : a ∈ DQ (G k) := by
  obtain ⟨z, rfl⟩ := ha
  exact intCast_mem _ z

lemma int_W {a : ℝ*} (ha : ∃ z : ℤ, a = z) {ℓ : ℕ} (hℓ : ℓ.Prime) : a ∈ W ℓ hℓ := by
  obtain ⟨z, rfl⟩ := ha
  exact dz_W hℓ (intCast_mem _ z)

/-- A rational element of `D_Z` is an integer. -/
lemma rat_DZω_int {q : ℚ} (hq : (q : ℝ*) ∈ DZω) : ∃ z : ℤ, (q : ℝ*) = z := by
  by_cases hd : q.den = 1
  · refine ⟨q.num, ?_⟩
    have e : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).1 hd
    have e' : ((q.num : ℚ) : ℝ*) = (q.num : ℝ*) := Rat.cast_intCast _
    rw [← e', e]
  · exfalso
    obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hd
    obtain ⟨k, hk⟩ := hℓd
    have hw : (k : ℝ*) * (q : ℝ*) ∈ DZω := mul_mem (natCast_mem _ k) hq
    have h : (q.num : ℝ*) = ℓ * ((k : ℝ*) * q) := by
      have hcn : (q : ℝ*) * (q.den : ℝ*) = (q.num : ℝ*) := by exact_mod_cast Rat.mul_den_eq_num q
      rw [← hcn, hk]; push_cast; ring
    have h1 : ℓ ∣ q.num.natAbs := Int.natCast_dvd.1 (int_dvd_of_DZ ℓ hℓ q.num hw h)
    have h2 : ℓ ∣ q.den := ⟨k, hk⟩
    have h3 := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one q.reduced] at h3
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 h3)

section LemmaA

variable {S} {s : ℝ*} (hsS : s ∈ S) (hs0 : s ∈ DQ (G 0)) (hsZ : s ∈ DZω) (hpos : 0 < s)
  (hnz : ∀ z : ℤ, s ≠ z)
include hsS hs0 hsZ hpos hnz

private lemma s_level (k : ℕ) : s ∈ DQ (G k) := dqG_mono (Nat.zero_le k) hs0

private lemma sub_level {a b : ℝ*} (h : a + b = s) {k : ℕ} (ha : a ∈ DQ (G k)) :
    b ∈ DQ (G k) := by
  have : b = s - a := by rw [← h]; ring
  rw [this]; exact sub_mem (s_level hsS hs0 hsZ hpos hnz k) ha

private lemma sub_W {a b : ℝ*} (h : a + b = s) {ℓ : ℕ} (hℓ : ℓ.Prime) (ha : a ∈ W ℓ hℓ) :
    b ∈ W ℓ hℓ := by
  have : b = s - a := by rw [← h]; ring
  rw [this]; exact sub_mem (dz_W hℓ hsZ) ha

private lemma case_std_frozen {a b : ℝ*} (h : a + b = s) (ha : ∃ z : ℤ, a = z) {n : ℕ}
    (hb : FrozenP S n b) : False :=
  frozen_bad S hb (sub_W hsS hs0 hsZ hpos hnz h _ (int_W ha _))

private lemma case_std_special {a b : ℝ*} (h : a + b = s) (ha : ∃ z : ℤ, a = z) {m : ℕ}
    (hb : SpecialP S m b) : False :=
  special_not_level S hb (sub_level hsS hs0 hsZ hpos hnz h (int_level ha m))

private lemma case_frozen_frozen {a b : ℝ*} (h : a + b = s) {n n' : ℕ} (ha : FrozenP S n a)
    (hb : FrozenP S n' b) : False := by
  have h' : b + a = s := by rw [add_comm]; exact h
  rcases lt_trichotomy n n' with hnn | rfl | hnn
  · exact frozen_bad S hb (sub_W hsS hs0 hsZ hpos hnz h _ (frozen_good S hnn ha))
  · rcases frozen_same S ha hb with e | e
    · apply frozen_bad S ha
      apply W_two _ (by have := hℓs_gt_two S n; omega)
      rw [e] at h
      rw [h]; exact dz_W _ hsZ
    · rw [e, add_neg_cancel] at h
      exact hnz 0 (by rw [← h]; simp)
  · exact frozen_bad S ha (sub_W hsS hs0 hsZ hpos hnz h' _ (frozen_good S hnn hb))

private lemma case_frozen_special {a b : ℝ*} (h : a + b = s) {n m : ℕ} (ha : FrozenP S n a)
    (hb : SpecialP S m b) : False := by
  have h' : b + a = s := by rw [add_comm]; exact h
  by_cases hm : m < Nlev n
  · exact frozen_bad S ha (sub_W hsS hs0 hsZ hpos hnz h' _ (special_good S hm hb))
  · exact special_not_level S hb (sub_level hsS hs0 hsZ hpos hnz h
      (dqG_mono (Nat.le_of_not_lt hm) (frozen_level S ha)))

/-- Two multiples of one transcendental generator cannot sum into the lower level unless the
coefficients cancel. -/
private lemma same_gen {m : ℕ} (_hs : IsSplitStage m) {r r' : ℚ} {y : ℝ*}
    (hy : y ∉ DQ (G m)) (h : (r : ℝ*) * y + (r' : ℝ*) * y = s) : False := by
  by_cases hrr : r + r' = 0
  · have : s = 0 := by
      rw [← h, ← add_mul, ← Rat.cast_add, hrr, Rat.cast_zero, zero_mul]
    exact hnz 0 (by rw [this]; simp)
  · apply hy
    have e : y = ((r + r')⁻¹ : ℚ) * s := by
      rw [← h, ← add_mul, ← Rat.cast_add, ← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hrr,
        Rat.cast_one, one_mul]
    rw [e]; exact mul_mem (rat_mem_DQ _ _) (s_level hsS hs0 hsZ hpos hnz m)

/-- Two forms of one generator cannot sum into the lower level: the coefficients would cancel
and leave a rational. -/
private lemma same_form {m : ℕ} (hs : IsSplitStage m) {r r' : ℚ} {f f' : ℕ × ℤ}
    (h : (r : ℝ*) * (((f.1 : D) * splitGenD hs + (f.2 : D) : D) : ℝ*) +
      (r' : ℝ*) * (((f'.1 : D) * splitGenD hs + (f'.2 : D) : D) : ℝ*) = s) : False := by
  have h' : (r : ℝ*) * ((f.1 : ℝ*) * splitGen m + f.2) +
      (r' : ℝ*) * ((f'.1 : ℝ*) * splitGen m + f'.2) = s := by
    simpa [splitGenD] using h
  by_cases hrr : r * f.1 + r' * f'.1 = 0
  · have hsq : s = ((r * f.2 + r' * f'.2 : ℚ) : ℝ*) := by
      have e : (r : ℝ*) * f.1 + (r' : ℝ*) * f'.1 = 0 := by exact_mod_cast hrr
      rw [← h']
      push_cast
      linear_combination splitGen m * e
    obtain ⟨z, hz⟩ := rat_DZω_int (hsq ▸ hsZ)
    exact hnz z (hsq.trans hz)
  · apply splitGen_not_mem_level hs
    have hd' : (r : ℝ*) * f.1 + (r' : ℝ*) * f'.1 ≠ 0 := by exact_mod_cast hrr
    have e : splitGen m = ((r * f.1 + r' * f'.1)⁻¹ : ℚ) *
        (s - (r : ℝ*) * f.2 - (r' : ℝ*) * f'.2) := by
      rw [← h']
      push_cast
      field_simp
      ring
    rw [e]
    exact mul_mem (rat_mem_DQ _ _) (sub_mem (sub_mem (s_level hsS hs0 hsZ hpos hnz m)
      (mul_mem (rat_mem_DQ _ _) (intCast_mem _ _))) (mul_mem (rat_mem_DQ _ _) (intCast_mem _ _)))

/-- The mixed same-stage case: generator plus partner. -/
private lemma same_mixed {m : ℕ} (hs : IsSplitStage m) (hS : PartnerSp S m) {r r' : ℚ}
    (hr : ∀ ℓ : Nat.Primes, ‖(r : ℚ_[ℓ])‖ * ‖hev S ℓ (splitGenD hs)‖ = 1)
    (h : (r : ℝ*) * splitGen m + (r' : ℝ*) * (splitTarget m - splitGen m) = s) : False := by
  by_cases hrr : r = r'
  · subst hrr
    have hsx : s = (r : ℝ*) * splitTarget m := by rw [← h]; ring
    rcases gen_coeff S hs hr with rfl | rfl
    · apply hS.1
      have e : splitTarget m = s := by rw [hsx, Rat.cast_one, one_mul]
      rw [e]; exact hsS
    · have hx := (splitGen_pos_lt hs).1.trans (splitGen_pos_lt hs).2
      rw [hsx, Rat.cast_neg, Rat.cast_one] at hpos
      linarith
  · apply splitGen_not_mem_level hs
    have hd : r - r' ≠ 0 := sub_ne_zero.2 hrr
    have hd' : (r : ℝ*) - (r' : ℝ*) ≠ 0 := by
      rw [← Rat.cast_sub]; exact_mod_cast hd
    have e : splitGen m = ((r - r')⁻¹ : ℚ) * (s - (r' : ℝ*) * splitTarget m) := by
      rw [← h]
      push_cast
      field_simp
      ring
    rw [e]
    exact mul_mem (rat_mem_DQ _ _) (sub_mem (s_level hsS hs0 hsZ hpos hnz m)
      (mul_mem (rat_mem_DQ _ _) (splitTarget_mem hs)))

private lemma case_special_special {a b : ℝ*} (h : a + b = s) {m m' : ℕ} (ha : SpecialP S m a)
    (hb : SpecialP S m' b) : False := by
  have h' : b + a = s := by rw [add_comm]; exact h
  rcases lt_trichotomy m m' with hmm | rfl | hmm
  · exact special_not_level S hb (sub_level hsS hs0 hsZ hpos hnz h
      (dqG_mono hmm (special_level S ha)))
  · obtain ⟨hs, r, y, hy, hr, rfl⟩ := ha
    obtain ⟨hs', r', y', hy', hr', rfl⟩ := hb
    rcases hy with ⟨f, hf, rfl⟩ | ⟨hS, rfl⟩ <;> rcases hy' with ⟨f', hf', rfl⟩ | ⟨hS', rfl⟩
    · exact same_form hsS hs0 hsZ hpos hnz hs h
    · obtain rfl := forms_plain hS'.2 hf
      simp only [Nat.cast_one, one_mul, Int.cast_zero, add_zero] at hr h
      exact same_mixed hsS hs0 hsZ hpos hnz hs hS' hr h
    · obtain rfl := forms_plain hS.2 hf'
      simp only [Nat.cast_one, one_mul, Int.cast_zero, add_zero] at hr' h'
      exact same_mixed hsS hs0 hsZ hpos hnz hs hS hr' h'
    · exact same_gen hsS hs0 hsZ hpos hnz hs (splitOther_not_mem_level hs) h
  · exact special_not_level S ha (sub_level hsS hs0 hsZ hpos hnz h'
      (dqG_mono hmm (special_level S hb)))

end LemmaA

/-- **Lemma A.** A positive non-integer element of `S ∩ ℤ[ω]` is not a sum of two primes of
`MH S`, whatever their signs. -/
theorem no_sum_S {s : ℝ*} (hsS : s ∈ S) (hs0 : s ∈ DZ (G 0)) (hpos : 0 < s)
    (hnz : ∀ z : ℤ, s ≠ z) {A B : MH S} (hA : Prime A) (hB : Prime B) :
    ((A : D) : ℝ*) + ((B : D) : ℝ*) ≠ s := by
  intro h
  have hq := dz_le_dq _ _ hs0
  have hz := dz_le_DZ 0 hs0
  have std : ∀ {C : MH S}, FailingR.StdPrimeR (C : D) → ∃ z : ℤ, ((C : D) : ℝ*) = z :=
    fun hC => std_DZ hC
  have h' : ((B : D) : ℝ*) + ((A : D) : ℝ*) = s := by rw [add_comm]; exact h
  rcases classify_h S hA with hA' | ⟨n, hn⟩ | ⟨m, hm⟩ <;>
    rcases classify_h S hB with hB' | ⟨n', hn'⟩ | ⟨m', hm'⟩
  · obtain ⟨z, hz1⟩ := std hA'
    obtain ⟨z', hz2⟩ := std hB'
    exact hnz (z + z') (by rw [← h, hz1, hz2]; push_cast; ring)
  · exact case_std_frozen hsS hq hz hpos hnz h (std hA') hn'
  · exact case_std_special hsS hq hz hpos hnz h (std hA') hm'
  · exact case_std_frozen hsS hq hz hpos hnz h' (std hB') hn
  · exact case_frozen_frozen hsS hq hz hpos hnz h hn hn'
  · exact case_frozen_special hsS hq hz hpos hnz h hn hm'
  · exact case_std_special hsS hq hz hpos hnz h' (std hB') hm
  · exact case_frozen_special hsS hq hz hpos hnz h' hn' hm
  · exact case_special_special hsS hq hz hpos hnz h hm hm'

/-! ### Lemma B: Goldbach off `S` -/

/-- **Lemma B.** A positive infinite even element of `MH S` outside `S` is a sum of two positive
primes, the generator and the partner of a plain splitting stage of the target. -/
theorem hybrid_pair {x y : MH S} (hxy : (x : D) = 2 * (y : D)) (hpos : 0 < ((x : D) : ℝ*))
    (hinf : ¬ Bdd ((x : D) : ℝ*)) (hS : ((x : D) : ℝ*) ∉ S) :
    ∃ n, ∃ hs : IsSplitStage n, ∃ p q : MH S, Prime p ∧ Prime q ∧ x = p + q ∧
      (p : D) = splitGenD hs ∧ (q : D) = splitTargetD hs - splitGenD hs := by
  obtain ⟨n, -, hs, ht, hpl⟩ := plain_stage_exists_ge 0 (mem_D.mp (x : D).2) hpos hinf
  have htD : splitTargetD hs = (x : D) := Subtype.ext ht
  have hloc (ℓ : Nat.Primes) : ‖hev S ℓ (splitTargetD hs) / 2‖ ≤ 1 := by
    rw [htD, hxy, map_mul, map_ofNat, mul_comm (2 : ℚ_[ℓ]),
      mul_div_cancel_right₀ _ (by norm_num)]
    exact y.2 ℓ
  have h1 : FailingR.UnitValR (hev S) (splitGenD hs) := fun ℓ => hev_gen_unit S ℓ hs
  have h2 : FailingR.UnitValR (hev S) (splitTargetD hs - splitGenD hs) :=
    fun ℓ => hev_other_unit S ℓ hs ⟨by rw [ht]; exact hS, hpl⟩ (hloc ℓ)
  refine ⟨n, hs, ⟨_, FailingR.unitVal_mem _ h1⟩, ⟨_, FailingR.unitVal_mem _ h2⟩,
    FailingR.unitVal_prime _ h1 (splitGen_prime hs),
    FailingR.unitVal_prime _ h2 (splitOther_prime hs), ?_, rfl, rfl⟩
  apply Subtype.ext
  change (x : D) = splitGenD hs + (splitTargetD hs - splitGenD hs)
  rw [← htD]; abel

/-! ### Lemma C: Chen on `S` -/

/-- **Lemma C.** Let `s ∈ MH S` be positive, infinite and even, and `q` an odd prime with
`‖τ_q s‖ = 1` and `s / q ∉ S`. Then `s = p + q r` with `p = s - q u` and `r = u` primes of `MH S`,
where `u` is the generator of a plain splitting stage of the target `s / q`. -/
theorem hybrid_chen {s y : MH S} (hsy : (s : D) = 2 * (y : D)) (hpos : 0 < ((s : D) : ℝ*))
    (hinf : ¬ Bdd ((s : D) : ℝ*)) (q : Nat.Primes) (hq2 : (q : ℕ) ≠ 2)
    (hqs : ‖hev S q (s : D)‖ = 1) (hS : ((1 / (q : ℚ) : ℚ) : ℝ*) * ((s : D) : ℝ*) ∉ S) :
    ∃ n, ∃ hs : IsSplitStage n, ∃ p r : MH S, Prime p ∧ Prime r ∧
      s = p + ((q : ℕ) : MH S) * r ∧ (r : D) = splitGenD hs ∧
      (p : D) = ((q : ℕ) : D) * (splitTargetD hs - splitGenD hs) := by
  set c : ℚ := 1 / (q : ℚ) with hc
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  set aD : D := algebraMap ℚ D c * (s : D) with haD
  have haval : (aD : ℝ*) = (c : ℝ*) * ((s : D) : ℝ*) := by
    rw [haD, Subalgebra.coe_mul, coe_rat_D]
  have hqpos : (0 : ℝ*) < (q : ℝ*) := by exact_mod_cast q.2.pos
  have hcpos : (0 : ℝ*) < (c : ℝ*) := by
    rw [hc]; push_cast; exact one_div_pos.2 hqpos
  have hapos : 0 < (aD : ℝ*) := by rw [haval]; exact mul_pos hcpos hpos
  have hainf : ¬ Bdd (aD : ℝ*) := by
    intro hb
    apply hinf
    obtain ⟨k, hk⟩ := bdd_iff.mp hb
    refine bdd_iff.mpr ⟨(q : ℕ) * k, ?_⟩
    have e : ((s : D) : ℝ*) = (q : ℝ*) * (aD : ℝ*) := by
      rw [haval, hc, ← mul_assoc]; push_cast; field_simp
    rw [e, abs_mul, abs_of_pos hqpos]; push_cast
    exact mul_le_mul_of_nonneg_left hk hqpos.le
  obtain ⟨n, -, hs, ht, hpl⟩ := plain_stage_exists_ge 0 (mem_D.mp aD.2) hapos hainf
  have htD : splitTargetD hs = aD := Subtype.ext ht
  have hgen : FailingR.UnitValR (hev S) (splitGenD hs) := fun ℓ => hev_gen_unit S ℓ hs
  set P : D := splitTargetD hs - splitGenD hs with hP
  set pD : D := ((q : ℕ) : D) * P with hpD
  have hpunit : FailingR.UnitValR (hev S) pD := by
    intro ℓ
    by_cases hℓ : ℓ = q
    · subst hℓ
      have hca : ‖hev S ℓ (splitTargetD hs)‖ = (ℓ : ℝ) := by
        rw [htD, haD, map_mul, norm_mul, hev_rat, hqs, mul_one, hc, Rat.cast_div, Rat.cast_one,
          norm_div, norm_one, Rat.cast_natCast, Padic.norm_p, one_div, inv_inv]
      have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast ℓ.2.one_lt
      have hPn : ‖hev S ℓ P‖ = (ℓ : ℝ) := by
        rw [hP, map_sub, sub_eq_add_neg, Padic.add_eq_max_of_ne, norm_neg, hca,
          hev_gen_unit, max_eq_left hℓ1.le]
        rw [norm_neg, hca, hev_gen_unit]; exact hℓ1.ne'
      rw [hpD, map_mul, norm_mul, map_natCast, hPn, Padic.norm_p]
      field_simp
    · have hℓq : ‖((q : ℕ) : ℚ_[ℓ])‖ = 1 := by
        rw [Padic.norm_natCast_eq_one_iff]
        exact (Nat.coprime_primes ℓ.2 q.2).2 (fun h => hℓ (Subtype.ext h))
      have hloc : ‖hev S ℓ (splitTargetD hs) / 2‖ ≤ 1 := by
        have e : hev S ℓ (splitTargetD hs) / 2 = ((c : ℚ) : ℚ_[ℓ]) * hev S ℓ (y : D) := by
          rw [htD, haD, map_mul, hsy, map_mul, map_ofNat, hev_rat]
          field_simp
        have hcn : ‖((c : ℚ) : ℚ_[ℓ])‖ = 1 := by
          rw [hc, Rat.cast_div, Rat.cast_one, norm_div, norm_one, Rat.cast_natCast, hℓq,
            div_one]
        rw [e, norm_mul, hcn, one_mul]; exact y.2 ℓ
      rw [hpD, map_mul, norm_mul, map_natCast, hℓq, one_mul]
      exact hev_other_unit S ℓ hs ⟨by rw [ht, haval]; exact hS, hpl⟩ hloc
  have hPprime : Prime P := splitOther_prime hs
  have hpprime : Prime pD := by
    have hu : IsUnit ((q : ℕ) : D) := by
      rw [← map_natCast (algebraMap ℚ D)]
      exact (isUnit_iff_ne_zero.2 (by exact_mod_cast q.2.ne_zero)).map _
    rw [hpD]
    exact (associated_unit_mul_left P _ hu).symm.prime hPprime
  refine ⟨n, hs, ⟨pD, FailingR.unitVal_mem _ hpunit⟩, ⟨_, FailingR.unitVal_mem _ hgen⟩,
    FailingR.unitVal_prime _ hpunit hpprime, FailingR.unitVal_prime _ hgen (splitGen_prime hs),
    ?_, rfl, rfl⟩
  apply Subtype.ext
  change (s : D) = pD + ((q : ℕ) : D) * splitGenD hs
  have hsa : (s : D) = ((q : ℕ) : D) * splitTargetD hs := by
    rw [htD, haD, ← mul_assoc, ← map_natCast (algebraMap ℚ D), ← map_mul, hc,
      mul_one_div_cancel hq0, map_one, one_mul]
  rw [hsa, hpD, hP]; ring

/-! ### Cofinal primes -/

/-- Generators of the splitting stages for the targets `ω y` are cofinal positive primes. -/
theorem hybrid_cofinal (b : MH S) : ∃ p : MH S, Prime p ∧ ((b : D) : ℝ*) < ((p : D) : ℝ*) ∧
    0 < ((p : D) : ℝ*) := by
  set y : ℝ* := max ((b : D) : ℝ*) 0 + 1 with hydef
  have hy1 : (1 : ℝ*) ≤ y := le_add_of_nonneg_left (le_max_right _ _)
  have hby : ((b : D) : ℝ*) < y := (le_max_left _ _).trans_lt (lt_add_one _)
  have hyD : y ∈ D := by
    have hmax : max ((b : D) : ℝ*) 0 ∈ D := by
      rcases le_total ((b : D) : ℝ*) 0 with h | h
      · rw [max_eq_right h]; exact zero_mem _
      · rw [max_eq_left h]; exact (b : D).2
    exact add_mem hmax (one_mem _)
  set x : ℝ* := ω * y with hxdef
  have hxD : x ∈ D := mul_mem omega_mem_D hyD
  have hxpos : 0 < x := mul_pos omega_pos' (zero_lt_one.trans_le hy1)
  have hωx : ω ≤ x := le_mul_of_one_le_right omega_pos'.le hy1
  have hxinf : ¬ Bdd x := by
    intro hb
    obtain ⟨k, hk⟩ := bdd_iff.mp hb
    exact (not_lt_of_ge ((le_abs_self _).trans hk)) ((natCast_lt_omega k).trans_le hωx)
  obtain ⟨n, hs, ht⟩ := split_stage_exists (mem_D.mp hxD) hxpos hxinf
  have hgen : FailingR.UnitValR (hev S) (splitGenD hs) := fun ℓ => hev_gen_unit S ℓ hs
  refine ⟨⟨_, FailingR.unitVal_mem _ hgen⟩, FailingR.unitVal_prime _ hgen (splitGen_prime hs),
    ?_, (splitGen_pos_lt hs).1⟩
  obtain ⟨hδ0, -, -⟩ := dlt_spec (RQ (G n)) (rq_countable (linv_all n).fin)
  set δ : ℝ := dlt (RQ (G n)) with hδdef
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkω : ((k : ℝ) : ℝ*) < ω := by exact_mod_cast natCast_lt_omega k
  have h1 : ((1 / δ : ℝ) : ℝ*) < ω := (coe_lt_coe.2 hk).trans hkω
  have hδω : (1 : ℝ*) ≤ (δ : ℝ*) * ω := by
    have he : (δ : ℝ*) * ((1 / δ : ℝ) : ℝ*) = 1 := by
      rw [← coe_mul, mul_one_div_cancel hδ0.ne', coe_one]
    rw [← he]
    exact mul_le_mul_of_nonneg_left h1.le (coe_pos.2 hδ0).le
  change ((b : D) : ℝ*) < splitGen n
  rw [splitGen, ht, hxdef, ← mul_assoc]
  calc ((b : D) : ℝ*) < y := hby
    _ ≤ ((δ : ℝ*) * ω) * y := le_mul_of_one_le_left (zero_le_one.trans hy1) hδω

/-! ### Dirichlet -/

/-- A target `ω y` above `c`: positive, infinite, and every splitting generator for it lies
above `c`. -/
lemma target_above (c : MH S) : ∃ x : ℝ*, (∃ k, x ∈ DQ (G k)) ∧ 0 < x ∧ ¬ Bdd x ∧
    ∀ n, IsSplitStage n → splitTarget n = x → ((c : D) : ℝ*) < splitGen n := by
  set y : ℝ* := max ((c : D) : ℝ*) 0 + 1 with hydef
  have hy1 : (1 : ℝ*) ≤ y := le_add_of_nonneg_left (le_max_right _ _)
  have hcy : ((c : D) : ℝ*) < y := (le_max_left _ _).trans_lt (lt_add_one _)
  have hyD : y ∈ D := by
    have hmax : max ((c : D) : ℝ*) 0 ∈ D := by
      rcases le_total ((c : D) : ℝ*) 0 with h | h
      · rw [max_eq_right h]; exact zero_mem _
      · rw [max_eq_left h]; exact (c : D).2
    exact add_mem hmax (one_mem _)
  set x : ℝ* := ω * y with hxdef
  have hxD : x ∈ D := mul_mem omega_mem_D hyD
  have hxpos : 0 < x := mul_pos omega_pos' (zero_lt_one.trans_le hy1)
  have hωx : ω ≤ x := le_mul_of_one_le_right omega_pos'.le hy1
  have hxinf : ¬ Bdd x := by
    intro hb
    obtain ⟨k, hk⟩ := bdd_iff.mp hb
    exact (not_lt_of_ge ((le_abs_self _).trans hk)) ((natCast_lt_omega k).trans_le hωx)
  refine ⟨x, mem_D.mp hxD, hxpos, hxinf, fun n _ ht => ?_⟩
  obtain ⟨hδ0, -, -⟩ := dlt_spec (RQ (G n)) (rq_countable (linv_all n).fin)
  set δ : ℝ := dlt (RQ (G n)) with hδdef
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkω : ((k : ℝ) : ℝ*) < ω := by exact_mod_cast natCast_lt_omega k
  have h1 : ((1 / δ : ℝ) : ℝ*) < ω := (coe_lt_coe.2 hk).trans hkω
  have hδω : (1 : ℝ*) ≤ (δ : ℝ*) * ω := by
    have he : (δ : ℝ*) * ((1 / δ : ℝ) : ℝ*) = 1 := by
      rw [← coe_mul, mul_one_div_cancel hδ0.ne', coe_one]
    rw [← he]
    exact mul_le_mul_of_nonneg_left h1.le (coe_pos.2 hδ0).le
  rw [splitGen, ht, hxdef, ← mul_assoc]
  calc ((c : D) : ℝ*) < y := hcy
    _ ≤ ((δ : ℝ*) * ω) * y := le_mul_of_one_le_left (zero_le_one.trans hy1) hδω

/-- **Dirichlet in `MH S`.** For `1 < m` and `b` prime to `m`, the generators of the Dirichlet
stages of type `(m, b)` for the targets `ω y` are cofinal positive primes `≡ b` mod `m`. -/
theorem hybrid_dirichlet {m b : ℕ} (hm : 1 < m) (hb : Nat.Coprime b m) (c : MH S) :
    ∃ p k : MH S, Prime p ∧ ((c : D) : ℝ*) < ((p : D) : ℝ*) ∧ 0 < ((p : D) : ℝ*) ∧
      p = (b : MH S) + (m : MH S) * k := by
  classical
  -- a stage beyond the decisions at the primes dividing `m`
  obtain ⟨N, hN⟩ : ∃ N, ∀ ℓ : Nat.Primes, (ℓ : ℕ) ∣ m → (hdec S ℓ).N ≤ N := by
    have hfin : {ℓ : Nat.Primes | (ℓ : ℕ) ∣ m}.Finite :=
      ((Set.finite_le_nat m).preimage Subtype.val_injective.injOn).subset
        (fun ℓ hℓ => Nat.le_of_dvd (by omega) hℓ)
    obtain ⟨N, hN⟩ := (hfin.image (fun ℓ => (hdec S ℓ).N)).bddAbove
    exact ⟨N, fun ℓ hℓ => hN ⟨ℓ, hℓ, rfl⟩⟩
  obtain ⟨x, hxD, hxpos, hxinf, habove⟩ := target_above S c
  obtain ⟨n, hn, hs, ht, hty⟩ := dir_stage_exists_ge N hm hb hxD hxpos hxinf
  have hgen : FailingR.UnitValR (hev S) (splitGenD hs) := fun ℓ => hev_gen_unit S ℓ hs
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  set kD : D := algebraMap ℚ D (1 / (m : ℚ)) * (splitGenD hs - (b : D)) with hkD
  have hk : kD ∈ MH S := by
    intro ℓ
    have e : hev S ℓ kD = (hev S ℓ (splitGenD hs) - b) / m := by
      rw [hkD, map_mul, hev_rat, map_sub, map_natCast]; push_cast; ring
    rw [e]
    by_cases hℓ : (hdec S ℓ).N ≤ n
    · exact hev_dir S ℓ hs hℓ hty
    · have hℓm : ¬ (ℓ : ℕ) ∣ m := fun h => hℓ ((hN ℓ h).trans hn)
      have hm1 : ‖(m : ℚ_[ℓ])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd ℓ.2).2 hℓm)
      rw [norm_div, hm1, div_one, sub_eq_add_neg]
      refine (Padic.nonarchimedean _ _).trans (max_le (hgen ℓ).le ?_)
      rw [norm_neg]
      simpa using Padic.norm_int_le_one (p := ℓ) (b : ℤ)
  refine ⟨⟨_, FailingR.unitVal_mem _ hgen⟩, ⟨kD, hk⟩,
    FailingR.unitVal_prime _ hgen (splitGen_prime hs), ?_, (splitGen_pos_lt hs).1, ?_⟩
  · exact habove n hs ht
  · apply Subtype.ext
    change splitGenD hs = ((b : MH S) : D) + ((m : MH S) : D) * kD
    have h1 : (m : D) * algebraMap ℚ D (1 / (m : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ D), ← map_mul, mul_one_div_cancel hm0, map_one]
    push_cast
    rw [hkD, ← mul_assoc, h1, one_mul]
    ring

/-! ### Linear patterns -/

/-- A splitting generator is infinite. -/
lemma splitGen_not_bdd {n : ℕ} (hs : IsSplitStage n) : ¬ Bdd (splitGen n) := by
  obtain ⟨hδ0, -, -⟩ := dlt_spec (RQ (G n)) (rq_countable (linv_all n).fin)
  refine not_bdd_of_ge hδ0 ?_ hs.2.2.2
  rw [splitGen, abs_mul, abs_of_pos (coe_pos.2 hδ0)]

/-- A positive leading coefficient makes a form of a splitting generator positive. -/
lemma splitGen_form_pos {n : ℕ} (hs : IsSplitStage n) {a : ℕ} (ha : 0 < a) (c : ℤ) :
    0 < (a : ℝ*) * splitGen n + c := by
  have hu := (splitGen_pos_lt hs).1
  have hc : -(c : ℝ*) < splitGen n := by
    by_contra h
    push Not at h
    apply splitGen_not_bdd hs
    refine bdd_of_abs_le (bdd_rat (c : ℚ)) ?_
    rw [abs_of_pos hu, Rat.cast_intCast]
    exact h.trans (neg_le_abs _)
  have ha1 : (1 : ℝ*) ≤ a := by exact_mod_cast ha
  nlinarith

/-- **Linear patterns in `MH S`.** For an eligible system `Ψ` of forms, the generators `u` of the
linear stages of `Ψ` for the targets `ω y` are cofinal, and every form `a u + c` of `Ψ` is a
positive prime. -/
theorem hybrid_linear {Ψ : List (ℕ × ℤ)} (hΨ : LEligible Ψ) (c : MH S) :
    ∃ p : MH S, ((c : D) : ℝ*) < ((p : D) : ℝ*) ∧
      ∀ f ∈ Ψ, Prime ((f.1 : MH S) * p + (f.2 : MH S)) ∧
        0 < ((((f.1 : MH S) * p + (f.2 : MH S) : MH S) : D) : ℝ*) := by
  obtain ⟨x, hxD, hxpos, hxinf, habove⟩ := target_above S c
  obtain ⟨n, -, hs, ht, hty⟩ := linear_stage_exists_ge 0 hΨ hxD hxpos hxinf
  have hsh : forms n = Ψ := by simp [forms, hty]
  have hgen : FailingR.UnitValR (hev S) (splitGenD hs) := fun ℓ => hev_gen_unit S ℓ hs
  refine ⟨⟨_, FailingR.unitVal_mem _ hgen⟩, habove n hs ht, fun f hf => ?_⟩
  have hf' : f ∈ forms n := hsh ▸ hf
  have hu : FailingR.UnitValR (hev S) ((f.1 : D) * splitGenD hs + (f.2 : D)) :=
    fun ℓ => hev_form_unit S ℓ hs hf'
  have e : ((f.1 : MH S) * (⟨_, FailingR.unitVal_mem _ hgen⟩ : MH S) + (f.2 : MH S) : MH S) =
      ⟨_, FailingR.unitVal_mem _ hu⟩ := Subtype.ext rfl
  rw [e]
  refine ⟨FailingR.unitVal_prime _ hu (splitGen_form_prime hs (forms_pos hf').ne' f.2), ?_⟩
  change (0 : ℝ*) < (f.1 : ℝ*) * splitGen n + f.2
  exact splitGen_form_pos hs (forms_pos hf') f.2

end

end Failing.Pid
