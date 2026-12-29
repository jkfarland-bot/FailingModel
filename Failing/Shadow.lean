module

public import Mathlib

@[expose] public section

/-!
# The shadow obstruction to Goldbach in split rings

A *split ring* is a discretely ordered commutative ring `M` with a ring homomorphism
`ε : M →+* ℤ` (the "shadow", e.g. the constant term of an omnific integer) such that
`x - ε x` is divisible by every non-zero integer.  Conway's omnific integers, Shepherdson's
model and every truncation integer part of a non-archimedean real closed field are split.

Main results:
* `Failing.Shadow.neg_one_le_shadow_of_prime`: every positive prime has shadow `≥ -1`.
* `Failing.Shadow.shadow_sum_ge`: a sum of `k` positive primes has shadow `≥ -k`.
* `Failing.Shadow.not_sum_two_primes`: an element of shadow `≤ -3` is not a sum of two
  positive primes; in particular Goldbach fails at every positive even element of shadow `-4`.
* `Failing.Shadow.goldbach_fails_cofinally`: in a nonstandard split ring there are arbitrarily
  large even elements that are not sums of two positive primes.
-/

namespace Failing.Shadow

variable {M : Type*} [CommRing M] [LinearOrder M] [IsStrictOrderedRing M]

/-- Split-ring data on `M`. -/
structure Split (M : Type*) [CommRing M] where
  /-- the shadow homomorphism -/
  ε : M →+* ℤ
  /-- `x - ε x` is divisible by every non-zero integer -/
  dvd : ∀ (x : M) (d : ℤ), d ≠ 0 → ∃ y : M, x - (ε x : M) = (d : M) * y

/-- Discreteness: no element strictly between `0` and `1`. -/
def Discrete (M : Type*) [CommRing M] [LinearOrder M] : Prop :=
  ∀ y : M, 0 < y → 1 ≤ y

lemma one_le_abs (hd : Discrete M) {y : M} (hy : y ≠ 0) : 1 ≤ |y| :=
  hd _ (abs_pos.mpr hy)

/-- In a discretely ordered ring the units are `±1`. -/
lemma isUnit_iff (hd : Discrete M) {u : M} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := by rintro rfl; simp at hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have h1 : 1 ≤ |u| := one_le_abs hd hu0
  have h2 : 1 ≤ |v| := one_le_abs hd hv0
  have h3 : |u| * |v| = 1 := by rw [← abs_mul, hv, abs_one]
  have h4 : |u| = 1 := by nlinarith
  rcases abs_eq (zero_le_one' M) |>.mp h4 with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma intCast_isUnit_iff (hd : Discrete M) {c : ℤ} (h : IsUnit (c : M)) : c = 1 ∨ c = -1 := by
  rcases isUnit_iff hd h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- Every positive prime of a split ring has shadow at least `-1`. -/
theorem neg_one_le_shadow_of_prime (S : Split M) (hd : Discrete M) {p : M}
    (hp : Prime p) (hpos : 0 < p) : -1 ≤ S.ε p := by
  by_contra hlt
  push Not at hlt
  set c := S.ε p with hc
  have hc0 : c ≠ 0 := by omega
  obtain ⟨y, hy⟩ := S.dvd p c hc0
  -- p = c * (1 + y)
  have hfac : p = (c : M) * (1 + y) := by rw [mul_add, mul_one, ← hy]; ring
  rcases hp.irreducible.isUnit_or_isUnit hfac with h | h
  · rcases intCast_isUnit_iff hd h with h' | h' <;> omega
  · rcases isUnit_iff hd h with h' | h'
    · -- p = c, impossible since c < 0 < p
      rw [h', mul_one] at hfac
      have : (c : M) < 0 := by exact_mod_cast (show c < 0 by omega)
      linarith
    · -- p = -c, so ε p = -c > 0, contradiction
      rw [h', mul_neg_one] at hfac
      have : S.ε p = -c := by rw [hfac]; simp
      omega

/-- A sum of `k` positive primes has shadow at least `-k`. -/
theorem shadow_sum_ge (S : Split M) (hd : Discrete M) (s : Multiset M)
    (hs : ∀ p ∈ s, Prime p ∧ 0 < p) : -(Multiset.card s : ℤ) ≤ S.ε s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ p ∈ s, Prime p ∧ 0 < p := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    have h1 := neg_one_le_shadow_of_prime S hd ha.1 ha.2
    have h2 := ih hs'
    simp only [Multiset.sum_cons, map_add, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- No element of shadow `≤ -(k+1)` is a sum of `k` positive primes. -/
theorem not_sum_primes (S : Split M) (hd : Discrete M) (x : M) (s : Multiset M)
    (hx : S.ε x ≤ -((Multiset.card s : ℤ) + 1)) (hs : ∀ p ∈ s, Prime p ∧ 0 < p) :
    s.sum ≠ x := by
  intro hsum
  have := shadow_sum_ge S hd s hs
  rw [hsum] at this
  omega

/-- Binary form: an element of shadow `≤ -3` is not a sum of two positive primes. -/
theorem not_sum_two_primes (S : Split M) (hd : Discrete M) {x : M} (hx : S.ε x ≤ -3) :
    ¬ ∃ p q : M, Prime p ∧ Prime q ∧ 0 < p ∧ 0 < q ∧ p + q = x := by
  rintro ⟨p, q, hp, hq, hp0, hq0, rfl⟩
  have h1 := neg_one_le_shadow_of_prime S hd hp hp0
  have h2 := neg_one_le_shadow_of_prime S hd hq hq0
  rw [map_add] at hx
  omega

/-- Elements between `0` and a natural number are natural numbers. -/
lemma eq_natCast_of_le (hd : Discrete M) : ∀ (n : ℕ) (x : M), 0 ≤ x → x ≤ n → ∃ m : ℕ, x = m
  | 0, x, h0, h1 => ⟨0, by simp at h1 ⊢; exact le_antisymm h1 h0⟩
  | n + 1, x, h0, h1 => by
    rcases h0.lt_or_eq with hpos | hzero
    · have hx1 : 1 ≤ x := hd x hpos
      obtain ⟨m, hm⟩ := eq_natCast_of_le hd n (x - 1) (by linarith) (by push_cast at h1; linarith)
      exact ⟨m + 1, by push_cast; linarith⟩
    · exact ⟨0, by simp [← hzero]⟩

/-- If some element is not an integer, then some element is not bounded by any integer. -/
lemma exists_infinite (hd : Discrete M) {m : M} (hm : ∀ n : ℤ, m ≠ n) :
    ∀ n : ℕ, (n : M) < |m| := by
  intro n
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := eq_natCast_of_le hd n |m| (abs_nonneg m) h
  rcases abs_choice m with h' | h'
  · exact hm k (by rw [← h', hk]; simp)
  · exact hm (-k) (by have : m = -|m| := by rw [h']; ring
                      rw [this, hk]; simp)

/-- In a nonstandard split ring, Goldbach fails cofinally: above every element there is a
positive even element of shadow `-4`, which is therefore not a sum of two positive primes. -/
theorem goldbach_fails_cofinally (S : Split M) (hd : Discrete M) {m : M}
    (hm : ∀ n : ℤ, m ≠ n) (b : M) :
    ∃ x : M, b < x ∧ 0 < x ∧ (2 : M) ∣ x ∧ S.ε x = -4 ∧
      ¬ ∃ p q : M, Prime p ∧ Prime q ∧ 0 < p ∧ 0 < q ∧ p + q = x := by
  set w : M := |b| + |m| + 5 with hw
  have hinf := exists_infinite hd hm
  -- j = w - ε w lies in the kernel and exceeds |b| + 4
  set j : M := w - (S.ε w : M) with hj
  have hεj : S.ε j = 0 := by simp [hj]
  have hbig : |b| + 4 < j := by
    have h := hinf (S.ε w).natAbs
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    have hle := le_abs_self ((S.ε w : ℤ) : M)
    rw [hj, hw]; linarith
  refine ⟨2 * j - 4, ?_, ?_, ⟨j - 2, by ring⟩, ?_, ?_⟩
  · linarith [le_abs_self b, abs_nonneg b]
  · linarith [abs_nonneg b]
  · simp [map_sub, map_mul, map_ofNat, hεj]
  · apply not_sum_two_primes S hd
    simp [map_sub, map_mul, map_ofNat, hεj]

/-! ### Infinite primes have shadow `±1`, so Dirichlet's theorem fails in split rings -/

/-- An infinite positive prime of a split ring has shadow `1` or `-1`. -/
theorem shadow_eq_one_or_neg_one (S : Split M) (hd : Discrete M) {p : M}
    (hp : Prime p) (hpos : 0 < p) (hinf : ∀ n : ℕ, (n : M) < p) :
    S.ε p = 1 ∨ S.ε p = -1 := by
  have hlow := neg_one_le_shadow_of_prime S hd hp hpos
  set c := S.ε p with hc
  -- a factorization `p = d * y` with `d` a non-unit integer forces `p = ±d`
  have key : ∀ (d : ℤ) (y : M), p = (d : M) * y → d ≠ 1 → d ≠ -1 → False := by
    intro d y hpy hd1 hdm1
    rcases hp.irreducible.isUnit_or_isUnit hpy with h | h
    · rcases intCast_isUnit_iff hd h with h' | h' <;> contradiction
    · have hdp : (d.natAbs : M) < p := hinf d.natAbs
      rcases isUnit_iff hd h with h' | h'
      · rw [h', mul_one] at hpy
        have : (d : M) ≤ (d.natAbs : M) := by
          rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
        linarith
      · rw [h', mul_neg_one] at hpy
        have : -(d : M) ≤ (d.natAbs : M) := by
          rw [Nat.cast_natAbs, Int.cast_abs]; exact neg_le_abs _
        linarith
  by_cases h0 : c = 0
  · obtain ⟨y, hy⟩ := S.dvd p 2 (by norm_num)
    rw [← hc, h0] at hy
    exact (key 2 y (by simpa using hy) (by norm_num) (by norm_num)).elim
  · obtain ⟨y, hy⟩ := S.dvd p c h0
    have hfac : p = (c : M) * (1 + y) := by rw [mul_add, mul_one, ← hy]; ring
    by_cases h1 : c = 1
    · exact Or.inl h1
    · by_cases hm1 : c = -1
      · exact Or.inr hm1
      · exact (key c (1 + y) hfac h1 hm1).elim

/-- Every infinite positive prime of a split ring is congruent to `±1` modulo every non-zero
integer. -/
theorem prime_congr_pm_one (S : Split M) (hd : Discrete M) {p : M}
    (hp : Prime p) (hpos : 0 < p) (hinf : ∀ n : ℕ, (n : M) < p) (m : ℤ) (hm : m ≠ 0) :
    (∃ y : M, p = 1 + (m : M) * y) ∨ ∃ y : M, p = -1 + (m : M) * y := by
  obtain ⟨y, hy⟩ := S.dvd p m hm
  rcases shadow_eq_one_or_neg_one S hd hp hpos hinf with h | h
  · left; refine ⟨y, ?_⟩; rw [h] at hy; push_cast at hy; linear_combination hy
  · right; refine ⟨y, ?_⟩; rw [h] at hy; push_cast at hy; linear_combination hy

/-- **Dirichlet fails in split rings.** If `b` is congruent to neither `1` nor `-1` modulo `m`,
then no infinite positive prime of a split ring is congruent to `b` modulo `m`. For example, a
nonstandard split ring has no infinite prime congruent to `2` modulo `5`, so its primes in that
class are bounded (this is the step of Carl, arXiv 1605.09222, Lemma 7, that excludes split
models of `IE₂`). -/
theorem no_infinite_prime_in_class (S : Split M) (hd : Discrete M) {m b : ℤ} (hm : m ≠ 0)
    (hb : ∀ k : ℤ, b ≠ 1 + m * k ∧ b ≠ -1 + m * k) {p : M}
    (hp : Prime p) (hpos : 0 < p) (hinf : ∀ n : ℕ, (n : M) < p) :
    ¬ ∃ y : M, p = (b : M) + (m : M) * y := by
  rintro ⟨y, hy⟩
  rcases prime_congr_pm_one S hd hp hpos hinf m hm with ⟨z, hz⟩ | ⟨z, hz⟩
  · have e : ((b : ℤ) : M) = (1 : ℤ) + (m : M) * (z - y) := by push_cast; linear_combination hz - hy
    have := congrArg S.ε e
    rw [map_add, map_mul, map_sub, map_intCast, map_intCast, map_intCast] at this
    exact (hb (S.ε z - S.ε y)).1 this
  · have e : ((b : ℤ) : M) = (-1 : ℤ) + (m : M) * (z - y) := by push_cast; linear_combination hz - hy
    have := congrArg S.ε e
    rw [map_add, map_mul, map_sub, map_intCast, map_intCast, map_intCast] at this
    exact (hb (S.ε z - S.ε y)).2 this

/-- In a nonstandard split ring the primes congruent to `2` modulo `5` are bounded. -/
theorem primes_two_mod_five_bounded (S : Split M) (hd : Discrete M) {p : M}
    (hp : Prime p) (hpos : 0 < p) (hinf : ∀ n : ℕ, (n : M) < p) :
    ¬ ∃ y : M, p = 2 + 5 * y := by
  have h := no_infinite_prime_in_class S hd (m := 5) (b := 2) (by norm_num)
    (fun k => ⟨by omega, by omega⟩) hp hpos hinf
  simpa using h

end Failing.Shadow
