module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Proposition E, elementary core: the least divisor of `x² + 1` above `x`

This is the divisor step of Proposition E in the desk note `ie1_pinf/THEOREM_C_PART2.md` (§3,
31 Dec 2026). The name `tE x` is the least divisor of `x² + 1` that exceeds `x`. It is a recipe in
the sense of `Failing.Recipes.Basic`: a least-witness search bounded by `x² + 1`, with the bounded
existential condition `∃ z ≤ x² + 1, y * z = x² + 1` (`dvd_sq_add_one_iff_exists_le`).

The counting half of Proposition E (a prime factor above `X` for at least `X/2 - O(X / log X)` of
the `x ≤ X`, by Chebyshev's method in `ℤ[i]`) is not formalised here. This file proves the step
that turns such a prime factor into the value of the name:

* `sq_add_one_lt_mul`, `not_mul_dvd_sq_add_one`, `not_exists_two_primes_gt`: for `x ≥ 1`, no
  product of two numbers above `x` (in particular of two primes above `x`, equal or not) divides
  `x² + 1`, since `(x + 1)² > x² + 1`.
* `prime_gt_unique`, `not_sq_dvd_sq_add_one`, `cofactor_le`: so `x² + 1` has at most one prime
  factor above `x`, it divides `x² + 1` exactly once, and its cofactor is at most `x`.
* `tE`, `lt_tE`, `tE_dvd`, `tE_le`, `tE_le_of_dvd`: the name and its basic properties.
* `tE_eq_of_prime`, `tE_prime_iff`, `tE_eq_iff`: `tE x` is prime if and only if `x² + 1` has a
  prime factor above `x`, and then `tE x` is that prime.
* `tE_not_prime_iff`: otherwise every prime factor of `x² + 1` is at most `x`. This is the computed
  observation of the desk note ("t(x) is prime exactly when P⁺(x² + 1) > x"), now for every `x`.
-/

namespace Failing.Recipes.PropE

/-! ## Two factors above `x` do not fit into `x² + 1` -/

/-- For `x ≥ 1`, a product of two numbers above `x` exceeds `x² + 1`, since `(x + 1)² > x² + 1`. -/
theorem sq_add_one_lt_mul {x p q : ℕ} (hx : 1 ≤ x) (hp : x < p) (hq : x < q) :
    x ^ 2 + 1 < p * q := by
  have h : (x + 1) * (x + 1) ≤ p * q := Nat.mul_le_mul hp hq
  nlinarith

/-- For `x ≥ 1`, no product of two numbers above `x` divides `x² + 1`. -/
theorem not_mul_dvd_sq_add_one {x p q : ℕ} (hx : 1 ≤ x) (hp : x < p) (hq : x < q) :
    ¬ p * q ∣ x ^ 2 + 1 := fun h =>
  absurd (Nat.le_of_dvd (Nat.succ_pos _) h) (not_le.mpr (sq_add_one_lt_mul hx hp hq))

/-- **Proposition E (a).** For `x ≥ 1` there are no primes `p, q` (equal or not), both above `x`,
with `p * q ∣ x² + 1`. -/
theorem not_exists_two_primes_gt {x : ℕ} (hx : 1 ≤ x) :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ x < q ∧ p * q ∣ x ^ 2 + 1 := by
  rintro ⟨p, q, -, -, hp, hq, h⟩
  exact not_mul_dvd_sq_add_one hx hp hq h

/-- A prime above `x` divides `x² + 1` at most once. -/
theorem not_sq_dvd_sq_add_one {x p : ℕ} (hp : p.Prime) (hpx : x < p) : ¬ p ^ 2 ∣ x ^ 2 + 1 := by
  intro h
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have : p ^ 2 ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using h)
    have := hp.two_le
    nlinarith
  · exact not_mul_dvd_sq_add_one hx hpx hpx (by simpa [sq] using h)

/-- `x² + 1` has at most one prime factor above `x`. -/
theorem prime_gt_unique {x p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpx : x < p) (hqx : x < q)
    (hpd : p ∣ x ^ 2 + 1) (hqd : q ∣ x ^ 2 + 1) : p = q := by
  by_contra hne
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact hp.one_lt.ne' (Nat.dvd_one.mp (by simpa using hpd))
  · exact not_mul_dvd_sq_add_one hx hpx hqx
      (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd)

/-- If a prime `p > x` divides `x² + 1`, the cofactor is at most `x`. -/
theorem cofactor_le {x p : ℕ} (hp : p.Prime) (hpx : x < p) (hpd : p ∣ x ^ 2 + 1) :
    (x ^ 2 + 1) / p ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact absurd (Nat.dvd_one.mp (by simpa using hpd)) hp.one_lt.ne'
  · refine le_of_not_gt fun hlt => ?_
    have h : p * ((x ^ 2 + 1) / p) = x ^ 2 + 1 := Nat.mul_div_cancel' hpd
    exact absurd h (sq_add_one_lt_mul hx hpx hlt).ne'

/-! ## The name `tE` -/

/-- `x² + 1` is itself a divisor of `x² + 1` above `x`. -/
theorem exists_dvd_sq_add_one_gt (x : ℕ) : ∃ d, x < d ∧ d ∣ x ^ 2 + 1 :=
  ⟨x ^ 2 + 1, by nlinarith, dvd_rfl⟩

/-- **Proposition E (b).** `tE x` is the least divisor of `x² + 1` above `x`. -/
def tE (x : ℕ) : ℕ := Nat.find (exists_dvd_sq_add_one_gt x)

/-- The search condition of `tE` as a bounded existential formula: `d ∣ x² + 1` if and only if
`d * z = x² + 1` for some `z ≤ x² + 1`. -/
theorem dvd_sq_add_one_iff_exists_le {x d : ℕ} :
    d ∣ x ^ 2 + 1 ↔ ∃ z ≤ x ^ 2 + 1, d * z = x ^ 2 + 1 := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_, hz.symm⟩
    exact Nat.le_of_dvd (Nat.succ_pos _) ⟨d, by rw [hz, mul_comm]⟩
  · rintro ⟨z, -, hz⟩
    exact ⟨z, hz.symm⟩

theorem lt_tE (x : ℕ) : x < tE x := (Nat.find_spec (exists_dvd_sq_add_one_gt x)).1

theorem tE_dvd (x : ℕ) : tE x ∣ x ^ 2 + 1 := (Nat.find_spec (exists_dvd_sq_add_one_gt x)).2

/-- `tE x` is at most every divisor of `x² + 1` above `x`. -/
theorem tE_le_of_dvd {x d : ℕ} (hd : x < d) (hdd : d ∣ x ^ 2 + 1) : tE x ≤ d :=
  Nat.find_min' (exists_dvd_sq_add_one_gt x) ⟨hd, hdd⟩

/-- The search for `tE x` is bounded by `x² + 1`. -/
theorem tE_le (x : ℕ) : tE x ≤ x ^ 2 + 1 :=
  tE_le_of_dvd (by nlinarith) dvd_rfl

theorem tE_pos (x : ℕ) : 0 < tE x := (Nat.zero_le x).trans_lt (lt_tE x)

/-- **Proposition E (c), value.** If a prime `p > x` divides `x² + 1`, then `tE x = p`. -/
theorem tE_eq_of_prime {x p : ℕ} (hp : p.Prime) (hpx : x < p) (hpd : p ∣ x ^ 2 + 1) : tE x = p := by
  have hle : tE x ≤ p := tE_le_of_dvd hpx hpd
  by_cases hdiv : p ∣ tE x
  · exact le_antisymm hle (Nat.le_of_dvd (tE_pos x) hdiv)
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact absurd (Nat.dvd_one.mp (by simpa using hpd)) hp.one_lt.ne'
    · have hcop : Nat.Coprime p (tE x) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hdiv
      exact absurd (hcop.mul_dvd_of_dvd_of_dvd hpd (tE_dvd x))
        (not_mul_dvd_sq_add_one hx hpx (lt_tE x))

/-- **Proposition E (c).** `tE x` is prime if and only if `x² + 1` has a prime factor above `x`. -/
theorem tE_prime_iff {x : ℕ} : (tE x).Prime ↔ ∃ p, p.Prime ∧ x < p ∧ p ∣ x ^ 2 + 1 := by
  constructor
  · intro h
    exact ⟨tE x, h, lt_tE x, tE_dvd x⟩
  · rintro ⟨p, hp, hpx, hpd⟩
    rw [tE_eq_of_prime hp hpx hpd]
    exact hp

/-- For a prime `p`, `tE x = p` if and only if `p > x` and `p ∣ x² + 1`. -/
theorem tE_eq_iff {x p : ℕ} (hp : p.Prime) : tE x = p ↔ x < p ∧ p ∣ x ^ 2 + 1 := by
  constructor
  · rintro rfl
    exact ⟨lt_tE x, tE_dvd x⟩
  · rintro ⟨hpx, hpd⟩
    exact tE_eq_of_prime hp hpx hpd

/-- `tE x` is not prime exactly when every prime factor of `x² + 1` is at most `x`. -/
theorem tE_not_prime_iff {x : ℕ} : ¬ (tE x).Prime ↔ ∀ p, p.Prime → p ∣ x ^ 2 + 1 → p ≤ x := by
  rw [tE_prime_iff, not_exists]
  exact forall_congr' fun p =>
    ⟨fun h hp hpd => not_lt.mp fun hpx => h ⟨hp, hpx, hpd⟩,
      fun h ⟨hp, hpx, hpd⟩ => absurd (h hp hpd) (not_le.mpr hpx)⟩

/-- When `tE x` is prime, `x² + 1 = tE x * s` with `s ≤ x`. -/
theorem sq_add_one_eq_tE_mul {x : ℕ} (h : (tE x).Prime) :
    ∃ s ≤ x, x ^ 2 + 1 = tE x * s :=
  ⟨(x ^ 2 + 1) / tE x, cofactor_le h (lt_tE x) (tE_dvd x), (Nat.mul_div_cancel' (tE_dvd x)).symm⟩

end Failing.Recipes.PropE
