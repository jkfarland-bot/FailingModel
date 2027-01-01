module

public import Failing.Recipes.Window
public import Mathlib.Data.Nat.Find
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.PrimesCongruentOne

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

The second half sets common prime success against rare Goldbach success for this one name:

* `exists_tE_eq_iff`, `infinite_setOf_tE_prime`: the prime values of `tE` are exactly the primes
  `p` with `p % 4 ≠ 3`, so `tE x` is prime for infinitely many `x`.
* `eq_or_add_eq_of_dvd_sq_add_one`, `card_le_two_of_tE_eq`: `tE` takes each prime value at most
  twice (the two roots of `x² ≡ -1 (mod p)` below `p`).
* `densityZero_succ_tE`: hence, by Lemma M (`densityZero_of_fiber`), the Goldbach success set
  `Succ tE` (`tE x` and `2x - tE x` both prime) has density zero.
* `densityZero_succB_tE`: likewise `tE x` is a prime in the Bertrand window `(x, 2x]` only on a
  density-zero set (the window sentences stay rare-success for this name).
* `infinite_setOf_tE_not_prime`: `tE x` is not prime for infinitely many `x` (`x = 4k² + 2k + 1`,
  where `x² + 1 = (4k² + 1) * 2 * (2k² + 2k + 1)` has no prime factor above `x`).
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

/-! ## Fibers of `tE`, its prime values, and its Goldbach success set -/

/-- Two roots of `x² ≡ -1 (mod p)` below a prime `p` are equal or add up to `p`. -/
theorem eq_or_add_eq_of_dvd_sq_add_one {p x y : ℕ} (hp : p.Prime) (hx : x < p) (hy : y < p)
    (hpx : p ∣ x ^ 2 + 1) (hpy : p ∣ y ^ 2 + 1) : x = y ∨ x + y = p := by
  wlog hyx : y ≤ x generalizing x y
  · rcases this hy hx hpy hpx (le_of_not_ge hyx) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
  have hsplit : (y + d) ^ 2 + 1 = (y ^ 2 + 1) + d * (y + d + y) := by ring
  rw [hsplit] at hpx
  rcases (Nat.Prime.dvd_mul hp).mp ((Nat.dvd_add_right hpy).mp hpx) with h | h
  · left
    have : d = 0 := Nat.eq_zero_of_dvd_of_lt h (by omega)
    omega
  · right
    rcases Nat.eq_zero_or_pos (y + d + y) with h0 | h0
    · have hy0 : y = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hy0 hd0
      exact absurd (Nat.dvd_one.mp (by simpa using hpy)) hp.one_lt.ne'
    · obtain ⟨k, hk⟩ := h
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · omega
        · rfl
        · nlinarith
      rw [hk1, mul_one] at hk
      omega

/-- `tE` takes each prime value at most twice. -/
theorem card_le_two_of_tE_eq {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : ∀ x ∈ s, tE x = p) :
    s.card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp h)
  have key : ∀ x ∈ s, x < p ∧ p ∣ x ^ 2 + 1 := fun x hx => (tE_eq_iff hp).mp (hs x hx)
  obtain ⟨ha1, ha2⟩ := key a ha
  obtain ⟨hb1, hb2⟩ := key b hb
  obtain ⟨hc1, hc2⟩ := key c hc
  have h1 := eq_or_add_eq_of_dvd_sq_add_one hp ha1 hb1 ha2 hb2
  have h2 := eq_or_add_eq_of_dvd_sq_add_one hp ha1 hc1 ha2 hc2
  have h3 := eq_or_add_eq_of_dvd_sq_add_one hp hb1 hc1 hb2 hc2
  omega

/-- **Rare Goldbach success.** The success set of `tE` (the `x` with `tE x` and `2x - tE x` both
prime) has density zero, by Lemma M: `tE` takes each prime value at most twice. -/
theorem densityZero_succ_tE : DensityZero (Succ tE) :=
  densityZero_of_fiber tE 2 2 (fun _ hx => ⟨hx.1, lt_of_mem_succ hx⟩) densityZero_empty
    fun v s hs => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      have hv : v.Prime := (hs x₀ hx₀).2.2 ▸ (hs x₀ hx₀).1.1
      exact card_le_two_of_tE_eq hv s fun x hx => (hs x hx).2.2

/-- Divisibility of `x² + 1` by `p` as a square root of `-1` in `ZMod p`. -/
theorem dvd_sq_add_one_iff_zmod {p x : ℕ} : p ∣ x ^ 2 + 1 ↔ (x : ZMod p) ^ 2 = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact add_eq_zero_iff_eq_neg

/-- The prime values of `tE`: a prime `p` is a value of `tE` if and only if `p % 4 ≠ 3`. -/
theorem exists_tE_eq_iff {p : ℕ} (hp : p.Prime) : (∃ x, tE x = p) ↔ p % 4 ≠ 3 := by
  have := Fact.mk hp
  constructor
  · rintro ⟨x, hx⟩
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one
      (dvd_sq_add_one_iff_zmod.mp ((tE_eq_iff hp).mp hx).2)
  · intro h
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr h
    refine ⟨r.val, (tE_eq_iff hp).mpr ⟨ZMod.val_lt r, dvd_sq_add_one_iff_zmod.mpr ?_⟩⟩
    rw [ZMod.natCast_zmod_val, hr, sq]

/-- **Common prime success.** `tE x` is prime for infinitely many `x` (one for each prime
`p ≡ 1 (mod 4)`). Proposition E says much more (lower density at least `1/2`); that counting step is
not formalised here. -/
theorem infinite_setOf_tE_prime : {x | (tE x).Prime}.Infinite := by
  have hsub : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]} ⊆ tE '' {x | (tE x).Prime} := by
    rintro p ⟨hp, h1⟩
    have h4 : p % 4 = 1 := h1
    obtain ⟨x, hx⟩ := (exists_tE_eq_iff hp).mpr (by omega)
    exact ⟨x, show (tE x).Prime from hx ▸ hp, hx⟩
  exact ((Nat.infinite_setOfPred_prime_modEq_one (by norm_num)).mono hsub).of_image _

/-- **Rare Bertrand success.** `tE x` is a prime in the window `(x, 2x]` only for a density-zero set
of `x` (Lemma M, fibers at most `2`), although it is a prime above `x` infinitely often. -/
theorem densityZero_succB_tE : DensityZero (SuccB tE) :=
  densityZero_succB_of_fiber densityZero_empty 2 fun v s hs => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hv : v.Prime := (hs x₀ hx₀).2.2 ▸ (hs x₀ hx₀).1.1
    exact card_le_two_of_tE_eq hv s fun x hx => (hs x hx).2.2

/-! ## `tE` also fails infinitely often -/

/-- The identity behind a family of smooth values: for `x = 4k² + 2k + 1`,
`x² + 1 = (4k² + 1) * (2 * (2k² + 2k + 1))`. -/
theorem sq_add_one_family (k : ℕ) :
    (4 * k ^ 2 + 2 * k + 1) ^ 2 + 1 = (4 * k ^ 2 + 1) * (2 * (2 * k ^ 2 + 2 * k + 1)) := by
  ring

/-- For `k ≥ 1` and `x = 4k² + 2k + 1`, every prime factor of `x² + 1` is at most `x`, so `tE x` is
not prime. -/
theorem not_prime_tE_family {k : ℕ} (hk : 1 ≤ k) : ¬ (tE (4 * k ^ 2 + 2 * k + 1)).Prime := by
  rw [tE_not_prime_iff]
  intro p hp hpd
  rw [sq_add_one_family] at hpd
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · have := Nat.le_of_dvd (by positivity) h
    nlinarith
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      nlinarith
    · have := Nat.le_of_dvd (by positivity) h
      nlinarith

/-- `tE x` fails to be prime for infinitely many `x` (the single-name case of "no prime above `x`"
for this name; the desk note's `P∞_cof` needs such failures jointly for finite lists of names). -/
theorem infinite_setOf_tE_not_prime : {x | ¬ (tE x).Prime}.Infinite := by
  have hmono : StrictMono (fun k : ℕ => 4 * (k + 1) ^ 2 + 2 * (k + 1) + 1) := by
    intro a b hab
    simp only
    nlinarith
  exact Set.infinite_of_injective_forall_mem hmono.injective fun k => not_prime_tE_family (by omega)

end Failing.Recipes.PropE
