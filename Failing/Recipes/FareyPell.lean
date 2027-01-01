module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Seat R-3's requests (a) and (b): the Pell prime lemma and the Farey step

From `lanes/R/R-3/CLASSES.md` §2, §3 of the v22A run.

* (a) `pell_prime_lemma`: for an odd prime `v`, `u² = x v² + 1` with `1 ≤ x` forces
  `x = k (k v² + 2)` or `x = k (k v² − 2)` with `k ≥ 1`. As LB-1 noted, the request as first
  stated is false at `x = 0` (`v = 3`, `u = 1`); the hypothesis `1 ≤ x` is added here.
* (b) `farey_identity`: if `u x = v m + 1` and `θ = α x − m`, then `α v − u = (θ v − 1)/x`; and
  `farey_bound`: `|α v − u| < 1` when `0 ≤ θ < 1` and `v < x`, provided `2 ≤ x` (at `x = 1`,
  `v = 0`, `u = 1` the value is `−1`, so the strict bound needs `2 ≤ x`).
-/

namespace Failing.Recipes.R3

/-- **R-3 (a), Pell prime lemma** (with `1 ≤ x`). -/
theorem pell_prime_lemma {v u x : ℕ} (hv : v.Prime) (hv2 : 2 < v) (h : u ^ 2 = x * v ^ 2 + 1)
    (hu : 1 ≤ u) (hx : 1 ≤ x) :
    ∃ k ≥ 1, x = k * (k * v ^ 2 + 2) ∨ (2 ≤ k * v ^ 2 ∧ x = k * (k * v ^ 2 - 2)) := by
  obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
  have hw : w * (w + 2) = x * v ^ 2 := by
    have : (w + 1) ^ 2 = w * (w + 2) + 1 := by ring
    omega
  have hvpos : 0 < v ^ 2 := pow_pos hv.pos 2
  have hw0 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0
      have : 0 < x * v ^ 2 := Nat.mul_pos (by omega) hvpos
      simp at hw; omega
    · exact h0
  have hv2d : v ^ 2 ∣ w * (w + 2) := hw ▸ dvd_mul_left _ _
  have hvd : v ∣ w * (w + 2) := dvd_trans (dvd_pow_self v two_ne_zero) hv2d
  have hnot2 : ¬ v ∣ 2 := fun h2 => by have := Nat.le_of_dvd two_pos h2; omega
  rcases (Nat.Prime.dvd_mul hv).1 hvd with h1 | h1
  · -- `v ∣ w`, so `v` is prime to `w + 2` and `v² ∣ w`
    have hc : Nat.Coprime (v ^ 2) (w + 2) := by
      refine Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hv).2 fun h2 => ?_)
      exact hnot2 ((Nat.dvd_add_right h1).1 h2)
    obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_right hv2d
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hk; omega
      · exact h0
    refine ⟨k, hk1, Or.inl (Nat.eq_of_mul_eq_mul_left hvpos ?_)⟩
    calc v ^ 2 * x = w * (w + 2) := by rw [hw]; ring
      _ = v ^ 2 * (k * (k * v ^ 2 + 2)) := by rw [hk]; ring
  · -- `v ∣ w + 2`, so `v` is prime to `w` and `v² ∣ w + 2`
    have hc : Nat.Coprime (v ^ 2) w := by
      refine Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hv).2 fun h2 => ?_)
      exact hnot2 ((Nat.dvd_add_right h2).1 h1)
    obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hv2d
    set N := k * v ^ 2 with hN
    have hkN : w + 2 = N := by rw [hk, hN]; ring
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hk
      · exact h0
    have hwN : w = N - 2 := by omega
    refine ⟨k, hk1, Or.inr ⟨by omega, Nat.eq_of_mul_eq_mul_left hvpos ?_⟩⟩
    calc v ^ 2 * x = w * (w + 2) := by rw [hw]; ring
      _ = v ^ 2 * (k * (N - 2)) := by rw [hkN, ← hwN, hN]; ring

/-- **R-3 (b), Farey step identity**: `u x = v m + 1` gives `α v − u = ((α x − m) v − 1)/x`. -/
theorem farey_identity (α : ℝ) {m x u v : ℕ} (hx : 0 < x) (h : u * x = v * m + 1) :
    α * v - u = ((α * x - m) * v - 1) / x := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have h' : (u : ℝ) * x = v * m + 1 := by exact_mod_cast h
  field_simp
  linear_combination -h'

/-- **R-3 (b), Farey step bound**: with `0 ≤ α x − m < 1`, `v < x` and `2 ≤ x`,
`|α v − u| < 1`. -/
theorem farey_bound (α : ℝ) {m x u v : ℕ} (hx : 2 ≤ x) (h : u * x = v * m + 1)
    (hθ0 : 0 ≤ α * x - m) (hθ1 : α * x - m < 1) (hvx : v < x) :
    |α * v - u| < 1 := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hvx' : (v : ℝ) + 1 ≤ x := by exact_mod_cast hvx
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  rw [farey_identity α (by omega) h, abs_div, abs_of_pos hxpos, div_lt_one hxpos, abs_lt]
  constructor
  · nlinarith
  · nlinarith

end Failing.Recipes.R3
