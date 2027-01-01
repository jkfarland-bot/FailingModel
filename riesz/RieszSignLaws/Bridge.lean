/-
# `G_k` is the order-`k` Riesz sum of the alternating Goldbach sum (note s.1)

`G_k(X) = Σ_{N < X} c(N) (X - N)^k` with `c(N) = Σ_{m ≤ N} a_m a_{N-m}`. For
`a = a4` (`a_p = χ₋₄(p) log p`), `c(N) = ds(N) = (-1)^(N/2+1) r_θ(N)` (`Sign.lean`).
-/
import RieszSignLaws.Averaging
import RieszSignLaws.TheoremC

open Finset

namespace RieszSignLaws

variable {a : ℕ → ℝ}

/-- The convolution `c(N) = Σ_{m+n=N} a_m a_n`. -/
noncomputable def conv (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ m ∈ range (N + 1), a m * a (N - m)

theorem G_eq_riesz_conv (k : ℕ) (X : ℝ) :
    G a k X = ∑ N ∈ range (⌈X⌉₊ + 1), conv a N * ramp k N X := by
  set B := ⌈X⌉₊ + 1
  have hBX : X < B := by
    have := Nat.le_ceil X; simp only [B]; push_cast; linarith
  rw [G_eq_finsum k X le_rfl]
  rw [← sum_fiberwise_of_maps_to (t := range (2 * B)) (g := fun p : ℕ × ℕ => p.1 + p.2)
    (fun p hp => by
      simp only [mem_product, mem_range] at hp ⊢; omega)]
  have hfib : ∀ N ∈ range (2 * B),
      ∑ p ∈ (range B ×ˢ range B).filter (fun p : ℕ × ℕ => p.1 + p.2 = N),
        a p.1 * a p.2 * ramp k ((p.1 : ℝ) + p.2) X = conv a N * ramp k N X := by
    intro N _
    rcases lt_or_ge N B with hN | hN
    · have hset : (range B ×ˢ range B).filter (fun p : ℕ × ℕ => p.1 + p.2 = N) =
          antidiagonal N := by
        ext p
        simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
      rw [hset, Nat.sum_antidiagonal_eq_sum_range_succ_mk, conv, sum_mul]
      refine sum_congr rfl fun m hm => ?_
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
      simp only
      rw [Nat.cast_sub hmN, add_sub_cancel]
    · have hr : ramp k N X = 0 := by
        have : ¬ ((N : ℝ) < X) := by
          have : (B : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        simp [ramp, this]
      rw [hr, mul_zero]
      refine sum_eq_zero fun p hp => ?_
      have hpN : p.1 + p.2 = N := (mem_filter.mp hp).2
      have : ((p.1 : ℝ) + p.2) = N := by exact_mod_cast hpN
      rw [this, hr, mul_zero]
  rw [sum_congr rfl hfib]
  symm
  refine sum_subset (fun N hN => by simp only [mem_range] at hN ⊢; omega) fun N _ hN => ?_
  have hN' : B ≤ N := by simpa using hN
  have : ¬ ((N : ℝ) < X) := by
    have : (B : ℝ) ≤ N := by exact_mod_cast hN'
    linarith
  simp [ramp, this]

/-- For χ₋₄ the convolution is the alternating Goldbach sum `ds(N) = (-1)^(N/2+1) r_θ(N)`. -/
theorem conv_a4 (N : ℕ) : conv a4 N = ds (fun n => Real.log n) N := by
  unfold conv ds
  refine sum_congr rfl fun m hm => ?_
  unfold a4
  by_cases h1 : m.Prime
  · by_cases h2 : (N - m).Prime
    · by_cases h3 : m % 2 = 1
      · by_cases h4 : (N - m) % 2 = 1
        · simp [h1, h2, h3, h4]
        · have : N - m = 2 := (Nat.Prime.eq_one_or_self_of_dvd h2 2 (by omega)).resolve_left
            (by norm_num) |>.symm
          simp [h1, this, chi4]
      · have : m = 2 := ((Nat.Prime.eq_one_or_self_of_dvd h1 2 (by omega)).resolve_left
          (by norm_num)).symm
        simp [this, chi4]
    · simp [h2]
  · simp [h1]

/-- **The alternating Goldbach Riesz sum.** `G4 k X = Σ_{N<X} (-1)^(N/2+1) r_θ(N) (X - N)^k`,
`r_θ(N) = Σ_{p+q=N} log p log q` over ordered pairs of odd primes. -/
theorem G4_eq_alternating_riesz (k : ℕ) (X : ℝ) :
    G4 k X = ∑ N ∈ range (⌈X⌉₊ + 1),
      (-1 : ℝ) ^ (N / 2 + 1) * rw (fun n => Real.log n) N * ramp k N X := by
  rw [G4, G_eq_riesz_conv]
  refine sum_congr rfl fun N _ => ?_
  rw [conv_a4, ds_eq_alternating]

end RieszSignLaws
