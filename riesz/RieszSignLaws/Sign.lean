/-
# The alternating Goldbach sign (note s.1)

For odd `p, q` with `p + q = N`, `χ₋₄(p) χ₋₄(q) = (-1)^(N/2+1)`: the product is `+1`
exactly when `p ≡ q (mod 4)`, i.e. when `N ≡ 2 (mod 4)`. Hence the χ₋₄-weighted two-prime
convolution `ds(N)` is the alternating Goldbach sum `(-1)^(N/2+1) r_θ(N)`.
-/
import Mathlib

namespace RieszSignLaws

/-- The non-principal character mod 4, as an integer-valued function on `ℕ`. -/
def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4_of_odd {n : ℕ} (hn : n % 2 = 1) : chi4 n = (-1) ^ (n / 2) := by
  have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h
  · have : n / 2 = 2 * (n / 4) := by omega
    simp [chi4, h, this, pow_mul]
  · have : n / 2 = 2 * (n / 4) + 1 := by omega
    simp [chi4, h, this, pow_succ, pow_mul]

/-- **Sign identity.** For odd `p, q`: `χ₋₄(p) χ₋₄(q) = (-1)^((p+q)/2 + 1)`. -/
theorem chi4_mul_chi4_of_odd {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1) :
    chi4 p * chi4 q = (-1) ^ ((p + q) / 2 + 1) := by
  have : (p + q) / 2 + 1 = p / 2 + q / 2 + 2 := by omega
  rw [chi4_of_odd hp, chi4_of_odd hq, this, pow_add, pow_add]
  ring

/-- The χ₋₄-weighted convolution of a weight `w` over ordered pairs of odd primes. -/
noncomputable def ds (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (N + 1),
    if p.Prime ∧ (N - p).Prime ∧ p % 2 = 1 ∧ (N - p) % 2 = 1 then
      (chi4 p : ℝ) * w p * ((chi4 (N - p) : ℝ) * w (N - p)) else 0

/-- The (unsigned) weighted Goldbach count over ordered pairs of odd primes. -/
noncomputable def rw (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (N + 1),
    if p.Prime ∧ (N - p).Prime ∧ p % 2 = 1 ∧ (N - p) % 2 = 1 then w p * w (N - p) else 0

/-- **ds is the alternating Goldbach sum.** For every `N` and weight `w`,
`ds w N = (-1)^(N/2+1) * r_w(N)` (the identity is trivially `0 = 0` unless `N` is even). -/
theorem ds_eq_alternating (w : ℕ → ℝ) (N : ℕ) :
    ds w N = (-1 : ℝ) ^ (N / 2 + 1) * rw w N := by
  unfold ds rw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  split_ifs with h
  · obtain ⟨-, -, h1, h2⟩ := h
    have key := chi4_mul_chi4_of_odd h1 h2
    have hsum : p + (N - p) = N := Nat.add_sub_cancel' hpN
    rw [hsum] at key
    have key' : ((chi4 p : ℝ) * (chi4 (N - p) : ℝ)) = (-1 : ℝ) ^ (N / 2 + 1) := by
      exact_mod_cast key
    calc (chi4 p : ℝ) * w p * ((chi4 (N - p) : ℝ) * w (N - p))
        = ((chi4 p : ℝ) * (chi4 (N - p) : ℝ)) * (w p * w (N - p)) := by ring
      _ = _ := by rw [key']
  · simp

end RieszSignLaws
