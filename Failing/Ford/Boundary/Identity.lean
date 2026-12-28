module

public import Failing.Ford.Theorem

@[expose] public section

/-!
# Ford's boundary line `α + ν = 1`: the `k = 1` identity

For `0 ≤ θ` write `Λ_{n^θ}(n) = ∑_{d ∣ n} μ(d) max(θ log n - log d, 0)` (`LamV θ n`): the truncated
von Mangoldt function at the variable level `n^θ`. Splitting `θ log n - log d` into its positive and
negative parts gives, for every `n`,

  `Λ(n) = Λ_{n^ν}(n) - T(n)`,  `T(n) = ∑_{d ∣ n} μ(d) max(log d - ν log n, 0)`,

and for squarefree `n` the substitution `d = n / m` turns `T(n)` into `μ(n) Λ_{n^{1-ν}}(n)`. Hence, for
every `n` and every sequence `c`,

  `c_n Λ(n) = c_n Λ_{n^ν}(n) - μ(n) c_n Λ_{n^{1-ν}}(n) - [n not squarefree] c_n (Λ_{n^ν}(n) - Λ(n))`.

The first sum is a Type I sum governed by `R(ν)`, the second by Hooley's `H(1 - ν)`, and the third
lives on the non-squarefree integers.
-/

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- The truncated von Mangoldt function at the variable level `n^θ`. -/
def LamV (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * max (θ * Real.log n - Real.log d) 0

/-- The complementary sum `T(n) = ∑_{d ∣ n} μ(d) max(log d - θ log n, 0)`. -/
def LamT (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * max (Real.log d - θ * Real.log n) 0

theorem vonMangoldt_eq_LamV_sub (θ : ℝ) (n : ℕ) : Λ n = LamV θ n - LamT θ n := by
  unfold LamV LamT
  rw [← sum_sub_distrib]
  have h : ∀ d ∈ n.divisors, (μ d : ℝ) * max (θ * Real.log n - Real.log d) 0 -
      (μ d : ℝ) * max (Real.log d - θ * Real.log n) 0 =
      θ * Real.log n * (μ d : ℝ) - (μ d : ℝ) * Real.log d := by
    intro d _
    have := max_zero_sub_max_neg_zero_eq_self (θ * Real.log n - Real.log d)
    rw [neg_sub] at this
    rw [← mul_sub, this]; ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_moebius_divisors_eq]
  have h2 : ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d = -Λ n := by
    rw [← sum_moebius_mul_log_eq]; simp [log_apply]
  rw [h2]
  split_ifs with h1
  · subst h1; simp
  · ring

/-- For squarefree `n`, `T(n) = μ(n) Λ_{n^{1-θ}}(n)`. -/
theorem LamT_of_squarefree (θ : ℝ) {n : ℕ} (hn : Squarefree n) :
    LamT θ n = (μ n : ℝ) * LamV (1 - θ) n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  unfold LamT LamV
  rw [← Nat.sum_div_divisors n, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ∣ n := Nat.dvd_of_mem_divisors hm
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hmn
  obtain ⟨k, rfl⟩ := hmn
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hn0
  have hdiv : m * k / m = k := Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm0)
  rw [hdiv]
  have hcop : m.Coprime k := Nat.coprime_of_squarefree_mul hn
  have hmu : (μ (m * k) : ℝ) = (μ m : ℝ) * μ k := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop]; push_cast; ring
  have hm2 : (μ m : ℝ) * μ m = 1 := by
    have hsm : Squarefree m := hn.of_mul_left
    rw [← Int.cast_mul, ← sq, moebius_sq_eq_one_of_squarefree hsm]; simp
  have hlog : Real.log ((m * k : ℕ) : ℝ) = Real.log m + Real.log k := by
    push_cast; exact Real.log_mul (by exact_mod_cast hm0) (by exact_mod_cast hk0)
  rw [hmu, hlog]
  have e : Real.log k - θ * (Real.log m + Real.log k) =
      (1 - θ) * (Real.log m + Real.log k) - Real.log m := by ring
  rw [e]
  calc (μ k : ℝ) * max ((1 - θ) * (Real.log m + Real.log k) - Real.log m) 0
      = ((μ m : ℝ) * μ m) * ((μ k : ℝ) * max ((1 - θ) * (Real.log m + Real.log k) - Real.log m) 0) := by
        rw [hm2, one_mul]
    _ = (μ m : ℝ) * μ k * ((μ m : ℝ) * max ((1 - θ) * (Real.log m + Real.log k) - Real.log m) 0) := by
        ring

/-- The pointwise decomposition behind Theorem B at `k = 1`. -/
theorem boundary_pointwise (c : ℕ → ℝ) (ν : ℝ) (n : ℕ) :
    c n * Λ n = c n * LamV ν n - gmu c n * LamV (1 - ν) n -
      (if Squarefree n then 0 else c n * (LamV ν n - Λ n)) := by
  split_ifs with h
  · rw [vonMangoldt_eq_LamV_sub ν n, LamT_of_squarefree ν h]; unfold gmu; ring
  · have hmu : (μ n : ℝ) = 0 := by rw [moebius_eq_zero_of_not_squarefree h]; simp
    unfold gmu; rw [hmu]; ring

end

end Failing.Ford
