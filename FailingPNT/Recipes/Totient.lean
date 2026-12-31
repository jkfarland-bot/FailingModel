module

public import PrimeNumberTheoremAnd.IEANTN.Mertens

@[expose] public section

/-!
# `n / φ(n) ≪ log log n`

From Mertens' third theorem (`Mertens.E₃.abs_le` in PrimeNumberTheoremAnd). Split the prime factors of
`n` at `y = log n`: the small ones contribute at most `∏_{p ≤ y} (1 - 1/p)⁻¹ ≪ log y`, and there are at
most `y / log y` large ones, each contributing at most `exp (2 / y)`.

Used by the divisor-pair recipe theorem (`FailingPNT/Recipes/DivisorPair.lean`) to bound the singular
series `(E / φ(E))²` of the two-form sieve.
-/

open Finset Real Filter

namespace Failing.Recipes

/-- `-log (1 - u) ≤ 2u` for `0 ≤ u ≤ 1/2`. -/
lemma neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) : -log (1 - u) ≤ 2 * u := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : -log (1 - u) = log (1 - u)⁻¹ := by rw [log_inv]
  rw [h2]
  have h3 := log_le_sub_one_of_pos (inv_pos.2 h1)
  have h4 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [inv_eq_one_div, div_sub_one h1.ne', div_le_iff₀ h1]
    nlinarith
  linarith

/-- `n / φ(n) = exp (∑_{p ∣ n} -log (1 - 1/p))`. -/
lemma div_totient_eq_exp (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) / n.totient = exp (∑ p ∈ n.primeFactors, -log (1 - (p : ℝ)⁻¹)) := by
  have hφ : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    push_cast at this
    exact this
  have hpos : ∀ p ∈ n.primeFactors, 0 < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) =
      exp (∑ p ∈ n.primeFactors, log (1 - (p : ℝ)⁻¹)) := by
    rw [exp_sum]
    exact prod_congr rfl fun p hp => (exp_log (hpos p hp)).symm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hφ, hprod, sum_neg_distrib, exp_neg, div_mul_eq_div_div, div_self hn', one_div]

/-- **`n / φ(n) ≪ log log n`**, with an explicit threshold: there are `C > 0` and `N₀` such that for
`n ≥ N₀`, `log log n ≥ 1` and `n / φ(n) ≤ C log log n`. -/
theorem exists_div_totient_le :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ log (log n) ∧ (n : ℝ) / n.totient ≤ C * log (log n) := by
  obtain ⟨C₃, hC₃⟩ := Mertens.E₃.abs_le
  set K : ℝ := eulerMascheroniConstant + |C₃| + 2 with hK
  refine ⟨exp K, exp_pos K, ?_⟩
  have hlim : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hlim.eventually_ge_atTop 1).and (eventually_ge_atTop 1))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hll, hn1⟩ := hN₀ n hn
  refine ⟨hll, ?_⟩
  set y : ℝ := log n with hy
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hy0 : 0 ≤ y := log_nonneg hn1'
  have hypos : 0 < y := by
    rcases hy0.lt_or_eq with h | h
    · exact h
    · rw [← h, log_zero] at hll
      norm_num at hll
  have hey : exp 1 ≤ y := (le_log_iff_exp_le hypos).1 hll
  have hy2 : 2 ≤ y := le_trans (by have := exp_one_gt_d9; linarith) hey
  have hly : 0 < log y := by linarith
  -- the exponent
  set P := n.primeFactors
  set f : ℕ → ℝ := fun p => -log (1 - (p : ℝ)⁻¹) with hf
  have hf0 : ∀ p ∈ P, 0 ≤ f p := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have : log (1 - (p : ℝ)⁻¹) ≤ 0 :=
      log_nonpos this.le (by have := inv_nonneg.2 (by linarith : (0 : ℝ) ≤ p); linarith)
    simp only [hf]
    linarith
  -- small primes
  have hsmall : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ y), f p ≤ log (log y) + eulerMascheroniConstant + |C₃| := by
    have hsub : (P.filter fun p : ℕ => (p : ℝ) ≤ y) ⊆ (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [mem_filter] at hp ⊢
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      refine ⟨mem_Ioc.2 ⟨hpr.pos, Nat.le_floor hp.2⟩, hpr⟩
    have h1 : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ y), f p ≤ ∑ p ∈ Ioc 0 ⌊y⌋₊ with p.Prime, f p := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      simp only [mem_filter] at hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2
        linarith
      have : log (1 - (p : ℝ)⁻¹) ≤ 0 :=
        log_nonpos this.le (by have := inv_nonneg.2 (by linarith : (0 : ℝ) ≤ p); linarith)
      simp only [hf]
      linarith
    have h2 : ∑ p ∈ Ioc 0 ⌊y⌋₊ with p.Prime, f p =
        -(Mertens.E₃ y - log (log y) - eulerMascheroniConstant) := by
      simp only [hf, Mertens.E₃, sum_neg_distrib, one_div]
      ring
    have h3 := hC₃ y hy2
    have h4 : C₃ / log y ≤ |C₃| := by
      rw [div_le_iff₀ hly]
      have : 1 ≤ log y := hll
      nlinarith [le_abs_self C₃, abs_nonneg C₃]
    have h5 := (abs_le.1 h3).1
    rw [h2] at h1
    linarith
  -- large primes
  have hlarge : ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), f p ≤ 2 := by
    set L := P.filter fun p : ℕ => ¬ (p : ℝ) ≤ y
    have hterm : ∀ p ∈ L, f p ≤ 2 / y := by
      intro p hp
      simp only [L, mem_filter, not_le] at hp
      have hpy : y < p := hp.2
      have hp0 : (0 : ℝ) < p := by linarith
      have hu : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have := neg_log_one_sub_le (inv_nonneg.2 hp0.le) hu
      have hinv : (p : ℝ)⁻¹ ≤ 1 / y := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le hypos hpy.le
      simp only [hf]
      calc _ ≤ 2 * (p : ℝ)⁻¹ := this
        _ ≤ 2 * (1 / y) := by linarith
        _ = 2 / y := by ring
    have hcard : (L.card : ℝ) * log y ≤ y := by
      have hlogp : ∀ p ∈ L, log y ≤ log p := by
        intro p hp
        simp only [L, mem_filter, not_le] at hp
        exact log_le_log hypos hp.2.le
      calc (L.card : ℝ) * log y = ∑ _p ∈ L, log y := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ L, log (p : ℝ) := sum_le_sum hlogp
        _ ≤ ∑ p ∈ P, log (p : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
            exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
        _ = log ((∏ p ∈ P, p : ℕ) : ℝ) := by
            rw [Nat.cast_prod, log_prod]
            intro p hp
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        _ ≤ y := by
            rw [hy]
            refine log_le_log (by exact_mod_cast (prod_pos fun p hp =>
              (Nat.prime_of_mem_primeFactors hp).pos)) ?_
            exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    calc ∑ p ∈ L, f p ≤ ∑ _p ∈ L, 2 / y := sum_le_sum hterm
      _ = L.card * (2 / y) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 := by
        have hl1 : 1 ≤ log y := hll
        have : (L.card : ℝ) ≤ y := by
          calc (L.card : ℝ) ≤ L.card * log y := le_mul_of_one_le_right (Nat.cast_nonneg _) hl1
            _ ≤ y := hcard
        rw [mul_div_assoc', div_le_iff₀ hypos]
        linarith
  -- combine
  have hsplit := sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ y) f
  rw [div_totient_eq_exp n (by omega)]
  have hle : ∑ p ∈ P, f p ≤ log (log y) + K := by rw [← hsplit, hK]; linarith
  calc exp (∑ p ∈ P, f p) ≤ exp (log (log y) + K) := exp_le_exp.2 hle
    _ = exp K * log y := by rw [exp_add, exp_log hly]; ring

/-- **Uniform form.** There is `C` such that, for all large `X`, every `n ∈ [1, X]` has
`n / φ(n) ≤ C log log X`. -/
theorem exists_div_totient_le_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, 1 ≤ log (log X) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → (n : ℝ) / n.totient ≤ C * log (log X) := by
  obtain ⟨C, hC, N₀, hN₀⟩ := exists_div_totient_le
  refine ⟨C + N₀, by positivity, ?_⟩
  have hlim : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [hlim.eventually_ge_atTop 1] with X hX
  refine ⟨hX, fun n hn hnX => ?_⟩
  have hφ : (1 : ℝ) ≤ n.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hdiv : (n : ℝ) / n.totient ≤ n := div_le_self (Nat.cast_nonneg n) hφ
  by_cases h : N₀ ≤ n
  · obtain ⟨hll, hb⟩ := hN₀ n h
    have hlogn : 0 < log (n : ℝ) := by
      by_contra hneg
      push Not at hneg
      have : log (log (n : ℝ)) ≤ 0 := by
        rcases hneg.lt_or_eq with h' | h'
        · have : log (log (n : ℝ)) = log (-log (n : ℝ)) := by rw [log_neg_eq_log]
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have := log_nonneg hn1
          linarith
        · rw [h', log_zero]
      linarith
    have hmono : log (log (n : ℝ)) ≤ log (log X) :=
      log_le_log hlogn (log_le_log (by exact_mod_cast hn) hnX)
    calc (n : ℝ) / n.totient ≤ C * log (log n) := hb
      _ ≤ C * log (log X) := mul_le_mul_of_nonneg_left hmono hC.le
      _ ≤ (C + N₀) * log (log X) := by
          have : 0 ≤ (N₀ : ℝ) * log (log X) := by positivity
          nlinarith
  · push Not at h
    calc (n : ℝ) / n.totient ≤ n := hdiv
      _ ≤ N₀ := by exact_mod_cast h.le
      _ ≤ N₀ * log (log X) := le_mul_of_one_le_right (Nat.cast_nonneg _) hX
      _ ≤ (C + N₀) * log (log X) := by
          have : 0 ≤ C * log (log X) := by positivity
          nlinarith

end Failing.Recipes
