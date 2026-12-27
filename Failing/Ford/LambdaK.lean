module

public import Mathlib

@[expose] public section

/-!
# The generalised von Mangoldt functions `Λ_k = μ ∗ log^k`

Basic facts used for Ford's asymptotic sieve theorem:
* `LK k = μ ∗ L^k`, values as a divisor sum;
* the recursion `Λ_{k+1} = L·Λ_k + Λ ∗ Λ_k`;
* `Λ_0 = δ`, `Λ_1 = Λ`, the values at prime powers, the coprime Leibniz rule, `Λ_k ≥ 0`;
* the Mertens-type bound `∑_{a ≤ y} Λ(a)/a ≤ log y + 6` and the Chebyshev-type bound
  `∑_{n ≤ y} Λ_k(n) ≤ 7^k y (1 + log y)^{k-1}`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Failing.Ford

noncomputable section

/-- `L^k` as an arithmetic function: `n ↦ (log n)^k` for `n ≥ 1`. -/
def Lp (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else Real.log n ^ k, by simp⟩

theorem Lp_apply {k n : ℕ} (hn : n ≠ 0) : Lp k n = Real.log n ^ k := by
  simp [Lp, hn]

/-- The generalised von Mangoldt function `Λ_k = μ ∗ L^k`. -/
def LK (k : ℕ) : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * Lp k

theorem LK_apply (k n : ℕ) :
    LK k n = ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log x.2 ^ k := by
  rw [LK, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hb : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at h1; exact hn h1.symm
  rw [Lp_apply hb, intCoe_apply]

theorem LK_apply_divisors (k n : ℕ) :
    LK k n = ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) ^ k := by
  rw [LK_apply, Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℝ) * Real.log (b : ℝ) ^ k)]

theorem Lp_zero_eq : Lp 0 = (ζ : ArithmeticFunction ℝ) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Lp_apply hn, natCoe_apply, zeta_apply, hn]

theorem Lp_one_eq : Lp 1 = log := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Lp_apply hn, log_apply]

theorem LK_zero : LK 0 = 1 := by
  rw [LK, Lp_zero_eq, coe_moebius_mul_coe_zeta]

theorem LK_one : LK 1 = Λ := by
  rw [LK, Lp_one_eq, moebius_mul_log_eq_vonMangoldt]

/-- `μ·L = -(Λ ∗ μ)`. -/
theorem pmul_moebius_log : (μ : ArithmeticFunction ℝ).pmul log = -(Λ * (μ : ArithmeticFunction ℝ)) := by
  have h1 : (μ : ArithmeticFunction ℝ).pmul log * ζ = -Λ := by
    ext n
    rw [coe_mul_zeta_apply, neg_apply, ← sum_moebius_mul_log_eq]
    refine sum_congr rfl fun d _ => ?_
    simp [pmul_apply, intCoe_apply, log_apply]
  calc (μ : ArithmeticFunction ℝ).pmul log
      = (μ : ArithmeticFunction ℝ).pmul log * ((ζ : ArithmeticFunction ℝ) * μ) := by
        rw [coe_zeta_mul_coe_moebius, mul_one]
    _ = -Λ * (μ : ArithmeticFunction ℝ) := by rw [← mul_assoc, h1]
    _ = _ := by ext n; simp [ArithmeticFunction.mul_apply]

/-- The recursion `Λ_{k+1} = L·Λ_k + Λ ∗ Λ_k`, pointwise. -/
theorem LK_succ_apply (k n : ℕ) :
    LK (k + 1) n = Real.log n * LK k n + (Λ * LK k) n := by
  have hP : (Λ * LK k) n = -(((μ : ArithmeticFunction ℝ).pmul log * Lp k) n) := by
    rw [pmul_moebius_log, LK, ← mul_assoc, neg_mul, neg_apply, neg_neg]
  rw [hP, LK_apply, LK_apply, ArithmeticFunction.mul_apply, mul_sum, ← sub_eq_add_neg,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have ha : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hx1; exact hn hx1.symm
  have hb : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx1; exact hn hx1.symm
  rw [← hx1]
  simp only [pmul_apply, intCoe_apply, log_apply, Lp_apply hb, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

theorem LK_succ_apply_sum (k n : ℕ) :
    LK (k + 1) n = Real.log n * LK k n +
      ∑ x ∈ n.divisorsAntidiagonal, Λ x.1 * LK k x.2 := by
  rw [LK_succ_apply, ArithmeticFunction.mul_apply]

/-- Values at prime powers: `Λ_k(p^a) = (a log p)^k - ((a-1) log p)^k` for `a ≥ 1`. -/
theorem LK_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) (ha : a ≠ 0) :
    LK k (p ^ a) = ((a : ℝ) * Real.log p) ^ k - (((a - 1 : ℕ) : ℝ) * Real.log p) ^ k := by
  rw [LK_apply_divisors, Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have hz : ∑ i ∈ range (a - 1), (μ (p ^ (i + 1 + 1)) : ℝ) *
      Real.log ((p ^ a / p ^ (i + 1 + 1) : ℕ) : ℝ) ^ k = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [moebius_apply_prime_pow hp (by omega)]; simp
  have hsplit : range a = range (a - 1 + 1) := by congr 1; omega
  rw [hsplit, sum_range_succ', hz, zero_add]
  simp only [pow_zero, Nat.div_one, moebius_apply_one, zero_add, pow_one,
    moebius_apply_prime hp]
  have h1 : p ^ a / p = p ^ (a - 1) := by
    have := Nat.pow_div (Nat.one_le_iff_ne_zero.mpr ha) hp.pos; rwa [pow_one] at this
  rw [h1]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  have : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ha)]; simp
  push_cast [this]
  ring

theorem LK_prime_pow_nonneg {p : ℕ} (hp : p.Prime) (k a : ℕ) (ha : a ≠ 0) :
    0 ≤ LK k (p ^ a) := by
  rw [LK_prime_pow hp k a ha, sub_nonneg]
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  apply pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hl)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le a 1) hl

/-- The coprime Leibniz rule `Λ_k(ab) = ∑_j C(k,j) Λ_j(a) Λ_{k-j}(b)` for coprime `a, b`. -/
theorem LK_mul_coprime {a b : ℕ} (hab : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) :
    LK k (a * b) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * LK j a * LK (k - j) b := by
  rw [LK_apply_divisors, Nat.divisors_mul, Finset.mul_def,
    sum_image (fun x hx y hy h => hab.mul_injOn_divisors (by simpa using hx) (by simpa using hy) h),
    sum_product]
  have key : ∀ d₁ ∈ a.divisors, ∀ d₂ ∈ b.divisors,
      (μ (d₁ * d₂) : ℝ) * Real.log ((a * b / (d₁ * d₂) : ℕ) : ℝ) ^ k =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) *
        ((μ d₁ : ℝ) * Real.log ((a / d₁ : ℕ) : ℝ) ^ j) *
        ((μ d₂ : ℝ) * Real.log ((b / d₂ : ℕ) : ℝ) ^ (k - j)) := by
    intro d₁ h₁ d₂ h₂
    have hd₁ := Nat.dvd_of_mem_divisors h₁
    have hd₂ := Nat.dvd_of_mem_divisors h₂
    have hcop : d₁.Coprime d₂ := Nat.Coprime.of_dvd hd₁ hd₂ hab
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop]
    have hdiv : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := Nat.div_mul_div_comm hd₁ hd₂ |>.symm
    have hq1 : a / d₁ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd₁)
      (Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_ne_zero ha))).ne'
    have hq2 : b / d₂ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd₂)
      (Nat.pos_of_dvd_of_pos hd₂ (Nat.pos_of_ne_zero hb))).ne'
    rw [hdiv, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hq1) (Nat.cast_ne_zero.mpr hq2),
      add_pow]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [sum_congr rfl fun d₁ h₁ => sum_congr rfl fun d₂ h₂ => key d₁ h₁ d₂ h₂]
  rw [sum_comm]
  simp_rw [sum_comm (s := b.divisors)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [LK_apply_divisors, LK_apply_divisors, mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun d₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d₂ _ => ?_
  ring

/-- `Λ_k ≥ 0`. -/
theorem LK_nonneg (k n : ℕ) : 0 ≤ LK k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases Nat.lt_trichotomy n 1 with h | rfl | h
    · rw [Nat.lt_one_iff.mp h]; simp
    · rw [LK_apply_divisors]; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h.ne'
      have hn0 : n ≠ 0 := by omega
      set a := n.factorization p
      set m := n / p ^ a
      have hm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : (p ^ a).Coprime m := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn0)
      have ha : a ≠ 0 := by
        have : p ∣ n := Nat.minFac_dvd n
        exact (hp.factorization_pos_of_dvd hn0 this).ne'
      have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hm; exact hn0 hm.symm
      have hmlt : m < n := by
        rw [← hm]
        have : 1 < p ^ a := Nat.one_lt_pow ha hp.one_lt
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ a * m := Nat.mul_lt_mul_of_pos_right this (Nat.pos_of_ne_zero hm0)
      rw [← hm, LK_mul_coprime hcop (pow_ne_zero _ hp.ne_zero) hm0]
      refine sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (ih m hmlt _)
      exact LK_prime_pow_nonneg hp j a ha

/-! ## Mertens- and Chebyshev-type upper bounds -/

theorem psi_nat_le (y : ℕ) : ∑ n ∈ Ioc 0 y, Λ n ≤ 6 * y := by
  have h := Chebyshev.psi_le_const_mul_self (x := (y : ℝ)) (Nat.cast_nonneg _)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  have : Real.log 4 + 4 ≤ 6 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) y]

/-- Mertens-type bound: `∑_{a ≤ y} Λ(a)/a ≤ log y + 6`. -/
theorem sum_vonMangoldt_div_le (y : ℕ) (hy : 1 ≤ y) :
    ∑ a ∈ Ioc 0 y, Λ a / a ≤ Real.log y + 6 := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  -- `∑ log n = ∑ Λ(a) ⌊y/a⌋`
  have h1 : ∑ n ∈ Ioc 0 y, Real.log n = ∑ a ∈ Ioc 0 y, Λ a * ((y / a : ℕ) : ℝ) := by
    have := sum_Ioc_mul_zeta_eq_sum (Λ : ArithmeticFunction ℝ) y
    rw [vonMangoldt_mul_zeta] at this
    simpa [log_apply] using this
  have h2 : ∑ n ∈ Ioc 0 y, Real.log n ≤ y * Real.log y := by
    calc ∑ n ∈ Ioc 0 y, Real.log n ≤ ∑ _n ∈ Ioc 0 y, Real.log y :=
          sum_le_sum fun n hn => Real.log_le_log (by
            have := (mem_Ioc.mp hn).1; exact_mod_cast this) (by exact_mod_cast (mem_Ioc.mp hn).2)
      _ = y * Real.log y := by simp
  have h3 : ∑ a ∈ Ioc 0 y, Λ a * ((y : ℝ) / a - 1) ≤ ∑ a ∈ Ioc 0 y, Λ a * ((y / a : ℕ) : ℝ) := by
    refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
    have := Nat.lt_div_mul_add (a := y) (mem_Ioc.mp ha).1
    have h' : (y : ℝ) < ((y / a : ℕ) : ℝ) * a + a := by exact_mod_cast this
    rw [div_sub_one ha0.ne', div_le_iff₀ ha0]; linarith
  have h4 : ∑ a ∈ Ioc 0 y, Λ a * ((y : ℝ) / a - 1) =
      y * ∑ a ∈ Ioc 0 y, Λ a / a - ∑ a ∈ Ioc 0 y, Λ a := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => by ring
  have h5 := psi_nat_le y
  have : (y : ℝ) * ∑ a ∈ Ioc 0 y, Λ a / a ≤ y * (Real.log y + 6) := by nlinarith
  exact le_of_mul_le_mul_left this hy0

/-- Chebyshev-type bound `∑_{n ≤ y} Λ_k(n) ≤ 7^k y (1 + log y)^{k-1}` for `k ≥ 1`. -/
theorem sum_LK_le (k : ℕ) (hk : 1 ≤ k) (y : ℕ) :
    ∑ n ∈ Ioc 0 y, LK k n ≤ 7 ^ k * y * (1 + Real.log y) ^ (k - 1) := by
  induction k, hk using Nat.le_induction generalizing y with
  | base =>
    rw [LK_one]; simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
    linarith [psi_nat_le y]
  | succ k hk ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
    have hlog : 0 ≤ Real.log y := Real.log_nonneg hy1
    simp_rw [LK_succ_apply]
    rw [sum_add_distrib, sum_Ioc_mul_eq_sum_sum]
    have hA : ∑ n ∈ Ioc 0 y, Real.log n * LK k n ≤ Real.log y * ∑ n ∈ Ioc 0 y, LK k n := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (LK_nonneg k n)
      exact Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1) (by exact_mod_cast (mem_Ioc.mp hn).2)
    have hB : ∑ a ∈ Ioc 0 y, Λ a * ∑ m ∈ Ioc 0 (y / a), LK k m ≤
        ∑ a ∈ Ioc 0 y, Λ a * (7 ^ k * ((y : ℝ) / a) * (1 + Real.log y) ^ (k - 1)) := by
      refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
      refine (ih (y / a)).trans ?_
      have hq : ((y / a : ℕ) : ℝ) ≤ (y : ℝ) / a := Nat.cast_div_le
      have hl : (1 + Real.log ((y / a : ℕ) : ℝ)) ^ (k - 1) ≤ (1 + Real.log y) ^ (k - 1) := by
        rcases Nat.eq_zero_or_pos (y / a) with h0 | hpos
        · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, add_zero, one_pow]
          exact one_le_pow₀ (by linarith)
        · apply pow_le_pow_left₀ (by
            have : 0 ≤ Real.log ((y / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
            linarith)
          have : Real.log ((y / a : ℕ) : ℝ) ≤ Real.log y :=
            Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.div_le_self y a)
          linarith
      have h7 : (0 : ℝ) ≤ 7 ^ k := by positivity
      calc 7 ^ k * ((y / a : ℕ) : ℝ) * (1 + Real.log ((y / a : ℕ) : ℝ)) ^ (k - 1)
          ≤ 7 ^ k * ((y : ℝ) / a) * (1 + Real.log ((y / a : ℕ) : ℝ)) ^ (k - 1) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq h7)
            exact pow_nonneg (by
              rcases Nat.eq_zero_or_pos (y / a) with h0 | hpos
              · rw [h0]; simp
              · have : 0 ≤ Real.log ((y / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
                linarith) _
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    have hB' : ∑ a ∈ Ioc 0 y, Λ a * (7 ^ k * ((y : ℝ) / a) * (1 + Real.log y) ^ (k - 1)) =
        7 ^ k * y * (1 + Real.log y) ^ (k - 1) * ∑ a ∈ Ioc 0 y, Λ a / a := by
      rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
    have hM := sum_vonMangoldt_div_le y hy
    have hih := ih y
    have hpow : (1 + Real.log y) ^ (k + 1 - 1) = (1 + Real.log y) ^ (k - 1) * (1 + Real.log y) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, pow_succ]
    have hP : (0 : ℝ) ≤ 7 ^ k * y * (1 + Real.log y) ^ (k - 1) := by positivity
    have hS : (0 : ℝ) ≤ ∑ n ∈ Ioc 0 y, LK k n := sum_nonneg fun n _ => LK_nonneg k n
    calc ∑ n ∈ Ioc 0 y, Real.log n * LK k n + ∑ a ∈ Ioc 0 y, Λ a * ∑ m ∈ Ioc 0 (y / a), LK k m
        ≤ Real.log y * (7 ^ k * y * (1 + Real.log y) ^ (k - 1)) +
            7 ^ k * y * (1 + Real.log y) ^ (k - 1) * (Real.log y + 6) := by
          have := mul_le_mul_of_nonneg_left hih hlog
          have := mul_le_mul_of_nonneg_left hM hP
          linarith [hA, hB, hB']
      _ ≤ 7 ^ k * 7 * y * ((1 + Real.log y) ^ (k - 1) * (1 + Real.log y)) := by
          nlinarith [hP]

end

end Failing.Ford
