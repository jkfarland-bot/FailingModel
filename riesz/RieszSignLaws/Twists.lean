/-
# The other twists (note v3, s.8.5): a general factorisation and the χ₋₃, χ₁₂ sign laws

For a function `χ : ℕ → ℤ` with `|χ| ≤ 1`, `χ 0 = 0`, and a *sign law*
`χ(p) χ(d) = e(p + d)` whenever `χ(p), χ(d) ≠ 0`, the twisted alternating count factors:
`A^χ_M(s) = S_χ(s) · T^χ_M(s)`. If `χ` is also completely multiplicative,
`T^χ_M(s) = Σ_{e | M} μ(e) χ(e) T^χ_1(e s)`.

Instances: χ₋₃ with `e3(N) = -1` if `3 ∣ N`, else `+1`; χ₁₂ with `e12(N) = +1` for
`N ≡ 0, 2, 10 (mod 12)` and `-1` for `N ≡ 4, 6, 8 (mod 12)`.
-/
import RieszSignLaws.TWMobius

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace RieszSignLaws

section General

variable (χ : ℕ → ℤ) (e : ℕ → ℤ)

/-- `a^χ_n = χ(n) log n` on primes. -/
noncomputable def aχ (n : ℕ) : ℝ := if n.Prime then (χ n : ℝ) * Real.log n else 0

/-- `t^χ_M(d) = χ(d)` if `(d, M) = 1`, else `0`. -/
def tχ (M d : ℕ) : ℤ := if Nat.Coprime d M then χ d else 0

/-- `T^χ_M(s) = Σ_{(d, M) = 1} χ(d) e^{-ds}`. -/
noncomputable def Tχ (M : ℕ) (s : ℝ) : ℝ := ∑' d, (tχ χ M d : ℝ) * Real.exp (-(s * d))

/-- `ρ^χ_M(N) = Σ log p` over primes `p < N` with `χ(p) ≠ 0`, `χ(N - p) ≠ 0`, `(N - p, M) = 1`. -/
noncomputable def rhoχ (M N : ℕ) : ℝ :=
  ∑ p ∈ range N, if p.Prime ∧ χ p ≠ 0 ∧ χ (N - p) ≠ 0 ∧ Nat.Coprime (N - p) M then Real.log p else 0

/-- `A^χ_M(s) = Σ_N e(N) ρ^χ_M(N) e^{-Ns}`. -/
noncomputable def Aχ (M : ℕ) (s : ℝ) : ℝ :=
  ∑' N, (e N : ℝ) * rhoχ χ M N * Real.exp (-(s * N))

/-- The sign law: `χ(p) χ(d) = e(p + d)` when both are non-zero. -/
def SignLaw : Prop := ∀ p d : ℕ, χ p ≠ 0 → χ d ≠ 0 → χ p * χ d = e (p + d)

/-- `|χ| ≤ 1` and `χ 0 = 0`. -/
def Unit1 : Prop := χ 0 = 0 ∧ ∀ n, |(χ n : ℝ)| ≤ 1

variable {χ e}

lemma conv_tχ (hlaw : SignLaw χ e) (h0 : χ 0 = 0) (M N : ℕ) :
    ∑ p ∈ range (N + 1), aχ χ p * (tχ χ M (N - p) : ℝ) = (e N : ℝ) * rhoχ χ M N := by
  rw [rhoχ, mul_sum, sum_range_succ]
  have hlast : aχ χ N * (tχ χ M (N - N) : ℝ) = 0 := by simp [tχ, h0]
  rw [hlast, add_zero]
  refine sum_congr rfl fun p hp => ?_
  have hpN : p < N := mem_range.mp hp
  unfold aχ tχ
  by_cases h1 : p.Prime
  · by_cases h2 : χ p = 0
    · simp [h1, h2]
    · by_cases h3 : χ (N - p) = 0
      · simp [h1, h3]
      · by_cases h4 : Nat.Coprime (N - p) M
        · have hs := hlaw p (N - p) h2 h3
          rw [show p + (N - p) = N by omega] at hs
          have hs' : ((χ p : ℝ) * (χ (N - p) : ℝ)) = (e N : ℝ) := by exact_mod_cast hs
          have hc : p.Prime ∧ χ p ≠ 0 ∧ χ (N - p) ≠ 0 ∧ Nat.Coprime (N - p) M := ⟨h1, h2, h3, h4⟩
          split_ifs
          rw [← hs']; ring
        · simp [h1, h4]
  · simp [h1]

lemma abs_aχ_le (hu : Unit1 χ) (n : ℕ) : |aχ χ n| ≤ n := by
  unfold aχ
  split_ifs with hp
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn
    rw [abs_mul, abs_of_nonneg hl]
    calc |(χ n : ℝ)| * Real.log n ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right (hu.2 n) hl
      _ ≤ n := by rw [one_mul]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  · simp

theorem absAbel_aχ (hu : Unit1 χ) : AbsAbel (aχ χ) := by
  intro σ hσ
  have hs : Summable fun n : ℕ => (n : ℝ) * Real.exp (-(σ * n)) := by
    have := Real.summable_pow_mul_exp_neg_nat_mul 1 hσ
    simpa [mul_comm σ] using this
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun n => mul_le_mul_of_nonneg_right (abs_aχ_le hu n) (Real.exp_pos _).le) hs

lemma abs_tχ_le (hu : Unit1 χ) (M d : ℕ) : |(tχ χ M d : ℝ)| ≤ 1 := by
  unfold tχ; split_ifs
  · exact hu.2 d
  · simp

lemma summable_tχ_norm (hu : Unit1 χ) (M : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable fun d => ‖(tχ χ M d : ℝ) * Real.exp (-(s * d))‖ := by
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_) (summable_exp_neg_nat hs)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  nlinarith [Real.exp_pos (-(s * d)), abs_tχ_le hu M d, abs_nonneg ((tχ χ M d : ℝ))]

/-- **The twisted factorisation** `A^χ_M = S_χ · T^χ_M` (note s.8.5, product form). -/
theorem twist_factor (hlaw : SignLaw χ e) (hu : Unit1 χ) (M : ℕ) {s : ℝ} (hs : 0 < s) :
    Aχ χ e M s = S (aχ χ) s * Tχ χ M s := by
  have hf : Summable fun n => ‖aχ χ n * Real.exp (-(s * n))‖ := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using absAbel_aχ hu s hs
  rw [S, Tχ, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf (summable_tχ_norm hu M hs), Aχ]
  refine tsum_congr fun N => ?_
  have : ∀ p ∈ range (N + 1), aχ χ p * Real.exp (-(s * p)) * ((tχ χ M (N - p) : ℝ) *
      Real.exp (-(s * ((N - p : ℕ) : ℝ)))) =
      (aχ χ p * (tχ χ M (N - p) : ℝ)) * Real.exp (-(s * N)) := by
    intro p hp
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [Nat.cast_sub hpN]
    have : Real.exp (-(s * p)) * Real.exp (-(s * ((N : ℝ) - p))) = Real.exp (-(s * N)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc aχ χ p * Real.exp (-(s * p)) * ((tχ χ M (N - p) : ℝ) * Real.exp (-(s * ((N : ℝ) - p))))
        = (aχ χ p * (tχ χ M (N - p) : ℝ)) *
            (Real.exp (-(s * p)) * Real.exp (-(s * ((N : ℝ) - p)))) := by ring
      _ = _ := by rw [this]
  rw [sum_congr rfl this, ← sum_mul, conv_tχ hlaw hu.1 M N]

lemma tχ_eq_sum (M : ℕ) (hM : M ≠ 0) (d : ℕ) :
    (tχ χ M d : ℝ) = ∑ e ∈ M.divisors, if e ∣ d then (μ e : ℝ) * χ d else 0 := by
  rw [← sum_filter, ← sum_mul]
  have hfil : M.divisors.filter (· ∣ d) = (Nat.gcd d M).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h2, h1⟩, Nat.gcd_ne_zero_right hM⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h2, hM⟩, h1⟩
  rw [hfil]
  have := sum_divisors_moebius (Nat.gcd d M)
  have hc : ((∑ e ∈ (Nat.gcd d M).divisors, (μ e : ℝ))) =
      ((∑ e ∈ (Nat.gcd d M).divisors, (μ e : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hc, this, tχ]
  by_cases h : Nat.Coprime d M
  · simp [h]
  · simp [h]

lemma Tχ_one_eq_sum (u : ℝ) : Tχ χ 1 u = ∑' j, (χ j : ℝ) * Real.exp (-(u * j)) := by
  unfold Tχ tχ; congr 1; funext j; simp

/-- **Möbius form.** For completely multiplicative `χ`:
`T^χ_M(s) = Σ_{e | M} μ(e) χ(e) T^χ_1(e s)`. -/
theorem Tχ_mobius (hu : Unit1 χ) (hmul : ∀ m n, χ (m * n) = χ m * χ n) (M : ℕ) (hM : M ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    Tχ χ M s = ∑ e ∈ M.divisors, (μ e : ℝ) * χ e * Tχ χ 1 (e * s) := by
  set g : ℕ → ℕ → ℝ := fun e d =>
    if e ∣ d then (μ e : ℝ) * χ d * Real.exp (-(s * d)) else 0 with hg
  have hT : Tχ χ M s = ∑' d, ∑ e ∈ M.divisors, g e d := by
    unfold Tχ
    congr 1; funext d
    rw [tχ_eq_sum M hM d, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    simp only [hg]; split_ifs <;> simp
  have hsum : ∀ e ∈ M.divisors, Summable (g e) := by
    intro e _
    refine Summable.of_norm_bounded (summable_exp_neg_nat hs) fun d => ?_
    simp only [hg]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 := hu.2 d
      calc |(μ e : ℝ)| * |(χ d : ℝ)| * Real.exp (-(s * d)) ≤ 1 * 1 * Real.exp (-(s * d)) := by
            gcongr
        _ = _ := by ring
    · simpa using (Real.exp_pos _).le
  rw [hT, Summable.tsum_finsetSum hsum]
  refine sum_congr rfl fun e he => ?_
  have hepos : 0 < e := Nat.pos_of_mem_divisors he
  have hinj : Function.Injective (fun j : ℕ => e * j) := fun a b h => by
    simpa [hepos.ne'] using h
  have hsupp : Function.support (g e) ⊆ Set.range (fun j : ℕ => e * j) := by
    intro d hd
    simp only [Function.mem_support, hg] at hd
    split_ifs at hd with h
    · obtain ⟨j, rfl⟩ := h; exact ⟨j, rfl⟩
    · exact absurd rfl hd
  rw [← hinj.tsum_eq hsupp, Tχ_one_eq_sum, ← tsum_mul_left]
  congr 1; funext j
  simp only [hg, dvd_mul_right, ite_true, hmul]
  push_cast
  ring_nf

end General

/-! ## χ₋₃ -/

/-- χ₋₃ on `ℕ`. -/
def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The χ₋₃ sign function: `-1` if `3 ∣ N`, else `+1`. -/
def e3 (N : ℕ) : ℤ := if N % 3 = 0 then -1 else 1

theorem signLaw_chi3 : SignLaw chi3 e3 := by
  intro p d hp hd
  unfold chi3 at *; unfold e3
  have hpd : (p + d) % 3 = (p % 3 + d % 3) % 3 := Nat.add_mod _ _ _
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h <;>
  rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h' | h' | h' <;>
  simp_all

theorem unit1_chi3 : Unit1 chi3 := ⟨by decide, fun n => by unfold chi3; split_ifs <;> simp⟩

lemma chi3_mul (m n : ℕ) : chi3 (m * n) = chi3 m * chi3 n := by
  unfold chi3
  rw [Nat.mul_mod]
  have hm : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hn : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize m % 3 = a at *
  generalize n % 3 = b at *
  interval_cases a <;> interval_cases b <;> simp

/-- **χ₋₃ twist** (note s.8.5, d coprime to `3M` as written): `A3_M = S₋₃ · T3_M`. -/
theorem twist_factor_chi3 (M : ℕ) {s : ℝ} (hs : 0 < s) :
    Aχ chi3 e3 M s = S (aχ chi3) s * Tχ chi3 M s :=
  twist_factor signLaw_chi3 unit1_chi3 M hs

/-! ## χ₁₂ -/

/-- χ₁₂ on `ℕ`: `+1` on `1, 11`, `-1` on `5, 7 (mod 12)`, `0` otherwise. -/
def chi12 (n : ℕ) : ℤ :=
  if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0

/-- The χ₁₂ sign function on even `N`. -/
def e12 (N : ℕ) : ℤ :=
  if N % 12 = 0 ∨ N % 12 = 2 ∨ N % 12 = 10 then 1
  else if N % 12 = 4 ∨ N % 12 = 6 ∨ N % 12 = 8 then -1 else 0

theorem signLaw_chi12 : SignLaw chi12 e12 := by
  intro p d hp hd
  unfold chi12 at *; unfold e12
  rw [Nat.add_mod]
  have ha : p % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hb : d % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize p % 12 = a at *
  generalize d % 12 = b at *
  interval_cases a <;> interval_cases b <;> simp_all

theorem unit1_chi12 : Unit1 chi12 := ⟨by decide, fun n => by unfold chi12; split_ifs <;> simp⟩

lemma chi12_mul (m n : ℕ) : chi12 (m * n) = chi12 m * chi12 n := by
  unfold chi12
  rw [Nat.mul_mod]
  have hm : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hn : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  generalize m % 12 = a at *
  generalize n % 12 = b at *
  interval_cases a <;> interval_cases b <;> simp

/-- **χ₁₂ twist** (note s.8.5): `A12_M = S₁₂ · T12_M`. -/
theorem twist_factor_chi12 (M : ℕ) {s : ℝ} (hs : 0 < s) :
    Aχ chi12 e12 M s = S (aχ chi12) s * Tχ chi12 M s :=
  twist_factor signLaw_chi12 unit1_chi12 M hs

end RieszSignLaws
