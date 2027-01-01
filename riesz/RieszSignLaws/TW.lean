/-
# Theorem TW: the twisted alternating counts factor (note s.8, Abel form)

For `M : ℕ` let `ρ_M(N) = Σ log p` over odd primes `p < N` with `gcd(N - p, 2M) = 1`
(for `M` the odd part of `P#` this is the lpf-restricted count `N - p = 1` or
`lpf(N - p) > P`). Then, for `s > 0`,

  `Σ_N (-1)^(N/2+1) ρ_M(N) e^{-Ns} = S(s) · T_M(s)`,  `T_M(s) = Σ_{(d, M) = 1} χ₋₄(d) e^{-ds}`.

For `M = 1`, `T_1(s) = Σ_{d odd} χ₋₄(d) e^{-ds} = 1 / (2 cosh s)`.
-/
import RieszSignLaws.TheoremC

open Finset Real

namespace RieszSignLaws

/-- `t_M(d) = χ₋₄(d)` if `(d, M) = 1`, else `0`. -/
def tM (M d : ℕ) : ℤ := if Nat.Coprime d M then chi4 d else 0

/-- `T_M(s) = Σ_d t_M(d) e^{-ds}`. -/
noncomputable def TM (M : ℕ) (s : ℝ) : ℝ := ∑' d, (tM M d : ℝ) * Real.exp (-(s * d))

/-- The restricted count `ρ_M(N)`. -/
noncomputable def rhoM (M N : ℕ) : ℝ :=
  ∑ p ∈ range N, if p.Prime ∧ p % 2 = 1 ∧ Nat.Coprime (N - p) (2 * M) then Real.log p else 0

/-- The Abel sum of the twisted alternating count. -/
noncomputable def AM (M : ℕ) (s : ℝ) : ℝ :=
  ∑' N, (-1 : ℝ) ^ (N / 2 + 1) * rhoM M N * Real.exp (-(s * N))

lemma chi4_eq_zero_of_even {n : ℕ} (h : n % 2 = 0) : chi4 n = 0 := by
  unfold chi4; split_ifs <;> omega

lemma abs_chi4_le (n : ℕ) : |(chi4 n : ℝ)| ≤ 1 := by
  unfold chi4; split_ifs <;> simp

/-- The per-`N` identity behind TW. -/
lemma conv_tM (M : ℕ) (N : ℕ) :
    ∑ p ∈ range (N + 1), a4 p * (tM M (N - p) : ℝ) = (-1 : ℝ) ^ (N / 2 + 1) * rhoM M N := by
  rw [rhoM, mul_sum, sum_range_succ]
  have hlast : a4 N * (tM M (N - N) : ℝ) = 0 := by
    simp [tM, chi4]
  rw [hlast, add_zero]
  refine sum_congr rfl fun p hp => ?_
  have hpN : p < N := mem_range.mp hp
  unfold a4 tM
  by_cases h1 : p.Prime
  · by_cases h3 : p % 2 = 1
    · by_cases h4 : (N - p) % 2 = 1
      · have hsign := chi4_mul_chi4_of_odd h3 h4
        have hsum : p + (N - p) = N := by omega
        rw [hsum] at hsign
        have hsign' : ((chi4 p : ℝ) * (chi4 (N - p) : ℝ)) = (-1 : ℝ) ^ (N / 2 + 1) := by
          exact_mod_cast hsign
        have hcop : Nat.Coprime (N - p) (2 * M) ↔ Nat.Coprime (N - p) M := by
          rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.odd_iff]
          exact ⟨fun h => h.2, fun h => ⟨h4, h⟩⟩
        by_cases h5 : Nat.Coprime (N - p) M
        · have hc : p.Prime ∧ p % 2 = 1 ∧ Nat.Coprime (N - p) (2 * M) := ⟨h1, h3, hcop.mpr h5⟩
          split_ifs
          rw [← hsign']; ring
        · have h5' : ¬ Nat.Coprime (N - p) (2 * M) := fun h => h5 (hcop.mp h)
          simp [h1, h5, h5']
      · have h0 := chi4_eq_zero_of_even (n := N - p) (by omega)
        have h5' : ¬ Nat.Coprime (N - p) (2 * M) := by
          rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.odd_iff]
          omega
        simp [h1, h0, h5']
    · have h0 := chi4_eq_zero_of_even (n := p) (by omega)
      simp [h1, h3, h0]
  · simp [h1]

lemma summable_tM_norm (M : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable fun d => ‖(tM M d : ℝ) * Real.exp (-(s * d))‖ := by
  have hg : Summable fun d : ℕ => Real.exp (-(s * d)) := by
    have := Real.summable_exp_neg_nat.comp_injective (i := id) (fun _ _ h => h)
    simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 hs)
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_) hg
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : |(tM M d : ℝ)| ≤ 1 := by
    unfold tM; split_ifs
    · exact abs_chi4_le d
    · simp
  nlinarith [Real.exp_pos (-(s * d)), abs_nonneg ((tM M d : ℝ))]

/-- **Theorem TW (i).** `A_M(s) = S(s) T_M(s)` for every `s > 0` and every `M`. -/
theorem TW_factor (M : ℕ) {s : ℝ} (hs : 0 < s) :
    AM M s = S a4 s * TM M s := by
  have hf : Summable fun n => ‖a4 n * Real.exp (-(s * n))‖ := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using absAbel_a4 s hs
  rw [S, TM, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf (summable_tM_norm M hs), AM]
  refine tsum_congr fun N => ?_
  have : ∀ p ∈ range (N + 1), a4 p * Real.exp (-(s * p)) * ((tM M (N - p) : ℝ) *
      Real.exp (-(s * ((N - p : ℕ) : ℝ)))) = (a4 p * (tM M (N - p) : ℝ)) * Real.exp (-(s * N)) := by
    intro p hp
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [Nat.cast_sub hpN]
    have : Real.exp (-(s * p)) * Real.exp (-(s * ((N : ℝ) - p))) = Real.exp (-(s * N)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc a4 p * Real.exp (-(s * p)) * ((tM M (N - p) : ℝ) * Real.exp (-(s * ((N : ℝ) - p))))
        = (a4 p * (tM M (N - p) : ℝ)) * (Real.exp (-(s * p)) * Real.exp (-(s * ((N : ℝ) - p)))) := by
          ring
      _ = _ := by rw [this]
  rw [sum_congr rfl this, ← sum_mul, conv_tM M N]

end RieszSignLaws

namespace RieszSignLaws

lemma chi4_two_mul_add_one (k : ℕ) : chi4 (2 * k + 1) = (-1) ^ k := by
  rw [chi4_of_odd (by omega)]
  congr 1; omega

/-- **Theorem TW (ii), `M = 1`.** `T_1(s) = e^{-s} / (1 + e^{-2s}) = 1 / (2 cosh s)`. -/
theorem TM_one {s : ℝ} (hs : 0 < s) :
    TM 1 s = Real.exp (-s) / (1 + Real.exp (-(2 * s))) := by
  set f : ℕ → ℝ := fun d => (tM 1 d : ℝ) * Real.exp (-(s * d)) with hf
  have hr : |-Real.exp (-(2 * s))| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have he : HasSum (fun k : ℕ => f (2 * k)) 0 := by
    have : (fun k : ℕ => f (2 * k)) = fun _ => 0 := by
      funext k
      have : tM 1 (2 * k) = 0 := by
        unfold tM; rw [chi4_eq_zero_of_even (by omega)]; simp
      simp only [hf, this, Int.cast_zero, zero_mul]
    rw [this]; exact hasSum_zero
  have ho : HasSum (fun k : ℕ => f (2 * k + 1))
      (Real.exp (-s) * (1 - -Real.exp (-(2 * s)))⁻¹) := by
    have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left (Real.exp (-s))
    refine hg.congr_fun fun k => ?_
    have ht : tM 1 (2 * k + 1) = (-1) ^ k := by
      unfold tM; simp [chi4_two_mul_add_one]
    simp only [hf, ht]
    push_cast
    rw [neg_pow (Real.exp _), ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have h : HasSum f (0 + Real.exp (-s) * (1 - -Real.exp (-(2 * s)))⁻¹) := he.even_add_odd ho
  have hT : TM 1 s = ∑' d, f d := rfl
  rw [hT, h.tsum_eq, zero_add, sub_neg_eq_add, div_eq_mul_inv]

/-- The `cosh` form. -/
theorem TM_one_cosh {s : ℝ} (hs : 0 < s) : TM 1 s = 1 / (2 * Real.cosh s) := by
  rw [TM_one hs, Real.cosh_eq]
  have h1 : Real.exp (-(2 * s)) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos s
  have hq := Real.exp_pos (-s)
  rw [h1]
  field_simp
  nlinarith [h2]

/-- **TW, `M = 1`, in Abel form:** `A_1(s) = S(s) / (2 cosh s)`. So `A_1` and `S` have the
same sign for every `s > 0`, and the same zeros. -/
theorem AM_one {s : ℝ} (hs : 0 < s) : AM 1 s = S a4 s / (2 * Real.cosh s) := by
  rw [TW_factor 1 hs, TM_one_cosh hs]; ring

end RieszSignLaws
