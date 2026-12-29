module

public import Failing.Ford.Boundary.Residual.PerPart
public import Failing.Ford.Boundary.Assembly

@[expose] public section

/-!
# Lemma N and Theorem B at `k = 1`

Every non-squarefree `n ≤ x` is `s m` with `s > 1` squarefull, `m` squarefree and `(s, m) = 1`.
With `g(n) = max(|Λ_{n^θ}(n)| - Λ(n), 0)`,

  `Σ_{n ≤ x, μ(n) = 0} g(n) ≤ Σ_{1 < s ≤ x squarefull} G_s(⌊x / s⌋)`.

For `s ≤ S₀` each term is `o(x)` (`Gs_eventually_le`). For `s > S₀` the uniform bound
`G_s(M) ≤ M √K_s` and `K_s ≤ 32 (C₀ + 1) s^{3/4}` give `G_s(⌊x / s⌋) / x ≤ C s^{-5/8}`, and
`Σ_{s squarefull} s^{-9/16}` converges, so the tail is `O(S₀^{-1/16})`. Hence the residual is `o(x)`
(`nonSqfResidual_of_inputs`), and Theorem B at `k = 1` holds on `R(ν)`, `H(1 - ν)` and the two
classical inputs `DITBounded` (Dress–Iwaniec–Tenenbaum 1983) and `DivisorWindow` (the integers with a
divisor in `(y, Z y]` have density tending to `0`; Tenenbaum 1984, Ford 2008).
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- The excess `g(n) = max(|Λ_{n^θ}(n)| - Λ(n), 0)`. -/
def gex (θ : ℝ) (n : ℕ) : ℝ := max (|LamV θ n| - Λ n) 0

theorem gex_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ gex θ n := le_max_right _ _

theorem abs_LamV_le_gex (θ : ℝ) (n : ℕ) : |LamV θ n| ≤ Λ n + gex θ n := by
  unfold gex
  have := le_max_left (|LamV θ n| - Λ n) 0
  linarith

/-- The squarefull `s` with `1 < s ≤ x`. -/
def SFset (x : ℕ) : Finset ℕ := (Icc 1 x).filter (fun s => Squarefull s ∧ 1 < s)

theorem Gs_nonneg (θ : ℝ) {s : ℕ} (hs1 : 1 < s) (M : ℕ) : 0 ≤ Gs θ s M :=
  sum_nonneg fun m _ => Fsum_nonneg (pS_prime hs1).one_lt.le _ _ _ m

theorem gex_sm_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s m x : ℕ} (hs1 : 1 < s)
    (hm : m ∈ Mset s (x / s)) :
    gex θ (s * m) ≤ Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) (NS θ s (x / s)) m := by
  obtain ⟨hmI, hmsq, hsm⟩ := mem_filter.1 hm
  obtain ⟨hm0, hmM⟩ := mem_Ioc.1 hmI
  have hN1 : rS s * m ≤ NS θ s (x / s) := by
    unfold NS; exact le_add_right (Nat.mul_le_mul_left _ hmM)
  have hN2 : Real.exp (Lev θ s m) ≤ NS θ s (x / s) := by
    unfold NS
    have h1 : Lev θ s m ≤ Lev θ s ((x / s : ℕ) : ℝ) :=
      Lev_nat_mono hθ0 hθ1 (s := s) (by omega) m (x / s) hm0 hmM
    have h2 := Nat.le_ceil (Real.exp (Lev θ s ((x / s : ℕ) : ℝ)))
    have h3 : (0 : ℝ) ≤ (rS s : ℝ) * ((x / s : ℕ) : ℝ) := by positivity
    push_cast
    calc Real.exp (Lev θ s m) ≤ Real.exp (Lev θ s ((x / s : ℕ) : ℝ)) := Real.exp_le_exp.2 h1
      _ ≤ _ := h2
      _ ≤ _ := by linarith
  have h := abs_LamV_sm_le θ hs1 hmsq hsm hN1 hN2
  unfold gex
  exact max_le (by linarith) (Fsum_nonneg (pS_prime hs1).one_lt.le _ _ _ m)

/-- **The decomposition inequality.** -/
theorem sum_gex_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : ℕ) :
    ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), gex θ n ≤
      ∑ s ∈ SFset x, Gs θ s (x / s) := by
  set T := (SFset x).sigma (fun s => Mset s (x / s)) with hT
  have hsub : (Ioc 0 x).filter (fun n => ¬ Squarefree n) ⊆ T.image (fun q => q.1 * q.2) := by
    intro n hn
    obtain ⟨hnI, hsq⟩ := mem_filter.1 hn
    obtain ⟨hn0, hnx⟩ := mem_Ioc.1 hnI
    obtain ⟨s, m, rfl, hsf, hs1, hm, hsm⟩ := exists_squarefull_mul (by omega) hsq
    refine mem_image.2 ⟨⟨s, m⟩, ?_, rfl⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
    have hsx : s ≤ x := le_trans (Nat.le_mul_of_pos_right s hm0) hnx
    have hmx : m ≤ x / s := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hnx)
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨(by omega : 1 ≤ s), hsx⟩, hsf, hs1⟩,
      mem_filter.2 ⟨mem_Ioc.2 ⟨hm0, hmx⟩, hm, hsm⟩⟩
  calc ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), gex θ n
      ≤ ∑ n ∈ T.image (fun q => q.1 * q.2), gex θ n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => gex_nonneg θ n)
    _ ≤ ∑ q ∈ T, gex θ (q.1 * q.2) := sum_image_le_of_nonneg (fun q _ => gex_nonneg θ _)
    _ = ∑ s ∈ SFset x, ∑ m ∈ Mset s (x / s), gex θ (s * m) := sum_sigma _ _ _
    _ ≤ ∑ s ∈ SFset x, Gs θ s (x / s) := by
        refine sum_le_sum fun s hs => ?_
        have hs1 := (mem_filter.1 hs).2.2
        unfold Gs
        exact sum_le_sum fun m hm => gex_sm_le hθ0 hθ1 hs1 hm

/-- `K_s ≤ 32 (C₀ + 1) s^{3/4}` for squarefull `s > 1`. -/
theorem Ks_le {s : ℕ} (hs1 : 1 < s) (hsf : Squarefull s) {C0 : ℝ} (hC0 : 0 ≤ C0) :
    Ks C0 s ≤ 32 * (C0 + 1) * (s : ℝ) ^ (3 / 4 : ℝ) := by
  have hp := pS_prime hs1
  have hR := rad_eq_pS_mul hs1
  have hr1 := rS_pos hs1
  have hp1 : (1 : ℝ) ≤ pS s := by exact_mod_cast hp.one_lt.le
  have hr1' : (1 : ℝ) ≤ rS s := by exact_mod_cast hr1
  have hRr : (rad s : ℝ) = pS s * rS s := by exact_mod_cast hR
  have hpR : (pS s : ℝ) ≤ rad s := by rw [hRr]; nlinarith
  have hrR : (rS s : ℝ) ≤ rad s := by rw [hRr]; nlinarith
  have hR1 : (1 : ℝ) ≤ rad s := le_trans hp1 hpR
  have hL1 : 1 ≤ Real.log (3 * rad s) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have hlp : Real.log (pS s) ≤ Real.log (3 * rad s) := Real.log_le_log (by linarith) (by linarith)
  have hl3p : Real.log (3 * pS s) ≤ Real.log (3 * rad s) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl3p0 : 0 ≤ Real.log (3 * (pS s : ℝ)) := Real.log_nonneg (by linarith)
  have hK1 : Ks C0 s ≤ (C0 + 1) * rad s * Real.log (3 * rad s) ^ 2 := by
    unfold Ks
    have h1 : C0 * rS s * Real.log (3 * pS s) ≤ C0 * rad s * Real.log (3 * rad s) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrR hC0) hl3p hl3p0 (by positivity)
    have h2 : (rad s : ℝ) ≤ rad s * Real.log (3 * rad s) := by nlinarith
    have h3 : 0 ≤ C0 * rS s * Real.log (3 * pS s) + rad s := by positivity
    calc Real.log (pS s) * (C0 * rS s * Real.log (3 * pS s) + rad s)
        ≤ Real.log (3 * rad s) * (C0 * rad s * Real.log (3 * rad s) +
            rad s * Real.log (3 * rad s)) :=
          mul_le_mul hlp (by linarith) h3 (by linarith)
      _ = (C0 + 1) * rad s * Real.log (3 * rad s) ^ 2 := by ring
  have hL4 : Real.log (3 * rad s) ≤ 4 * (3 * (rad s : ℝ)) ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div (x := 3 * (rad s : ℝ)) (by positivity)
      (show (0 : ℝ) < 1 / 4 by norm_num)
    calc Real.log (3 * rad s) ≤ (3 * (rad s : ℝ)) ^ (1 / 4 : ℝ) / (1 / 4) := this
      _ = 4 * (3 * (rad s : ℝ)) ^ (1 / 4 : ℝ) := by ring
  have hq : ((3 * (rad s : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 * Real.sqrt (rad s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) (by positivity)]
    norm_num
  have hs3 : Real.sqrt 3 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ 2 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hsR := Real.sqrt_nonneg (rad s : ℝ)
  have hL2 : Real.log (3 * rad s) ^ 2 ≤ 32 * Real.sqrt (rad s) := by
    have h1 : Real.log (3 * rad s) ^ 2 ≤ (4 * (3 * (rad s : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hL4 2
    rw [mul_pow, hq] at h1
    nlinarith
  have hRs : (rad s : ℝ) ^ 2 ≤ s := by exact_mod_cast rad_sq_le (by omega) hsf
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have ht0 : 0 ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have ht4 : ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]; norm_num
  have ht3 : ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (s : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]; norm_num
  have hsq : Real.sqrt (rad s) ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.sqrt (rad s : ℝ) ^ 4 ≤ ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [ht4, show Real.sqrt (rad s : ℝ) ^ 4 = (Real.sqrt (rad s : ℝ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
      exact hRs
    exact (pow_le_pow_iff_left₀ hsR ht0 (by norm_num)).1 h1
  have hRR : (rad s : ℝ) * Real.sqrt (rad s) ≤ (s : ℝ) ^ (3 / 4 : ℝ) := by
    have e : Real.sqrt (rad s : ℝ) ^ 3 = rad s * Real.sqrt (rad s) := by
      rw [pow_succ, Real.sq_sqrt (by positivity)]
    rw [← e, ← ht3]
    exact pow_le_pow_left₀ hsR hsq 3
  have hC1 : 0 ≤ (C0 + 1) * (rad s : ℝ) := by positivity
  calc Ks C0 s ≤ (C0 + 1) * rad s * Real.log (3 * rad s) ^ 2 := hK1
    _ ≤ (C0 + 1) * rad s * (32 * Real.sqrt (rad s)) := mul_le_mul_of_nonneg_left hL2 hC1
    _ = 32 * (C0 + 1) * (rad s * Real.sqrt (rad s)) := by ring
    _ ≤ 32 * (C0 + 1) * (s : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hRR (by positivity)

/-- The tail coefficient: `√K_s / s ≤ C S₀^{-1/16} s^{-9/16}` for squarefull `s ≥ S₀`. -/
theorem sqrt_Ks_div_le {s : ℕ} (hs1 : 1 < s) (hsf : Squarefull s) {C0 : ℝ} (hC0 : 0 ≤ C0)
    {S0 : ℕ} (hS0 : 1 ≤ S0) (hsS : S0 ≤ s) :
    Real.sqrt (Ks C0 s) / s ≤
      Real.sqrt (32 * (C0 + 1)) * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h1 : Real.sqrt (Ks C0 s) ≤ Real.sqrt (32 * (C0 + 1)) * (s : ℝ) ^ (3 / 8 : ℝ) := by
    calc Real.sqrt (Ks C0 s) ≤ Real.sqrt (32 * (C0 + 1) * (s : ℝ) ^ (3 / 4 : ℝ)) :=
          Real.sqrt_le_sqrt (Ks_le hs1 hsf hC0)
      _ = Real.sqrt (32 * (C0 + 1)) * (s : ℝ) ^ (3 / 8 : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((s : ℝ) ^ (3 / 4 : ℝ)),
            ← Real.rpow_mul hs0.le]
          norm_num
  have hSs : (S0 : ℝ) ^ (1 / 16 : ℝ) ≤ (s : ℝ) ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsS) (by norm_num)
  have hA : 0 < (S0 : ℝ) ^ (1 / 16 : ℝ) := by
    have : (0 : ℝ) < S0 := by exact_mod_cast hS0
    positivity
  have hB : 0 < (s : ℝ) ^ (9 / 16 : ℝ) := by positivity
  have hkey : (s : ℝ) ^ (3 / 8 : ℝ) * ((S0 : ℝ) ^ (1 / 16 : ℝ) * (s : ℝ) ^ (9 / 16 : ℝ)) ≤ s := by
    calc (s : ℝ) ^ (3 / 8 : ℝ) * ((S0 : ℝ) ^ (1 / 16 : ℝ) * (s : ℝ) ^ (9 / 16 : ℝ))
        ≤ (s : ℝ) ^ (3 / 8 : ℝ) * ((s : ℝ) ^ (1 / 16 : ℝ) * (s : ℝ) ^ (9 / 16 : ℝ)) := by
          gcongr
      _ = s := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
          norm_num
  have h2 : (s : ℝ) ^ (3 / 8 : ℝ) ≤
      ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ * s := by
    rw [← mul_inv, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hkey
  rw [div_le_iff₀ hs0]
  calc Real.sqrt (Ks C0 s) ≤ Real.sqrt (32 * (C0 + 1)) * (s : ℝ) ^ (3 / 8 : ℝ) := h1
    _ ≤ Real.sqrt (32 * (C0 + 1)) *
          (((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ * s) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- For one squarefull part, `G_s(⌊x / s⌋) = o(x)`. -/
theorem Gs_div_tendsto {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {s : ℕ} (hs1 : 1 < s) {C0 : ℝ}
    (hC0 : 0 ≤ C0)
    (hC : ∀ y : ℕ, ∑ d1 ∈ Ioc 0 y, ∑ d2 ∈ Ioc 0 y, (μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ) ≤ C0)
    (hDiv : DivisorWindow) : Tendsto (fun x : ℕ => Gs θ s (x / s) / x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x =>
    lt_of_lt_of_le ha (div_nonneg (Gs_nonneg θ hs1 _) (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨M0, hM0⟩ := Gs_eventually_le hθ0 hθ1 hs1 hC0 hC hDiv (ε := ε / 2) (by linarith)
  filter_upwards [eventually_ge_atTop (s * M0 + 1)] with x hx
  have hxr : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hM : M0 ≤ x / s :=
    (Nat.le_div_iff_mul_le (by omega)).2 ((mul_comm M0 s).le.trans (le_trans (Nat.le_succ _) hx))
  have h1 := hM0 (x / s) hM
  have h2 : ((x / s : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.div_le_self x s
  rw [div_lt_iff₀ hxr]
  calc Gs θ s (x / s) ≤ ε / 2 * (x / s : ℕ) := h1
    _ ≤ ε / 2 * x := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ < ε * x := by nlinarith

/-- **Lemma N.** On the two classical inputs, the non-squarefree residual is `o(x)` at every level
`0 < θ < 1`. -/
theorem nonSqfResidual_of_inputs (hDIT : DITBounded) (hDiv : DivisorWindow) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : NonSqfResidual θ := by
  obtain ⟨C0, hC⟩ := hDIT
  have hC0 : 0 ≤ C0 := by simpa using hC 0
  have hmain : Tendsto (fun x : ℕ =>
      (∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), gex θ n) / x) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x => lt_of_lt_of_le ha
      (div_nonneg (sum_nonneg fun n _ => gex_nonneg θ n) (Nat.cast_nonneg _)), fun ε hε => ?_⟩
    set C1 := Real.sqrt (32 * (C0 + 1)) with hC1_def
    set Csf := (∑' c : ℕ, ((c : ℝ) ^ (9 / 8 : ℝ))⁻¹) * ∑' a : ℕ, ((a : ℝ) ^ (27 / 16 : ℝ))⁻¹
      with hCsf_def
    have hCsf : 0 ≤ Csf :=
      mul_nonneg (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity)
    have hlim : Tendsto (fun S : ℕ => C1 * ((S : ℝ) ^ (1 / 16 : ℝ))⁻¹ * Csf) atTop (𝓝 0) := by
      have h1 : Tendsto (fun S : ℕ => ((S : ℝ) ^ (1 / 16 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      have h2 := (h1.const_mul C1).mul_const Csf
      rwa [mul_zero, zero_mul] at h2
    obtain ⟨S1, hS1⟩ := eventually_atTop.1
      (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)))
    set S0 := max S1 1 with hS0_def
    have hS0 : 1 ≤ S0 := le_max_right _ _
    have htail := hS1 S0 (le_max_left _ _)
    set F := (Icc 1 S0).filter (fun s => Squarefull s ∧ 1 < s) with hF_def
    have hfin : Tendsto (fun x : ℕ => ∑ s ∈ F, Gs θ s (x / s) / x) atTop (𝓝 0) := by
      have h := tendsto_finsetSum F (fun s hs =>
        Gs_div_tendsto hθ0 hθ1 (mem_filter.1 hs).2.2 hC0 hC hDiv)
      rwa [sum_const_zero] at h
    filter_upwards [hfin.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)),
      eventually_ge_atTop 1] with x hx hx1
    have hxr : (0 : ℝ) < x := by exact_mod_cast hx1
    have hper : ∀ s ∈ SFset x, S0 ≤ s → Gs θ s (x / s) / x ≤
        C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ := by
      intro s hs hSs
      obtain ⟨-, hsf, hs1⟩ := mem_filter.1 hs
      have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have h1 := Gs_le_uniform hθ0.le hθ1.le hs1 hC0 hC (x / s)
      have h2 : ((x / s : ℕ) : ℝ) ≤ (x : ℝ) / s := Nat.cast_div_le
      have hK0 := Real.sqrt_nonneg (Ks C0 s)
      have h3 : Gs θ s (x / s) / x ≤ Real.sqrt (Ks C0 s) / s := by
        rw [div_le_div_iff₀ hxr hs0]
        calc Gs θ s (x / s) * s ≤ ((x : ℝ) / s * Real.sqrt (Ks C0 s)) * s :=
              mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h2 hK0)) hs0.le
          _ = Real.sqrt (Ks C0 s) * x := by field_simp
      exact h3.trans (sqrt_Ks_div_le hs1 hsf hC0 hS0 hSs)
    have hcoef : 0 ≤ C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ := by positivity
    have hT : ∑ s ∈ (SFset x).filter (fun s => ¬ s ≤ S0), Gs θ s (x / s) / x ≤
        C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * Csf := by
      calc ∑ s ∈ (SFset x).filter (fun s => ¬ s ≤ S0), Gs θ s (x / s) / x
          ≤ ∑ s ∈ (SFset x).filter (fun s => ¬ s ≤ S0),
              C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ :=
            sum_le_sum fun s hs => hper s (mem_filter.1 hs).1 (by
              have := (mem_filter.1 hs).2; omega)
        _ = C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ *
              ∑ s ∈ (SFset x).filter (fun s => ¬ s ≤ S0), ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ := by
            rw [mul_sum]
        _ ≤ C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ *
              ∑ s ∈ (Icc 1 x).filter Squarefull, ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
              (fun s _ _ => by positivity)) hcoef
            intro s hs
            obtain ⟨hs', -⟩ := mem_filter.1 hs
            obtain ⟨hsI, hsf, -⟩ := mem_filter.1 hs'
            exact mem_filter.2 ⟨hsI, hsf⟩
        _ ≤ C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * Csf :=
            mul_le_mul_of_nonneg_left (sum_squarefull_le x) hcoef
    have hFb : ∑ s ∈ (SFset x).filter (fun s => s ≤ S0), Gs θ s (x / s) / x ≤
        ∑ s ∈ F, Gs θ s (x / s) / x := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        obtain ⟨hs', hsS⟩ := mem_filter.1 hs
        obtain ⟨hsI, hsf, hs1⟩ := mem_filter.1 hs'
        exact mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hsI).1, hsS⟩, hsf, hs1⟩
      · intro s hs _
        exact div_nonneg (Gs_nonneg θ (mem_filter.1 hs).2.2 _) (Nat.cast_nonneg _)
    calc (∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), gex θ n) / x
        ≤ (∑ s ∈ SFset x, Gs θ s (x / s)) / x :=
          div_le_div_of_nonneg_right (sum_gex_le hθ0.le hθ1.le x) hxr.le
      _ = ∑ s ∈ SFset x, Gs θ s (x / s) / x := by rw [sum_div]
      _ = ∑ s ∈ (SFset x).filter (fun s => s ≤ S0), Gs θ s (x / s) / x +
            ∑ s ∈ (SFset x).filter (fun s => ¬ s ≤ S0), Gs θ s (x / s) / x :=
          (sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ ∑ s ∈ F, Gs θ s (x / s) / x + C1 * ((S0 : ℝ) ^ (1 / 16 : ℝ))⁻¹ * Csf :=
          add_le_add hFb hT
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hx htail.le
      _ = ε := by ring
  unfold NonSqfResidual
  have hsum := nonsqf_vonMangoldt_tendsto.add hmain
  rw [add_zero] at hsum
  refine squeeze_zero (fun x => div_nonneg (sum_nonneg fun n _ => abs_nonneg _)
    (Nat.cast_nonneg _)) (fun x => ?_) hsum
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun n _ => abs_LamV_le_gex θ n) (Nat.cast_nonneg _)

/-- **Theorem B at `k = 1`** under the weak forms of `R(ν)` and `H(1 - ν)` (both level sums
`o(x / log x)`), on the two classical inputs. -/
theorem ford_boundary_k1_weak (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (ν : ℝ) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hR : LevelW c ν) (hH : LevelW (gmu c) (1 - ν)) (hDIT : DITBounded)
    (hDiv : DivisorWindow) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, c n * Λ n) / x) atTop (𝓝 0) :=
  ford_boundary_k1_weak_of_residual c hc ν hν0 hν1 hR hH
    (nonSqfResidual_of_inputs hDIT hDiv hν0 hν1)

/-- **Theorem B at `k = 1`** (Ford's boundary line `α + ν = 1`): `R(ν)` and Hooley's `H(1 - ν)` for
`c = a - 1` give `Σ_{n ≤ x} c(n) Λ(n) = o(x)`, on the two classical inputs. -/
theorem ford_boundary_k1 (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (ν : ℝ) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hR : LevelR c ν) (hH : HooleyH c (1 - ν)) (hDIT : DITBounded)
    (hDiv : DivisorWindow) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, c n * Λ n) / x) atTop (𝓝 0) :=
  ford_boundary_k1_of_residual c hc ν hν0 hν1 hR hH (nonSqfResidual_of_inputs hDIT hDiv hν0 hν1)

end

end Failing.Ford
