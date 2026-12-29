module

public import Failing.Ford.Boundary.Residual.Block

@[expose] public section

/-!
# Lemma N: one squarefull part

For a squarefull `s > 1` write `p = minFac s`, `rad s = p r'`, and for `m` squarefree and coprime to
`s` put `n = s m`, so `rad n = p (r' m)`. The level is the smaller of the two admissible levels,

  `L_s(m) = min(θ log(sm), log(rad(s) m) - θ log(sm))`,

which is nondecreasing in `m` and satisfies `e^{2 L_s(m)} ≤ rad(s) m`. Then
`|Λ_{n^θ}(n)| ≤ Λ(n) + F(m)` with `F = Fsum p r' L_s N`, and the sum `G_s(M)` of `F` over the
admissible `m ≤ M` satisfies

* `G_s(M) ≤ M √K_s` for every `M` (the uniform bound), and
* `G_s(M) ≤ ε M` for `M ≥ M₀(s, ε)` (using `DivisorWindow` and the rough-number density).
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- The level `L_s(z) = min(θ log(sz), log(rad(s) z) - θ log(sz))`. -/
def Lev (θ : ℝ) (s : ℕ) (z : ℝ) : ℝ :=
  min (θ * Real.log (s * z)) (Real.log (rad s * z) - θ * Real.log (s * z))

theorem rad_pos (s : ℕ) : (0 : ℝ) < rad s := by
  exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero s)

theorem Lev_eq (θ : ℝ) {s : ℕ} (hs : 1 ≤ s) {z : ℝ} (hz : 0 < z) :
    Lev θ s z = min (θ * (Real.log s + Real.log z))
      (Real.log (rad s) + Real.log z - θ * (Real.log s + Real.log z)) := by
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold Lev
  rw [Real.log_mul hs' hz.ne', Real.log_mul (rad_pos s).ne' hz.ne']

theorem Lev_mono {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℕ} (hs : 1 ≤ s) {z1 z2 : ℝ}
    (hz1 : 0 < z1) (h12 : z1 ≤ z2) : Lev θ s z1 ≤ Lev θ s z2 := by
  rw [Lev_eq θ hs hz1, Lev_eq θ hs (lt_of_lt_of_le hz1 h12)]
  have hl : Real.log z1 ≤ Real.log z2 := Real.log_le_log hz1 h12
  apply min_le_min <;> nlinarith

theorem two_Lev_le (θ : ℝ) (s : ℕ) (z : ℝ) : 2 * Lev θ s z ≤ Real.log (rad s * z) := by
  unfold Lev
  have h1 := min_le_left (θ * Real.log (s * z)) (Real.log (rad s * z) - θ * Real.log (s * z))
  have h2 := min_le_right (θ * Real.log (s * z)) (Real.log (rad s * z) - θ * Real.log (s * z))
  linarith

theorem exp_Lev_sq_le (θ : ℝ) (s : ℕ) {z : ℝ} (hz : 0 < z) :
    Real.exp (Lev θ s z) ^ 2 ≤ rad s * z := by
  rw [← Real.exp_nat_mul, ← Real.exp_log (mul_pos (rad_pos s) hz)]
  exact Real.exp_le_exp.2 (by push_cast; linarith [two_Lev_le θ s z])

theorem Lev_le_add {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℕ} (hs : 1 ≤ s) {δ z : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hz : 0 < z) :
    Lev θ s z ≤ Lev θ s (δ * z) + Real.log (1 / δ) := by
  rw [Lev_eq θ hs hz, Lev_eq θ hs (mul_pos hδ0 hz), Real.log_mul hδ0.ne' hz.ne', one_div,
    Real.log_inv]
  have hlδ : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
  have key : min (θ * (Real.log s + Real.log z))
      (Real.log (rad s) + Real.log z - θ * (Real.log s + Real.log z)) - (-Real.log δ) ≤
      min (θ * (Real.log s + (Real.log δ + Real.log z)))
        (Real.log (rad s) + (Real.log δ + Real.log z) -
          θ * (Real.log s + (Real.log δ + Real.log z))) := by
    apply le_min
    · have := min_le_left (θ * (Real.log s + Real.log z))
        (Real.log (rad s) + Real.log z - θ * (Real.log s + Real.log z))
      nlinarith
    · have := min_le_right (θ * (Real.log s + Real.log z))
        (Real.log (rad s) + Real.log z - θ * (Real.log s + Real.log z))
      nlinarith
  linarith

theorem Lev_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℕ} (hs : 1 ≤ s) {z : ℝ} (hz : 1 ≤ z) :
    min θ (1 - θ) * Real.log z - Real.log s ≤ Lev θ s z := by
  rw [Lev_eq θ hs (by linarith)]
  have hlz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hls : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast hs)
  have hlR : 0 ≤ Real.log (rad s) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (rad_ne_zero s))
  have h1 := min_le_left θ (1 - θ)
  have h2 := min_le_right θ (1 - θ)
  apply le_min <;> nlinarith

/-! ### The data attached to `s` -/

/-- `p = minFac s`. -/
def pS (s : ℕ) : ℕ := s.minFac

/-- `r' = rad s / p`. -/
def rS (s : ℕ) : ℕ := rad s / s.minFac

/-- The admissible `m ≤ M`: squarefree and coprime to `s`. -/
def Mset (s M : ℕ) : Finset ℕ := (Ioc 0 M).filter (fun m => Squarefree m ∧ s.Coprime m)

/-- The cut-off for the Abel sums. -/
def NS (θ : ℝ) (s M : ℕ) : ℕ := rS s * M + ⌈Real.exp (Lev θ s M)⌉₊

/-- `G_s(M) = Σ_{m ≤ M admissible} F(m)`. -/
def Gs (θ : ℝ) (s M : ℕ) : ℝ :=
  ∑ m ∈ Mset s M, Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) (NS θ s M) m

/-- `K_s = log p · (C₀ r' log 3p + rad s)`. -/
def Ks (C0 : ℝ) (s : ℕ) : ℝ := Real.log (pS s) * (C0 * rS s * Real.log (3 * pS s) + rad s)

theorem pS_prime {s : ℕ} (hs : 1 < s) : (pS s).Prime := (rad_split hs).1

theorem rS_pos {s : ℕ} (hs : 1 < s) : 1 ≤ rS s := by
  have h := (rad_split hs).2.2.1
  have : rS s ≠ 0 := by
    intro h0; unfold rS at h0; rw [h0, mul_zero] at h; exact rad_ne_zero s h
  omega

theorem rad_eq_pS_mul {s : ℕ} (hs : 1 < s) : rad s = pS s * rS s := (rad_split hs).2.2.1

theorem Lev_nat_mono {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℕ} (hs : 1 ≤ s) :
    ∀ a b : ℕ, 1 ≤ a → a ≤ b → (fun m : ℕ => Lev θ s m) a ≤ (fun m : ℕ => Lev θ s m) b :=
  fun a b ha hab => Lev_mono hθ0 hθ1 hs (by exact_mod_cast ha) (by exact_mod_cast hab)

/-- **Pointwise bound** for `n = s m`. -/
theorem abs_LamV_sm_le (θ : ℝ) {s m : ℕ} (hs1 : 1 < s) (hm : Squarefree m) (hsm : s.Coprime m)
    {N : ℕ} (hN1 : rS s * m ≤ N) (hN2 : Real.exp (Lev θ s m) ≤ N) :
    |LamV θ (s * m)| ≤ Λ (s * m) + Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) N m := by
  obtain ⟨hp, hps, -, hpr⟩ := rad_split hs1
  change (pS s).Prime at hp
  change pS s ∣ s at hps
  change ¬ pS s ∣ rS s at hpr
  have hR := rad_eq_pS_mul hs1
  have hs0 : s ≠ 0 := by omega
  have hm0 : m ≠ 0 := hm.ne_zero
  have hn : s * m ≠ 0 := mul_ne_zero hs0 hm0
  have hrad : rad (s * m) = pS s * (rS s * m) := by
    rw [rad_mul_of_coprime hs0 hm hsm, hR, mul_assoc]
  have hpk : ¬ pS s ∣ rS s * m := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · exact hpr h1
    · have := Nat.dvd_gcd hps h1
      rw [hsm.gcd_eq_one] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hk0 : rS s * m ≠ 0 := mul_ne_zero (by have := rS_pos hs1; omega) hm0
  have hlev : Lev θ s m = θ * Real.log ((s * m : ℕ) : ℝ) ∨
      Lev θ s m = Real.log (rad (s * m)) - θ * Real.log ((s * m : ℕ) : ℝ) := by
    rw [rad_mul_of_coprime hs0 hm hsm]
    unfold Lev
    push_cast
    exact min_choice _ _
  have h1 := abs_LamV_le_level θ hn (Lev θ s m) hlev
  rw [hrad] at h1
  have h2 := abs_Vf_prime_mul_le hp hpk hk0 (Lev θ s m) hN1 hN2
  calc |LamV θ (s * m)| ≤ Λ (s * m) + |Vf (pS s * (rS s * m)) (Lev θ s m)| := h1
    _ ≤ Λ (s * m) + ∑ t ∈ Ico 1 N, wt (pS s) (Lev θ s m) t * |Mpart t (rS s * m)| := by linarith
    _ = Λ (s * m) + Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) N m := rfl

theorem Sig2_le_Ks {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℕ} (hs1 : 1 < s) {C0 : ℝ}
    (hC0 : 0 ≤ C0)
    (hC : ∀ y : ℕ, ∑ d1 ∈ Ioc 0 y, ∑ d2 ∈ Ioc 0 y, (μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ) ≤ C0)
    (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    Sig2 (pS s) (rS s) (fun m : ℕ => Lev θ s m) N M ≤
      (C0 * rS s * Real.log (3 * pS s) + rad s) * M := by
  have h := Sig2_le (pS_prime hs1).one_lt.le (rS_pos hs1) (Lev_nat_mono hθ0 hθ1 (s := s) (by omega)) hC0 hC
    N M
  have h2 := exp_Lev_sq_le θ s (show (0 : ℝ) < M by exact_mod_cast hM)
  nlinarith

theorem Ks_nonneg {s : ℕ} (hs1 : 1 < s) {C0 : ℝ} (hC0 : 0 ≤ C0) : 0 ≤ Ks C0 s := by
  have hp := pS_prime hs1
  have hp1 : (1 : ℝ) ≤ pS s := by exact_mod_cast hp.one_lt.le
  unfold Ks
  apply mul_nonneg (Real.log_nonneg hp1)
  have : 0 ≤ Real.log (3 * pS s) := Real.log_nonneg (by linarith)
  have : (0 : ℝ) ≤ rS s := Nat.cast_nonneg _
  have := rad_pos s
  positivity

/-- **The uniform bound** `G_s(M) ≤ M √K_s`. -/
theorem Gs_le_uniform {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s : ℕ} (hs1 : 1 < s) {C0 : ℝ}
    (hC0 : 0 ≤ C0)
    (hC : ∀ y : ℕ, ∑ d1 ∈ Ioc 0 y, ∑ d2 ∈ Ioc 0 y, (μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ) ≤ C0)
    (M : ℕ) : Gs θ s M ≤ M * Real.sqrt (Ks C0 s) := by
  have hp1 : 1 ≤ pS s := (pS_prime hs1).one_lt.le
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Gs, Mset]
  have hsub : Mset s M ⊆ Ioc 0 M := filter_subset _ _
  have hsq := sum_Fsum_sq_le hp1 (rS s) (fun m : ℕ => Lev θ s m) (NS θ s M) M hsub
  have hS2 := Sig2_le_Ks hθ0 hθ1 hs1 hC0 hC (NS θ s M) hM
  have hcard : (#(Mset s M) : ℝ) ≤ M := by
    have := card_le_card hsub; rw [Nat.card_Ioc] at this; exact_mod_cast this
  have hlp : 0 ≤ Real.log (pS s) := Real.log_nonneg (by exact_mod_cast hp1)
  have hG0 : 0 ≤ Gs θ s M := sum_nonneg fun m _ => Fsum_nonneg hp1 _ _ _ m
  have hK := Ks_nonneg hs1 hC0
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hbound : Gs θ s M ^ 2 ≤ (M * Real.sqrt (Ks C0 s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
    refine hsq.trans ?_
    calc Real.log (pS s) * #(Mset s M) * Sig2 (pS s) (rS s) (fun m : ℕ => Lev θ s m) (NS θ s M) M
        ≤ Real.log (pS s) * M * ((C0 * rS s * Real.log (3 * pS s) + rad s) * M) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hcard hlp) hS2
            (Sig2_nonneg hp1 _ _ _ _) (mul_nonneg hlp hMr)
      _ = (M : ℝ) ^ 2 * Ks C0 s := by unfold Ks; ring
  exact (pow_le_pow_iff_left₀ hG0 (by positivity) two_ne_zero).1 hbound


theorem tendsto_exp_Lev {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {s : ℕ} (hs : 1 ≤ s) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun M : ℕ => Real.exp (Lev θ s (δ * M))) atTop atTop := by
  set a := min θ (1 - θ)
  have ha : 0 < a := lt_min hθ0 (by linarith)
  have h1 : Tendsto (fun M : ℕ => δ * (M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  have h2 : Tendsto (fun M : ℕ => a * Real.log (δ * M) + -Real.log s) atTop atTop :=
    ((Real.tendsto_log_atTop.comp h1).const_mul_atTop ha).atTop_add tendsto_const_nhds
  have h3 : Tendsto (fun M : ℕ => Lev θ s (δ * M)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [h1.eventually_ge_atTop 1] with M hM
    have := Lev_ge hθ0.le hθ1.le hs hM
    linarith
  exact Real.tendsto_exp_atTop.comp h3

theorem sum_Fsum_sq_le_bad {p : ℕ} (hp : 1 ≤ p) (r' : ℕ) (L : ℕ → ℝ) (N M : ℕ)
    {S Bad : Finset ℕ} (hS : S ⊆ Ioc 0 M) (hgood : ∀ m ∈ S, m ∉ Bad → Fsum p r' L N m = 0) :
    (∑ m ∈ S, Fsum p r' L N m) ^ 2 ≤
      (Real.log p * #(S.filter (· ∈ Bad))) * Sig2 p r' L N M := by
  have h1 : ∑ m ∈ S, Fsum p r' L N m = ∑ m ∈ S.filter (· ∈ Bad), Fsum p r' L N m := by
    rw [sum_filter_of_ne]
    intro m hm hF
    by_contra hb
    exact hF (hgood m hm hb)
  rw [h1]
  exact sum_Fsum_sq_le hp r' L N M ((filter_subset _ _).trans hS)

theorem Ioc_zero_eq_Ico (M : ℕ) : Ioc 0 M = Ico 1 (1 + M) := by
  ext m; simp only [mem_Ioc, mem_Ico]; omega

set_option maxHeartbeats 2000000 in
/-- **One squarefull part is `o(M)`.** -/
theorem Gs_eventually_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {s : ℕ} (hs1 : 1 < s) {C0 : ℝ}
    (hC0 : 0 ≤ C0)
    (hC : ∀ y : ℕ, ∑ d1 ∈ Ioc 0 y, ∑ d2 ∈ Ioc 0 y, (μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ) ≤ C0)
    (hDiv : DivisorWindow) {ε : ℝ} (hε : 0 < ε) : ∃ M0 : ℕ, ∀ M ≥ M0, Gs θ s M ≤ ε * M := by
  have hp : (pS s).Prime := pS_prime hs1
  have hp1 : 1 ≤ pS s := hp.one_lt.le
  have hpr : (2 : ℝ) ≤ pS s := by exact_mod_cast hp.two_le
  have hr1 : 1 ≤ rS s := rS_pos hs1
  have hR := rad_eq_pS_mul hs1
  have hRr : (1 : ℝ) ≤ rad s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (rad_ne_zero s)
  set lp := Real.log (pS s) with hlp_def
  have hlp : 0 < lp := Real.log_pos (by linarith)
  set K : ℝ := C0 * rS s * Real.log (3 * pS s) + rad s with hK_def
  have hK : 0 ≤ K := by
    have : 0 ≤ Real.log (3 * (pS s : ℝ)) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ rS s := Nat.cast_nonneg _
    positivity
  set δ : ℝ := min (1 / 2) (ε ^ 2 / (4 * (lp * K + 1))) with hδ_def
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδK : lp * δ * K ≤ ε ^ 2 / 4 := by
    have h1 : δ ≤ ε ^ 2 / (4 * (lp * K + 1)) := min_le_right _ _
    have h2 : 0 ≤ lp * K := mul_nonneg hlp.le hK
    have h3 : lp * K * δ ≤ lp * K * (ε ^ 2 / (4 * (lp * K + 1))) := mul_le_mul_of_nonneg_left h1 h2
    have h4 : lp * K * (ε ^ 2 / (4 * (lp * K + 1))) ≤ ε ^ 2 / 4 := by
      rw [show lp * K * (ε ^ 2 / (4 * (lp * K + 1))) = (ε ^ 2 / 4) * (lp * K / (lp * K + 1)) by
        field_simp]
      have : lp * K / (lp * K + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have : 0 ≤ ε ^ 2 / 4 := by positivity
      nlinarith
    nlinarith
  obtain ⟨P, hP0, hPφ⟩ := exists_totient_small (η := δ / 3) (by positivity)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP0
  set Z : ℕ := ⌈2 * (pS s : ℝ) * P / δ⌉₊ + 2 with hZ_def
  have hZ2 : 2 ≤ Z := Nat.le_add_left _ _
  have hZr : 2 * (pS s : ℝ) * P / δ ≤ Z := by
    have := Nat.le_ceil (2 * (pS s : ℝ) * P / δ)
    simp only [hZ_def]; push_cast; linarith
  set εw : ℝ := δ / (3 * (Z : ℝ) ^ 2 * rad s) with hεw_def
  have hεw : 0 < εw := by
    have : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
    positivity
  obtain ⟨Y, hY⟩ := hDiv Z hZ2 εw hεw
  set V0 : ℝ := 2 * pS s * (1 + P) + pS s * (P * (Y + 1) + 1) with hV0_def
  obtain ⟨M1, hM1⟩ := eventually_atTop.1
    ((tendsto_exp_Lev hθ0 hθ1 (s := s) (by omega) hδ0).eventually_ge_atTop V0)
  refine ⟨max M1 (P + 1), fun M hM => ?_⟩
  have hMM1 : M1 ≤ M := le_of_max_le_left hM
  have hMP : P + 1 ≤ M := le_of_max_le_right hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hMPr : (P : ℝ) ≤ M := by exact_mod_cast (show P ≤ M by omega)
  set V := Real.exp (Lev θ s (δ * M)) with hV_def
  have hV : V0 ≤ V := hM1 M hMM1
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hV1 : 2 * pS s * (1 + P) ≤ V := by
    have : 0 ≤ (pS s : ℝ) * (P * (Y + 1) + 1) := by positivity
    linarith
  have hV2 : (pS s : ℝ) * (P * Y + 1) ≤ V := by
    have : (pS s : ℝ) * (P * Y + 1) ≤ pS s * (P * (Y + 1) + 1) := by nlinarith
    have : 0 ≤ 2 * (pS s : ℝ) * (1 + P) := by positivity
    linarith
  have hVp : (pS s : ℝ) * (P + 1) ≤ V := by nlinarith
  have hpos : (0 : ℝ) < pS s := by linarith
  set N := NS θ s M with hN_def
  set y : ℕ := ⌊(V / pS s - 1) / P⌋₊ with hy_def
  have hyarg : 0 ≤ (V / pS s - 1) / P := by
    apply div_nonneg _ (by linarith)
    rw [sub_nonneg, le_div_iff₀ hpos]; nlinarith
  have hyle : (y : ℝ) ≤ (V / pS s - 1) / P := Nat.floor_le hyarg
  have hδM0 : 0 < δ * (M : ℝ) := by positivity
  have hVM : V ≤ Real.exp (Lev θ s M) :=
    Real.exp_le_exp.2 (Lev_mono hθ0.le hθ1.le (s := s) (by omega) hδM0
      (by nlinarith))
  have hexpM := exp_Lev_sq_le θ s (show (0 : ℝ) < M by linarith)
  -- the windows of the upper block
  have hwin : ∀ m ∈ Ioc ⌊δ * M⌋₊ M, ∀ t ∈ Ico 1 N, wt (pS s) (Lev θ s m) t ≠ 0 →
      P * y ≤ t ∧ t ≤ Z * y := by
    intro m hm t ht hw
    obtain ⟨hm1, hm2⟩ := mem_Ioc.1 hm
    have ht1 := (mem_Ico.1 ht).1
    obtain ⟨hlt, hgt⟩ := wt_ne_zero hp1 ht1 hw
    have hδm : δ * M ≤ m := by
      have h1 := Nat.lt_floor_add_one (δ * M)
      have h2 : ((⌊δ * M⌋₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast at h2
      linarith
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le hδM0 hδm
    have hVm : V ≤ Real.exp (Lev θ s m) :=
      Real.exp_le_exp.2 (Lev_mono hθ0.le hθ1.le (s := s) (by omega) hδM0 hδm)
    have hmM : Real.exp (Lev θ s m) ≤ V / δ := by
      have h1 := Lev_mono hθ0.le hθ1.le (s := s) (by omega) hm0
        (show (m : ℝ) ≤ M by exact_mod_cast hm2)
      have h2 := Lev_le_add hθ0.le hθ1.le (s := s) (by omega) hδ0 (by linarith)
        (show (0 : ℝ) < M by linarith)
      calc Real.exp (Lev θ s m) ≤ Real.exp (Lev θ s (δ * M) + Real.log (1 / δ)) :=
            Real.exp_le_exp.2 (h1.trans h2)
        _ = V / δ := by rw [Real.exp_add, Real.exp_log (by positivity)]; ring
    constructor
    · have hVt : V / pS s < t + 1 := by
        rw [div_lt_iff₀ hpos]; linarith
      have : (P : ℝ) * y < t := by
        calc (P : ℝ) * y ≤ P * ((V / pS s - 1) / P) := by gcongr
          _ = V / pS s - 1 := by field_simp
          _ < t := by linarith
      exact_mod_cast this.le
    · have hyl : (V / pS s - 1) / P - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
      have hc0 : 0 ≤ (V / pS s - 1) / P - 1 := by
        rw [sub_nonneg, le_div_iff₀ (by linarith), le_sub_iff_add_le, le_div_iff₀ hpos]; nlinarith
      have h1 : (2 * pS s * P / δ) * ((V / pS s - 1) / P - 1) ≤ (Z : ℝ) * y :=
        mul_le_mul hZr hyl.le hc0 (by positivity)
      have h2 : (2 * pS s * P / δ) * ((V / pS s - 1) / P - 1) = (2 / δ) * (V - pS s - pS s * P) := by
        field_simp
      have h3 : V / δ ≤ (2 / δ) * (V - pS s - pS s * P) := by
        rw [div_le_iff₀ hδ0]
        have : (2 / δ) * (V - pS s - pS s * P) * δ = 2 * (V - pS s - pS s * P) := by field_simp
        rw [this]; nlinarith
      have : (t : ℝ) < Z * y := by linarith
      exact_mod_cast this.le
  -- the bad set and its size
  set B := (Ioc 0 M).filter (fun m => Nat.Coprime (rS s * m) P ∨
    ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y) with hB_def
  have hcount : (#B : ℝ) ≤ δ * M := by
    rw [hB_def, filter_or]
    have hc := card_union_le ((Ioc 0 M).filter (fun m => Nat.Coprime (rS s * m) P))
      ((Ioc 0 M).filter (fun m => ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y))
    have hA : (#((Ioc 0 M).filter (fun m => Nat.Coprime (rS s * m) P)) : ℝ) ≤ 2 * (δ / 3) * M := by
      have hsub : (Ioc 0 M).filter (fun m => Nat.Coprime (rS s * m) P) ⊆
          (Ico 1 (1 + M)).filter (fun m => P.Coprime m) := by
        intro m hm
        rw [← Ioc_zero_eq_Ico]
        obtain ⟨h1, h2⟩ := mem_filter.1 hm
        exact mem_filter.2 ⟨h1, (Nat.Coprime.coprime_mul_left h2).symm⟩
      have h1 := (card_le_card hsub).trans (Nat.Ico_filter_coprime_le 1 M hP0.ne')
      have h2 : (#((Ioc 0 M).filter (fun m => Nat.Coprime (rS s * m) P)) : ℝ) ≤
          (P.totient : ℝ) * ((M / P : ℕ) + 1) := by exact_mod_cast h1
      have h3 : ((M / P : ℕ) : ℝ) ≤ (M : ℝ) / P := Nat.cast_div_le
      have h4 : (P.totient : ℝ) * ((M / P : ℕ) + 1) ≤ (δ / 3 * P) * ((M : ℝ) / P + 1) := by
        apply mul_le_mul hPφ (by linarith) (by positivity) (by positivity)
      have h5 : (δ / 3 * P) * ((M : ℝ) / P + 1) = δ / 3 * (M + P) := by field_simp
      nlinarith
    have hB2 : (#((Ioc 0 M).filter (fun m => ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y)) : ℝ)
        ≤ δ / 3 * M := by
      set N' := Z ^ 2 * rad s * M with hN'
      have hinj : #((Ioc 0 M).filter (fun m => ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y)) ≤
          #((Ioc 0 N').filter (fun k => ∃ d ∈ k.divisors, y < d ∧ d ≤ Z * y)) := by
        refine card_le_card_of_injOn (fun m => rS s * m) ?_ ?_
        · intro m hm
          obtain ⟨h1, h2⟩ := mem_filter.1 hm
          obtain ⟨h1a, h1b⟩ := mem_Ioc.1 h1
          refine mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.mul_pos (by omega) h1a, ?_⟩, h2⟩
          have hrR : rS s ≤ rad s := by rw [hR]; exact Nat.le_mul_of_pos_left _ hp.pos
          calc rS s * m ≤ rad s * M := Nat.mul_le_mul hrR h1b
            _ ≤ Z ^ 2 * (rad s * M) := Nat.le_mul_of_pos_left _ (by positivity)
            _ = Z ^ 2 * rad s * M := by ring
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left (by omega) hab
      have hYy : Y ≤ y := by
        apply Nat.le_floor
        rw [le_div_iff₀ (by linarith), le_sub_iff_add_le, le_div_iff₀ hpos]
        nlinarith
      have hZy : (Z * y) ^ 2 ≤ N' := by
        have hyV : (y : ℝ) ≤ V := by
          refine hyle.trans ?_
          rw [div_le_iff₀ (by linarith)]
          have hV0 : 0 ≤ V := (Real.exp_pos _).le
          have : V / pS s ≤ V := div_le_self hV0 (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left hPr hV0]
        have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
        have : ((Z * y) ^ 2 : ℕ) ≤ (N' : ℝ) := by
          push_cast [hN']
          have h1 : (y : ℝ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hy0 hyV 2
          have h2 : V ^ 2 ≤ Real.exp (Lev θ s M) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hVM 2
          have hZ0 : (0 : ℝ) ≤ (Z : ℝ) ^ 2 := by positivity
          nlinarith
        exact_mod_cast this
      have hcnt := hY y N' hYy hZy
      have h1 : (#((Ioc 0 M).filter (fun m => ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y)) : ℝ) ≤
          #((Ioc 0 N').filter (fun k => ∃ d ∈ k.divisors, y < d ∧ d ≤ Z * y)) := by
        exact_mod_cast hinj
      have h2 : εw * N' = δ / 3 * M := by
        rw [hεw_def, hN']
        have : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
        have := rad_pos s
        push_cast; field_simp
      linarith
    have : (#((Ioc 0 M).filter (fun m => Nat.Coprime (rS s * m) P) ∪
        (Ioc 0 M).filter (fun m => ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y)) : ℝ) ≤
        #((Ioc 0 M).filter (fun m => Nat.Coprime (rS s * m) P)) +
        #((Ioc 0 M).filter (fun m => ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y)) := by
      exact_mod_cast hc
    linarith
  -- good `m` in the upper block contribute nothing
  have hgood : ∀ m ∈ (Mset s M).filter (fun m => ¬ m ≤ ⌊δ * M⌋₊), m ∉ B →
      Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) N m = 0 := by
    intro m hm hmB
    obtain ⟨hmM, hmδ⟩ := mem_filter.1 hm
    obtain ⟨hmI, hmsq, hsm⟩ := mem_filter.1 hmM
    have hnot : ¬ (Nat.Coprime (rS s * m) P ∨ ∃ d ∈ (rS s * m).divisors, y < d ∧ d ≤ Z * y) :=
      fun h => hmB (mem_filter.2 ⟨hmI, h⟩)
    push Not at hnot
    obtain ⟨hcop, hnd⟩ := hnot
    obtain ⟨q, hq, hqk, hqP⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
    have hqP' : q ≤ P := Nat.le_of_dvd hP0 hqP
    have hr'sq : Squarefree (rS s) := by
      have := squarefree_rad s; rw [hR] at this; exact this.of_mul_right
    have hr's : rS s ∣ s := by
      have : rS s ∣ rad s := by rw [hR]; exact dvd_mul_left _ _
      exact this.trans (rad_dvd s)
    have hk : Squarefree (rS s * m) :=
      (Nat.squarefree_mul (Nat.Coprime.coprime_dvd_left hr's hsm)).2 ⟨hr'sq, hmsq⟩
    have hmIoc : m ∈ Ioc ⌊δ * M⌋₊ M := mem_Ioc.2 ⟨by omega, (mem_Ioc.1 hmI).2⟩
    refine sum_eq_zero fun t ht => ?_
    by_cases hw : wt (pS s) (Lev θ s m) t = 0
    · simp [hw]
    obtain ⟨hPy, hZy⟩ := hwin m hmIoc t ht hw
    have hzero : Mpart t (rS s * m) = 0 := by
      refine Mpart_eq_zero hk hq hqk fun g hg hgt => ?_
      obtain ⟨h1, h2⟩ := hgt
      have hqy : q * y ≤ P * y := Nat.mul_le_mul_right _ hqP'
      have hyg : y < g := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hqy.trans hPy) h1)
      exact absurd (le_trans h2 hZy) (not_le.2 (hnd g hg hyg))
    simp [hzero]
  -- assemble
  have hS2 := Sig2_le_Ks hθ0.le hθ1.le hs1 hC0 hC N (show 1 ≤ M by omega)
  have hfin : ∀ X : ℝ, 0 ≤ X → ∀ c : ℝ, 0 ≤ c → c ≤ δ * M →
      X ^ 2 ≤ (lp * c) * Sig2 (pS s) (rS s) (fun m : ℕ => Lev θ s m) N M → X ≤ ε * M / 2 := by
    intro X hX c hc0 hc hXsq
    have hSig := Sig2_nonneg hp1 (rS s) (fun m : ℕ => Lev θ s m) N M
    have h1 : X ^ 2 ≤ (ε * M / 2) ^ 2 := by
      calc X ^ 2 ≤ (lp * c) * Sig2 (pS s) (rS s) (fun m : ℕ => Lev θ s m) N M := hXsq
        _ ≤ (lp * (δ * M)) * (K * M) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hc hlp.le) hS2 hSig (by positivity)
        _ = (lp * δ * K) * (M : ℝ) ^ 2 := by ring
        _ ≤ (ε ^ 2 / 4) * (M : ℝ) ^ 2 := by gcongr
        _ = (ε * M / 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 h1
  have hsplit := sum_filter_add_sum_filter_not (Mset s M) (fun m => m ≤ ⌊δ * M⌋₊)
    (fun m => Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) N m)
  unfold Gs
  rw [← hN_def, ← hsplit]
  have hlowsub : (Mset s M).filter (fun m => m ≤ ⌊δ * M⌋₊) ⊆ Ioc 0 M :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hhighsub : (Mset s M).filter (fun m => ¬ m ≤ ⌊δ * M⌋₊) ⊆ Ioc 0 M :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hlow : ∑ m ∈ (Mset s M).filter (fun m => m ≤ ⌊δ * M⌋₊),
      Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) N m ≤ ε * M / 2 := by
    refine hfin _ (sum_nonneg fun m _ => Fsum_nonneg hp1 _ _ _ m) _ (Nat.cast_nonneg _) ?_
      (sum_Fsum_sq_le hp1 _ _ N M hlowsub)
    have hsub : (Mset s M).filter (fun m => m ≤ ⌊δ * M⌋₊) ⊆ Ioc 0 ⌊δ * M⌋₊ := by
      intro m hm
      obtain ⟨h1, h2⟩ := mem_filter.1 hm
      exact mem_Ioc.2 ⟨(mem_Ioc.1 (mem_filter.1 h1).1).1, h2⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at h1
    have h2 : (#((Mset s M).filter (fun m => m ≤ ⌊δ * M⌋₊)) : ℝ) ≤ ⌊δ * M⌋₊ := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le hδM0.le)
  have hhigh : ∑ m ∈ (Mset s M).filter (fun m => ¬ m ≤ ⌊δ * M⌋₊),
      Fsum (pS s) (rS s) (fun m : ℕ => Lev θ s m) N m ≤ ε * M / 2 := by
    refine hfin _ (sum_nonneg fun m _ => Fsum_nonneg hp1 _ _ _ m) _ (Nat.cast_nonneg _) ?_
      (sum_Fsum_sq_le_bad hp1 _ _ N M hhighsub hgood)
    have : ((Mset s M).filter (fun m => ¬ m ≤ ⌊δ * M⌋₊)).filter (· ∈ B) ⊆ B := fun m hm =>
      (mem_filter.1 hm).2
    have h1 := card_le_card this
    have h2 : (#(((Mset s M).filter (fun m => ¬ m ≤ ⌊δ * M⌋₊)).filter (· ∈ B)) : ℝ) ≤ #B := by
      exact_mod_cast h1
    linarith
  linarith

end

end Failing.Ford
