/-
# Theorem TW12 (note v3, s.8.5)

`T12_1(u) = e^{-u}(1 - e^{-4u})/(1 + e^{-6u}) > 0`; `T12_M(s)/s → c_M = 2 ∏_{l | M}(1 - χ₁₂(l) l) ≠ 0`;
so `T12_M` has the fixed sign of `c_M` near `0`, and with the two analytic inputs named below,
"`A12_M` has constant sign near `0`" ⟺ GRH(χ₁₂), the sign under GRH being `-sign c_M`.
-/
import RieszSignLaws.Twists
import Mathlib.Analysis.Calculus.Deriv.Slope

open Finset Real Filter Topology Set ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RieszSignLaws

/-- The closed form of `T12_1`. -/
noncomputable def q12 (u : ℝ) : ℝ :=
  Real.exp (-u) * (1 - Real.exp (-u) ^ 4) / (1 + Real.exp (-u) ^ 6)

lemma chi12_add_twelve (d : ℕ) : chi12 (d + 12) = chi12 d := by
  unfold chi12; rw [Nat.add_mod_right]

lemma exp_neg_mul_nat (u : ℝ) (n : ℕ) : Real.exp (-(u * n)) = Real.exp (-u) ^ n := by
  rw [← Real.exp_natCast_mul]; ring_nf

/-- **`T12_1` in closed form.** -/
theorem T12_one {u : ℝ} (hu : 0 < u) : Tχ chi12 1 u = q12 u := by
  set x := Real.exp (-u) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set f : ℕ → ℝ := fun d => (chi12 d : ℝ) * Real.exp (-(u * d)) with hf
  have hT : Tχ chi12 1 u = ∑' d, f d := by rw [Tχ_one_eq_sum]
  have hsum : Summable f :=
    (summable_tχ_norm unit1_chi12 1 hu).of_norm.congr fun d => by simp [tχ, hf]
  have hsplit := hsum.sum_add_tsum_nat_add 12
  have hshift : (fun i => f (i + 12)) = fun i => x ^ 12 * f i := by
    funext i
    simp only [hf, chi12_add_twelve, exp_neg_mul_nat, ← hx]
    ring
  rw [hshift, tsum_mul_left] at hsplit
  have hP : ∑ i ∈ range 12, f i = x - x ^ 5 - x ^ 7 + x ^ 11 := by
    simp [hf, sum_range_succ, chi12, exp_neg_mul_nat, ← hx]; ring
  rw [hP] at hsplit
  have h12 : 0 < 1 - x ^ 12 := by
    have : x ^ 12 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
    linarith
  have hT' : ∑' d, f d = (x - x ^ 5 - x ^ 7 + x ^ 11) / (1 - x ^ 12) := by
    rw [eq_div_iff h12.ne']; linarith
  rw [hT, hT', q12, ← hx]
  have h6 : 0 < 1 + x ^ 6 := by positivity
  have h6' : 0 < 1 - x ^ 6 := by
    have : x ^ 6 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
    linarith
  rw [div_eq_div_iff h12.ne' h6.ne']
  ring

lemma q12_pos {u : ℝ} (hu : 0 < u) : 0 < q12 u := by
  unfold q12
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : Real.exp (-u) ^ 4 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have : 0 < 1 + Real.exp (-u) ^ 6 := by positivity
  apply div_pos _ this
  exact mul_pos hx0 (by linarith)

/-- `T12_1(u) > 0` for every `u > 0`. -/
theorem T12_one_pos {u : ℝ} (hu : 0 < u) : 0 < Tχ chi12 1 u := by
  rw [T12_one hu]; exact q12_pos hu

lemma hasDerivAt_q12 : HasDerivAt q12 2 0 := by
  have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-1) 0 := by
    have := (hasDerivAt_neg (0:ℝ)).exp
    simpa using this
  have h4 := he.pow 4
  have h6 := he.pow 6
  have hnum := he.mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub h4)
  have hden := (hasDerivAt_const (0:ℝ) (1:ℝ)).add h6
  have hq := hnum.div hden (by simp)
  convert hq using 1
  · funext u; simp [q12, Pi.mul_apply, Pi.div_apply]
  · simp; norm_num

/-- `T12_1(u)/u → 2` as `u → 0⁺`. -/
lemma tendsto_q12_div : Tendsto (fun u => q12 u / u) (𝓝[>] 0) (𝓝 2) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_q12
  have hq0 : q12 0 = 0 := by simp [q12]
  have h' : Tendsto (fun t => t⁻¹ • (q12 (0 + t) - q12 0)) (𝓝[>] 0) (𝓝 2) :=
    h.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  refine h'.congr fun t => ?_
  simp [hq0, div_eq_inv_mul]

/-- The leading coefficient `c_M = 2 Σ_{e | M} μ(e) χ₁₂(e) e`. -/
noncomputable def c12 (M : ℕ) : ℝ := 2 * ∑ e ∈ M.divisors, (μ e : ℝ) * chi12 e * e

/-- **`T12_M(s)/s → c_M`** as `s → 0⁺`. -/
theorem tendsto_T12_div (M : ℕ) (hM : M ≠ 0) :
    Tendsto (fun s => Tχ chi12 M s / s) (𝓝[>] 0) (𝓝 (c12 M)) := by
  have hterm : ∀ e ∈ M.divisors, Tendsto (fun s => (μ e : ℝ) * chi12 e * (e * (q12 (e * s) / (e * s))))
      (𝓝[>] 0) (𝓝 ((μ e : ℝ) * chi12 e * (e * 2))) := by
    intro e he
    have hepos : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
    have hmap : Tendsto (fun s : ℝ => (e : ℝ) * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun s : ℝ => (e : ℝ) * s) (𝓝 0) (𝓝 ((e : ℝ) * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos hepos hs
    exact ((tendsto_q12_div.comp hmap).const_mul (e : ℝ)).const_mul _
  have hlim := tendsto_finsetSum M.divisors hterm
  have hc : ∑ e ∈ M.divisors, (μ e : ℝ) * chi12 e * (e * 2) = c12 M := by
    rw [c12, mul_sum]; refine sum_congr rfl fun e _ => by ring
  rw [hc] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Tχ_mobius unit1_chi12 chi12_mul M hM hs, sum_div]
  refine sum_congr rfl fun e he => ?_
  have hepos : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
  rw [T12_one (mul_pos hepos hs)]
  field_simp

/-- `χ₁₂(n) n` as a multiplicative arithmetic function. -/
noncomputable def f12 : ArithmeticFunction ℝ :=
  ⟨fun n => (chi12 n : ℝ) * n, by simp⟩

lemma f12_mult : f12.IsMultiplicative := by
  refine ⟨by simp [f12, chi12], fun {m n} _ => ?_⟩
  simp only [f12, coe_mk, chi12_mul]
  push_cast; ring

/-- `c_M = 2 ∏_{l | M} (1 - χ₁₂(l) l)`, and `c_M ≠ 0`. -/
theorem c12_eq_prod (M : ℕ) (hM : M ≠ 0) :
    c12 M = 2 * ∏ l ∈ M.primeFactors, (1 - (chi12 l : ℝ) * l) := by
  have := IsMultiplicative.prodPrimeFactors_one_sub f12 f12_mult hM
  simp only [f12, coe_mk] at this
  rw [c12, this]
  congr 1; refine sum_congr rfl fun e _ => by ring

theorem c12_ne_zero (M : ℕ) (hM : M ≠ 0) : c12 M ≠ 0 := by
  rw [c12_eq_prod M hM]
  refine mul_ne_zero two_ne_zero (prod_ne_zero_iff.mpr fun l hl => ?_)
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).two_le
  unfold chi12
  split_ifs <;> push_cast <;> intro h <;> linarith

/-- **`T12_M` has the fixed sign of `c_M` on some `(0, δ)`.** -/
theorem T12_sign (M : ℕ) (hM : M ≠ 0) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ, 0 < c12 M * Tχ chi12 M s := by
  have hc := c12_ne_zero M hM
  have hlim := (tendsto_T12_div M hM).const_mul (c12 M)
  have hpos : 0 < c12 M * c12 M := mul_self_pos.mpr hc
  have hev : ∀ᶠ s in 𝓝[>] 0, 0 < c12 M * (Tχ chi12 M s / s) :=
    hlim.eventually (lt_mem_nhds hpos)
  have hev' : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev.and hev')
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hsub hs
  have : c12 M * (Tχ chi12 M s / s) = c12 M * Tχ chi12 M s / s := by ring
  rw [this] at h1
  exact (div_pos_iff_of_pos_right h2).mp h1

/-- `a12 n = χ₁₂(p) log p` on primes (only `p ≥ 5` contribute), and `A12_M`. -/
noncomputable abbrev a12 : ℕ → ℝ := aχ chi12

noncomputable abbrev A12 (M : ℕ) (s : ℝ) : ℝ := Aχ chi12 e12 M s

/-- **Theorem TW12 (note v3, s.8.5).** Let `GRH12` stand for GRH(χ₁₂). Take the two analytic
inputs of the note's proof as named hypotheses:
* `hland` (Landau's step, with `L(σ, χ₁₂) > 0` on `(0, 1)` and the prime-square part): if the Abel
  sum `S₁₂` has constant sign near `0`, then GRH(χ₁₂);
* `hexp` (explicit formula under GRH, `|W₁₂| ≤ 0.0129 < √π/2`): GRH(χ₁₂) gives `S₁₂ < 0` near `0`.
Then for every `M ≥ 1`: `A12_M` has constant sign near `0` ⟺ GRH(χ₁₂). -/
theorem TW12 {GRH12 : Prop}
    (hland : ConstSignNearZero a12 → GRH12)
    (hexp : GRH12 → ∃ ε > 0, ∀ s ∈ Set.Ioo 0 ε, S a12 s < 0)
    (M : ℕ) (hM : M ≠ 0) :
    (∃ ε > 0, (∀ s ∈ Set.Ioo 0 ε, A12 M s < 0) ∨ (∀ s ∈ Set.Ioo 0 ε, 0 < A12 M s)) ↔ GRH12 := by
  obtain ⟨δ, hδ, hT⟩ := T12_sign M hM
  have hfac : ∀ s, 0 < s → A12 M s = S a12 s * Tχ chi12 M s := fun s hs =>
    twist_factor_chi12 M hs
  constructor
  · rintro ⟨ε, hε, hA⟩
    apply hland
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    have key : ∀ s ∈ Set.Ioo 0 (min ε δ),
        s ∈ Set.Ioo 0 ε ∧ 0 < c12 M * Tχ chi12 M s := fun s hs =>
      ⟨⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩,
        hT s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩⟩
    rcases lt_or_gt_of_ne (c12_ne_zero M hM) with hc | hc
    · -- `T < 0`
      rcases hA with hA | hA
      · right; intro s hs
        obtain ⟨hs1, hcT⟩ := key s hs
        have hTn : Tχ chi12 M s < 0 := by nlinarith
        have := hA s hs1; rw [hfac s hs.1] at this
        nlinarith [mul_neg_iff.mp this]
      · left; intro s hs
        obtain ⟨hs1, hcT⟩ := key s hs
        have hTn : Tχ chi12 M s < 0 := by nlinarith
        have := hA s hs1; rw [hfac s hs.1] at this
        by_contra h; push Not at h; nlinarith
    · rcases hA with hA | hA
      · left; intro s hs
        obtain ⟨hs1, hcT⟩ := key s hs
        have hTp : 0 < Tχ chi12 M s := by nlinarith
        have := hA s hs1; rw [hfac s hs.1] at this
        by_contra h; push Not at h; nlinarith
      · right; intro s hs
        obtain ⟨hs1, hcT⟩ := key s hs
        have hTp : 0 < Tχ chi12 M s := by nlinarith
        have := hA s hs1; rw [hfac s hs.1] at this
        by_contra h; push Not at h; nlinarith
  · intro hg
    obtain ⟨ε, hε, hS⟩ := hexp hg
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    have key : ∀ s ∈ Set.Ioo 0 (min ε δ), S a12 s < 0 ∧ 0 < c12 M * Tχ chi12 M s := fun s hs =>
      ⟨hS s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩,
        hT s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩⟩
    rcases lt_or_gt_of_ne (c12_ne_zero M hM) with hc | hc
    · right; intro s hs
      obtain ⟨h1, h2⟩ := key s hs
      have hTn : Tχ chi12 M s < 0 := by nlinarith
      rw [hfac s hs.1]; nlinarith
    · left; intro s hs
      obtain ⟨h1, h2⟩ := key s hs
      have hTp : 0 < Tχ chi12 M s := by nlinarith
      rw [hfac s hs.1]; nlinarith

/-- **The sign under GRH(χ₁₂)**: `A12_M` has the sign of `-c_M` near `0`. -/
theorem TW12_sign {GRH12 : Prop}
    (hexp : GRH12 → ∃ ε > 0, ∀ s ∈ Set.Ioo 0 ε, S a12 s < 0) (hg : GRH12)
    (M : ℕ) (hM : M ≠ 0) :
    ∃ ε > 0, ∀ s ∈ Set.Ioo 0 ε, c12 M * A12 M s < 0 := by
  obtain ⟨δ, hδ, hT⟩ := T12_sign M hM
  obtain ⟨ε, hε, hS⟩ := hexp hg
  refine ⟨min ε δ, lt_min hε hδ, fun s hs => ?_⟩
  have h1 := hS s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have h2 := hT s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  rw [show A12 M s = S a12 s * Tχ chi12 M s from twist_factor_chi12 M hs.1]
  nlinarith

end RieszSignLaws
