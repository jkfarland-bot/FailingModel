module

public import Failing.Ford.Main

@[expose] public section

/-!
# Ford's open case `α + ν > 1`: the positive theorem

Ford (2004) asked whether a level of distribution `R(ν)` together with Hooley's averaged parity
condition `H(α)` at a level `α > 1 - ν` forces Bombieri's asymptotic sieve. With `c_n = a_n - 1`,
we prove `∑_{n ≤ x} c_n Λ_k(n) = O(x (log x)^{k-2})` for every `k ≥ 1`, i.e.
`∑ a_n Λ_k(n) = ∑ Λ_k(n) + O(x (log x)^{k-2})`.

Hypotheses are stated for `c` (`|c| ≤ 1`, i.e. `0 ≤ a ≤ 2`):
* `LevelR c ν`: `∑_{d ≤ t^ν} |∑_{n ≤ t, d | n} c_n| ≪_B t / (log t)^B`;
* `HooleyH c α`: `∑_{d ≤ t^α} |∑_{n ≤ t, d | n} μ(n) c_n| ≪_B t / (log t)^B`.
-/

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- Level of distribution `R(ν)` for `c`. -/
def LevelR (c : ℕ → ℝ) (ν : ℝ) : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
    ∑ d ∈ Ioc 0 ⌊(t : ℝ) ^ ν⌋₊, |Hs c d t| ≤ C * t / Real.log t ^ B

/-- Hooley's condition `H(α)` for `c`. -/
def HooleyH (c : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
    ∑ d ∈ Ioc 0 ⌊(t : ℝ) ^ α⌋₊, |Hs (gmu c) d t| ≤ C * t / Real.log t ^ B

theorem eventually_logpow_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * (1 + Real.log x) ^ a ≤ x ^ ε := by
  have h := isLittleO_log_rpow_rpow_atTop (a : ℝ) hε
  have hM : 0 ≤ |K| * 2 ^ a := by positivity
  have hc : (0 : ℝ) < 1 / (|K| * 2 ^ a + 1) := by positivity
  filter_upwards [h.def hc, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hl : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hxe' : 0 ≤ x ^ ε := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ Real.log x) a), abs_of_nonneg hxe'] at hx
  have h1 : (1 + Real.log x) ^ a ≤ 2 ^ a * Real.log x ^ a := by
    rw [← mul_pow]; gcongr; linarith
  calc K * (1 + Real.log x) ^ a ≤ |K| * (2 ^ a * Real.log x ^ a) :=
        mul_le_mul (le_abs_self K) h1 (by positivity) (abs_nonneg K)
    _ ≤ |K| * (2 ^ a * (1 / (|K| * 2 ^ a + 1) * x ^ ε)) := by gcongr
    _ = (|K| * 2 ^ a / (|K| * 2 ^ a + 1)) * x ^ ε := by ring
    _ ≤ 1 * x ^ ε := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = x ^ ε := one_mul _

theorem eventually_nat {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) :
    ∀ᶠ x : ℕ in atTop, p (x : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

theorem pieceC (k : ℕ) (L Lm xr Z ν' CH AH K3 S1 WD H M0 N Blk : ℝ)
    (hL1 : 1 ≤ L) (hLm : Lm = 1 + L) (hx : 0 ≤ xr) (hZ : Z = xr * Lm ^ k / Lm ^ 2) (hν' : 0 < ν')
    (hK3 : K3 = 4 * |CH| * (4 / ν') ^ 5)
    (hS1 : S1 ≤ |CH| * xr / L ^ 5) (hWD0 : 0 ≤ WD) (hWD : WD ≤ xr / Lm ^ 3)
    (hH0 : 0 ≤ H) (hH : H ≤ Lm) (hM00 : 0 ≤ M0) (hM0 : M0 * Lm ^ 2 ≤ xr)
    (hBlk : Blk ≤ N * (AH * xr)) (hN0 : 0 ≤ N) (hN : N ≤ 4 * Lm ^ 3) (hAH0 : 0 ≤ AH)
    (hAH : AH ≤ |CH| * (4 / ν') ^ 5 / Lm ^ 5) :
    L ^ k * (S1 + (WD + WD * H + M0 + Blk)) ≤ (32 * |CH| + 3 + K3) * Z := by
  have hLm1 : 1 ≤ Lm := by linarith
  have hLm0 : 0 < Lm := by linarith
  have hL0 : 0 < L := by linarith
  have hLk : L ^ k ≤ Lm ^ k := pow_le_pow_left₀ hL0.le (by linarith) k
  have hLk0 : 0 ≤ L ^ k := by positivity
  have hZ' : Z = Lm ^ k * (xr / Lm ^ 2) := by rw [hZ]; ring
  have hc1 : L ^ k * S1 ≤ 32 * |CH| * Z := by
    have h1 : Lm ^ 5 ≤ 32 * L ^ 5 := by
      calc Lm ^ 5 ≤ (2 * L) ^ 5 := pow_le_pow_left₀ hLm0.le (by linarith) 5
        _ = 32 * L ^ 5 := by ring
    have hLinv : 1 / L ^ 5 ≤ 32 / Lm ^ 5 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h32 : (32 : ℝ) / Lm ^ 5 ≤ 32 / Lm ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hLm1 (by norm_num))
    have hA0 : 0 ≤ |CH| * xr := by positivity
    calc L ^ k * S1 ≤ L ^ k * (|CH| * xr / L ^ 5) := mul_le_mul_of_nonneg_left hS1 hLk0
      _ = L ^ k * (|CH| * xr) * (1 / L ^ 5) := by ring
      _ ≤ Lm ^ k * (|CH| * xr) * (32 / Lm ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hLk hA0) hLinv (by positivity) (by positivity)
      _ ≤ Lm ^ k * (|CH| * xr) * (32 / Lm ^ 2) := mul_le_mul_of_nonneg_left h32 (by positivity)
      _ = 32 * |CH| * Z := by rw [hZ']; ring
  have hc2 : L ^ k * (WD + WD * H) ≤ 2 * Z := by
    have h1 : WD + WD * H ≤ (xr / Lm ^ 3) * (2 * Lm) := by
      have : WD + WD * H ≤ WD * (2 * Lm) := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right hWD (by positivity))
    have h0 : 0 ≤ WD + WD * H := by positivity
    calc L ^ k * (WD + WD * H) ≤ Lm ^ k * ((xr / Lm ^ 3) * (2 * Lm)) :=
          mul_le_mul hLk h1 h0 (by positivity)
      _ = 2 * Z := by rw [hZ']; field_simp
  have hc3 : L ^ k * M0 ≤ Z := by
    have : M0 ≤ xr / Lm ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hM0
    rw [hZ']; exact mul_le_mul hLk this hM00 (by positivity)
  have hc4 : L ^ k * Blk ≤ K3 * Z := by
    have h1 : Blk ≤ 4 * Lm ^ 3 * (|CH| * (4 / ν') ^ 5 / Lm ^ 5 * xr) :=
      hBlk.trans (mul_le_mul hN (mul_le_mul_of_nonneg_right hAH hx) (by positivity) (by positivity))
    calc L ^ k * Blk ≤ Lm ^ k * (4 * Lm ^ 3 * (|CH| * (4 / ν') ^ 5 / Lm ^ 5 * xr)) := by
          rcases le_total 0 Blk with hb | hb
          · exact mul_le_mul hLk h1 hb (by positivity)
          · exact (mul_nonpos_of_nonneg_of_nonpos hLk0 hb).trans (by positivity)
      _ = K3 * Z := by rw [hZ', hK3]; field_simp
  have e : L ^ k * (S1 + (WD + WD * H + M0 + Blk)) =
      L ^ k * S1 + L ^ k * (WD + WD * H) + L ^ k * M0 + L ^ k * Blk := by ring
  rw [e]
  linarith [hc1, hc2, hc3, hc4]

set_option maxHeartbeats 20000000 in
/-- **Ford's open case.** If `R(ν)` and `H(α)` hold with `α + ν > 1`, then for every `k ≥ 1`
`∑_{n ≤ x} c_n Λ_k(n) = O(x (log x)^{k-2})`. -/
theorem ford_positive (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (ν α : ℝ) (hν : ν ≤ 1) (hα : α ≤ 1)
    (hαν : 1 < α + ν) (hR : LevelR c ν) (hH : HooleyH c α) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      |∑ n ∈ Ioc 0 x, c n * LK k n| ≤ C * x * (1 + Real.log x) ^ k / (1 + Real.log x) ^ 2 := by
  set δ := (α + ν - 1) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ν' := ν - 2 * δ with hν'
  set θ := 1 - δ with hθ
  have hν'0 : 0 < ν' := by rw [hν', hδ]; linarith
  have hν'1 : ν' < 1 := by rw [hν']; linarith
  have hθ0 : 0 < θ := by rw [hθ, hδ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hν0 : 0 ≤ ν := by linarith
  obtain ⟨CR, tR, hRb⟩ := hR (3 * k + 20)
  obtain ⟨CH, tH, hHb⟩ := hH 5
  set BR := 3 * k + 20
  -- constants
  set K1 : ℝ := (∑ j ∈ Ico 1 k, (k.choose j : ℝ) * j * 7 ^ k) * Kpp
  set K2 : ℝ := 8 * |CR| * (2 / θ) ^ BR
  set K3 : ℝ := 4 * |CH| * (4 / ν') ^ 5
  refine ⟨|K1| + 1 + (k + 1) * (K2 + 1) + 1 + 32 * |CH| + 3 + K3, ?_⟩
  -- eventual facts
  have ev := (eventually_nat (eventually_ge_atTop (3 : ℝ))).and <|
    (eventually_nat (eventually_logpow_le 0 (by positivity : 0 < 2 * δ) 4)).and <|
    (eventually_nat (eventually_logpow_le (2 * k + 12) hδ0 4)).and <|
    (eventually_nat (eventually_logpow_le 2 hδ0 k)).and <|
    (eventually_nat (eventually_logpow_le 2 hν'0 2)).and <|
    (eventually_nat (eventually_logpow_le 0 (by positivity : 0 < ν' / 2) 2)).and <|
    (eventually_nat (eventually_logpow_le 3 (by linarith : 0 < 1 - ν') 5)).and <|
    (eventually_nat (eventually_logpow_le 0 hθ0 tR)).and <|
    (eventually_nat (eventually_logpow_le 0 (by positivity : 0 < ν' / 2) tH)).and
    (eventually_nat (eventually_logpow_le 3 (by norm_num : (0 : ℝ) < 1 / 2) 4))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp ev
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hx0 x hx
  simp only [pow_zero, mul_one] at e2 e6 e8 e9
  -- basic sizes
  set xr : ℝ := (x : ℝ) with hxr
  have hx0' : 0 < xr := by linarith
  have hxr1 : 1 ≤ xr := by linarith
  set L := Real.log xr with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hx0']
    linarith [Real.exp_one_lt_d9]
  set Lm := 1 + L with hLm
  have hLm1 : 1 ≤ Lm := by linarith
  have hLm0 : 0 < Lm := by linarith
  have hLmL : Lm ≤ 2 * L := by linarith
  have hLLm : L ≤ Lm := by linarith
  have hrpow : ∀ a b : ℝ, xr ^ (a + b) = xr ^ a * xr ^ b := fun a b => Real.rpow_add hx0' a b
  have hpos : ∀ a : ℝ, 0 < xr ^ a := fun a => Real.rpow_pos_of_pos hx0' a
  -- the cut `D`
  set y := xr ^ ν' with hy
  have hy2 : 2 ≤ y := by nlinarith [pow_le_pow_left₀ zero_le_one hLm1 2]
  set D := ⌊y⌋₊ with hD
  have hDle : (D : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hDge : y / 2 ≤ D := by have := Nat.sub_one_lt_floor y; linarith
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hyx : y ≤ xr := by
    have := Real.rpow_le_rpow_of_exponent_le hxr1 hν'1.le
    rwa [Real.rpow_one] at this
  have hDx : D ≤ x := by
    have : (D : ℝ) ≤ x := hDle.trans hyx
    exact_mod_cast this
  have hysq : xr ^ (ν' / 2) ≤ (D : ℝ) := by
    have : y = xr ^ (ν' / 2) * xr ^ (ν' / 2) := by rw [hy, ← hrpow]; ring_nf
    nlinarith [hpos (ν' / 2)]
  have hD0 : (0 : ℝ) < D := by linarith [hpos (ν' / 2)]
  have hlogD : ν' / 2 * L ≤ Real.log D := by
    rw [hL, ← Real.log_rpow hx0']
    exact Real.log_le_log (hpos _) hysq
  -- `x^{1-ν'} = x / y`
  have hxy : xr ^ (1 - ν') * y = xr := by
    show xr ^ (1 - ν') * xr ^ ν' = xr
    rw [← hrpow]; simp
  set M0 := x / D with hM0
  have hM0le : (M0 : ℝ) ≤ 2 * xr ^ (1 - ν') := by
    have h1 : (M0 : ℝ) ≤ xr / D := Nat.cast_div_le
    have h2 : xr / D ≤ xr / (y / 2) := div_le_div_of_nonneg_left hx0'.le (by positivity) hDge
    have h3 : xr / (y / 2) = 2 * xr ^ (1 - ν') := by
      have hy0 : y ≠ 0 := by linarith
      have : xr / (y / 2) = 2 * (xr ^ (1 - ν') * y) / y := by rw [hxy]; ring
      rw [this]; field_simp
    linarith
  have hM0ge : xr ^ (1 - ν') - 1 ≤ M0 := by
    have h1 : xr / D - 1 < M0 := by
      have := Nat.lt_div_mul_add (a := x) (b := D) hD1
      have h' : (x : ℝ) < (M0 : ℝ) * D + D := by exact_mod_cast this
      rw [div_sub_one hD0.ne', div_lt_iff₀ hD0]; linarith
    have h2 : xr ^ (1 - ν') ≤ xr / D := by
      rw [le_div_iff₀ hD0]
      calc xr ^ (1 - ν') * D ≤ xr ^ (1 - ν') * y := by gcongr
        _ = xr := hxy
    linarith
  -- `E`
  set E := ⌈Lm ^ (k + 6)⌉₊ with hE
  have hEge : Lm ^ (k + 6) ≤ E := Nat.le_ceil _
  have hEle : (E : ℝ) ≤ 2 * Lm ^ (k + 6) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Lm ^ (k + 6) by positivity)
    have : 1 ≤ Lm ^ (k + 6) := one_le_pow₀ hLm1
    linarith
  have hE1 : 1 ≤ E := by
    have : (1 : ℝ) ≤ E := (one_le_pow₀ hLm1).trans hEge
    exact_mod_cast this
  have hE0 : (0 : ℝ) < E := by linarith [one_le_pow₀ (n := k + 6) hLm1]
  -- `T1`
  set T1 := ⌊xr ^ θ⌋₊ with hT1
  have hT1x : T1 < x := by
    have h1 : (T1 : ℝ) ≤ xr ^ θ := Nat.floor_le (hpos θ).le
    have h2 : xr ^ θ < xr := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < xr) hθ1
      rwa [Real.rpow_one] at this
    have : (T1 : ℝ) < x := by linarith
    exact_mod_cast this
  -- `W`
  set P := ⌈Lm ^ 3⌉₊ with hP
  have hPge : Lm ^ 3 ≤ P := Nat.le_ceil _
  have hPle : (P : ℝ) ≤ Lm ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ P := (one_le_pow₀ hLm1).trans hPge
    exact_mod_cast this
  have h2P : 2 * P ≤ M0 := by
    have : (2 * P : ℝ) ≤ M0 := by
      have := one_le_pow₀ (n := 3) hLm1
      nlinarith
    exact_mod_cast this
  set W := M0 / P with hW
  have hW1 : 1 ≤ W := by
    rw [hW, Nat.le_div_iff_mul_le (by omega)]; omega
  set N := M0 / W with hN
  have hN : N ≤ 2 * P := by
    have h1 : N * W ≤ M0 := Nat.div_mul_le_self M0 W
    have h2 : M0 < W * P + P := Nat.lt_div_mul_add (a := M0) (b := P) (by omega)
    have h3 : M0 ≤ (2 * P) * W := by
      have hu : 2 * P * W = 2 * (W * P) := by ring
      rw [hu]
      generalize W * P = u at h2 ⊢
      omega
    exact Nat.le_of_mul_le_mul_right (h1.trans h3) (by omega)
  have hNr : (N : ℝ) ≤ 4 * Lm ^ 3 := by
    have : (N : ℝ) ≤ 2 * P := by exact_mod_cast hN
    have := one_le_pow₀ (n := 3) hLm1
    linarith
  have hWD : (W : ℝ) * D ≤ xr / Lm ^ 3 := by
    have h1 : W * P ≤ M0 := Nat.div_mul_le_self M0 P
    have h2 : M0 * D ≤ x := Nat.div_mul_le_self x D
    have h3 : W * D * P ≤ x := by nlinarith
    have h4 : (W : ℝ) * D * P ≤ xr := by rw [hxr]; exact_mod_cast h3
    rw [le_div_iff₀ (by positivity)]
    calc (W : ℝ) * D * Lm ^ 3 ≤ W * D * P := by gcongr
      _ ≤ xr := h4
  -- the decomposition
  rw [decomp c k x D hDx]
  set AR : ℝ := |CR| / (θ * L) ^ BR with hAR
  have hAR0 : 0 ≤ AR := by positivity
  have hRt : ∀ t ∈ Ioc T1 x, ∑ q ∈ Ioc 0 (D * E ^ 2), |Hs c q t| ≤ AR * t := by
    intro t ht
    have htT : xr ^ θ < t := Nat.lt_of_floor_lt (mem_Ioc.mp ht).1
    have ht0 : (0 : ℝ) < t := lt_trans (hpos θ) htT
    have htR : tR ≤ t := by
      have : (tR : ℝ) ≤ t := by linarith
      exact_mod_cast this
    have hlt : θ * L ≤ Real.log t := by
      rw [hL, ← Real.log_rpow hx0']; exact Real.log_le_log (hpos θ) htT.le
    have hθL : 0 < θ * L := by positivity
    have hsub : D * E ^ 2 ≤ ⌊(t : ℝ) ^ ν⌋₊ := by
      apply Nat.le_floor
      push_cast
      have hE2 : (E : ℝ) ^ 2 ≤ xr ^ δ := by
        have : (E : ℝ) ^ 2 ≤ (2 * Lm ^ (k + 6)) ^ 2 := by gcongr
        have h' : (2 * Lm ^ (k + 6)) ^ 2 = 4 * Lm ^ (2 * k + 12) := by ring
        linarith
      have h1 : (D : ℝ) * E ^ 2 ≤ y * xr ^ δ := mul_le_mul hDle hE2 (by positivity) (by linarith)
      have h2 : y * xr ^ δ = xr ^ (ν - δ) := by rw [hy, ← hrpow, hν']; ring_nf
      have h3 : xr ^ (ν - δ) ≤ xr ^ (θ * ν) := by
        apply Real.rpow_le_rpow_of_exponent_le hxr1
        rw [hθ]; nlinarith
      have h4 : xr ^ (θ * ν) ≤ (t : ℝ) ^ ν := by
        rw [Real.rpow_mul hx0'.le]
        exact Real.rpow_le_rpow (hpos θ).le htT.le hν0
      linarith
    calc ∑ q ∈ Ioc 0 (D * E ^ 2), |Hs c q t| ≤ ∑ q ∈ Ioc 0 ⌊(t : ℝ) ^ ν⌋₊, |Hs c q t| :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hsub) (fun _ _ _ => abs_nonneg _)
      _ ≤ CR * t / Real.log t ^ BR := hRb t htR
      _ ≤ |CR| * t / (θ * L) ^ BR := by
          have : CR * t ≤ |CR| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
          calc CR * t / Real.log t ^ BR ≤ |CR| * t / Real.log t ^ BR := by gcongr
            _ ≤ |CR| * t / (θ * L) ^ BR := by gcongr
      _ = AR * t := by rw [hAR]; ring
  have hTI := typeI_part c hc k x D E T1 hk hD1 hDx hE1 hT1x AR hAR0 hRt
  have hTT := tail_bound c hc k x D W hD1 hW1
  -- Hooley at `x`
  have hH1 : ∑ j ∈ Ioc 0 M0, |Hs (gmu c) j x| ≤ |CH| * xr / L ^ 5 := by
    have hsub : M0 ≤ ⌊xr ^ α⌋₊ := by
      apply Nat.le_floor
      have : xr ^ α = xr ^ (1 - ν') * xr ^ (2 * δ) := by
        rw [← hrpow, hν', hδ]; ring_nf
      rw [this]; nlinarith [hpos (1 - ν')]
    have hxt : tH ≤ x := by
      have h1 : xr ^ (ν' / 2) ≤ xr := by
        have := Real.rpow_le_rpow_of_exponent_le hxr1 (show ν' / 2 ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
      have : (tH : ℝ) ≤ x := by linarith
      exact_mod_cast this
    calc ∑ j ∈ Ioc 0 M0, |Hs (gmu c) j x| ≤ ∑ j ∈ Ioc 0 ⌊xr ^ α⌋₊, |Hs (gmu c) j x| :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hsub) (fun _ _ _ => abs_nonneg _)
      _ ≤ CH * x / Real.log x ^ 5 := hHb x hxt
      _ ≤ |CH| * xr / L ^ 5 := by gcongr; exact le_abs_self _
  -- the blocks
  set AH : ℝ := |CH| / (ν' / 2 * L) ^ 5 with hAH
  have hblock : ∀ i ∈ Ioc 0 N,
      ∑ m ∈ Ico (i * W) ((i + 1) * W), |Hs (gmu c) m (i * W * D)| ≤ AH * xr := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ioc.mp hi).1
    have hiN : i ≤ N := (mem_Ioc.mp hi).2
    set Y := i * W * D with hY
    have hYx : Y ≤ x := by
      have h1 : i * W ≤ M0 := (Nat.mul_le_mul_right W hiN).trans (Nat.div_mul_le_self M0 W)
      have h2 : M0 * D ≤ x := Nat.div_mul_le_self x D
      calc Y = i * W * D := rfl
        _ ≤ M0 * D := Nat.mul_le_mul_right D h1
        _ ≤ x := h2
    have hDY : D ≤ Y := by
      have : 1 ≤ i * W := Nat.mul_le_mul hi1 hW1
      calc D = 1 * D := (one_mul D).symm
        _ ≤ i * W * D := Nat.mul_le_mul_right D this
    have hYr : (D : ℝ) ≤ Y := by exact_mod_cast hDY
    have hY0 : (0 : ℝ) < Y := by linarith
    have hYxr : (Y : ℝ) ≤ xr := by rw [hxr]; exact_mod_cast hYx
    have hYt : tH ≤ Y := by
      have : (tH : ℝ) ≤ Y := by linarith
      exact_mod_cast this
    have hsub : Ico (i * W) ((i + 1) * W) ⊆ Ioc 0 ⌊(Y : ℝ) ^ α⌋₊ := by
      have hkey : (2 * (i * W) : ℝ) ≤ (Y : ℝ) ^ α := by
        have hp : (Y : ℝ) ^ (1 - α) ≤ xr ^ (1 - α) :=
          Real.rpow_le_rpow hY0.le hYxr (by linarith)
        have hx2 : xr ^ (ν') = xr ^ (1 - α) * xr ^ (2 * δ) := by
          rw [← hrpow, hν', hδ]; ring_nf
        have hpD : 2 * (Y : ℝ) ^ (1 - α) ≤ D := by
          nlinarith [hpos (1 - α), hpos (2 * δ)]
        have hsplit : (Y : ℝ) = (Y : ℝ) ^ (1 - α) * (Y : ℝ) ^ α := by
          rw [← Real.rpow_add hY0]; simp
        have hYeq : (Y : ℝ) = (i * W : ℕ) * D := by rw [hY]; push_cast; ring
        have h1 : 2 * (Y : ℝ) ≤ D * (Y : ℝ) ^ α := by
          calc 2 * (Y : ℝ) = 2 * (Y : ℝ) ^ (1 - α) * (Y : ℝ) ^ α := by rw [mul_assoc, ← hsplit]
            _ ≤ D * (Y : ℝ) ^ α := by gcongr
        rw [hYeq] at h1
        have : (2 * (i * W : ℕ) : ℝ) * D ≤ (Y : ℝ) ^ α * D := by
          rw [hYeq]; nlinarith
        have h3 := le_of_mul_le_mul_right this hD0
        push_cast at h3 ⊢; linarith
      intro m hm
      simp only [mem_Ico, mem_Ioc] at hm ⊢
      refine ⟨lt_of_lt_of_le (Nat.mul_pos hi1 hW1) hm.1, ?_⟩
      have hm2 : m + 1 ≤ 2 * (i * W) := by
        have : (i + 1) * W ≤ 2 * (i * W) := by nlinarith
        omega
      have : m + 1 ≤ ⌊(Y : ℝ) ^ α⌋₊ + 1 := by
        have : 2 * (i * W) ≤ ⌊(Y : ℝ) ^ α⌋₊ := Nat.le_floor (by exact_mod_cast hkey)
        omega
      omega
    have hlogY : ν' / 2 * L ≤ Real.log Y := hlogD.trans (Real.log_le_log hD0 hYr)
    calc ∑ m ∈ Ico (i * W) ((i + 1) * W), |Hs (gmu c) m Y|
        ≤ ∑ m ∈ Ioc 0 ⌊(Y : ℝ) ^ α⌋₊, |Hs (gmu c) m Y| :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ CH * Y / Real.log Y ^ 5 := hHb Y hYt
      _ ≤ |CH| * Y / (ν' / 2 * L) ^ 5 := by
          gcongr
          · exact le_abs_self _
      _ ≤ |CH| * xr / (ν' / 2 * L) ^ 5 := by gcongr
      _ = AH * xr := by rw [hAH]; ring
  have hblocks : ∑ i ∈ Ioc 0 N, ∑ m ∈ Ico (i * W) ((i + 1) * W), |Hs (gmu c) m (i * W * D)| ≤
      N * (AH * xr) := by
    refine (sum_le_sum hblock).trans ?_
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  -- the non-squarefree part
  have hNS : |∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), c n * LK k n| ≤
      K1 * xr * Lm ^ (k - 2) + L ^ k * ((Nat.sqrt x : ℝ) * (Nat.log 2 x + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (nonsqf_mass_le k hk x)
    refine sum_le_sum fun n _ => ?_
    rw [abs_mul, abs_of_nonneg (LK_nonneg k n)]
    exact mul_le_of_le_one_left (LK_nonneg k n) (hc n)
  -- final arithmetic
  set Z := xr * Lm ^ k / Lm ^ 2 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hLk : L ^ k ≤ Lm ^ k := pow_le_pow_left₀ (by linarith) hLLm k
  have hLk1 : L ^ (k - 1) ≤ Lm ^ (k - 1) := pow_le_pow_left₀ (by linarith) hLLm _
  have hLmk : Lm ^ k = Lm ^ (k - 1) * Lm := by
    rw [← pow_succ]; congr 1; omega
  -- piece A
  have hA : K1 * xr * Lm ^ (k - 2) + L ^ k * ((Nat.sqrt x : ℝ) * (Nat.log 2 x + 1)) ≤ (|K1| + 1) * Z := by
    have hA1 : K1 * xr * Lm ^ (k - 2) ≤ |K1| * Z := by
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have : k = 1 := by omega
        have hK : K1 = 0 := by simp [K1, this]
        rw [hK]; simp
      · have : Lm ^ k = Lm ^ (k - 2) * Lm ^ 2 := by rw [← pow_add]; congr 1; omega
        have hZ' : Z = xr * Lm ^ (k - 2) := by rw [hZ, this]; field_simp
        rw [hZ']
        have := le_abs_self K1
        have : 0 ≤ xr * Lm ^ (k - 2) := by positivity
        nlinarith
    have hlog2 : (Nat.log 2 x : ℝ) ≤ 2 * L := by
      have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 : ℝ)) ^ Nat.log 2 x ≤ xr := by rw [hxr]; exact_mod_cast h1
      have h3 : (Nat.log 2 x : ℝ) * Real.log 2 ≤ L := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
      have h4 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hsq : (Nat.sqrt x : ℝ) ≤ xr ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [hxr]; exact_mod_cast Nat.sqrt_le' x)
    have hsq2 : xr ^ ((1 : ℝ) / 2) * xr ^ ((1 : ℝ) / 2) = xr := by rw [← hrpow]; norm_num
    have hA2 : L ^ k * ((Nat.sqrt x : ℝ) * (Nat.log 2 x + 1)) ≤ Z := by
      have h1 : (Nat.log 2 x : ℝ) + 1 ≤ 2 * Lm := by linarith
      have h2 : L ^ k * ((Nat.sqrt x : ℝ) * (Nat.log 2 x + 1)) ≤ Lm ^ k * (xr ^ ((1 : ℝ) / 2) * (2 * Lm)) := by
        gcongr
      refine h2.trans ?_
      rw [hZ, le_div_iff₀ (by positivity)]
      -- `Lm^k √x 2Lm Lm² ≤ x Lm^k` from `2 Lm³ ≤ √x` (e10 gives `4Lm³ ≤ √x`)
      have h3 : 2 * Lm ^ 3 ≤ xr ^ ((1 : ℝ) / 2) := by linarith [pow_pos hLm0 3]
      have h4 : xr ^ ((1 : ℝ) / 2) * (2 * Lm ^ 3) ≤ xr :=
        (mul_le_mul_of_nonneg_left h3 (hpos _).le).trans hsq2.le
      have h5 : 0 ≤ Lm ^ k := by positivity
      calc Lm ^ k * (xr ^ ((1 : ℝ) / 2) * (2 * Lm)) * Lm ^ 2
          = Lm ^ k * (xr ^ ((1 : ℝ) / 2) * (2 * Lm ^ 3)) := by ring
        _ ≤ Lm ^ k * xr := by gcongr
        _ = xr * Lm ^ k := by ring
    linarith
  -- piece B
  set Q := (E : ℝ) ^ 3 * AR + (1 + Real.log x) ^ 5 / E with hQ
  have hQb : Q ≤ (K2 + 1) / Lm ^ 2 := by
    have hθL : θ * Lm / 2 ≤ θ * L := by nlinarith
    have hE3 : (E : ℝ) ^ 3 ≤ 8 * Lm ^ (3 * k + 18) := by
      calc (E : ℝ) ^ 3 ≤ (2 * Lm ^ (k + 6)) ^ 3 := by gcongr
        _ = 8 * Lm ^ (3 * k + 18) := by ring
    have hARb : AR ≤ |CR| * (2 / θ) ^ BR / Lm ^ BR := by
      calc AR = |CR| / (θ * L) ^ BR := hAR
        _ ≤ |CR| / (θ * Lm / 2) ^ BR := by gcongr
        _ = |CR| * (2 / θ) ^ BR / Lm ^ BR := by
            rw [div_pow, div_pow, mul_pow]; field_simp
    have h1 : (E : ℝ) ^ 3 * AR ≤ K2 / Lm ^ 2 := by
      calc (E : ℝ) ^ 3 * AR ≤ 8 * Lm ^ (3 * k + 18) * (|CR| * (2 / θ) ^ BR / Lm ^ BR) :=
            mul_le_mul hE3 hARb hAR0 (by positivity)
        _ = K2 / Lm ^ 2 := by
            have : Lm ^ BR = Lm ^ (3 * k + 18) * Lm ^ 2 := by rw [← pow_add]
            rw [this]; field_simp; rfl
    have h2 : (1 + Real.log x) ^ 5 / E ≤ 1 / Lm ^ 2 := by
      rw [div_le_div_iff₀ hE0 (by positivity), one_mul]
      calc Lm ^ 5 * Lm ^ 2 = Lm ^ 7 := by ring
        _ ≤ Lm ^ (k + 6) := pow_le_pow_right₀ hLm1 (by omega)
        _ ≤ E := hEge
    have : (K2 + 1) / Lm ^ 2 = K2 / Lm ^ 2 + 1 / Lm ^ 2 := by ring
    rw [this]; linarith
  have hQ0 : 0 ≤ Q := by positivity
  have hB : Real.log x ^ k * (x * Q) + k * Real.log x ^ (k - 1) * (T1 * (1 + Real.log x) + x * Q) ≤
      ((k + 1) * (K2 + 1) + 1) * Z := by
    have hK2 : 0 ≤ K2 + 1 := by positivity
    have hxQ : xr * Q ≤ (K2 + 1) * (xr / Lm ^ 2) := by
      calc xr * Q ≤ xr * ((K2 + 1) / Lm ^ 2) := by gcongr
        _ = _ := by ring
    have hb1 : L ^ k * (xr * Q) ≤ (K2 + 1) * Z := by
      calc L ^ k * (xr * Q) ≤ Lm ^ k * ((K2 + 1) * (xr / Lm ^ 2)) := by gcongr
        _ = _ := by rw [hZ]; ring
    have hb2 : k * L ^ (k - 1) * (xr * Q) ≤ k * ((K2 + 1) * Z) := by
      calc k * L ^ (k - 1) * (xr * Q) ≤ k * Lm ^ (k - 1) * ((K2 + 1) * (xr / Lm ^ 2)) := by gcongr
        _ ≤ k * Lm ^ k * ((K2 + 1) * (xr / Lm ^ 2)) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hLm1 (Nat.sub_le k 1)) (Nat.cast_nonneg k)) (by positivity)
        _ = k * ((K2 + 1) * Z) := by rw [hZ]; ring
    have hb3 : k * L ^ (k - 1) * (T1 * Lm) ≤ Z := by
      have hT : (T1 : ℝ) ≤ xr ^ θ := Nat.floor_le (hpos θ).le
      have hxs : xr ^ θ * xr ^ δ = xr := by rw [← hrpow, hθ]; simp
      calc k * L ^ (k - 1) * (T1 * Lm) ≤ k * Lm ^ (k - 1) * (xr ^ θ * Lm) := by gcongr
        _ = k * Lm ^ k * xr ^ θ := by rw [hLmk]; ring
        _ ≤ Z := by
            rw [hZ, le_div_iff₀ (by positivity)]
            calc k * Lm ^ k * xr ^ θ * Lm ^ 2 = Lm ^ k * (xr ^ θ * (k * Lm ^ 2)) := by ring
              _ ≤ Lm ^ k * (xr ^ θ * xr ^ δ) := by gcongr
              _ = xr * Lm ^ k := by rw [hxs]; ring
    have : Real.log x ^ k * (x * Q) + k * Real.log x ^ (k - 1) * (T1 * (1 + Real.log x) + x * Q) =
        L ^ k * (xr * Q) + k * L ^ (k - 1) * (T1 * Lm) + k * L ^ (k - 1) * (xr * Q) := by ring
    rw [this]
    have e : ((k : ℝ) + 1) * (K2 + 1) * Z + Z = (K2 + 1) * Z + k * ((K2 + 1) * Z) + Z := by ring
    rw [add_mul, one_mul, e]
    linarith
  -- piece C
  have hAHb : AH ≤ |CH| * (4 / ν') ^ 5 / Lm ^ 5 := by
    have hle : ν' * Lm / 4 ≤ ν' / 2 * L := by
      have := mul_le_mul_of_nonneg_left hLmL hν'0.le
      linarith
    have hp : 0 < ν' * Lm / 4 := by positivity
    calc AH = |CH| / (ν' / 2 * L) ^ 5 := hAH
      _ ≤ |CH| / (ν' * Lm / 4) ^ 5 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hp 5) (pow_le_pow_left₀ hp.le hle 5)
      _ = |CH| * (4 / ν') ^ 5 / Lm ^ 5 := by
          rw [div_pow, div_pow, mul_pow]; field_simp
  have hsum1 : ∑ m ∈ Ioc 0 (x / D), (1 : ℝ) / m ≤ Lm := by
    refine (sum_inv_le _).trans ?_
    have hle : ((x / D : ℕ) : ℝ) ≤ xr := by rw [hxr]; exact_mod_cast Nat.div_le_self x D
    rcases Nat.eq_zero_or_pos (x / D) with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero, add_zero]; linarith
    · have h0 : (0 : ℝ) < ((x / D : ℕ) : ℝ) := by exact_mod_cast h
      have := Real.log_le_log h0 hle
      linarith
  have hM0' : (M0 : ℝ) * Lm ^ 2 ≤ xr :=
    calc (M0 : ℝ) * Lm ^ 2 ≤ (2 * xr ^ (1 - ν')) * Lm ^ 2 :=
          mul_le_mul_of_nonneg_right hM0le (by positivity)
      _ = xr ^ (1 - ν') * (2 * Lm ^ 2) := by ring
      _ ≤ xr ^ (1 - ν') * y := mul_le_mul_of_nonneg_left e5 (hpos _).le
      _ = xr := hxy
  have hC := pieceC k L Lm xr Z ν' CH AH K3 _ ((W : ℝ) * D) _ (M0 : ℝ) (N : ℝ) _
    hL1 hLm (by positivity) hZ hν'0 rfl hH1 (by positivity) hWD
    (sum_nonneg fun _ _ => by positivity) hsum1 (Nat.cast_nonneg _) hM0' hblocks
    (Nat.cast_nonneg _) hNr (by positivity) hAHb
  -- combine
  have htot : |∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), c n * LK k n +
      (∑ d ∈ Ioc 0 D, (μ d : ℝ) *
          ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), sqfPart c n * Real.log ((n : ℝ) / d) ^ k +
        ∑ j ∈ Ioc 0 x, (μ j : ℝ) * Real.log j ^ k *
          ∑ d ∈ (Ioc 0 (x / j)).filter (fun d => D < d), gmu c (j * d))| ≤
      (|K1| + 1) * Z + ((k + 1) * (K2 + 1) + 1) * Z + (32 * |CH| + 3 + K3) * Z := by
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (∑ d ∈ Ioc 0 D, (μ d : ℝ) *
          ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), sqfPart c n * Real.log ((n : ℝ) / d) ^ k)
        (∑ j ∈ Ioc 0 x, (μ j : ℝ) * Real.log j ^ k *
          ∑ d ∈ (Ioc 0 (x / j)).filter (fun d => D < d), gmu c (j * d))
    linarith [hNS.trans hA, hTI.trans hB, hTT.trans hC]
  refine htot.trans (le_of_eq ?_)
  rw [hZ]; ring

end

end Failing.Ford
