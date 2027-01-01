/-
# Theorem C and Theorem C'(a) (note s.4)

Step 1 (`StepOne.lean`) shows that, under the prime-square input, `G_k ≥ 0` eventually leaves
the Abel sum `S` without zeros on some `(0, ε)`. Here:

* `S` is continuous on `(0, ∞)`, so it then has **constant sign** on `(0, ε)`;
* **Step 2** (Landau's theorem for the one-signed function `σ ↦ S(σ)` near `0`, with
  `L(σ, χ₋₄) > 0` for real `σ > 0`) turns constant sign into GRH(χ₋₄). Mathlib has no Landau
  theorem for Laplace/Mellin transforms, so Step 2 enters as the named hypothesis
  `LandauStep` (classical: Landau 1905; Hardy-Littlewood 1918).
* The prime-square input enters as the named hypothesis `NotSqrtSmall` (see `StepOne.lean`).

GRH for χ₋₄ is stated with Mathlib's own `DirichletCharacter.LFunction`.
-/
import RieszSignLaws.StepOne
import RieszSignLaws.Sign

open MeasureTheory Set Real Filter Topology

namespace RieszSignLaws

variable {a : ℕ → ℝ}

/-- The Abel sum is continuous on `(0, ∞)`. -/
theorem continuousOn_S (ha : AbsAbel a) : ContinuousOn (S a) (Ioi 0) := by
  refine continuousOn_of_locally_continuousOn fun x hx => ⟨Ioi (x / 2), isOpen_Ioi, ?_, ?_⟩
  · have : (0 : ℝ) < x := hx; show x / 2 < x; linarith
  · have hx2 : (0 : ℝ) < x / 2 := by have : (0 : ℝ) < x := hx; linarith
    refine ContinuousOn.mono ?_ inter_subset_right
    refine continuousOn_tsum (u := fun n => |a n| * Real.exp (-(x / 2 * n)))
      (fun n => by fun_prop) (ha _ hx2) fun n σ hσ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have : x / 2 < σ := hσ
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- "`S` has constant sign on `(0, ε)`." -/
def ConstSignNearZero (a : ℕ → ℝ) : Prop :=
  ∃ ε > 0, (∀ σ ∈ Ioo 0 ε, S a σ < 0) ∨ (∀ σ ∈ Ioo 0 ε, 0 < S a σ)

lemma constSign_of_no_zeros (ha : AbsAbel a) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ σ ∈ Ioo 0 ε, S a σ ≠ 0) : ConstSignNearZero a := by
  refine ⟨ε, hε, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩ := h
  have hcont : ContinuousOn (S a) (Ioo 0 ε) :=
    (continuousOn_S ha).mono fun t ht => (mem_Ioo.mp ht).1
  have hx' : 0 < S a x := lt_of_le_of_ne hx0 (hz x hx).symm
  have hy' : S a y < 0 := lt_of_le_of_ne hy0 (hz y hy)
  obtain ⟨z, hz', hz0⟩ := isPreconnected_Ioo.intermediate_value hy hx hcont
    ⟨hy'.le, hx'.le⟩
  exact hz z hz' hz0

/-- **Theorem C, abstract form.** For any proposition `P` that follows from constant sign of
the Abel sum near `0` (Landau's step), `G_k ≥ 0` eventually implies `P`. -/
theorem theoremC_abstract {P : Prop} (ha : AbsAbel a) (hns : NotSqrtSmall a)
    (hland : ConstSignNearZero a → P) (k : ℕ) (X₀ : ℝ) (hpos : ∀ X ≥ X₀, 0 ≤ G a k X) : P := by
  obtain ⟨ε, hε, hz⟩ := abel_no_zeros_near_zero ha hns k X₀ hpos
  exact hland (constSign_of_no_zeros ha hε hz)

/-! ### The character χ₋₄ -/

/-- Our `chi4` is Mathlib's `ZMod.χ₄`. -/
theorem chi4_eq_χ₄ (n : ℕ) : chi4 n = ZMod.χ₄ n := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  unfold chi4
  split_ifs <;> omega

/-- `a_p = χ₋₄(p) log p` on primes, `0` elsewhere (so `a_2 = 0`: only odd primes count). -/
noncomputable def a4 (n : ℕ) : ℝ := if n.Prime then (chi4 n : ℝ) * Real.log n else 0

lemma abs_a4_le (n : ℕ) : |a4 n| ≤ n := by
  unfold a4
  split_ifs with hp
  · have hc : |(chi4 n : ℝ)| ≤ 1 := by
      unfold chi4; split_ifs <;> simp
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn
    rw [abs_mul, abs_of_nonneg hl]
    calc |(chi4 n : ℝ)| * Real.log n ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right hc hl
      _ ≤ n := by rw [one_mul]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  · simp

theorem absAbel_a4 : AbsAbel a4 := by
  intro σ hσ
  have hs : Summable fun n : ℕ => (n : ℝ) * Real.exp (-(σ * n)) := by
    have := Real.summable_pow_mul_exp_neg_nat_mul 1 hσ
    simpa [mul_comm σ] using this
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun n => mul_le_mul_of_nonneg_right (abs_a4_le n) (Real.exp_pos _).le) hs

/-- χ₋₄ as a complex Dirichlet character mod 4. -/
noncomputable def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- **GRH for χ₋₄**: every zero of `L(s, χ₋₄)` in the critical strip lies on `Re s = 1/2`. -/
def GRH4 : Prop :=
  ∀ s : ℂ, DirichletCharacter.LFunction chi4C s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- **Landau's step for χ₋₄** (named input): if the Abel sum `Σ χ₋₄(p) log p e^{-pσ}` has
constant sign on some `(0, ε)`, then GRH(χ₋₄). Classical: Landau's theorem on Laplace
transforms of one-signed functions applied to `Γ(w) Σ χ₋₄(p) log p p^{-w}`, with
`L(σ, χ₋₄) > 0` for real `σ > 0` (note s.4, Step 2). -/
def LandauStep4 : Prop := ConstSignNearZero a4 → GRH4

/-- The Riesz sums of the alternating Goldbach sum: `G_k(X) = Σ_{N<X} ds(N) (X - N)^k`
with `ds(N) = (-1)^(N/2+1) r_θ(N)` (see `Sign.lean`). -/
noncomputable abbrev G4 (k : ℕ) (X : ℝ) : ℝ := G a4 k X

/-- **Theorem C (χ₋₄, every natural order `k`).** If the order-`k` Riesz sum of the
alternating Goldbach sum is `≥ 0` for all large `X`, then GRH(χ₋₄) holds.
Inputs: the prime-square input `NotSqrtSmall a4` and Landau's step `LandauStep4`. -/
theorem theoremC (hns : NotSqrtSmall a4) (hland : LandauStep4) (k : ℕ) (X₀ : ℝ)
    (hpos : ∀ X ≥ X₀, 0 ≤ G4 k X) : GRH4 :=
  theoremC_abstract absAbel_a4 hns hland k X₀ hpos

/-- **Theorem C'(a) (χ₋₄).** Unconditionally (given the prime-square input), every Riesz sum
`G_k` of the alternating Goldbach sum is positive for arbitrarily large `X`: it is never
`≤ 0` for all large `X`. -/
theorem theoremC'_a (hns : NotSqrtSmall a4) (k : ℕ) : ∀ X₀, ∃ X ≥ X₀, 0 < G4 k X :=
  G_pos_frequently absAbel_a4 hns k

end RieszSignLaws
