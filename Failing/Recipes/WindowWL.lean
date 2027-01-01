module

public import Failing.Recipes.WindowPD
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# The window lemma WL for `k`-part factorisations with finitely many shapes

Seat SK-E1's window lemma (v22A run, 31 Dec 2026), as blind-proved by seat BP-5
(`proof/BP-5/PROOF.md` §3), over the standard model.

A *shape* is a coefficient vector `a ∈ ℤ^k`, a constant `c ∈ ℤ` and a modulus `m ≥ 1`. A recipe `t`
has *window values of finitely many shapes* if, whenever `t x ∈ (x, 2x]`, there are a shape `s`
(from a finite list, indexed by `Fin S`) and an ordered factorisation `x = d₀ ⋯ d_{k-1}` with
`m_s · t x = Σ a_{s,i} d_i + c_s`. Put `A ≥ Σ_i |a_{s,i}|` and `C ≥ |c_s|` for all shapes.

* `window_lemma` (**WL**, one shape): if `x ≥ max(1, 2C)` and `v ∈ (x, ∞)` has the shape form, there
  is an index `i` with `1 ≤ a_i ≤ A` such that the cofactor `D = x / d_i` satisfies `D < 2kA`, and
  `m v = a_i d_i + r` with `|r| ≤ A · 2kA + C`.
* `window_value_form` (**WL** for recipes): every window value with `x ≥ max(1, 2C)` is
  `(α · (x / D) + r) / m_s` with `D ∣ x`, `0 < D < 2kA`, `1 ≤ α ≤ A`, `|r| ≤ A · 2kA + C`.
* `fiber_le_window` and `cnt_succB_le_window` (**corollary**):
  `#{x ≤ X : x ∈ SuccB t} ≤ A · 2kA · (2(A · 2kA + C) + 1) · S · π(2X) + 2C`.
* `densityZero_succB_window`: such recipes have density-zero Bertrand successes.

The number of parts `k` must be fixed (BP-5's scope caveat: with unboundedly many parts equal to
`1`, "least prime in `(x, 2x]`" would be such a recipe).
-/

open Finset

namespace Failing.Recipes

/-- **Window lemma WL** (one shape; BP-5 §3, Steps 1-3). Let `x = ∏ d_i ≥ 1` with `2C ≤ x`, and let
`v > x` satisfy `m v = Σ a_i d_i + c` with `m ≥ 1`, `Σ |a_i| ≤ A`, `|c| ≤ C`. Then some index `i`
has `1 ≤ a_i ≤ A`, cofactor `D` (`D · d_i = x`) below `2kA`, and `|m v − a_i d_i| ≤ A · 2kA + C`. -/
theorem window_lemma {k : ℕ} (a : Fin k → ℤ) (c : ℤ) (m : ℕ) (d : Fin k → ℕ) {x v A C : ℕ}
    (hA : ∑ i, |a i| ≤ A) (hC : |c| ≤ C) (hm : 1 ≤ m) (hx : ∏ i, d i = x) (hx0 : 0 < x)
    (hxC : 2 * C ≤ x) (hv : x < v) (hrep : (m : ℤ) * v = ∑ i, a i * d i + c) :
    ∃ i, 1 ≤ a i ∧ a i ≤ A ∧ ∃ D : ℕ, D * d i = x ∧ D < 2 * k * A ∧
      |(m : ℤ) * v - a i * d i| ≤ A * (2 * k * A) + C := by
  classical
  -- Step 1: the weighted sum exceeds `x / 2`.
  have hS : (x : ℤ) < 2 * ∑ i, a i * d i := by
    have h1 : (v : ℤ) ≤ m * v := by
      have : (1 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith [(Nat.cast_nonneg v : (0 : ℤ) ≤ v)]
    have h2 : c ≤ C := le_trans (le_abs_self c) hC
    have h3 : (x : ℤ) + 1 ≤ v := by exact_mod_cast hv
    have h4 : (2 * C : ℤ) ≤ x := by exact_mod_cast hxC
    linarith
  -- Step 2: some part with a positive coefficient carries more than `x / (2k)`.
  have hex : ∃ i, 1 ≤ a i ∧ (x : ℤ) < 2 * k * (a i * d i) := by
    by_contra hne
    push Not at hne
    have hle : ∀ i, 2 * (k : ℤ) * (a i * d i) ≤ x := by
      intro i
      by_cases hai : 1 ≤ a i
      · exact hne i hai
      · have h5 : a i * d i ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) (Nat.cast_nonneg _)
        have h6 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
        have h7 : (0 : ℤ) ≤ x := Nat.cast_nonneg x
        nlinarith
    have hsum : ∑ i, 2 * (k : ℤ) * (a i * d i) ≤ ∑ _i : Fin k, (x : ℤ) :=
      sum_le_sum fun i _ => hle i
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [univ_eq_empty, sum_empty, mul_zero] at hS
      omega
    · have : (0 : ℤ) < k := by exact_mod_cast hk
      nlinarith
  obtain ⟨i, hai, hix⟩ := hex
  have haiA : a i ≤ A := le_trans (le_abs_self _) (le_trans
    (single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (mem_univ i)) hA)
  set D := ∏ l ∈ univ.erase i, d l with hD
  have hDx : D * d i = x := by rw [hD, prod_erase_mul _ _ (mem_univ i), hx]
  have hdi : 0 < d i := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hDx; omega
  have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hDx; omega
  have hD2 : D < 2 * k * A := by
    have hxz : (x : ℤ) = D * d i := by exact_mod_cast hDx.symm
    have h1 : 2 * (k : ℤ) * (a i * d i) ≤ 2 * k * (A * d i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haiA (Nat.cast_nonneg _))
        (by positivity)
    have h2 : (D : ℤ) * d i < 2 * k * A * d i := by nlinarith
    have h3 : (D : ℤ) < 2 * k * A := lt_of_mul_lt_mul_right h2 (Nat.cast_nonneg _)
    exact_mod_cast h3
  refine ⟨i, hai, haiA, D, hDx, hD2, ?_⟩
  -- Step 3: every other part divides `D`, so the remainder is bounded.
  have hsplit : (m : ℤ) * v - a i * d i = ∑ l ∈ univ.erase i, a l * d l + c := by
    rw [hrep, ← add_sum_erase _ _ (mem_univ i)]
    ring
  have hdl : ∀ l ∈ univ.erase i, d l ≤ D := fun l hl =>
    Nat.le_of_dvd hD0 (dvd_prod_of_mem _ hl)
  have hbound : |∑ l ∈ univ.erase i, a l * (d l : ℤ)| ≤ A * D := by
    calc |∑ l ∈ univ.erase i, a l * (d l : ℤ)| ≤ ∑ l ∈ univ.erase i, |a l * (d l : ℤ)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ univ.erase i, |a l| * (D : ℤ) := by
          refine sum_le_sum fun l hl => ?_
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdl l hl) (abs_nonneg _)
      _ = (∑ l ∈ univ.erase i, |a l|) * D := by rw [sum_mul]
      _ ≤ (∑ l, |a l|) * D :=
          mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ => abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ A * D := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  rw [hsplit]
  have hD2' : (D : ℤ) ≤ 2 * k * A := by exact_mod_cast hD2.le
  have hA0 : (0 : ℤ) ≤ A := Nat.cast_nonneg A
  calc |∑ l ∈ univ.erase i, a l * (d l : ℤ) + c|
        ≤ |∑ l ∈ univ.erase i, a l * (d l : ℤ)| + |c| := abs_add_le _ _
    _ ≤ A * D + C := add_le_add hbound hC
    _ ≤ A * (2 * k * A) + C := by nlinarith

/-- Window values of finitely many shapes: whenever `t x ∈ (x, 2x]`, some shape `s : Fin S` and some
ordered factorisation `x = ∏ d_i` give `m_s · t x = Σ a_{s,i} d_i + c_s`. -/
def WindowShapes (k S : ℕ) (a : Fin S → Fin k → ℤ) (c : Fin S → ℤ) (m : Fin S → ℕ)
    (t : ℕ → ℕ) : Prop :=
  ∀ x, x < t x → t x ≤ 2 * x →
    ∃ s, ∃ d : Fin k → ℕ, ∏ i, d i = x ∧ (m s : ℤ) * t x = ∑ i, a s i * d i + c s

/-- **WL for recipes.** Every window value at `x ≥ max(1, 2C)` has the form
`(α · (x / D) + r) / m_s` with `D ∣ x`, `0 < D < 2kA`, `1 ≤ α ≤ A` and `|r| ≤ A · 2kA + C`. -/
theorem window_value_form {k S A C : ℕ} {a : Fin S → Fin k → ℤ} {c : Fin S → ℤ}
    {m : Fin S → ℕ} {t : ℕ → ℕ} (ht : WindowShapes k S a c m t)
    (hA : ∀ s, ∑ i, |a s i| ≤ A) (hC : ∀ s, |c s| ≤ C) (hm : ∀ s, 1 ≤ m s) {x : ℕ}
    (h1 : x < t x) (h2 : t x ≤ 2 * x) (hxC : 2 * C ≤ x) :
    ∃ s, ∃ α : ℤ, ∃ D : ℕ, ∃ r : ℤ, 1 ≤ α ∧ α ≤ A ∧ D ∣ x ∧ 0 < D ∧ D < 2 * k * A ∧
      |r| ≤ A * (2 * k * A) + C ∧ (m s : ℤ) * t x = α * ((x / D : ℕ) : ℤ) + r := by
  have hx0 : 0 < x := by omega
  obtain ⟨s, d, hd, hrep⟩ := ht x h1 h2
  obtain ⟨i, hai, haiA, D, hDx, hD2, hr⟩ :=
    window_lemma (a s) (c s) (m s) d (hA s) (hC s) (hm s) hd hx0 hxC h1 hrep
  have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hDx; omega
  have hq : x / D = d i := by rw [← hDx, Nat.mul_div_cancel_left _ hD0]
  refine ⟨s, a s i, D, (m s : ℤ) * t x - a s i * d i, hai, haiA, ⟨d i, hDx.symm⟩, hD0, hD2,
    hr, ?_⟩
  rw [hq]
  ring

/-- The bounded data `(α, D, r, s)` of WL. -/
def wlData (k S A C : ℕ) : Finset (ℤ × ℕ × ℤ × Fin S) :=
  Icc (1 : ℤ) A ×ˢ range (2 * k * A) ×ˢ
    Icc (-((A * (2 * k * A) + C : ℕ) : ℤ)) ((A * (2 * k * A) + C : ℕ) : ℤ) ×ˢ univ

lemma card_wlData (k S A C : ℕ) :
    (wlData k S A C).card = A * (2 * k * A) * (2 * (A * (2 * k * A) + C) + 1) * S := by
  simp only [wlData, card_product, Int.card_Icc, card_range, card_univ, Fintype.card_fin]
  have e1 : ((A : ℤ) + 1 - 1).toNat = A := by omega
  have e2 : (((A * (2 * k * A) + C : ℕ) : ℤ) + 1 - -((A * (2 * k * A) + C : ℕ) : ℤ)).toNat =
      2 * (A * (2 * k * A) + C) + 1 := by omega
  rw [e1, e2]
  ring

/-- **Fibers under WL.** A prime value `v` is taken, by a recipe with window values of finitely many
shapes, at no more than `#(wlData)` Bertrand successes `x ≥ 2C`: the data `(α, D, r, s)` determine
`x = D (m_s v − r) / α`. -/
theorem fiber_le_window {k S A C : ℕ} {a : Fin S → Fin k → ℤ} {c : Fin S → ℤ}
    {m : Fin S → ℕ} {t : ℕ → ℕ} (ht : WindowShapes k S a c m t)
    (hA : ∀ s, ∑ i, |a s i| ≤ A) (hC : ∀ s, |c s| ≤ C) (hm : ∀ s, 1 ≤ m s) (v : ℕ)
    (F : Finset ℕ) (hF : ∀ x ∈ F, x ∈ SuccB t ∧ x ∉ {x | x < 2 * C} ∧ t x = v) :
    F.card ≤ (wlData k S A C).card := by
  classical
  let R : ℕ → ℤ × ℕ × ℤ × Fin S → Prop := fun x φ =>
    φ.2.1 ∣ x ∧ 0 < φ.2.1 ∧ 1 ≤ φ.1 ∧
      (m φ.2.2.2 : ℤ) * v = φ.1 * ((x / φ.2.1 : ℕ) : ℤ) + φ.2.2.1
  refine card_le_card_of_forall_subsingleton (r := R) ?_ ?_
  · intro x hx
    obtain ⟨hB, hZ, hv⟩ := hF x hx
    simp only [Set.mem_ofPred_eq, not_lt] at hZ
    obtain ⟨s, α, D, r, hα1, hαA, hDx, hD0, hD2, hr, he⟩ :=
      window_value_form ht hA hC hm hB.2.1 hB.2.2 hZ
    refine ⟨(α, D, r, s), ?_, hDx, hD0, hα1, hv ▸ he⟩
    simp only [wlData, mem_product, mem_Icc, mem_range, mem_univ, and_true]
    exact ⟨⟨hα1, hαA⟩, hD2, abs_le.1 hr⟩
  · rintro ⟨α, D, r, s⟩ _ x hx y hy
    simp only [Set.mem_ofPred_eq, R] at hx hy
    obtain ⟨-, hDx, hD0, hα, hex⟩ := hx
    obtain ⟨-, hDy, -, -, hey⟩ := hy
    have kx : (α : ℤ) * x = D * ((m s : ℤ) * v - r) := by
      rw [hex]
      have : ((x : ℕ) : ℤ) = D * ((x / D : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hDx).symm
      rw [this]
      ring
    have ky : (α : ℤ) * y = D * ((m s : ℤ) * v - r) := by
      rw [hey]
      have : ((y : ℕ) : ℤ) = D * ((y / D : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hDy).symm
      rw [this]
      ring
    have : (x : ℤ) = y := mul_left_cancel₀ (by omega) (kx.trans ky.symm)
    exact_mod_cast this

/-- **Corollary of WL** (BP-5 §3, Counting). A recipe with window values of finitely many shapes has
`#{x ≤ X : x ∈ SuccB t} ≤ A · 2kA · (2(A · 2kA + C) + 1) · S · π(2X) + 2C`. -/
theorem cnt_succB_le_window {k S A C : ℕ} {a : Fin S → Fin k → ℤ} {c : Fin S → ℤ}
    {m : Fin S → ℕ} {t : ℕ → ℕ} (ht : WindowShapes k S a c m t)
    (hA : ∀ s, ∑ i, |a s i| ≤ A) (hC : ∀ s, |c s| ≤ C) (hm : ∀ s, 1 ≤ m s) (X : ℕ) :
    cnt (SuccB t) (X + 1) ≤
      A * (2 * k * A) * (2 * (A * (2 * k * A) + C) + 1) * S * Nat.primeCounting (2 * X) +
        2 * C := by
  have h := cnt_succB_le_of_fiber (Z := {x | x < 2 * C}) _
    (fun v F hF => fiber_le_window ht hA hC hm v F hF) X
  rw [card_wlData] at h
  have hZ : cnt {x | x < 2 * C} (X + 1) ≤ 2 * C := by
    unfold cnt
    calc _ ≤ #(range (2 * C)) := by
          refine card_le_card fun x hx => ?_
          simp only [mem_filter, Set.mem_ofPred_eq] at hx
          exact mem_range.2 hx.2
      _ = 2 * C := card_range _
  omega

/-- **Corollary of WL, density form.** A recipe with window values of finitely many shapes (fixed
number of parts) has density-zero Bertrand successes. -/
theorem densityZero_succB_window {k S A C : ℕ} {a : Fin S → Fin k → ℤ} {c : Fin S → ℤ}
    {m : Fin S → ℕ} {t : ℕ → ℕ} (ht : WindowShapes k S a c m t)
    (hA : ∀ s, ∑ i, |a s i| ≤ A) (hC : ∀ s, |c s| ≤ C) (hm : ∀ s, 1 ≤ m s) :
    DensityZero (SuccB t) :=
  densityZero_succB_of_fiber (densityZero_of_finite (Set.finite_Iio (2 * C)))
    (wlData k S A C).card fun v F hF => fiber_le_window ht hA hC hm v F hF

end Failing.Recipes
