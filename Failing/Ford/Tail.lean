module

public import Failing.Ford.TypeI

@[expose] public section

/-!
# The Hooley tail: block decomposition

`H_m(y) = ∑_{n ≤ y, m | n} g(n)` with `|g| ≤ 1`. The sums `H_m(mD)`, evaluated at a point that moves
with `m`, are compared block by block (`m ∈ [jW, (j+1)W)`) with `H_m(jWD)`, evaluated at one point per
block, where Hooley's condition applies.
-/

open Finset ArithmeticFunction

namespace Failing.Ford

noncomputable section

/-- `H_m(y) = ∑_{n ≤ y, m | n} g(n)`. -/
def Hs (g : ℕ → ℝ) (m y : ℕ) : ℝ := ∑ n ∈ (Ioc 0 y).filter (fun n => m ∣ n), g n

theorem card_multiples (m y : ℕ) : #((Ioc 0 y).filter (fun n => m ∣ n)) = y / m :=
  Nat.Ioc_filter_dvd_card_eq_div y m

theorem abs_Hs_le (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (m y : ℕ) : |Hs g m y| ≤ (y / m : ℕ) := by
  unfold Hs
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ (Ioc 0 y).filter (fun n => m ∣ n), |g n| ≤ ∑ _n ∈ (Ioc 0 y).filter (fun n => m ∣ n), (1 : ℝ) :=
        sum_le_sum fun n _ => hg n
    _ = (y / m : ℕ) := by rw [sum_const, card_multiples, nsmul_eq_mul, mul_one]

theorem abs_Hs_sub_le (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (m a b : ℕ) (hab : a ≤ b) :
    |Hs g m b - Hs g m a| ≤ ((b / m : ℕ) : ℝ) - (a / m : ℕ) := by
  unfold Hs
  have hsub : (Ioc 0 a).filter (fun n => m ∣ n) ⊆ (Ioc 0 b).filter (fun n => m ∣ n) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right hab)
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ (Ioc 0 b).filter (fun n => m ∣ n) \ (Ioc 0 a).filter (fun n => m ∣ n), |g n|
      ≤ ∑ _n ∈ (Ioc 0 b).filter (fun n => m ∣ n) \ (Ioc 0 a).filter (fun n => m ∣ n), (1 : ℝ) :=
        sum_le_sum fun n _ => hg n
    _ = _ := by
        rw [sum_const, card_sdiff_of_subset hsub, card_multiples, card_multiples, nsmul_eq_mul, mul_one,
          Nat.cast_sub (Nat.div_le_div_right hab)]

/-- One modulus: `|H_m(mD)| ≤ [m < W] D + [m ≥ W] |H_m(⌊m/W⌋ W D)| + W D / m + 1`. -/
theorem abs_Hs_mD_le (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (D W m : ℕ) (hW : 1 ≤ W) (hm : 1 ≤ m) :
    |Hs g m (m * D)| ≤ (if m / W = 0 then (D : ℝ) else |Hs g m (m / W * W * D)|) +
      (W : ℝ) * D / m + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hWD : (0 : ℝ) ≤ (W : ℝ) * D / m := by positivity
  split_ifs with hj
  · have := abs_Hs_le g hg m (m * D)
    rw [Nat.mul_div_cancel_left _ (by omega)] at this
    linarith
  · set j := m / W
    have hjm : j * W ≤ m := Nat.div_mul_le_self m W
    have hle : j * W * D ≤ m * D := Nat.mul_le_mul_right D hjm
    have h1 := abs_Hs_sub_le g hg m _ _ hle
    have h2 : |Hs g m (m * D)| ≤ |Hs g m (j * W * D)| + |Hs g m (m * D) - Hs g m (j * W * D)| := by
      have := abs_add_le (Hs g m (j * W * D)) (Hs g m (m * D) - Hs g m (j * W * D))
      rwa [add_sub_cancel] at this
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1
    -- `D - ⌊jWD/m⌋ ≤ W D / m + 1`
    have h3 : (D : ℝ) - ((j * W * D / m : ℕ) : ℝ) ≤ (W : ℝ) * D / m + 1 := by
      have hlt : m < (j + 1) * W := by
        have := Nat.lt_div_mul_add (a := m) (b := W) (by omega)
        rw [add_mul, one_mul]; exact this
      have hfl : ((j * W * D : ℕ) : ℝ) / m - 1 ≤ ((j * W * D / m : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (a := j * W * D) (b := m) hm
        have h' : ((j * W * D : ℕ) : ℝ) < ((j * W * D / m : ℕ) : ℝ) * m + m := by exact_mod_cast this
        rw [div_sub_one hm'.ne', div_le_iff₀ hm']; linarith
      have hmW : (m : ℝ) - (j * W : ℕ) ≤ W := by
        have : m ≤ (j * W : ℕ) + W := by rw [add_mul, one_mul] at hlt; omega
        have : (m : ℝ) ≤ ((j * W : ℕ) : ℝ) + W := by exact_mod_cast this
        linarith
      have key : (D : ℝ) - ((j * W * D : ℕ) : ℝ) / m = ((m : ℝ) - (j * W : ℕ)) * D / m := by
        push_cast; field_simp
      have : ((m : ℝ) - (j * W : ℕ)) * D / m ≤ (W : ℝ) * D / m := by
        apply div_le_div_of_nonneg_right _ hm'.le
        exact mul_le_mul_of_nonneg_right hmW (Nat.cast_nonneg _)
      linarith
    linarith

/-- **Block decomposition of the tail.** -/
theorem tail_blocks (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (D W M0 : ℕ) (hW : 1 ≤ W) :
    ∑ m ∈ Ioc 0 M0, |Hs g m (m * D)| ≤
      (W : ℝ) * D + (W : ℝ) * D * ∑ m ∈ Ioc 0 M0, (1 : ℝ) / m + M0 +
        ∑ j ∈ Ioc 0 (M0 / W), ∑ m ∈ Ico (j * W) ((j + 1) * W), |Hs g m (j * W * D)| := by
  calc ∑ m ∈ Ioc 0 M0, |Hs g m (m * D)|
      ≤ ∑ m ∈ Ioc 0 M0, ((if m / W = 0 then (D : ℝ) else |Hs g m (m / W * W * D)|) +
          (W : ℝ) * D / m + 1) :=
        sum_le_sum fun m hm => abs_Hs_mD_le g hg D W m hW (mem_Ioc.mp hm).1
    _ = ∑ m ∈ Ioc 0 M0, (if m / W = 0 then (D : ℝ) else 0) +
        ∑ m ∈ Ioc 0 M0, (if m / W = 0 then 0 else |Hs g m (m / W * W * D)|) +
        (W : ℝ) * D * ∑ m ∈ Ioc 0 M0, (1 : ℝ) / m + M0 := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_add_distrib (f := fun m => if m / W = 0 then (D : ℝ) else 0)]
        congr 1
        · congr 1
          · refine sum_congr rfl fun m _ => by split_ifs <;> simp
          · rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
        · simp
    _ ≤ (W : ℝ) * D +
        ∑ j ∈ Ioc 0 (M0 / W), ∑ m ∈ Ico (j * W) ((j + 1) * W), |Hs g m (j * W * D)| +
        (W : ℝ) * D * ∑ m ∈ Ioc 0 M0, (1 : ℝ) / m + M0 := by
        gcongr
        · -- at most `W` moduli with `m < W`
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          have : (Ioc 0 M0).filter (fun m => m / W = 0) ⊆ Ico 0 W := by
            intro m hm
            simp only [mem_filter, mem_Ioc, mem_Ico] at hm ⊢
            exact ⟨Nat.zero_le _, by rcases (Nat.div_eq_zero_iff).mp hm.2 with h' | h' <;> omega⟩
          have := card_le_card this
          rw [Nat.card_Ico, Nat.sub_zero] at this
          exact_mod_cast this
        · -- regroup the remaining moduli by blocks
          rw [show (∑ m ∈ Ioc 0 M0, if m / W = 0 then (0:ℝ) else |Hs g m (m / W * W * D)|) =
              ∑ m ∈ (Ioc 0 M0).filter (fun m => ¬ m / W = 0), |Hs g m (m / W * W * D)| by
            rw [sum_filter]; exact sum_congr rfl fun m _ => by split_ifs <;> simp_all]
          rw [← sum_fiberwise_of_maps_to (s := (Ioc 0 M0).filter (fun m => ¬ m / W = 0))
            (t := Ioc 0 (M0 / W)) (g := fun m => m / W) (fun m hm => by
              simp only [mem_filter, mem_Ioc] at hm ⊢
              exact ⟨Nat.pos_of_ne_zero hm.2, Nat.div_le_div_right hm.1.2⟩)]
          refine sum_le_sum fun j hj => ?_
          calc ∑ m ∈ ((Ioc 0 M0).filter (fun m => ¬ m / W = 0)).filter (fun m => m / W = j),
                |Hs g m (m / W * W * D)|
              = ∑ m ∈ ((Ioc 0 M0).filter (fun m => ¬ m / W = 0)).filter (fun m => m / W = j),
                |Hs g m (j * W * D)| := sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]
            _ ≤ ∑ m ∈ Ico (j * W) ((j + 1) * W), |Hs g m (j * W * D)| := by
                apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => abs_nonneg _
                intro m hm
                simp only [mem_filter, mem_Ioc] at hm
                simp only [mem_Ico]
                obtain ⟨_, hmj⟩ := hm
                constructor
                · rw [← hmj]; exact Nat.div_mul_le_self m W
                · rw [← hmj, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    _ = _ := by ring

end

end Failing.Ford
