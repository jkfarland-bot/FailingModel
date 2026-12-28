module

public import Failing.Ford.Sqf

@[expose] public section

/-!
# Assembly: the decomposition `Λ_k = (Type I, d ≤ D) + (squarefree tail) + (non-squarefree)`
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- `g(n) = μ(n) c(n)`. -/
def gmu (c : ℕ → ℝ) (n : ℕ) : ℝ := (μ n : ℝ) * c n

theorem abs_gmu_le (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (n : ℕ) : |gmu c n| ≤ 1 := by
  unfold gmu; rw [abs_mul]
  exact mul_le_one₀ (by exact_mod_cast abs_moebius_le_one) (abs_nonneg _) (hc n)

theorem abs_sqfPart_le (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (n : ℕ) : |sqfPart c n| ≤ 1 := by
  unfold sqfPart; split_ifs
  · exact hc n
  · simp

theorem hyperbola_swap (F : ℕ → ℕ → ℝ) (x : ℕ) :
    ∑ d ∈ Ioc 0 x, ∑ j ∈ Ioc 0 (x / d), F d j = ∑ j ∈ Ioc 0 x, ∑ d ∈ Ioc 0 (x / j), F d j := by
  have key : ∀ a ∈ Ioc 0 x, ∀ G : ℕ → ℝ,
      ∑ b ∈ Ioc 0 (x / a), G b = ∑ b ∈ Ioc 0 x, if b * a ≤ x then G b else 0 := by
    intro a ha G
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    have ha0 := (mem_Ioc.mp ha).1
    ext b
    simp only [mem_Ioc, mem_filter, Nat.le_div_iff_mul_le ha0]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0, le_trans (Nat.le_mul_of_pos_right b ha0) h1⟩, h1⟩
    · rintro ⟨⟨h0, _⟩, h1⟩; exact ⟨h0, h1⟩
  rw [sum_congr rfl (fun d hd => key d hd (F d)), sum_comm,
    sum_congr rfl (fun j hj => key j hj (fun d => F d j))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
  rw [mul_comm]

theorem moebius_mul_sqf {d j : ℕ} (h : Squarefree (d * j)) :
    (μ d : ℝ) = μ j * μ (d * j) := by
  have hcop := Nat.coprime_of_squarefree_mul h
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop]
  have hj : Squarefree j := Squarefree.of_mul_right h
  have h' : ((μ j : ℝ)) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hj
  push_cast
  linear_combination (-(μ d : ℝ)) * h'

/-- **The decomposition.** -/
theorem decomp (c : ℕ → ℝ) (k x D : ℕ) (hD : D ≤ x) :
    ∑ n ∈ Ioc 0 x, c n * LK k n =
      ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), c n * LK k n +
      (∑ d ∈ Ioc 0 D, (μ d : ℝ) *
          ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), sqfPart c n * Real.log ((n : ℝ) / d) ^ k +
        ∑ j ∈ Ioc 0 x, (μ j : ℝ) * Real.log j ^ k *
          ∑ d ∈ (Ioc 0 (x / j)).filter (fun d => D < d), gmu c (j * d)) := by
  have h1 : ∑ n ∈ Ioc 0 x, c n * LK k n =
      ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), c n * LK k n +
        ∑ n ∈ Ioc 0 x, sqfPart c n * LK k n := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold sqfPart
    by_cases h : Squarefree n <;> simp [h]
  rw [h1]
  congr 1
  have h2 : ∑ n ∈ Ioc 0 x, sqfPart c n * LK k n =
      ∑ d ∈ Ioc 0 x, ∑ j ∈ Ioc 0 (x / d), sqfPart c (d * j) * ((μ d : ℝ) * Real.log j ^ k) := by
    simp_rw [LK_apply_divisors, mul_sum]
    rw [sum_divisors_swap (fun d n => sqfPart c n * ((μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) ^ k)) x]
    refine sum_congr rfl fun d hd => sum_congr rfl fun j _ => ?_
    rw [Nat.mul_div_cancel_left j (mem_Ioc.mp hd).1]
  rw [h2, ← sum_filter_add_sum_filter_not (Ioc 0 x) (fun d => d ≤ D)]
  congr 1
  · have hset : (Ioc 0 x).filter (fun d => d ≤ D) = Ioc 0 D := by
      ext d; simp only [mem_filter, mem_Ioc]; omega
    rw [hset]
    refine sum_congr rfl fun d hd => ?_
    have hd0 := (mem_Ioc.mp hd).1
    rw [sum_filter_dvd_eq d x hd0, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have : ((d * j : ℕ) : ℝ) / d = j := by push_cast; field_simp
    rw [this]; ring
  · rw [sum_filter]
    have : ∀ d ∈ Ioc 0 x,
        (if ¬ d ≤ D then ∑ j ∈ Ioc 0 (x / d), sqfPart c (d * j) * ((μ d : ℝ) * Real.log j ^ k) else 0)
          = ∑ j ∈ Ioc 0 (x / d), (if D < d then (μ j : ℝ) * Real.log j ^ k * gmu c (j * d) else 0) := by
      intro d _
      by_cases h : D < d
      · rw [if_pos (not_le.mpr h)]
        refine sum_congr rfl fun j _ => ?_
        rw [if_pos h]
        unfold sqfPart gmu
        rw [mul_comm j d]
        by_cases hs : Squarefree (d * j)
        · rw [if_pos hs, moebius_mul_sqf hs]; ring
        · rw [if_neg hs, moebius_eq_zero_of_not_squarefree hs]; simp
      · rw [if_neg (by omega)]
        simp [h]
    rw [sum_congr rfl this, hyperbola_swap]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_filter]

/-- The squarefree tail, bounded by Hooley sums. -/
theorem tail_bound (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (k x D W : ℕ) (hD : 1 ≤ D) (hW : 1 ≤ W) :
    |∑ j ∈ Ioc 0 x, (μ j : ℝ) * Real.log j ^ k *
        ∑ d ∈ (Ioc 0 (x / j)).filter (fun d => D < d), gmu c (j * d)| ≤
      Real.log x ^ k * (∑ j ∈ Ioc 0 (x / D), |Hs (gmu c) j x| +
        ((W : ℝ) * D + (W : ℝ) * D * ∑ m ∈ Ioc 0 (x / D), (1 : ℝ) / m + (x / D : ℕ) +
          ∑ i ∈ Ioc 0 (x / D / W), ∑ m ∈ Ico (i * W) ((i + 1) * W), |Hs (gmu c) m (i * W * D)|)) := by
  set g := gmu c
  have hg : ∀ n, |g n| ≤ 1 := abs_gmu_le c hc
  have hlx : ∀ j ∈ Ioc 0 x, |(μ j : ℝ) * Real.log j ^ k| ≤ Real.log x ^ k := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ioc.mp hj).1
    have hjx : (j : ℝ) ≤ x := by exact_mod_cast (mem_Ioc.mp hj).2
    rw [abs_mul]
    have h0 : 0 ≤ Real.log j := Real.log_nonneg hj1
    calc |(μ j : ℝ)| * |Real.log j ^ k| ≤ 1 * Real.log x ^ k := by
          apply mul_le_mul (by exact_mod_cast abs_moebius_le_one) _ (abs_nonneg _) zero_le_one
          rw [abs_of_nonneg (pow_nonneg h0 _)]
          exact pow_le_pow_left₀ h0 (Real.log_le_log (by linarith) hjx) k
      _ = _ := one_mul _
  have hS : ∀ j ∈ Ioc 0 x, |∑ d ∈ (Ioc 0 (x / j)).filter (fun d => D < d), g (j * d)| ≤
      if j ≤ x / D then |Hs g j x| + |Hs g j (j * D)| else 0 := by
    intro j hj
    have hj0 := (mem_Ioc.mp hj).1
    split_ifs with hjD
    · have hDj : D ≤ x / j := by
        rw [Nat.le_div_iff_mul_le hj0]; rw [Nat.le_div_iff_mul_le (by omega)] at hjD; linarith
      have hsplit := sum_filter_add_sum_filter_not (Ioc 0 (x / j)) (fun d => D < d) (fun d => g (j * d))
      have hset : (Ioc 0 (x / j)).filter (fun d => ¬ D < d) = Ioc 0 D := by
        ext d; simp only [mem_filter, mem_Ioc]; omega
      rw [hset, ← sum_filter_dvd_eq j x hj0] at hsplit
      have h2 : ∑ d ∈ Ioc 0 D, g (j * d) = Hs g j (j * D) := by
        unfold Hs
        rw [sum_filter_dvd_eq j (j * D) hj0, Nat.mul_div_cancel_left D hj0]
      rw [h2] at hsplit
      have : ∑ d ∈ (Ioc 0 (x / j)).filter (fun d => D < d), g (j * d) = Hs g j x - Hs g j (j * D) := by
        unfold Hs at hsplit ⊢; linarith
      rw [this]; exact abs_sub _ _
    · have hempty : (Ioc 0 (x / j)).filter (fun d => D < d) = ∅ := by
        ext d
        simp only [mem_filter, mem_Ioc, Finset.notMem_empty, iff_false, not_and, not_lt]
        rintro ⟨_, hd⟩
        have : x / j < D := by
          rw [Nat.div_lt_iff_lt_mul hj0]
          have : x / D + 1 ≤ j := by omega
          have h3 := Nat.lt_div_mul_add (a := x) (b := D) (by omega)
          nlinarith
        omega
      rw [hempty]; simp
  have hlog : 0 ≤ Real.log x ^ k := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [hk]
      · simp [zero_pow hk.ne']
    · exact pow_nonneg (Real.log_nonneg (by exact_mod_cast h)) k
  calc _ ≤ ∑ j ∈ Ioc 0 x, |(μ j : ℝ) * Real.log j ^ k *
        ∑ d ∈ (Ioc 0 (x / j)).filter (fun d => D < d), g (j * d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Ioc 0 x, Real.log x ^ k * (if j ≤ x / D then |Hs g j x| + |Hs g j (j * D)| else 0) := by
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul (hlx j hj) (hS j hj) (abs_nonneg _) hlog
    _ = Real.log x ^ k * ∑ j ∈ Ioc 0 (x / D), (|Hs g j x| + |Hs g j (j * D)|) := by
        rw [← mul_sum, ← sum_filter]
        congr 2
        ext j; simp only [mem_filter, mem_Ioc]
        constructor
        · rintro ⟨⟨h0, _⟩, h⟩; exact ⟨h0, h⟩
        · rintro ⟨h0, h⟩; exact ⟨⟨h0, h.trans (Nat.div_le_self x D)⟩, h⟩
    _ ≤ _ := by
        rw [sum_add_distrib]
        gcongr
        exact tail_blocks g hg D W (x / D) hW

/-- The Type I part, through the transfer. -/
theorem typeI_part (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (k x D E T1 : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hDx : D ≤ x) (hE : 1 ≤ E) (hT1 : T1 < x) (AR : ℝ) (hAR : 0 ≤ AR)
    (hR : ∀ t ∈ Ioc T1 x, ∑ q ∈ Ioc 0 (D * E ^ 2), |Hs c q t| ≤ AR * t) :
    |∑ d ∈ Ioc 0 D, (μ d : ℝ) *
        ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), sqfPart c n * Real.log ((n : ℝ) / d) ^ k| ≤
      Real.log x ^ k * (x * ((E : ℝ) ^ 3 * AR + (1 + Real.log x) ^ 5 / E)) +
        k * Real.log x ^ (k - 1) *
          (T1 * (1 + Real.log x) + x * ((E : ℝ) ^ 3 * AR + (1 + Real.log x) ^ 5 / E)) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  set Q := (E : ℝ) ^ 3 * AR + (1 + Real.log x) ^ 5 / E with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the bound at large `t`
  have hbig : ∀ t ∈ Ioc T1 x, ∑ d ∈ Ioc 0 D, |Hs (sqfPart c) d t| ≤ t * Q := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by simp only [mem_Ioc] at ht; omega)
    have htx : (t : ℝ) ≤ x := by exact_mod_cast (mem_Ioc.mp ht).2
    refine (transfer c hc E D t hE).trans ?_
    have h5 : (t : ℝ) * (1 + Real.log t) ^ 5 / E ≤ t * ((1 + Real.log x) ^ 5 / E) := by
      rw [mul_div_assoc]
      gcongr
    have := hR t ht
    rw [hQ]; nlinarith [pow_nonneg hE0.le 3]
  have hsmall : ∀ t ∈ Ioc 0 T1, ∑ d ∈ Ioc 0 D, |Hs (sqfPart c) d t| ≤ t * (1 + Real.log x) := by
    intro t _
    calc ∑ d ∈ Ioc 0 D, |Hs (sqfPart c) d t| ≤ ∑ d ∈ Ioc 0 D, ((t / d : ℕ) : ℝ) :=
          sum_le_sum fun d _ => abs_Hs_le _ (abs_sqfPart_le c hc) d t
      _ ≤ ∑ d ∈ Ioc 0 D, (t : ℝ) * (1 / d) := sum_le_sum fun d _ => by rw [mul_one_div]; exact Nat.cast_div_le
      _ = t * ∑ d ∈ Ioc 0 D, (1 : ℝ) / d := by rw [mul_sum]
      _ ≤ t * (1 + Real.log x) := by
          gcongr
          refine (sum_inv_le D).trans ?_
          gcongr
  have htyp := typeI_bound (sqfPart c) k x D hk
  refine htyp.trans ?_
  have hA : ∑ d ∈ Ioc 0 D, |∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), sqfPart c n| ≤ x * Q :=
    hbig x (by simp only [mem_Ioc]; omega)
  have hB : ∑ t ∈ Ioc 0 x, (∑ d ∈ Ioc 0 D, |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), sqfPart c n|) / t ≤
      T1 * (1 + Real.log x) + x * Q := by
    rw [← sum_Ioc_consecutive _ (Nat.zero_le T1) hT1.le]
    gcongr ?_ + ?_
    · calc ∑ t ∈ Ioc 0 T1, (∑ d ∈ Ioc 0 D, |Hs (sqfPart c) d t|) / t
          ≤ ∑ t ∈ Ioc 0 T1, (1 + Real.log x) := by
            refine sum_le_sum fun t ht => ?_
            have ht0 : (0 : ℝ) < t := by exact_mod_cast (mem_Ioc.mp ht).1
            rw [div_le_iff₀ ht0, mul_comm]; exact hsmall t ht
        _ = T1 * (1 + Real.log x) := by rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    · calc ∑ t ∈ Ioc T1 x, (∑ d ∈ Ioc 0 D, |Hs (sqfPart c) d t|) / t ≤ ∑ t ∈ Ioc T1 x, Q := by
            refine sum_le_sum fun t ht => ?_
            have ht0 : (0 : ℝ) < t := by
              exact_mod_cast (show 0 < t by simp only [mem_Ioc] at ht; omega)
            rw [div_le_iff₀ ht0, mul_comm]; exact hbig t ht
        _ = (x - T1 : ℕ) * Q := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ x * Q := by gcongr; exact_mod_cast Nat.sub_le x T1
  have hk0 : (0 : ℝ) ≤ k * Real.log x ^ (k - 1) := by positivity
  gcongr

end

end Failing.Ford
