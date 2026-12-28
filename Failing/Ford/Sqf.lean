module

public import Failing.Ford.Tail
public import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# Divisor-sum tools and the squarefree transfer `R(ν) ⇒ R♭(ν♭)`

* `∑_{e² ∣ n} μ(e) = μ²(n)` (via `Nat.floorRoot 2 n`);
* `τ(ab) ≤ τ(a) τ(b)`, `∑_{m ≤ y} τ(m) ≤ y (1 + log y)`, `∑_{e ≤ T} τ(e)²/e ≤ (1 + log T)^4`;
* the transfer: the level of distribution of `μ²(n) c_n` is controlled by that of `c_n`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Failing.Ford

noncomputable section

theorem sum_inv_le (t : ℕ) : ∑ m ∈ Ioc 0 t, (1 : ℝ) / m ≤ 1 + Real.log t := by
  have h := harmonic_le_one_add_log t
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  rw [show Ioc 0 t = Icc 1 t by ext; simp only [mem_Ioc, mem_Icc]; omega]
  simpa [one_div] using h

theorem sum_moebius_divisors_eq (s : ℕ) : ∑ e ∈ s.divisors, (μ e : ℝ) = if s = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f s) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  rw [h']
  split_ifs with hs
  · subst hs; simp
  · simp [ArithmeticFunction.one_apply_ne hs]

theorem squarefree_iff_floorRoot (n : ℕ) : Squarefree n ↔ Nat.floorRoot 2 n = 1 := by
  constructor
  · intro h
    have := h (Nat.floorRoot 2 n) (by rw [← sq]; exact Nat.floorRoot_pow_dvd)
    exact Nat.isUnit_iff.mp this
  · intro h x hx
    rw [← sq, Nat.pow_dvd_iff_dvd_floorRoot, h] at hx
    exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp hx)

/-- `∑_{e² ∣ n} μ(e) = μ²(n)`. -/
theorem sum_moebius_sq_dvd (n : ℕ) :
    ∑ e ∈ (Nat.floorRoot 2 n).divisors, (μ e : ℝ) = if Squarefree n then 1 else 0 := by
  rw [sum_moebius_divisors_eq]
  by_cases h : Squarefree n
  · rw [if_pos h, if_pos ((squarefree_iff_floorRoot n).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((squarefree_iff_floorRoot n).mpr h'))]

theorem mem_floorRoot_divisors {n e : ℕ} (hn : n ≠ 0) :
    e ∈ (Nat.floorRoot 2 n).divisors ↔ e ^ 2 ∣ n := by
  rw [Nat.mem_divisors, ← Nat.pow_dvd_iff_dvd_floorRoot]
  simp [hn]

theorem card_divisors_mul_le (a b : ℕ) : #(a * b).divisors ≤ #a.divisors * #b.divisors := by
  rw [Nat.divisors_mul]; exact card_mul_le

/-- Multiples of `a` up to `T` are `a j`, `j ≤ T / a`. -/
theorem filter_dvd_eq_image (a T : ℕ) (ha : 0 < a) :
    (Ioc 0 T).filter (fun e => a ∣ e) = (Ioc 0 (T / a)).image (fun j => a * j) := by
  ext e
  simp only [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨he0, heT⟩, j, rfl⟩
    refine ⟨j, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at he0), ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le ha, mul_comm]; exact heT
  · rintro ⟨j, ⟨hj0, hjT⟩, rfl⟩
    refine ⟨⟨Nat.mul_pos ha hj0, ?_⟩, dvd_mul_right a j⟩
    rw [Nat.le_div_iff_mul_le ha] at hjT; rw [mul_comm]; exact hjT

theorem sum_filter_dvd_eq (a T : ℕ) (ha : 0 < a) (G : ℕ → ℝ) :
    ∑ e ∈ (Ioc 0 T).filter (fun e => a ∣ e), G e = ∑ j ∈ Ioc 0 (T / a), G (a * j) := by
  rw [filter_dvd_eq_image a T ha, sum_image]
  intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left ha h

/-- Swapping a divisor sum. -/
theorem sum_divisors_swap (G : ℕ → ℕ → ℝ) (T : ℕ) :
    ∑ e ∈ Ioc 0 T, ∑ a ∈ e.divisors, G a e = ∑ a ∈ Ioc 0 T, ∑ j ∈ Ioc 0 (T / a), G a (a * j) := by
  have h1 : ∀ e ∈ Ioc 0 T, ∑ a ∈ e.divisors, G a e = ∑ a ∈ Ioc 0 T, if a ∣ e then G a e else 0 := by
    intro e he
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at he ⊢
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd he.1, (Nat.le_of_dvd he.1 hd).trans he.2⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter, sum_filter_dvd_eq a T (mem_Ioc.mp ha).1]

theorem sum_div_card_le (T : ℕ) (b : ℕ) (hb : 0 < b) :
    ∑ j ∈ Ioc 0 (T / b), (1 : ℝ) / (b * j) ≤ (1 + Real.log T) / b := by
  have hT : ((T / b : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.div_le_self T b
  calc ∑ j ∈ Ioc 0 (T / b), (1 : ℝ) / (b * j) = (1 / b) * ∑ j ∈ Ioc 0 (T / b), (1 : ℝ) / j := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by field_simp
    _ ≤ (1 / b) * (1 + Real.log T) := by
        gcongr
        refine (sum_inv_le _).trans ?_
        rcases Nat.eq_zero_or_pos (T / b) with h | h
        · rw [h]; simp only [Nat.cast_zero, Real.log_zero, add_zero, le_add_iff_nonneg_right]
          rcases Nat.eq_zero_or_pos T with h' | h'
          · simp [h']
          · exact Real.log_nonneg (by exact_mod_cast h')
        · gcongr
    _ = _ := by ring

/-- `τ(m) = #divisors`. -/
abbrev tau (m : ℕ) : ℝ := (#m.divisors : ℝ)

theorem tau_nonneg (m : ℕ) : 0 ≤ tau m := Nat.cast_nonneg _

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau; exact_mod_cast card_divisors_mul_le a b

theorem sum_tau_div_le (T : ℕ) : ∑ e ∈ Ioc 0 T, tau e / e ≤ (1 + Real.log T) ^ 2 := by
  have hL : 0 ≤ 1 + Real.log T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast h)]
  calc ∑ e ∈ Ioc 0 T, tau e / e = ∑ e ∈ Ioc 0 T, ∑ a ∈ e.divisors, (1 : ℝ) / e := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_const, nsmul_eq_mul]; ring
    _ = ∑ a ∈ Ioc 0 T, ∑ j ∈ Ioc 0 (T / a), (1 : ℝ) / ((a * j : ℕ) : ℝ) :=
        sum_divisors_swap (fun _ e => (1 : ℝ) / e) T
    _ ≤ ∑ a ∈ Ioc 0 T, (1 + Real.log T) / a := by
        refine sum_le_sum fun a ha => ?_
        have := sum_div_card_le T a (mem_Ioc.mp ha).1
        simpa using this
    _ = (1 + Real.log T) * ∑ a ∈ Ioc 0 T, (1 : ℝ) / a := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
    _ ≤ (1 + Real.log T) * (1 + Real.log T) := by gcongr; exact sum_inv_le T
    _ = _ := by ring

theorem sum_tau_sq_div_le (T : ℕ) : ∑ e ∈ Ioc 0 T, tau e ^ 2 / e ≤ (1 + Real.log T) ^ 4 := by
  calc ∑ e ∈ Ioc 0 T, tau e ^ 2 / e = ∑ e ∈ Ioc 0 T, ∑ a ∈ e.divisors, tau e / e := by
        refine sum_congr rfl fun e _ => ?_
        rw [sum_const, nsmul_eq_mul]; ring
    _ = ∑ a ∈ Ioc 0 T, ∑ j ∈ Ioc 0 (T / a), tau (a * j) / ((a * j : ℕ) : ℝ) :=
        sum_divisors_swap (fun _ e => tau e / e) T
    _ ≤ ∑ a ∈ Ioc 0 T, ∑ j ∈ Ioc 0 T, (tau a / a) * (tau j / j) := by
        refine sum_le_sum fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
        calc ∑ j ∈ Ioc 0 (T / a), tau (a * j) / ((a * j : ℕ) : ℝ)
            ≤ ∑ j ∈ Ioc 0 (T / a), (tau a / a) * (tau j / j) := by
              refine sum_le_sum fun j hj => ?_
              have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Ioc.mp hj).1
              rw [div_mul_div_comm, Nat.cast_mul]
              exact div_le_div_of_nonneg_right (tau_mul_le a j) (by positivity)
          _ ≤ _ := by
              apply sum_le_sum_of_subset_of_nonneg
              · exact Ioc_subset_Ioc_right (Nat.div_le_self _ _)
              · intro j _ _; exact mul_nonneg (div_nonneg (tau_nonneg _) ha0.le)
                  (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ a ∈ Ioc 0 T, tau a / a) * (∑ j ∈ Ioc 0 T, tau j / j) := by rw [sum_mul_sum]
    _ ≤ (1 + Real.log T) ^ 2 * (1 + Real.log T) ^ 2 := by
        have h0 : 0 ≤ ∑ a ∈ Ioc 0 T, tau a / a :=
          sum_nonneg fun a _ => div_nonneg (tau_nonneg _) (Nat.cast_nonneg _)
        exact mul_le_mul (sum_tau_div_le T) (sum_tau_div_le T) h0 (by positivity)
    _ = _ := by ring

theorem sum_tau_le (y : ℕ) : ∑ m ∈ Ioc 0 y, tau m ≤ y * (1 + Real.log y) := by
  calc ∑ m ∈ Ioc 0 y, tau m = ∑ m ∈ Ioc 0 y, ∑ a ∈ m.divisors, (1 : ℝ) := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ a ∈ Ioc 0 y, ∑ j ∈ Ioc 0 (y / a), (1 : ℝ) := sum_divisors_swap (fun _ _ => (1 : ℝ)) y
    _ = ∑ a ∈ Ioc 0 y, ((y / a : ℕ) : ℝ) := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ Ioc 0 y, (y : ℝ) * (1 / a) := by
        refine sum_le_sum fun a _ => ?_
        rw [mul_one_div]; exact Nat.cast_div_le
    _ = y * ∑ a ∈ Ioc 0 y, (1 : ℝ) / a := by rw [mul_sum]
    _ ≤ y * (1 + Real.log y) := by gcongr; exact sum_inv_le y

theorem sum_tau_le' (y t : ℕ) (hyt : y ≤ t) : ∑ m ∈ Ioc 0 y, tau m ≤ y * (1 + Real.log t) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  refine (sum_tau_le y).trans ?_
  gcongr

/-! ### The transfer -/

/-- The squarefree part `μ²(n) c_n`. -/
def sqfPart (c : ℕ → ℝ) (n : ℕ) : ℝ := if Squarefree n then c n else 0

/-- The tail `∑_{e > E, e² ∣ n} μ(e)` of `μ²(n) = ∑_{e² ∣ n} μ(e)`. -/
def rE (E n : ℕ) : ℝ := ∑ e ∈ (Nat.floorRoot 2 n).divisors.filter (fun e => E < e), (μ e : ℝ)

theorem sqf_split (E n : ℕ) (hn : n ≠ 0) :
    (if Squarefree n then (1 : ℝ) else 0) =
      ∑ e ∈ Ioc 0 E, (if e ^ 2 ∣ n then (μ e : ℝ) else 0) + rE E n := by
  rw [← sum_moebius_sq_dvd, rE, ← sum_filter_add_sum_filter_not _ (fun e => e ≤ E)]
  congr 1
  · rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [mem_filter, mem_Ioc, mem_floorRoot_divisors hn]
    constructor
    · rintro ⟨h2, hE⟩
      refine ⟨⟨Nat.pos_of_ne_zero ?_, hE⟩, h2⟩
      rintro rfl; simp at h2; exact hn h2
    · rintro ⟨⟨_, hE⟩, h2⟩; exact ⟨h2, hE⟩
  · apply sum_congr _ (fun _ _ => rfl)
    ext e; simp only [mem_filter, not_le]

theorem Hs_sqfPart (c : ℕ → ℝ) (E d t : ℕ) :
    Hs (sqfPart c) d t = ∑ e ∈ Ioc 0 E, (μ e : ℝ) * Hs c (Nat.lcm d (e ^ 2)) t +
      ∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), c n * rE E n := by
  unfold Hs
  have h1 : ∀ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), sqfPart c n =
      ∑ e ∈ Ioc 0 E, (if e ^ 2 ∣ n then (μ e : ℝ) else 0) * c n + c n * rE E n := by
    intro n hn
    have hn0 : n ≠ 0 := by simp only [mem_filter, mem_Ioc] at hn; omega
    rw [← sum_mul, mul_comm _ (c n), ← mul_add, ← sqf_split E n hn0, sqfPart]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  have : ∀ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), (if e ^ 2 ∣ n then (μ e : ℝ) else 0) * c n =
      (μ e : ℝ) * (if e ^ 2 ∣ n then c n else 0) := by
    intro n _; split_ifs <;> simp
  rw [sum_congr rfl this, ← mul_sum, ← sum_filter, filter_filter, ← mul_sum]
  congr 1
  apply sum_congr (filter_congr ?_) (fun _ _ => rfl)
  intro n _; exact Nat.lcm_dvd_iff.symm

/-- Fibres of `d ↦ lcm(d, m)` have at most `τ(m)` points. -/
theorem sum_lcm_le (G : ℕ → ℝ) (hG : ∀ q, 0 ≤ G q) (D m : ℕ) (hm : 0 < m) :
    ∑ d ∈ Ioc 0 D, G (Nat.lcm d m) ≤ tau m * ∑ q ∈ Ioc 0 (D * m), G q := by
  rw [sum_comp, mul_sum]
  calc ∑ q ∈ (Ioc 0 D).image (fun d => Nat.lcm d m),
        #((Ioc 0 D).filter (fun d => Nat.lcm d m = q)) • G q
      ≤ ∑ q ∈ (Ioc 0 D).image (fun d => Nat.lcm d m), tau m * G q := by
        refine sum_le_sum fun q _ => ?_
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hG q)
        unfold tau
        exact_mod_cast card_le_card_of_injOn (fun d => Nat.gcd d m)
          (fun d _ => Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm.ne'⟩))
          (by
            intro d hd d' hd' h
            simp only [coe_filter, Set.mem_setOf_eq, mem_Ioc] at hd hd'
            have e1 := Nat.gcd_mul_lcm d m
            have e2 := Nat.gcd_mul_lcm d' m
            simp only at h
            rw [h, hd.2, ← hd'.2, e2] at e1
            exact (Nat.eq_of_mul_eq_mul_right hm e1).symm)
    _ ≤ ∑ q ∈ Ioc 0 (D * m), tau m * G q := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          simp only [mem_image, mem_Ioc] at hq ⊢
          obtain ⟨d, ⟨hd0, hdD⟩, rfl⟩ := hq
          exact ⟨Nat.lcm_pos hd0 hm, (Nat.le_of_dvd (Nat.mul_pos hd0 hm) (Nat.lcm_dvd (dvd_mul_right d m) (dvd_mul_left m d))).trans (Nat.mul_le_mul_right m hdD)⟩
        · intro q _ _; exact mul_nonneg (tau_nonneg m) (hG q)

theorem abs_rE_le (E n t : ℕ) (hn : n ∈ Ioc 0 t) :
    |rE E n| ≤ ∑ e ∈ Ioc E t, (if e ^ 2 ∣ n then (1 : ℝ) else 0) := by
  have hn0 : n ≠ 0 := by simp only [mem_Ioc] at hn; omega
  unfold rE
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter]
  calc ∑ e ∈ (Nat.floorRoot 2 n).divisors.filter (fun e => E < e), |(μ e : ℝ)|
      ≤ ∑ e ∈ (Nat.floorRoot 2 n).divisors.filter (fun e => E < e), (1 : ℝ) :=
        sum_le_sum fun e _ => by exact_mod_cast abs_moebius_le_one
    _ ≤ ∑ e ∈ (Ioc E t).filter (fun e => e ^ 2 ∣ n), (1 : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          simp only [mem_filter, mem_floorRoot_divisors hn0, mem_Ioc] at he ⊢
          refine ⟨⟨he.2, ?_⟩, he.1⟩
          have h1 : e ≤ e ^ 2 := by nlinarith
          have h2 := Nat.le_of_dvd (by simp only [mem_Ioc] at hn; omega) he.1
          simp only [mem_Ioc] at hn; omega
        · intro _ _ _; norm_num

/-- The large-`e` error. -/
theorem transfer_error (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (E D t : ℕ) (hE : 1 ≤ E) :
    ∑ d ∈ Ioc 0 D, |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), c n * rE E n| ≤
      t * (1 + Real.log t) ^ 5 / E := by
  have hL : 0 ≤ 1 + Real.log t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h]
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ t by exact_mod_cast h)]
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  calc ∑ d ∈ Ioc 0 D, |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), c n * rE E n|
      ≤ ∑ d ∈ Ioc 0 D, ∑ n ∈ Ioc 0 t, if d ∣ n then |rE E n| else 0 := by
        refine sum_le_sum fun d _ => (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_filter]
        refine sum_le_sum fun n _ => ?_
        split_ifs
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hc n)
        · exact le_rfl
    _ = ∑ n ∈ Ioc 0 t, ∑ d ∈ Ioc 0 D, if d ∣ n then |rE E n| else 0 := sum_comm
    _ ≤ ∑ n ∈ Ioc 0 t, tau n * ∑ e ∈ Ioc E t, (if e ^ 2 ∣ n then (1 : ℝ) else 0) := by
        refine sum_le_sum fun n hn => ?_
        have hn0 : n ≠ 0 := by simp only [mem_Ioc] at hn; omega
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul _ (abs_rE_le E n t hn) (abs_nonneg _) (tau_nonneg _)
        unfold tau
        exact_mod_cast card_le_card (fun d hd => by
          simp only [mem_filter, mem_Ioc] at hd
          exact Nat.mem_divisors.mpr ⟨hd.2, hn0⟩)
    _ = ∑ e ∈ Ioc E t, ∑ n ∈ (Ioc 0 t).filter (fun n => e ^ 2 ∣ n), tau n := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [sum_filter]; refine sum_congr rfl fun n _ => by split_ifs <;> simp
    _ ≤ ∑ e ∈ Ioc E t, tau e ^ 2 / e * (t * (1 + Real.log t) / E) := by
        refine sum_le_sum fun e he => ?_
        have he0 : 0 < e := by simp only [mem_Ioc] at he; omega
        have he1 : (E : ℝ) ≤ e := by simp only [mem_Ioc] at he; exact_mod_cast he.1.le
        have he' : (0 : ℝ) < e := by exact_mod_cast he0
        rw [sum_filter_dvd_eq _ _ (pow_pos he0 2)]
        calc ∑ j ∈ Ioc 0 (t / e ^ 2), tau (e ^ 2 * j)
            ≤ ∑ j ∈ Ioc 0 (t / e ^ 2), tau e ^ 2 * tau j := by
              refine sum_le_sum fun j _ => ?_
              refine (tau_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (tau_nonneg _))
              rw [sq, sq]; exact tau_mul_le e e
          _ = tau e ^ 2 * ∑ j ∈ Ioc 0 (t / e ^ 2), tau j := by rw [mul_sum]
          _ ≤ tau e ^ 2 * (((t / e ^ 2 : ℕ) : ℝ) * (1 + Real.log t)) := by
              gcongr; exact sum_tau_le' _ _ (Nat.div_le_self _ _)
          _ ≤ tau e ^ 2 * ((t : ℝ) / e ^ 2 * (1 + Real.log t)) := by
              gcongr
              exact (Nat.cast_div_le).trans (by push_cast; exact le_rfl)
          _ ≤ tau e ^ 2 / e * (t * (1 + Real.log t) / E) := by
              rw [div_mul_eq_mul_div, mul_div_assoc', div_mul_div_comm]
              have hE0 : (0 : ℝ) < E := by linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h0 : 0 ≤ tau e ^ 2 * (t * (1 + Real.log t)) := by positivity
              have : tau e ^ 2 * (t * (1 + Real.log t)) * (e * E) ≤
                  tau e ^ 2 * (t * (1 + Real.log t)) * e ^ 2 := by
                apply mul_le_mul_of_nonneg_left _ h0
                rw [sq]; exact mul_le_mul_of_nonneg_left he1 he'.le
              nlinarith [this]
    _ = (t * (1 + Real.log t) / E) * ∑ e ∈ Ioc E t, tau e ^ 2 / e := by
        rw [mul_sum]; refine sum_congr rfl fun e _ => by ring
    _ ≤ (t * (1 + Real.log t) / E) * (1 + Real.log t) ^ 4 := by
        gcongr
        refine le_trans ?_ (sum_tau_sq_div_le t)
        apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _))
        intro e _ _; exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Transfer.** The squarefree level is controlled by the full level at moduli `≤ D E²`. -/
theorem transfer (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (E D t : ℕ) (hE : 1 ≤ E) :
    ∑ d ∈ Ioc 0 D, |Hs (sqfPart c) d t| ≤
      (E : ℝ) ^ 3 * ∑ q ∈ Ioc 0 (D * E ^ 2), |Hs c q t| + t * (1 + Real.log t) ^ 5 / E := by
  have hS : 0 ≤ ∑ q ∈ Ioc 0 (D * E ^ 2), |Hs c q t| := sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ d ∈ Ioc 0 D, |Hs (sqfPart c) d t|
      ≤ ∑ d ∈ Ioc 0 D, (∑ e ∈ Ioc 0 E, |Hs c (Nat.lcm d (e ^ 2)) t| +
          |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), c n * rE E n|) := by
        refine sum_le_sum fun d _ => ?_
        rw [Hs_sqfPart c E d t]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one)
    _ = ∑ e ∈ Ioc 0 E, ∑ d ∈ Ioc 0 D, |Hs c (Nat.lcm d (e ^ 2)) t| +
          ∑ d ∈ Ioc 0 D, |∑ n ∈ (Ioc 0 t).filter (fun n => d ∣ n), c n * rE E n| := by
        rw [sum_add_distrib, sum_comm]
    _ ≤ ∑ e ∈ Ioc 0 E, (E : ℝ) ^ 2 * ∑ q ∈ Ioc 0 (D * E ^ 2), |Hs c q t| +
          t * (1 + Real.log t) ^ 5 / E := by
        gcongr ?_ + ?_
        · refine sum_le_sum fun e he => ?_
          have he0 : 0 < e := (mem_Ioc.mp he).1
          have heE : e ≤ E := (mem_Ioc.mp he).2
          refine (sum_lcm_le (fun q => |Hs c q t|) (fun _ => abs_nonneg _) D (e ^ 2)
            (pow_pos he0 2)).trans ?_
          apply mul_le_mul _ _ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · unfold tau
            have := Nat.card_divisors_le_self (e ^ 2)
            have h2 : e ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left heE 2
            exact_mod_cast this.trans h2
          · apply sum_le_sum_of_subset_of_nonneg
            · exact Ioc_subset_Ioc_right (Nat.mul_le_mul_left D (Nat.pow_le_pow_left heE 2))
            · intro _ _ _; exact abs_nonneg _
        · exact transfer_error c hc E D t hE
    _ = _ := by rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring

end

end Failing.Ford
