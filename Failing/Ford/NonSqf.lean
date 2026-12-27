module

public import Failing.Ford.LambdaK

@[expose] public section

/-!
# The `Λ_k`-mass of non-squarefree integers

`N_k(x) = ∑_{n ≤ x, n not squarefree} Λ_k(n) ≤ C_k x (1 + log x)^{k-2} + (log x)^k √x (1 + log₂ x)`,
with `C_1 = 0`. (Lemma 2 of the Ford note.) Proof: write `n = p^a m` with `a ≥ 2`, `p ∤ m`, apply the
coprime Leibniz rule and the Chebyshev-type bound for `∑ Λ_j`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

theorem LK_prime_pow_zero {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : a ≠ 0) : LK 0 (p ^ a) = 0 := by
  rw [LK_prime_pow hp 0 a ha]; simp

theorem LK_le_log_pow_of_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) (ha : a ≠ 0) :
    LK k (p ^ a) ≤ Real.log ((p ^ a : ℕ) : ℝ) ^ k := by
  rw [LK_prime_pow hp k a ha]
  push_cast; rw [Real.log_pow]
  have : 0 ≤ (((a - 1 : ℕ) : ℝ) * Real.log p) ^ k :=
    pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))) _
  linarith

/-- `u^j - v^j ≤ j u^{j-1} (u - v)` for `0 ≤ v ≤ u`. -/
theorem pow_sub_pow_le_mul (u v : ℝ) (hv : 0 ≤ v) (huv : v ≤ u) (j : ℕ) :
    u ^ j - v ^ j ≤ j * u ^ (j - 1) * (u - v) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  calc ∑ i ∈ range j, u ^ i * v ^ (j - 1 - i) ≤ ∑ _i ∈ range j, u ^ (j - 1) := by
        refine sum_le_sum fun i hi => ?_
        have hi' : i ≤ j - 1 := by have := mem_range.mp hi; omega
        calc u ^ i * v ^ (j - 1 - i) ≤ u ^ i * u ^ (j - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv huv _) (pow_nonneg (hv.trans huv) _)
          _ = u ^ (j - 1) := by rw [← pow_add]; congr 1; omega
    _ = j * u ^ (j - 1) := by simp

theorem LK_prime_pow_le {p : ℕ} (hp : p.Prime) (j a : ℕ) (ha : a ≠ 0) {x : ℕ} (hx : p ^ a ≤ x) :
    LK j (p ^ a) ≤ j * Real.log x ^ (j - 1) * Real.log p := by
  rw [LK_prime_pow hp j a ha]
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ha)]; simp
  have h1 := pow_sub_pow_le_mul ((a : ℝ) * Real.log p) (((a - 1 : ℕ) : ℝ) * Real.log p)
    (mul_nonneg (Nat.cast_nonneg _) hl)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le a 1) hl) j
  refine h1.trans ?_
  rw [hcast, show (a : ℝ) * Real.log p - ((a : ℝ) - 1) * Real.log p = Real.log p by ring]
  apply mul_le_mul_of_nonneg_right _ hl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hl)
  rw [← Real.log_pow]
  have hpa : (0 : ℝ) < (p : ℝ) ^ a := by have := hp.pos; positivity
  exact Real.log_le_log hpa (by exact_mod_cast hx)

/-- Grouping the multiples of `p²` by the exact power of `p`. -/
theorem sum_sq_dvd_eq {p : ℕ} (hp : p.Prime) (x : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Ioc 0 x).filter (fun n => p ^ 2 ∣ n), f n =
      ∑ a ∈ Icc 2 x, ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m), f (p ^ a * m) := by
  rw [sum_sigma']
  refine sum_bij' (fun n _ => ⟨n.factorization p, n / p ^ n.factorization p⟩)
    (fun am _ => p ^ am.1 * am.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hn0, hnx⟩, hdvd⟩ := hn
    have hn0' : n ≠ 0 := by omega
    have ha : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0').mp hdvd
    simp only [mem_sigma, mem_Icc, mem_filter, mem_Ioc]
    refine ⟨⟨ha, ?_⟩, ⟨Nat.pos_of_ne_zero ?_, ?_⟩, Nat.not_dvd_ordCompl hp hn0'⟩
    · exact (Nat.lt_pow_self hp.one_lt).le.trans ((Nat.ordProj_le p hn0').trans hnx)
    · exact (Nat.ordCompl_pos p hn0').ne'
    · rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _)]
      calc n / p ^ n.factorization p * p ^ n.factorization p = n := by
            rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
        _ ≤ x := hnx
  · intro am ham
    simp only [mem_sigma, mem_Icc, mem_filter, mem_Ioc] at ham
    obtain ⟨⟨ha2, _⟩, ⟨hm0, hmx⟩, _⟩ := ham
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨Nat.mul_pos (pow_pos hp.pos _) hm0, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _)] at hmx; linarith [mul_comm am.2 (p ^ am.1)]
    · exact Dvd.dvd.mul_right (pow_dvd_pow p ha2) _
  · intro n hn
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  · intro am ham
    simp only [mem_sigma, mem_Icc, mem_filter, mem_Ioc] at ham
    obtain ⟨⟨ha2, _⟩, ⟨hm0, _⟩, hpm⟩ := ham
    have hm0' : am.2 ≠ 0 := by omega
    have hfac : (p ^ am.1 * am.2).factorization p = am.1 := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm,
        add_zero]
    ext
    · exact hfac
    · simp only; rw [hfac, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  · intro n _; exact congrArg f (Nat.ordProj_mul_ordCompl_eq_self n p).symm

/-- The constant `∑_{n ≥ 1} 4 n^{-3/2}`, which bounds `∑_p ∑_{a ≥ 2} log p / p^a`. -/
def Kpp : ℝ := ∑' n : ℕ, 4 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹

theorem summable_Kpp : Summable fun n : ℕ => 4 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
  (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4

theorem sum_geom_tail_le {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    ∑ a ∈ Icc 2 x, ((p : ℝ) ^ a)⁻¹ ≤ 2 / (p : ℝ) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp'
  calc ∑ a ∈ Icc 2 x, ((p : ℝ) ^ a)⁻¹
      = ∑ b ∈ range (x + 1 - 2), ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ b := by
        rw [show Icc 2 x = Ico 2 (x + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
          sum_Ico_eq_sum_range]
        refine sum_congr rfl fun b _ => ?_
        rw [← pow_add, inv_pow]
    _ ≤ ∑ b ∈ range (x + 1), ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ b :=
        sum_le_sum_of_subset_of_nonneg (fun b hb => by simp only [mem_range] at hb ⊢; omega)
          fun _ _ _ => by positivity
    _ = ((p : ℝ)⁻¹) ^ 2 * ∑ a ∈ range (x + 1), ((p : ℝ)⁻¹) ^ a := by rw [mul_sum]
    _ ≤ ((p : ℝ)⁻¹) ^ 2 * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq (by linarith) _]
        rw [div_le_iff_of_neg (by linarith)]
        have : 0 ≤ ((p : ℝ)⁻¹) ^ (x + 1) := by positivity
        nlinarith
    _ = 2 / (p : ℝ) ^ 2 := by rw [inv_pow]; ring

theorem log_le_two_sqrt (n : ℕ) : Real.log n ≤ 2 * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at this
  linarith

theorem sum_log_div_pow_le (x : ℕ) :
    ∑ p ∈ (Ioc 0 x).filter Nat.Prime, ∑ a ∈ Icc 2 x, Real.log p / (p : ℝ) ^ a ≤ Kpp := by
  calc ∑ p ∈ (Ioc 0 x).filter Nat.Prime, ∑ a ∈ Icc 2 x, Real.log p / (p : ℝ) ^ a
      ≤ ∑ p ∈ (Ioc 0 x).filter Nat.Prime, 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        refine sum_le_sum fun p hp => ?_
        have hpp := (mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hp0 : (0 : ℝ) < p := by linarith
        simp_rw [div_eq_mul_inv]; rw [← mul_sum]
        have hg := sum_geom_tail_le hpp.two_le x
        have hl := log_le_two_sqrt p
        have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
        calc Real.log p * ∑ a ∈ Icc 2 x, ((p : ℝ) ^ a)⁻¹ ≤ (2 * Real.sqrt p) * (2 / (p : ℝ) ^ 2) :=
              mul_le_mul hl hg (sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 4 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
              rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 2 - 1 / 2 by norm_num,
                Real.rpow_sub hp0, Real.rpow_two]
              field_simp
              ring
    _ ≤ Kpp := Summable.sum_le_tsum _ (fun _ _ => by positivity) summable_Kpp

/-- Counting prime powers `p^a ≤ x` with `a ≥ 2`. -/
theorem card_prime_pow_le (x : ℕ) :
    ∑ p ∈ (Ioc 0 x).filter Nat.Prime, ∑ a ∈ Icc 2 x, (if p ^ a ≤ x then (1 : ℝ) else 0) ≤
      (Nat.sqrt x : ℝ) * (Nat.log 2 x + 1) := by
  calc ∑ p ∈ (Ioc 0 x).filter Nat.Prime, ∑ a ∈ Icc 2 x, (if p ^ a ≤ x then (1 : ℝ) else 0)
      ≤ ∑ p ∈ Icc 1 (Nat.sqrt x), ∑ a ∈ range (Nat.log 2 x + 1), (1 : ℝ) := by
        rw [← sum_filter_add_sum_filter_not ((Ioc 0 x).filter Nat.Prime) (fun p => p ≤ Nat.sqrt x)]
        have hzero : ∑ p ∈ ((Ioc 0 x).filter Nat.Prime).filter (fun p => ¬ p ≤ Nat.sqrt x),
            ∑ a ∈ Icc 2 x, (if p ^ a ≤ x then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun p hp => sum_eq_zero fun a ha => ?_
          rw [if_neg]
          intro h
          have hp' := (mem_filter.mp hp).2
          have ha2 := (mem_Icc.mp ha).1
          apply hp'
          rw [Nat.le_sqrt]
          calc p * p = p ^ 2 := (sq p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right (mem_filter.mp (mem_filter.mp hp).1).2.pos ha2
            _ ≤ x := h
        rw [hzero, add_zero]
        refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ?_)
        · have hp2 := (mem_filter.mp (mem_filter.mp hp).1).2.two_le
          calc ∑ a ∈ Icc 2 x, (if p ^ a ≤ x then (1 : ℝ) else 0)
              ≤ ∑ a ∈ Icc 2 x, (if a ≤ Nat.log 2 x then (1 : ℝ) else 0) := by
                refine sum_le_sum fun a _ => ?_
                by_cases h1 : p ^ a ≤ x
                · have : a ≤ Nat.log 2 x :=
                    Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp2 a).trans h1)
                  simp [h1, this]
                · simp only [h1, if_false]; split_ifs <;> norm_num
            _ = #((Icc 2 x).filter (fun a => a ≤ Nat.log 2 x)) := by rw [sum_boole]
            _ ≤ ∑ a ∈ range (Nat.log 2 x + 1), (1 : ℝ) := by
                rw [sum_const, card_range, nsmul_eq_mul, mul_one]
                exact_mod_cast (card_le_card (fun a ha => by
                  simp only [mem_filter, mem_Icc] at ha
                  simp only [mem_range]; omega)).trans (card_range _).le
        · intro p hp
          simp only [mem_filter, mem_Ioc] at hp
          simp only [mem_Icc]
          exact ⟨hp.1.1.1, hp.2⟩
        · positivity
    _ = (Nat.sqrt x : ℝ) * (Nat.log 2 x + 1) := by simp; ring

/-- **Lemma 2.** The `Λ_k`-mass of the non-squarefree integers. -/
theorem nonsqf_mass_le (k : ℕ) (hk : 1 ≤ k) (x : ℕ) :
    ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), LK k n ≤
      (∑ j ∈ Ico 1 k, (k.choose j : ℝ) * j * 7 ^ k) * Kpp * x * (1 + Real.log x) ^ (k - 2) +
      Real.log x ^ k * ((Nat.sqrt x : ℝ) * (Nat.log 2 x + 1)) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  set P := (Ioc 0 x).filter Nat.Prime
  -- Step A: overcount by a prime `p` with `p² ∣ n`.
  have hA : ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), LK k n ≤
      ∑ p ∈ P, ∑ n ∈ (Ioc 0 x).filter (fun n => p ^ 2 ∣ n), LK k n := by
    calc ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), LK k n
        ≤ ∑ n ∈ (Ioc 0 x).filter (fun n => ¬ Squarefree n), ∑ p ∈ P.filter (fun p => p ^ 2 ∣ n),
            LK k n := by
          refine sum_le_sum fun n hn => ?_
          simp only [mem_filter, mem_Ioc] at hn
          obtain ⟨p, hp, hpn⟩ : ∃ p, p.Prime ∧ p * p ∣ n := by
            have := hn.2
            rw [Nat.squarefree_iff_prime_squarefree] at this
            push Not at this
            exact this
          have hpP : p ∈ P.filter (fun p => p ^ 2 ∣ n) := by
            simp only [P, mem_filter, mem_Ioc]
            refine ⟨⟨⟨hp.pos, (Nat.le_of_dvd hn.1.1 (dvd_trans (dvd_mul_right p p) hpn)).trans hn.1.2⟩,
              hp⟩, by rwa [sq]⟩
          exact single_le_sum (f := fun _ => LK k n) (fun _ _ => LK_nonneg k n) hpP
      _ ≤ ∑ n ∈ Ioc 0 x, ∑ p ∈ P.filter (fun p => p ^ 2 ∣ n), LK k n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => sum_nonneg fun _ _ => LK_nonneg k _
      _ = ∑ p ∈ P, ∑ n ∈ (Ioc 0 x).filter (fun n => p ^ 2 ∣ n), LK k n := by
          simp_rw [sum_filter]; rw [sum_comm]
  refine hA.trans ?_
  -- Step B: write `n = p^a m` and expand by Leibniz.
  set Cst := ∑ j ∈ Ico 1 k, (k.choose j : ℝ) * j * 7 ^ k
  have hB : ∀ p ∈ P, ∑ n ∈ (Ioc 0 x).filter (fun n => p ^ 2 ∣ n), LK k n ≤
      Cst * x * (1 + Real.log x) ^ (k - 2) * ∑ a ∈ Icc 2 x, Real.log p / (p : ℝ) ^ a +
        Real.log x ^ k * ∑ a ∈ Icc 2 x, (if p ^ a ≤ x then (1 : ℝ) else 0) := by
    intro p hpP
    have hp : p.Prime := (mem_filter.mp hpP).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [sum_sq_dvd_eq hp x, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have ha2 := (mem_Icc.mp ha).1
    have ha0 : a ≠ 0 := by omega
    -- Leibniz in each term
    have hterm : ∀ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m),
        LK k (p ^ a * m) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * LK j (p ^ a) * LK (k - j) m := by
      intro m hm
      simp only [mem_filter, mem_Ioc] at hm
      exact LK_mul_coprime (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm.2))
        (pow_ne_zero _ hp.ne_zero) (by omega) k
    rw [sum_congr rfl hterm, sum_comm]
    -- split `j ∈ [0, k]` into `j = 0` (vanishes), `1 ≤ j < k`, `j = k`
    rw [show range (k + 1) = insert k (insert 0 (Ico 1 k)) by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega]
    rw [sum_insert (by simp; omega), sum_insert (by simp)]
    simp only [LK_prime_pow_zero hp a ha0, mul_zero, zero_mul, sum_const_zero, zero_add]
    by_cases hpa : p ^ a ≤ x
    · have hmid : ∀ j ∈ Ico 1 k, ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m),
          (k.choose j : ℝ) * LK j (p ^ a) * LK (k - j) m ≤
          (k.choose j : ℝ) * j * 7 ^ k * x * (1 + Real.log x) ^ (k - 2) * (Real.log p / (p : ℝ) ^ a) := by
        intro j hj
        have hj1 := (mem_Ico.mp hj).1
        have hjk := (mem_Ico.mp hj).2
        rw [← mul_sum]
        have hS : ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m), LK (k - j) m ≤
            7 ^ (k - j) * ((x : ℝ) / (p : ℝ) ^ a) * (1 + Real.log x) ^ (k - j - 1) := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => LK_nonneg _ _).trans ?_
          refine (sum_LK_le (k - j) (by omega) _).trans ?_
          have hq : ((x / p ^ a : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) ^ a := by
            have := Nat.cast_div_le (α := ℝ) (m := x) (n := p ^ a); push_cast at this; exact this
          apply mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) _ (by
            rcases Nat.eq_zero_or_pos (x / p ^ a) with h0 | hpos
            · rw [h0]; simp
            · exact pow_nonneg (by
                have := Real.log_nonneg (show (1 : ℝ) ≤ ((x / p ^ a : ℕ) : ℝ) by exact_mod_cast hpos)
                linarith) _) (by positivity)
          apply pow_le_pow_left₀
          · rcases Nat.eq_zero_or_pos (x / p ^ a) with h0 | hpos
            · rw [h0]; simp
            · have := Real.log_nonneg (show (1 : ℝ) ≤ ((x / p ^ a : ℕ) : ℝ) by exact_mod_cast hpos)
              linarith
          · rcases Nat.eq_zero_or_pos (x / p ^ a) with h0 | hpos
            · rw [h0]; simp [hlogx]
            · have := Real.log_le_log (by exact_mod_cast hpos)
                (show ((x / p ^ a : ℕ) : ℝ) ≤ x by exact_mod_cast Nat.div_le_self x _)
              linarith
        have hL := LK_prime_pow_le hp j a ha0 hpa
        have hLnn := LK_prime_pow_nonneg hp j a ha0
        calc (k.choose j : ℝ) * LK j (p ^ a) *
              ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m), LK (k - j) m
            ≤ (k.choose j : ℝ) * (j * Real.log x ^ (j - 1) * Real.log p) *
              (7 ^ (k - j) * ((x : ℝ) / (p : ℝ) ^ a) * (1 + Real.log x) ^ (k - j - 1)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) hS
                (sum_nonneg fun _ _ => LK_nonneg _ _)
              exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
          _ ≤ _ := by
              have h1 : Real.log x ^ (j - 1) ≤ (1 + Real.log x) ^ (j - 1) :=
                pow_le_pow_left₀ hlogx (by linarith) _
              have h7 : (7 : ℝ) ^ (k - j) ≤ 7 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
              have hpow : (1 + Real.log x) ^ (j - 1) * (1 + Real.log x) ^ (k - j - 1) =
                  (1 + Real.log x) ^ (k - 2) := by rw [← pow_add]; congr 1; omega
              have hxp : 0 ≤ (x : ℝ) / (p : ℝ) ^ a := by positivity
              have e1 : (k.choose j : ℝ) * (j * Real.log x ^ (j - 1) * Real.log p) *
                  (7 ^ (k - j) * ((x : ℝ) / (p : ℝ) ^ a) * (1 + Real.log x) ^ (k - j - 1)) ≤
                  (k.choose j : ℝ) * (j * (1 + Real.log x) ^ (j - 1) * Real.log p) *
                  (7 ^ k * ((x : ℝ) / (p : ℝ) ^ a) * (1 + Real.log x) ^ (k - j - 1)) := by
                gcongr
              refine e1.trans (le_of_eq ?_)
              rw [div_eq_mul_inv, div_eq_mul_inv, ← hpow]; ring
      have hlast : ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m),
          (k.choose k : ℝ) * LK k (p ^ a) * LK (k - k) m ≤ Real.log x ^ k * 1 := by
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
        rw [← mul_sum]
        have hsum : ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m), LK 0 m ≤ 1 := by
          rw [LK_zero]
          calc ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m), (1 : ArithmeticFunction ℝ) m
              ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ArithmeticFunction ℝ) m := by
                rw [← sum_filter_add_sum_filter_not _ (fun m => m = 1)]
                have h0 : ∑ m ∈ ((Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m)).filter (fun m => ¬ m = 1),
                    (1 : ArithmeticFunction ℝ) m = 0 :=
                  sum_eq_zero fun m hm => by simp [(mem_filter.mp hm).2]
                rw [h0, add_zero]
                exact sum_le_sum_of_subset_of_nonneg (fun m hm => by simp [(mem_filter.mp hm).2])
                  fun m _ _ => by by_cases h : m = 1 <;> simp [h]
            _ = 1 := by simp
        have hL : LK k (p ^ a) ≤ Real.log x ^ k := by
          refine (LK_le_log_pow_of_prime_pow hp k a ha0).trans ?_
          apply pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ hp.pos))
          exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos a) (by exact_mod_cast hpa)
        exact mul_le_mul hL hsum (sum_nonneg fun _ _ => LK_nonneg _ _) (pow_nonneg hlogx _)
      rw [if_pos hpa, mul_one]
      calc (∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m),
              (k.choose k : ℝ) * LK k (p ^ a) * LK (k - k) m) +
            ∑ j ∈ Ico 1 k, ∑ m ∈ (Ioc 0 (x / p ^ a)).filter (fun m => ¬ p ∣ m),
              (k.choose j : ℝ) * LK j (p ^ a) * LK (k - j) m
          ≤ Real.log x ^ k * 1 + ∑ j ∈ Ico 1 k, (k.choose j : ℝ) * j * 7 ^ k * x *
              (1 + Real.log x) ^ (k - 2) * (Real.log p / (p : ℝ) ^ a) :=
            add_le_add hlast (sum_le_sum hmid)
        _ = _ := by rw [mul_one, add_comm, ← sum_mul, ← sum_mul, ← sum_mul]
    · -- `p^a > x`: the `m`-range is empty
      have hempty : Ioc 0 (x / p ^ a) = ∅ := by
        rw [Nat.div_eq_of_lt (not_le.mp hpa)]; rfl
      simp only [hempty, filter_empty, sum_empty, sum_const_zero, hpa, if_false, mul_zero, add_zero]
      exact mul_nonneg (by positivity) (div_nonneg hlogp (by positivity))
  refine (sum_le_sum hB).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (card_prime_pow_le x) (pow_nonneg hlogx _))
  have hK := sum_log_div_pow_le x
  have hc : 0 ≤ Cst := sum_nonneg fun _ _ => by positivity
  calc Cst * x * (1 + Real.log x) ^ (k - 2) * ∑ p ∈ P, ∑ a ∈ Icc 2 x, Real.log p / (p : ℝ) ^ a
      ≤ Cst * x * (1 + Real.log x) ^ (k - 2) * Kpp :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

end

end Failing.Ford
