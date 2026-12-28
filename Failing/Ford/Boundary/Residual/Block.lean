module

public import Failing.Ford.Boundary.Residual.Decomp

@[expose] public section

/-!
# Lemma N: the estimate for one squarefull part

Fix a prime `p`, `r' ≥ 1` and a nondecreasing level `L(m)`. With the weights `w_t(m) = wt p (L m) t`
and `A_t(m) = M_t(r' m)`, put `F(m) = Σ_t w_t(m) |A_t(m)|`. Cauchy–Schwarz over the pairs `(m, t)`
gives `(Σ_{m ∈ S} F(m))² ≤ (log p · #S) · Σ₂`, where `Σ₂ = Σ_{m ≤ M} Σ_t w_t(m) A_t(m)²`. For each
`t` the `m` with `w_t(m) ≠ 0` form an interval, so the mean square of `M_t` bounds the inner sum,
and the windows have total weight `≤ log 3p`:

  `Σ₂ ≤ C₀ r' log(3p) M + e^{2 L(M)}`.
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- `F(m) = Σ_{1 ≤ t < N} w_t(m) |M_t(r' m)|`. -/
def Fsum (p r' : ℕ) (L : ℕ → ℝ) (N m : ℕ) : ℝ :=
  ∑ t ∈ Ico 1 N, wt p (L m) t * |Mpart t (r' * m)|

/-- `Σ₂ = Σ_{m ≤ M} Σ_{1 ≤ t < N} w_t(m) M_t(r' m)²`. -/
def Sig2 (p r' : ℕ) (L : ℕ → ℝ) (N M : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 M, ∑ t ∈ Ico 1 N, wt p (L m) t * Mpart t (r' * m) ^ 2

theorem Fsum_nonneg {p : ℕ} (hp : 1 ≤ p) (r' : ℕ) (L : ℕ → ℝ) (N m : ℕ) : 0 ≤ Fsum p r' L N m :=
  sum_nonneg fun t _ => mul_nonneg (wt_nonneg hp _ t) (abs_nonneg _)

theorem Sig2_nonneg {p : ℕ} (hp : 1 ≤ p) (r' : ℕ) (L : ℕ → ℝ) (N M : ℕ) : 0 ≤ Sig2 p r' L N M :=
  sum_nonneg fun _ _ => sum_nonneg fun t _ => mul_nonneg (wt_nonneg hp _ t) (sq_nonneg _)

/-- **Cauchy–Schwarz over `(m, t)`.** -/
theorem sum_Fsum_sq_le {p : ℕ} (hp : 1 ≤ p) (r' : ℕ) (L : ℕ → ℝ) (N M : ℕ) {S : Finset ℕ}
    (hS : S ⊆ Ioc 0 M) :
    (∑ m ∈ S, Fsum p r' L N m) ^ 2 ≤ (Real.log p * #S) * Sig2 p r' L N M := by
  have hsum : ∑ m ∈ S, Fsum p r' L N m =
      ∑ q ∈ S ×ˢ Ico 1 N, wt p (L q.1) q.2 * |Mpart q.2 (r' * q.1)| := by
    rw [sum_product]; rfl
  rw [hsum]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (S ×ˢ Ico 1 N)
    (f := fun q => wt p (L q.1) q.2) (g := fun q => wt p (L q.1) q.2 * Mpart q.2 (r' * q.1) ^ 2)
    (fun q _ => wt_nonneg hp _ _) (fun q _ => mul_nonneg (wt_nonneg hp _ _) (sq_nonneg _))
    (fun q _ => by rw [mul_pow, sq_abs]; nlinarith [wt_nonneg hp (L q.1) q.2])).trans ?_
  apply mul_le_mul
  · rw [sum_product]
    calc ∑ m ∈ S, ∑ t ∈ Ico 1 N, wt p (L m) t ≤ ∑ _m ∈ S, Real.log p :=
          sum_le_sum fun m _ => sum_wt_le hp _ N
      _ = Real.log p * #S := by rw [sum_const, nsmul_eq_mul]; ring
  · rw [sum_product]
    exact sum_le_sum_of_subset_of_nonneg hS fun m _ _ =>
      sum_nonneg fun t _ => mul_nonneg (wt_nonneg hp _ t) (sq_nonneg _)
  · exact sum_nonneg fun q _ => mul_nonneg (wt_nonneg hp _ _) (sq_nonneg _)
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (Nat.cast_nonneg _)

/-- The square-root form, keeping only the `m` where `F(m)` can be nonzero. -/
theorem sum_Fsum_le {p : ℕ} (hp : 1 ≤ p) (r' : ℕ) (L : ℕ → ℝ) (N M : ℕ) {S Bad : Finset ℕ}
    (hS : S ⊆ Ioc 0 M) (hgood : ∀ m ∈ S, m ∉ Bad → Fsum p r' L N m = 0) :
    ∑ m ∈ S, Fsum p r' L N m ≤
      Real.sqrt (Real.log p * #(S.filter (· ∈ Bad))) * Real.sqrt (Sig2 p r' L N M) := by
  have h1 : ∑ m ∈ S, Fsum p r' L N m = ∑ m ∈ S.filter (· ∈ Bad), Fsum p r' L N m := by
    rw [sum_filter_of_ne]
    intro m hm hF
    by_contra hb
    exact hF (hgood m hm hb)
  rw [h1, ← Real.sqrt_mul (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (Nat.cast_nonneg _))]
  refine Real.le_sqrt_of_sq_le ?_
  exact sum_Fsum_sq_le hp r' L N M ((filter_subset _ _).trans hS)

theorem sum_Ico_telescope' (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Ico a b, (f (t + 1) - f t) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; ring

theorem log_succ_sub_log_nonneg (t : ℕ) : 0 ≤ Real.log (t + 1 : ℕ) - Real.log t := by
  linarith [log_le_log_succ t]

theorem log_succ_sub_log_le {t : ℕ} (ht : 1 ≤ t) :
    Real.log (t + 1 : ℕ) - Real.log t ≤ 1 / t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [← Real.log_div (by positivity) ht'.ne']
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((t + 1 : ℕ) : ℝ) / t by positivity)
  have e : ((t + 1 : ℕ) : ℝ) / t - 1 = 1 / t := by push_cast; field_simp; ring
  linarith

/-- **The windows have total weight `≤ log 3p`.** -/
theorem sum_window_le {p : ℕ} (hp : 1 ≤ p) {U : ℝ} (hU : 0 < U) (N : ℕ) :
    ∑ t ∈ (Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U ∧ U < p * ((t : ℝ) + 1)),
      (Real.log (t + 1 : ℕ) - Real.log t) ≤ Real.log (3 * p) := by
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set t1 := max 1 ⌊U / p⌋₊ with ht1
  set t2 := ⌈U⌉₊ with ht2
  have hsub : (Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U ∧ U < p * ((t : ℝ) + 1)) ⊆ Ico t1 t2 := by
    intro t ht
    simp only [mem_filter, mem_Ico] at ht
    obtain ⟨⟨h1, -⟩, hlt, hgt⟩ := ht
    refine mem_Ico.2 ⟨max_le h1 ?_, Nat.lt_ceil.2 hlt⟩
    have : U / p < (t : ℝ) + 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have := (Nat.floor_lt (by positivity)).2 (show U / p < ((t + 1 : ℕ) : ℝ) by push_cast; exact this)
    omega
  have h3p : 0 ≤ Real.log (3 * p) := Real.log_nonneg (by linarith)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => log_succ_sub_log_nonneg t).trans ?_
  rcases le_or_gt t1 t2 with h12 | h12
  · rw [sum_Ico_telescope' (fun t => Real.log t) h12]
    have ht1r : (1 : ℝ) ≤ t1 := by exact_mod_cast le_max_left 1 _
    have ht2r : (t2 : ℝ) < U + 1 := Nat.ceil_lt_add_one hU.le
    have hkey : (t2 : ℝ) ≤ 3 * p * t1 := by
      rcases le_or_gt U (2 * p) with hU2 | hU2
      · nlinarith
      · have hfl : U / p - 1 < (⌊U / p⌋₊ : ℝ) := Nat.sub_one_lt_floor _
        have hfl' : (⌊U / p⌋₊ : ℝ) ≤ t1 := by exact_mod_cast le_max_right 1 _
        have hUp : U = p * (U / p) := by field_simp
        nlinarith
    have ht2pos : (0 : ℝ) < t2 := by
      have : (0 : ℝ) < t1 := by linarith
      exact_mod_cast (show 0 < t2 from by
        have := Nat.lt_ceil.2 (show ((0 : ℕ) : ℝ) < U by simpa using hU); simpa [ht2] using this)
    rw [← Real.log_div ht2pos.ne' (by linarith)]
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  · rw [Ico_eq_empty (by omega), sum_empty]; exact h3p

theorem sum_lt_le_sq {U : ℝ} (hU : 0 ≤ U) (N : ℕ) :
    ∑ t ∈ (Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U), (t : ℝ) ≤ U ^ 2 := by
  have hsub : (Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U) ⊆ Ico 1 ⌈U⌉₊ := by
    intro t ht
    simp only [mem_filter, mem_Ico] at ht
    exact mem_Ico.2 ⟨ht.1.1, Nat.lt_ceil.2 ht.2⟩
  have hcard : (#((Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U)) : ℝ) ≤ U := by
    have h1 := card_le_card hsub
    rw [Nat.card_Ico] at h1
    have h2 : ((⌈U⌉₊ - 1 : ℕ) : ℝ) ≤ U := by
      have := Nat.ceil_lt_add_one hU
      rcases Nat.eq_zero_or_pos ⌈U⌉₊ with h | h
      · rw [h]; simpa using hU
      · rw [Nat.cast_sub h]; push_cast; linarith
    exact le_trans (by exact_mod_cast h1) h2
  calc ∑ t ∈ (Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U), (t : ℝ)
      ≤ ∑ _t ∈ (Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U), U :=
        sum_le_sum fun t ht => (mem_filter.1 ht).2.le
    _ = #((Ico 1 N).filter (fun t : ℕ => (t : ℝ) < U)) * U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ U * U := by gcongr
    _ = U ^ 2 := by ring


/-- **The bound for `Σ₂`.** -/
theorem Sig2_le {p r' : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r') {L : ℕ → ℝ}
    (hL : ∀ a b : ℕ, 1 ≤ a → a ≤ b → L a ≤ L b) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hC : ∀ y : ℕ, ∑ d1 ∈ Ioc 0 y, ∑ d2 ∈ Ioc 0 y, (μ d1 * μ d2 : ℝ) / (Nat.lcm d1 d2 : ℕ) ≤ C0)
    (N M : ℕ) :
    Sig2 p r' L N M ≤ C0 * r' * Real.log (3 * p) * M + Real.exp (L M) ^ 2 := by
  set cond : ℕ → ℕ → Prop := fun m t => (t : ℝ) < Real.exp (L m) ∧ Real.exp (L m) < p * ((t : ℝ) + 1)
    with hcond
  set J : ℕ → Finset ℕ := fun t => (Ioc 0 M).filter (fun m => cond m t) with hJ
  set ω : ℕ → ℝ := fun t => Real.log (t + 1 : ℕ) - Real.log t with hω
  have hr' : (1 : ℝ) ≤ r' := by exact_mod_cast hr
  -- the bound for one `t`
  have hper : ∀ t ∈ Ico 1 N, ∑ m ∈ Ioc 0 M, wt p (L m) t * Mpart t (r' * m) ^ 2 ≤
      ω t * (C0 * r' * #(J t)) + (if (J t).Nonempty then (t : ℝ) else 0) := by
    intro t ht
    have ht1 : 1 ≤ t := (mem_Ico.1 ht).1
    have hωt : 0 ≤ ω t := log_succ_sub_log_nonneg t
    have hstep : ∑ m ∈ Ioc 0 M, wt p (L m) t * Mpart t (r' * m) ^ 2 =
        ∑ m ∈ J t, wt p (L m) t * Mpart t (r' * m) ^ 2 := by
      rw [hJ, sum_filter_of_ne]
      intro m _ h
      exact wt_ne_zero hp ht1 (left_ne_zero_of_mul h)
    rw [hstep]
    have hle : ∑ m ∈ J t, wt p (L m) t * Mpart t (r' * m) ^ 2 ≤
        ω t * ∑ m ∈ J t, Mpart t (r' * m) ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (wt_le hp _ t) (sq_nonneg _)
    refine hle.trans ?_
    by_cases hne : (J t).Nonempty
    · rw [ite_eq_left hne]
      set a := (J t).min' hne
      set b := (J t).max' hne
      have ha := (J t).min'_mem hne
      have hb := (J t).max'_mem hne
      have haJ := mem_filter.1 ha
      have hbJ := mem_filter.1 hb
      have ha1 : 1 ≤ a := (mem_Ioc.1 haJ.1).1
      have hbM : b ≤ M := (mem_Ioc.1 hbJ.1).2
      have hab : a ≤ b := (J t).min'_le _ hb
      have hsubI : J t ⊆ Icc a b := fun m hm =>
        mem_Icc.2 ⟨(J t).min'_le _ hm, (J t).le_max' _ hm⟩
      have hsubJ : Icc a b ⊆ J t := by
        intro m hm
        obtain ⟨ham, hmb⟩ := mem_Icc.1 hm
        refine mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
        · exact lt_of_lt_of_le haJ.2.1 (Real.exp_le_exp.2 (hL a m ha1 ham))
        · exact lt_of_le_of_lt (Real.exp_le_exp.2 (hL m b (by omega) hmb)) hbJ.2.2
      have hcardI : ((b + 1 - a : ℕ) : ℝ) ≤ #(J t) := by
        have := card_le_card hsubJ
        rw [Nat.card_Icc] at this
        exact_mod_cast this
      have hinj : Set.InjOn (fun m => r' * m) (Icc a b : Set ℕ) := fun x _ y _ hxy =>
        Nat.eq_of_mul_eq_mul_left (by omega) hxy
      have himg : (Icc a b).image (fun m => r' * m) ⊆ Ioc (r' * (a - 1)) (r' * b) := by
        intro k hk
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hk
        obtain ⟨ham, hmb⟩ := mem_Icc.1 hm
        exact mem_Ioc.2 ⟨Nat.mul_lt_mul_of_pos_left (by omega) (by omega),
          Nat.mul_le_mul_left _ hmb⟩
      have hms := Mpart_sq_sum_le hC t (show r' * (a - 1) ≤ r' * b from
        Nat.mul_le_mul_left _ (by omega))
      have hsumI : ∑ m ∈ J t, Mpart t (r' * m) ^ 2 ≤ C0 * r' * #(J t) + (t : ℝ) ^ 2 := by
        calc ∑ m ∈ J t, Mpart t (r' * m) ^ 2 ≤ ∑ m ∈ Icc a b, Mpart t (r' * m) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsubI fun m _ _ => sq_nonneg _
          _ = ∑ k ∈ (Icc a b).image (fun m => r' * m), Mpart t k ^ 2 :=
              (sum_image (f := fun k => Mpart t k ^ 2) hinj).symm
          _ ≤ ∑ k ∈ Ioc (r' * (a - 1)) (r' * b), Mpart t k ^ 2 :=
              sum_le_sum_of_subset_of_nonneg himg fun k _ _ => sq_nonneg _
          _ ≤ C0 * (((r' * b : ℕ) : ℝ) - ((r' * (a - 1) : ℕ) : ℝ)) + (t : ℝ) ^ 2 := hms
          _ = C0 * r' * ((b + 1 - a : ℕ) : ℝ) + (t : ℝ) ^ 2 := by
              rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha1]
              push_cast; ring
          _ ≤ C0 * r' * #(J t) + (t : ℝ) ^ 2 := by gcongr
      have htω : ω t * (t : ℝ) ^ 2 ≤ (t : ℝ) := by
        have h1 : ω t ≤ 1 / t := log_succ_sub_log_le ht1
        have htr : (0 : ℝ) < t := by exact_mod_cast ht1
        calc ω t * (t : ℝ) ^ 2 ≤ 1 / t * (t : ℝ) ^ 2 := by gcongr
          _ = (t : ℝ) := by field_simp
      calc ω t * ∑ m ∈ J t, Mpart t (r' * m) ^ 2 ≤ ω t * (C0 * r' * #(J t) + (t : ℝ) ^ 2) := by
            gcongr
        _ = ω t * (C0 * r' * #(J t)) + ω t * (t : ℝ) ^ 2 := by ring
        _ ≤ ω t * (C0 * r' * #(J t)) + (t : ℝ) := by linarith
    · rw [ite_eq_right hne, not_nonempty_iff_eq_empty.1 hne]; simp
  unfold Sig2
  rw [sum_comm]
  refine (sum_le_sum hper).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · -- the windows
    have hJcard : ∀ t, ((#(J t) : ℕ) : ℝ) = ∑ m ∈ Ioc 0 M, if cond m t then (1 : ℝ) else 0 := by
      intro t; rw [sum_boole]
    calc ∑ t ∈ Ico 1 N, ω t * (C0 * r' * #(J t))
        = C0 * r' * ∑ m ∈ Ioc 0 M, ∑ t ∈ (Ico 1 N).filter (fun t => cond m t), ω t := by
          simp_rw [hJcard, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          rw [sum_filter]
          refine sum_congr rfl fun t _ => ?_
          by_cases hc : cond m t
          · rw [ite_eq_left hc, ite_eq_left hc]; ring
          · rw [ite_eq_right hc, ite_eq_right hc]; ring
      _ ≤ C0 * r' * ∑ _m ∈ Ioc 0 M, Real.log (3 * p) := by
          gcongr with m hm
          exact sum_window_le hp (Real.exp_pos _) N
      _ = C0 * r' * Real.log (3 * p) * M := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]; ring
  · -- the error terms
    calc ∑ t ∈ Ico 1 N, (if (J t).Nonempty then (t : ℝ) else 0)
        ≤ ∑ t ∈ Ico 1 N, (if (t : ℝ) < Real.exp (L M) then (t : ℝ) else 0) := by
          refine sum_le_sum fun t _ => ?_
          by_cases hne : (J t).Nonempty
          · obtain ⟨m, hm⟩ := hne
            have hmJ := mem_filter.1 hm
            have hm1 := mem_Ioc.1 hmJ.1
            have : (t : ℝ) < Real.exp (L M) :=
              lt_of_lt_of_le hmJ.2.1 (Real.exp_le_exp.2 (hL m M hm1.1 hm1.2))
            rw [ite_eq_left ⟨m, hm⟩, ite_eq_left this]
          · rw [ite_eq_right hne]; split_ifs <;> positivity
      _ = ∑ t ∈ (Ico 1 N).filter (fun t : ℕ => (t : ℝ) < Real.exp (L M)), (t : ℝ) :=
          (sum_filter _ _).symm
      _ ≤ Real.exp (L M) ^ 2 := sum_lt_le_sq (Real.exp_pos _).le N

end

end Failing.Ford
