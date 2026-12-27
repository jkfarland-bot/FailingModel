module

public import Failing.Skel.Basic

@[expose] public section

/-!
# Root bounds, polynomials at `ω`, and choosing `δ`
-/

open Polynomial ArchimedeanClass Hyperreal

namespace Failing.Skel

/-- **Cauchy's bound.** -/
lemma cauchy (P : ℝ*[X]) (hd : 0 < P.natDegree) {y : ℝ*} (hy : P.eval y = 0) :
    |y| ≤ max 1 (∑ i ∈ Finset.range P.natDegree, |P.coeff i| / |P.leadingCoeff|) := by
  set d := P.natDegree
  set L := P.leadingCoeff
  have hL : L ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hd)
  have hL' : 0 < |L| := abs_pos.2 hL
  by_contra h
  push Not at h
  obtain ⟨h1, hB⟩ := max_lt_iff.1 h
  rw [← Finset.sum_div, div_lt_iff₀ hL'] at hB
  set T := ∑ i ∈ Finset.range d, |P.coeff i|
  rw [eval_eq_sum_range, Finset.sum_range_succ] at hy
  have hy0 : 0 < |y| := zero_lt_one.trans h1
  have hpow : ∀ i < d, |y| ^ i ≤ |y| ^ (d - 1) := fun i hi =>
    pow_le_pow_right₀ h1.le (by omega)
  have h2 : |L| * |y| ^ d ≤ T * |y| ^ (d - 1) := by
    have : L * y ^ d = -∑ i ∈ Finset.range d, P.coeff i * y ^ i := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hy
    calc |L| * |y| ^ d = |L * y ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ Finset.range d, P.coeff i * y ^ i| := by rw [this, abs_neg]
      _ ≤ ∑ i ∈ Finset.range d, |P.coeff i * y ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * |y| ^ (d - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (hpow i (Finset.mem_range.1 hi)) (abs_nonneg _)
      _ = T * |y| ^ (d - 1) := by rw [Finset.sum_mul]
  have h3 : T * |y| ^ (d - 1) < |L| * |y| * |y| ^ (d - 1) :=
    mul_lt_mul_of_pos_right (by linarith) (pow_pos hy0 _)
  have h4 : |L| * |y| * |y| ^ (d - 1) = |L| * |y| ^ d := by
    rw [mul_assoc, ← pow_succ']; congr 2; omega
  linarith

lemma common_bound (c : ℕ → ℝ*) (n : ℕ) (h : ∀ i < n, ∃ k : ℕ, |c i| ≤ ω ^ k) :
    ∃ K : ℕ, ∀ i < n, |c i| ≤ ω ^ K := by
  induction n with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih fun i hi => h i (by omega)
    obtain ⟨k, hk⟩ := h n (by omega)
    refine ⟨max K k, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (hK i hi).trans (omega_pow_mono (le_max_left _ _))
    · exact hk.trans (omega_pow_mono (le_max_right _ _))

/-- Roots of a nonzero polynomial with tame coefficients are bounded by a power of `ω`. -/
lemma root_bound (P : ℝ*[X]) (hP : P ≠ 0) (hc : ∀ i, Tame (P.coeff i)) {y : ℝ*}
    (hy : P.eval y = 0) : ∃ k : ℕ, |y| ≤ ω ^ k := by
  rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
  · rw [eq_C_of_natDegree_eq_zero hd, eval_C] at hy
    exact absurd (by rw [eq_C_of_natDegree_eq_zero hd, hy, C_0]) hP
  set L := P.leadingCoeff
  have hL : L ≠ 0 := leadingCoeff_ne_zero.2 hP
  obtain ⟨k0, hk0⟩ := tame_le (tame_inv (hc P.natDegree))
  obtain ⟨K, hK⟩ := common_bound (fun i => P.coeff i) P.natDegree
    fun i _ => tame_le (hc i)
  refine ⟨K + k0 + 1, (cauchy P hd hy).trans (max_le ?_ ?_)⟩
  · calc (1 : ℝ*) = ω ^ 0 := (pow_zero _).symm
      _ ≤ ω ^ (K + k0 + 1) := omega_pow_mono (by omega)
  · have hb : ∀ i ∈ Finset.range P.natDegree, |P.coeff i| / |L| ≤ ω ^ (K + k0) := by
      intro i hi
      rw [div_eq_mul_inv, ← abs_inv, pow_add]
      exact mul_le_mul (hK i (Finset.mem_range.1 hi)) hk0 (abs_nonneg _) (omega_pow_pos _).le
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (natCast_lt_omega _).le (omega_pow_pos _).le

/-- **Algebraic elements over a tame field are tame.** -/
lemma alg_tame (F : Subfield ℝ*) (hF : TameField F) {y : ℝ*} (hy : IsAlgebraic F y) : Tame y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact Or.inl rfl
  obtain ⟨p, hp0, hpy⟩ := hy
  set P : ℝ*[X] := p.map F.subtype
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff F.subtype_injective).2 hp0
  have hPc : ∀ i, Tame (P.coeff i) := by
    intro i; rw [coeff_map]; exact hF _ (p.coeff i).2
  have hPy : P.eval y = 0 := by rw [eval_map]; exact hpy
  obtain ⟨k1, hk1⟩ := root_bound P hP0 hPc hPy
  -- the reciprocal is a root of the reverse
  let _ := invertibleOfNonzero hy0
  have hrev : P.reverse.eval y⁻¹ = 0 := by
    have := eval₂_reverse_mul_pow (RingHom.id ℝ*) y P
    rw [← eval, ← eval, hPy, invOf_eq_inv] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hy0)
  have hrc : ∀ i, Tame (P.reverse.coeff i) := fun i => by rw [coeff_reverse]; exact hPc _
  obtain ⟨k2, hk2⟩ := root_bound P.reverse (by rwa [Ne, reverse_eq_zero]) hrc hrev
  refine Or.inr ⟨max k1 k2, ?_, hk1.trans (omega_pow_mono (le_max_left _ _))⟩
  rw [abs_inv] at hk2
  have hy' : 0 < |y| := abs_pos.2 hy0
  calc (ω ^ max k1 k2)⁻¹ ≤ (ω ^ k2)⁻¹ := omega_pow_inv_mono (le_max_right _ _)
    _ ≤ |y| := by rw [inv_le_comm₀ (omega_pow_pos _) hy']; exact hk2

/-! ### Polynomials with rational coefficients at `ω` -/

lemma omega_poly (P : ℝ*[X]) (hP : P ≠ 0) (hc : ∀ i, ∃ q : ℚ, P.coeff i = q) :
    P.eval ω ≠ 0 ∧ Tame (P.eval ω) ∧ (0 < P.natDegree → ¬ Bdd (P.eval ω)) := by
  set d := P.natDegree
  set L := P.leadingCoeff
  have hL : L ≠ 0 := leadingCoeff_ne_zero.2 hP
  obtain ⟨qL, hqL⟩ := hc d
  have hLq : L = (qL : ℝ*) := hqL
  have hqL0 : qL ≠ 0 := by rintro rfl; exact hL (by rw [hLq]; simp)
  set T := ∑ i ∈ Finset.range d, |P.coeff i|
  have hTb : Bdd T := by
    have : ∀ n, Bdd (∑ i ∈ Finset.range n, |P.coeff i|) := by
      intro n; induction n with
      | zero => simp [bdd_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        obtain ⟨q, hq⟩ := hc n
        refine bdd_add ih ?_
        rw [hq]; exact bdd_of_abs_le (bdd_rat |q|) (by simp)
    exact this d
  have hL' : 0 < |L| := abs_pos.2 hL
  -- `2T/|L| < ω`
  have hTω : T / |L| * 2 < ω := by
    have hb : Bdd (T / |L| * 2) := by
      rw [div_eq_mul_inv]
      refine bdd_mul (bdd_mul hTb ?_) (bdd_of_abs_le (bdd_rat 2) (by simp))
      rw [← abs_inv, hLq, ← Rat.cast_inv]
      exact bdd_of_abs_le (bdd_rat |qL⁻¹|) (by simp)
    obtain ⟨n, hn⟩ := bdd_iff.1 hb
    exact (le_abs_self _).trans hn |>.trans_lt (natCast_lt_omega n)
  have hsplit : P.eval ω = L * ω ^ d + ∑ i ∈ Finset.range d, P.coeff i * ω ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
  have hlow : ∑ i ∈ Finset.range d, |P.coeff i * ω ^ i| ≤ |L| / 2 * ω ^ d := by
    have hi : ∀ i ∈ Finset.range d, |P.coeff i * ω ^ i| ≤ |P.coeff i| * (ω ^ d / ω) := by
      intro i hi
      rw [abs_mul, abs_of_pos (pow_pos omega_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [le_div_iff₀ omega_pos, ← pow_succ]
      exact omega_pow_mono (by simp at hi; omega)
    refine (Finset.sum_le_sum hi).trans ?_
    rw [← Finset.sum_mul]
    have : T / ω ≤ |L| / 2 := by
      rw [div_le_div_iff₀ omega_pos two_pos]
      have := hTω
      rw [div_mul_eq_mul_div, div_lt_iff₀ hL'] at this
      linarith
    calc T * (ω ^ d / ω) = T / ω * ω ^ d := by ring
      _ ≤ |L| / 2 * ω ^ d := mul_le_mul_of_nonneg_right this (omega_pow_pos _).le
  have hge : |L| / 2 * ω ^ d ≤ |P.eval ω| := by
    rw [hsplit]
    have h1 := abs_sub_abs_le_abs_sub (L * ω ^ d) (-∑ i ∈ Finset.range d, P.coeff i * ω ^ i)
    rw [sub_neg_eq_add, abs_neg] at h1
    have h2 := Finset.abs_sum_le_sum_abs (fun i => P.coeff i * ω ^ i) (Finset.range d)
    rw [abs_mul, abs_of_pos (omega_pow_pos d)] at h1
    linarith
  have hle : |P.eval ω| ≤ (T + |L|) * ω ^ d := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (omega_pow_pos d)]
    have h2 := Finset.abs_sum_le_sum_abs (fun i => P.coeff i * ω ^ i) (Finset.range d)
    have : ∑ i ∈ Finset.range d, |P.coeff i * ω ^ i| ≤ T * ω ^ d := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_pos (pow_pos omega_pos _)]
      exact mul_le_mul_of_nonneg_left (omega_pow_mono (by simp at hi; omega)) (abs_nonneg _)
    linarith
  set r : ℝ := |(qL : ℝ)| / 2
  have hr : 0 < r := by positivity
  have hrL : (r : ℝ*) = |L| / 2 := by
    have hq : ((qL : ℝ) : ℝ*) = (qL : ℝ*) := map_ratCast Hyperreal.coeRingHom qL
    simp only [r]; rw [coe_div, coe_abs, hq, hLq, coe_ofNat]
  have hωd : |(ω ^ d : ℝ*)| = ω ^ d := abs_of_pos (omega_pow_pos d)
  have hpos0 : 0 < |L| / 2 * ω ^ d := by
    rw [← hrL]; exact mul_pos (coe_pos.2 hr) (omega_pow_pos d)
  have hpos : 0 < |P.eval ω| := lt_of_lt_of_le hpos0 hge
  refine ⟨abs_pos.1 hpos, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := bdd_iff.1 (bdd_add hTb (bdd_of_abs_le (x := |L|) (bdd_rat |qL|) (by rw [hLq]; simp)))
    refine tame_of_comparable (c := ω ^ d) (Or.inr ⟨d, ?_, le_of_eq hωd⟩)
      (omega_pow_pos d).ne' hr N (by rw [hωd, hrL]; exact hge) ?_
    · rw [hωd]
      calc (ω ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_omega)
        _ ≤ ω ^ d := one_le_pow₀ one_le_omega
    · rw [hωd]
      refine hle.trans (mul_le_mul_of_nonneg_right ?_ (omega_pow_pos d).le)
      exact (le_abs_self _).trans hN
  · intro hd hb
    refine not_bdd_of_ge hr (w := ω ^ d) (by rw [hωd, hrL]; exact hge) ?_ hb
    intro hw
    apply not_bdd_omega
    refine bdd_of_abs_le hw ?_
    rw [hωd, abs_of_pos omega_pos]
    calc ω = ω ^ 1 := (pow_one _).symm
      _ ≤ ω ^ d := omega_pow_mono hd

/-! ### Choosing `δ` -/

lemma polys_countable (S : Set ℝ) (hS : S.Countable) :
    {q : ℝ[X] | ∀ i, q.coeff i ∈ S}.Countable := by
  classical
  set g : ℝ[X] → Set (ℕ × ℝ) := fun q => (fun i => (i, q.coeff i)) '' (q.support : Set ℕ)
  have hmaps : Set.MapsTo g {q : ℝ[X] | ∀ i, q.coeff i ∈ S}
      {t : Set (ℕ × ℝ) | t.Finite ∧ t ⊆ (Set.univ : Set ℕ) ×ˢ S} := by
    intro q hq
    refine ⟨(Finset.finite_toSet _).image _, ?_⟩
    rintro _ ⟨i, -, rfl⟩
    exact ⟨trivial, hq i⟩
  have hinj : Set.InjOn g {q : ℝ[X] | ∀ i, q.coeff i ∈ S} := by
    intro q _ q' _ h
    have key : ∀ a b : ℝ[X], g a = g b → ∀ i, a.coeff i ≠ 0 → b.coeff i = a.coeff i := by
      intro a b hab i hi
      have : (i, a.coeff i) ∈ g b := hab ▸ ⟨i, by simpa using hi, rfl⟩
      obtain ⟨j, -, hj⟩ := this
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, h2⟩ := hj
      exact h2
    ext i
    by_cases hi : q.coeff i = 0
    · by_cases hi' : q'.coeff i = 0
      · rw [hi, hi']
      · exact absurd (key q' q h.symm i hi') (by rw [hi]; exact Ne.symm hi')
    · exact (key q q' h i hi).symm
  exact hmaps.countable_of_injOn hinj
    (Set.countable_setOf_finite_subset (Set.countable_univ.prod hS))

lemma exists_avoid (S : Set ℝ) (hS : S.Countable) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Avoids S δ := by
  set Q := {q : ℝ[X] | ∀ i, q.coeff i ∈ S}
  set bad : Set ℝ := ⋃ q ∈ Q \ {0}, {x | q.eval x = 0}
  have hbad : bad.Countable := by
    refine ((polys_countable S hS).mono Set.diff_subset).biUnion fun q hq => ?_
    refine (Set.Finite.subset (q.roots.toFinset.finite_toSet) ?_).countable
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots hq.2).2 hx
  have : ¬ Set.Ioo (0 : ℝ) 1 ⊆ bad := by
    intro h
    have h1 := (hbad.mono h).le_aleph0
    rw [Cardinal.mk_Ioo_real zero_lt_one] at h1
    exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨δ, ⟨h0, h1⟩, hδ⟩ := Set.not_subset.1 this
  refine ⟨δ, h0, h1, fun q hq hc he => hδ ?_⟩
  exact Set.mem_biUnion (x := q) ⟨hc, hq⟩ he

end Failing.Skel
