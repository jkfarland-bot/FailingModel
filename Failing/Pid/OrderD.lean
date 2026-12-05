module

public import Failing.Pid.NoSumD
public import Failing.Order

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# The order layer for the PID rung, and the main theorem

`K = ⋃ₙ R_n ⊆ ℝ*` (real closed). For `M = MD`:
* `M` is discretely ordered and an integer part of `K` (so `M ⊨ IOpen`; the direction of
  Shepherdson's criterion used here is proved in `Failing/Shep/`, see `pid_model_IOpen`);
* the primes of `M` are cofinal (`ω^(3^e) - 2`, normalised);
* `M` is a PID (`M_isPID`) and no `2ω + 2k` is a sum of two primes (`goldbach_fails`).
-/

namespace Failing.Pid

open Failing.Skel Hyperreal Polynomial

noncomputable section

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- `K = ⋃ₙ R_n`. -/
def KD : Subfield ℝ* := ⨆ n, RQ (G n)

lemma rqG_le {m n : ℕ} (h : m ≤ n) : RQ (G m) ≤ RQ (G n) := fun y hy => rq_mono (G_mono h) y hy

lemma mem_KD {y : ℝ*} : y ∈ KD ↔ ∃ n, y ∈ RQ (G n) :=
  Subfield.mem_iSup_of_directed (Monotone.directed_le fun _ _ h => rqG_le h)

lemma D_le_KD {y : ℝ*} (hy : y ∈ D) : y ∈ KD := by
  obtain ⟨n, hn⟩ := mem_D.1 hy
  exact mem_KD.2 ⟨n, dq_le_rq _ _ hn⟩

lemma abs_valD (a : KD) : ((|a| : KD) : ℝ*) = |(a : ℝ*)| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (show (0 : ℝ*) ≤ a from h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (show (a : ℝ*) ≤ 0 from h)]; rfl

lemma coeffs_in_rq (P : ℝ*[X]) (hP : CoeffIn KD P) : ∃ N, CoeffIn (RQ (G N)) P := by
  have h : ∀ i < P.natDegree + 1, ∃ n, P.coeff i ∈ RQ (G n) := fun i _ => mem_KD.1 (hP i)
  have key : ∀ m, (∀ i < m, ∃ n, P.coeff i ∈ RQ (G n)) → ∃ N, ∀ i < m, P.coeff i ∈ RQ (G N) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨N, hN⟩ := ih fun i hi => hm i (by omega)
      obtain ⟨n, hn⟩ := hm m (by omega)
      refine ⟨max N n, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact rqG_le (le_max_left _ _) (hN i hi)
      · exact rqG_le (le_max_right _ _) hn
  obtain ⟨N, hN⟩ := key _ h
  refine ⟨N, fun i => ?_⟩
  by_cases hi : i < P.natDegree + 1
  · exact hN i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _

/-- **`K` is real closed.** -/
lemma rcD : RealClosedData KD where
  sqrt := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_KD.1 y.2
    obtain ⟨z, hz⟩ := hyper_sqrt (y : ℝ*) hy
    have hzR : z ∈ RQ (G m) := by
      apply mem_rq_of_algOver
      refine ⟨X ^ 2 - C (y : ℝ*), ?_, fun i => ?_, ?_⟩
      · exact X_pow_sub_C_ne_zero (by norm_num) _
      · rw [coeff_sub, coeff_X_pow, coeff_C]
        split_ifs <;> first
          | (rw [sub_zero]; exact one_mem _) | (rw [zero_sub]; exact neg_mem hm)
          | (rw [sub_zero]; exact zero_mem _) | exact sub_mem (one_mem _) hm
      · simp [sq, hz]
    exact ⟨⟨z, mem_KD.2 ⟨m, hzR⟩⟩, Subtype.ext hz⟩
  odd_root := by
    intro p hp
    set P : ℝ*[X] := p.map KD.subtype
    have hdeg : P.natDegree = p.natDegree := natDegree_map_eq_of_injective KD.subtype_injective p
    obtain ⟨z, hz⟩ := hyper_odd_root P (hdeg ▸ hp)
    obtain ⟨N, hN⟩ := coeffs_in_rq P (fun i => by rw [coeff_map]; exact (p.coeff i).2)
    have hP0 : P ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; rw [← hdeg] at hp; exact Nat.not_odd_zero hp
    have hzR : z ∈ RQ (G N) := mem_rq_of_algOver ⟨P, hP0, hN, hz⟩
    refine ⟨⟨z, mem_KD.2 ⟨N, hzR⟩⟩, ?_⟩
    apply KD.subtype_injective
    rw [map_zero, ← eval₂_hom, ← eval_map]
    exact hz

/-! ### Density, discreteness, integer part -/

lemma denseD {a : ℝ*} (ha : a ∈ KD) : ∃ f ∈ D, ∃ N : ℕ, |a - f| ≤ N := by
  obtain ⟨m, hm⟩ := mem_KD.1 ha
  obtain ⟨k, hk⟩ := enum_surj _ (rq_countable (linv_all m).fin) hm
  set n := 2 * Nat.pair m k
  have hn2 : n / 2 = Nat.pair m k := by omega
  have hpar : n % 2 = 0 := by omega
  have ht : tgt n (G (n / 2).unpair.1) = a := by
    simp only [tgt, hn2, Nat.unpair_pair]; exact hk
  by_cases hfar : Far a (DQ (G n))
  · refine ⟨a + (dlt (RQ (G n)) : ℝ*) * 1, ?_, 1, ?_⟩
    · apply mem_D_of_G (n := n + 1)
      rw [G_succ, nextG, if_pos hpar, ht, if_pos hfar]; exact Set.mem_insert _ _
    · obtain ⟨h0, h1, -⟩ := dlt_spec (RQ (G n)) (rq_countable (linv_all n).fin)
      rw [mul_one, sub_add_cancel_left, abs_neg, ← coe_abs, Nat.cast_one, ← coe_one, coe_le_coe,
        abs_of_pos h0]
      exact h1.le
  · simp only [Far, not_forall, not_not] at hfar
    obtain ⟨c, hc, hb⟩ := hfar
    obtain ⟨N, hN⟩ := bdd_iff.1 hb
    exact ⟨c, dq_le_D n hc, N, hN⟩

/-- Every residue model over the tower is discretely ordered. -/
theorem discrete_residue (f : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) (m : FailingR.MR f) :
    ¬ (0 < ((m : D) : ℝ*) ∧ ((m : D) : ℝ*) < 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨q, hq⟩ := D_finRat _ (m : D).2
    (bdd_iff.2 ⟨1, by rw [abs_of_pos h0]; exact_mod_cast h1.le⟩)
  have hmq : (m : D) = algebraMap ℚ D q := Subtype.ext (by rw [coe_rat_D]; exact hq)
  have hmem := m.2
  rw [hmq] at hmem
  obtain ⟨z, rfl⟩ := (FailingR.rat_mem_iff_int f q).1 hmem
  rw [hq] at h0 h1
  push_cast at h0 h1
  have : (0 : ℤ) < z := by exact_mod_cast h0
  have : z < 1 := by exact_mod_cast h1
  omega

/-- A residue model with finite valuation support is an integer part of `K`. -/
theorem integer_part_residue (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ])
    (hstar : FailingR.StarR e) {a : ℝ*} (ha : a ∈ KD) :
    ∃ m : FailingR.MR e, ((m : D) : ℝ*) ≤ a ∧ a < ((m : D) : ℝ*) + 1 := by
  obtain ⟨f, hf, N, hN⟩ := denseD ha
  obtain ⟨c, hc⟩ := FailingR.shift e (FailingR.exists_nat_mul_mem e hstar) (⟨f, hf⟩ : D)
  set g : D := ⟨f, hf⟩ - algebraMap ℚ D c
  have hg : (g : ℝ*) = f - c := by simp [g, coe_rat_D]
  set t := a - (g : ℝ*)
  have ht : |t| ≤ ((N + ⌈|c|⌉₊ : ℕ) : ℝ*) := by
    have : t = (a - f) + (c : ℝ*) := by simp only [t, hg]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    push_cast
    have : |(c : ℝ*)| ≤ (⌈|c|⌉₊ : ℝ*) := by
      rw [← Rat.cast_abs]; exact_mod_cast Nat.le_ceil _
    linarith
  obtain ⟨z, hz1, hz2⟩ := Failing.exists_floor t _ ht
  refine ⟨⟨g + algebraMap ℚ D z, add_mem hc ((FailingR.rat_mem_iff_int e _).2 ⟨z, rfl⟩)⟩, ?_, ?_⟩
  · show ((g + algebraMap ℚ D z : D) : ℝ*) ≤ a
    rw [Subalgebra.coe_add, coe_rat_D]; push_cast; simp only [t] at hz1; linarith
  · show a < ((g + algebraMap ℚ D z : D) : ℝ*) + 1
    rw [Subalgebra.coe_add, coe_rat_D]; push_cast; simp only [t] at hz2; linarith

/-- The failing PID is discretely ordered. -/
theorem discreteD (m : MD) : ¬ (0 < ((m : D) : ℝ*) ∧ ((m : D) : ℝ*) < 1) :=
  discrete_residue ev m

/-- The failing PID is an integer part of `K`. -/
theorem integer_partD {a : ℝ*} (ha : a ∈ KD) :
    ∃ m : MD, ((m : D) : ℝ*) ≤ a ∧ a < ((m : D) : ℝ*) + 1 :=
  integer_part_residue ev star ha

/-! ### Cofinal primes -/

lemma not_cube_two (b : ℚ) : b ^ 3 ≠ 2 := by
  intro h
  have hirr : Irrational (b : ℝ) := by
    apply irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast h)
    · rintro ⟨y, hy⟩
      have h3 : (y : ℝ) ^ 3 = 2 := by rw [← hy]; exact_mod_cast h
      have hy3 : y ^ 3 = 2 := by exact_mod_cast h3
      rcases (show y ≤ 1 ∨ 2 ≤ y by omega) with h1 | h1
      · have hq : (0 : ℤ) ≤ y ^ 2 + y + 1 := by nlinarith [sq_nonneg (2 * y + 1)]
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hq]
      · nlinarith [sq_nonneg y, mul_le_mul h1 h1 (by norm_num) (by omega)]
    · norm_num
  exact hirr ⟨b, rfl⟩

lemma omega_mem_DZ0 : ω ∈ DZ (G 0) := Algebra.subset_adjoin (by rw [G_zero]; rfl)

lemma big_mem (e : ℕ) : ω ^ (3 ^ e) - 2 ∈ DZ (G 0) := by
  have h2 : (2 : ℝ*) ∈ DZ (G 0) := by simpa using natCast_mem (DZ (G 0)) 2
  exact sub_mem (pow_mem omega_mem_DZ0 _) h2

lemma prime_big (e : ℕ) (h : ω ^ (3 ^ e) - 2 ∈ DQ (G 0)) :
    Prime (⟨ω ^ (3 ^ e) - 2, h⟩ : DQ (G 0)) := by
  have key : ∀ (A : Subalgebra ℚ ℝ*) (_ : A = Algebra.adjoin ℚ {ω}) (h : ω ^ (3 ^ e) - 2 ∈ A),
      Prime (⟨ω ^ (3 ^ e) - 2, h⟩ : A) := by
    rintro A rfl h
    set φ := Polynomial.algEquivOfTranscendental ℚ ω omega_transc
    have hp : Prime (X ^ (3 ^ e) - C 2 : ℚ[X]) :=
      (X_pow_sub_C_irreducible_of_prime_pow_of_ne_two Nat.prime_three (by norm_num) e
        not_cube_two).prime
    have := (MulEquiv.prime_iff φ.toMulEquiv).2 hp
    convert this using 1
    apply Subtype.ext
    simp [φ]
  exact key _ (by rw [G_zero]; rfl) h

lemma mem_M_of_DZ0 {x : ℝ*} (hx : x ∈ DZ (G 0)) :
    (⟨x, DZ_le_D x (dz_le_DZ 0 hx)⟩ : D) ∈ MD := by
  intro ℓ
  obtain ⟨h, -⟩ := tau_res (exists_dec ℓ).choose x (dzG_mono (Nat.zero_le _) hx)
  exact h

/-- **The primes of `M` are cofinal.** -/
theorem cofinalD (m : MD) : ∃ A : MD, Prime A ∧ ((m : D) : ℝ*) < ((A : D) : ℝ*) := by
  obtain ⟨n, hn⟩ := mem_D.1 (m : D).2
  obtain ⟨K, hK⟩ := tame_le ((linv_all n).tame _ (dq_le_rq _ _ hn))
  set e := K + 2
  have hfZ := big_mem e
  set f : D := ⟨_, DZ_le_D _ (dz_le_DZ 0 hfZ)⟩
  have hfp : Prime f := prime_D (n := 0) (dz_le_dq _ _ hfZ) (prime_big e _)
  obtain ⟨q, hq0, hU⟩ := FailingR.exists_unitVal ev star hfp.ne_zero
  set u : D := algebraMap ℚ D q * f
  have hup : Prime u := by
    have : Associated f u :=
      ⟨((isUnit_iff_ne_zero.2 hq0).map (algebraMap ℚ D)).unit, by simp [u, mul_comm]⟩
    exact this.prime hfp
  have hA0 := FailingR.unitVal_prime ev hU hup
  have hfM : f ∈ MD := mem_M_of_DZ0 hfZ
  have hcM : algebraMap ℚ D q⁻¹ ∈ MD := by
    intro ℓ
    have h1 := hU ℓ
    rw [map_mul, norm_mul, ev_rat] at h1
    show ‖ev ℓ (algebraMap ℚ D q⁻¹)‖ ≤ 1
    rw [ev_rat, Rat.cast_inv, norm_inv]
    have hf1 : ‖ev ℓ f‖ ≤ 1 := hfM ℓ
    have hqpos : 0 < ‖((q : ℚ) : ℚ_[ℓ])‖ := by rw [norm_pos_iff]; exact_mod_cast hq0
    rw [inv_le_one₀ hqpos]
    nlinarith [norm_nonneg (ev ℓ f)]
  obtain ⟨c, hc⟩ := (FailingR.rat_mem_iff_int ev _).1 hcM
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hq0 hc
  have hq : q = (c : ℚ)⁻¹ := by rw [← hc, inv_inv]
  have hcR : (c : ℝ*) ≠ 0 := by exact_mod_cast hc0
  have huv : ((u : D) : ℝ*) = (ω ^ (3 ^ e) - 2) / c := by
    simp only [u, Subalgebra.coe_mul, coe_rat_D, hq, f]
    push_cast; field_simp
  -- sizes
  have hω1 : (1 : ℝ*) ≤ ω := by have := natCast_lt_omega 1; push_cast at this; exact this.le
  have hω3 : (3 : ℝ*) < ω := by have := natCast_lt_omega 3; push_cast at this; exact this
  have hcK : |(c : ℝ*)| < ω := by
    have := natCast_lt_omega c.natAbs
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  set P := ω ^ (K + 1)
  have hP1 : 1 ≤ P := one_le_pow₀ hω1
  have hKpos : 0 < ω ^ K := pow_pos (by linarith) _
  have he : K + 2 ≤ 3 ^ e := (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have hbig : P * ω ≤ ω ^ (3 ^ e) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hω1 he
  have hcP : |(c : ℝ*)| * ω ^ K < P := by
    calc |(c : ℝ*)| * ω ^ K < ω * ω ^ K := mul_lt_mul_of_pos_right hcK hKpos
      _ = P := (pow_succ' ω K).symm
  have hnum : |(c : ℝ*)| * ω ^ K < ω ^ (3 ^ e) - 2 := by nlinarith
  have hcpos : (0 : ℝ*) < |(c : ℝ*)| := abs_pos.2 hcR
  have hnn : 0 ≤ |(c : ℝ*)| * ω ^ K := mul_nonneg (abs_nonneg _) hKpos.le
  have hu_big : ω ^ K < |((u : D) : ℝ*)| := by
    rw [huv, abs_div, abs_of_pos (by linarith : (0 : ℝ*) < ω ^ (3 ^ e) - 2), lt_div_iff₀ hcpos]
    linarith
  have hm_le : ((m : D) : ℝ*) ≤ ω ^ K := (le_abs_self _).trans hK
  rcases lt_or_ge 0 ((u : D) : ℝ*) with hpos | hneg
  · refine ⟨_, hA0, ?_⟩
    show ((m : D) : ℝ*) < ((u : D) : ℝ*)
    rw [abs_of_pos hpos] at hu_big; linarith
  · refine ⟨-_, hA0.neg, ?_⟩
    show ((m : D) : ℝ*) < -((u : D) : ℝ*)
    rw [abs_of_nonpos hneg] at hu_big; linarith

/-! ### The main theorem -/

lemma target_memD (k : ℤ) : 2 * ω + 2 * (k : ℝ*) ∈ DZ (G 0) := by
  have h2 : (2 : ℝ*) ∈ DZ (G 0) := by simpa using natCast_mem (DZ (G 0)) 2
  exact add_mem (mul_mem h2 omega_mem_DZ0) (mul_mem h2 (intCast_mem _ _))

lemma target_nonstd (k : ℤ) (n : ℕ) : (n : ℝ*) < 2 * ω + 2 * (k : ℝ*) := by
  have hx := natCast_lt_omega (n + k.natAbs)
  have hk : -(k.natAbs : ℝ*) ≤ (k : ℝ*) := by
    have := neg_abs_le (k : ℝ*); rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have h0 : (0 : ℝ*) ≤ n := by positivity
  push_cast at hx
  linarith

/-- **Main theorem (PID rung, failing half; B5 Theorem 2).** There are a real closed field `K ⊆ ℝ*` and a
subring `M ⊆ K` such that `M` is a principal ideal domain, discretely ordered, an integer part
of `K` (so `M ⊨ IOpen`, by Shepherdson's criterion), with cofinal primes, and for every `k ∈ ℤ`
the nonstandard even element `2ω + 2k` of `M` is not a sum of two primes of `M`. -/
theorem pid_failing_model :
    RealClosedData KD ∧ (∀ x ∈ D, x ∈ KD) ∧ IsPrincipalIdealRing MD ∧
    (∀ m : MD, ¬ (0 < ((m : D) : ℝ*) ∧ ((m : D) : ℝ*) < 1)) ∧
    (∀ a ∈ KD, ∃ m : MD, ((m : D) : ℝ*) ≤ a ∧ a < ((m : D) : ℝ*) + 1) ∧
    (∀ m : MD, ∃ A : MD, Prime A ∧ ((m : D) : ℝ*) < ((A : D) : ℝ*)) ∧
    ∀ k : ℤ, (∃ t : MD, ((t : D) : ℝ*) = 2 * ω + 2 * k) ∧
      (∀ n : ℕ, (n : ℝ*) < 2 * ω + 2 * k) ∧
      ∀ A B : MD, Prime A → Prime B → ((A : D) : ℝ*) + ((B : D) : ℝ*) ≠ 2 * ω + 2 * k :=
  ⟨rcD, fun _ hx => D_le_KD hx, M_isPID, discreteD, fun _ ha => integer_partD ha, cofinalD,
    fun k => ⟨⟨⟨_, mem_M_of_DZ0 (target_memD k)⟩, rfl⟩, target_nonstd k,
      fun _ _ hA hB => goldbach_fails k hA hB⟩⟩

end

end Failing.Pid
