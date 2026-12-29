module

public import Failing.Ford.Boundary.Residual.MeanSquare

@[expose] public section

/-!
# Lemma N: squarefull parts, the rough-number density, and a squarefull sum

Every non-squarefree `n` is `s m` with `s > 1` squarefull, `m` squarefree and `(s, m) = 1`; then
`rad n = rad(s) m` and `rad(s)² ∣ s`. Every squarefull `s` is `c² a³`, which bounds
`Σ_{s squarefull} s^{-9/16}`. Finally `φ(P)/P` can be made small (`Σ 1/p` diverges).
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- `s` is squarefull: `p ∣ s ⇒ p² ∣ s`. -/
def Squarefull (s : ℕ) : Prop := ∀ p ∈ s.primeFactors, p ^ 2 ∣ s

instance : DecidablePred Squarefull := fun s => by unfold Squarefull; infer_instance

theorem prod_factorization_primeFactors {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

theorem exists_squarefull_mul {n : ℕ} (hn : n ≠ 0) (hsq : ¬ Squarefree n) :
    ∃ s m, s * m = n ∧ Squarefull s ∧ 1 < s ∧ Squarefree m ∧ s.Coprime m := by
  set P1 := n.primeFactors.filter (fun p => n.factorization p = 1) with hP1
  set P2 := n.primeFactors.filter (fun p => ¬ n.factorization p = 1) with hP2
  set m := ∏ p ∈ P1, p ^ n.factorization p with hm
  set s := ∏ p ∈ P2, p ^ n.factorization p with hs
  have hsm : s * m = n := by
    rw [hs, hm, mul_comm, prod_filter_mul_prod_filter_not, prod_factorization_primeFactors hn]
  have hs0 : s ≠ 0 := left_ne_zero_of_mul (hsm ▸ hn)
  have hmsq : Squarefree m := by
    have hm' : m = ∏ p ∈ P1, p := prod_congr rfl fun p hp => by
      rw [(mem_filter.1 hp).2, pow_one]
    have : m ∣ rad n := by
      rw [hm']; exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    exact (squarefree_rad n).squarefree_of_dvd this
  refine ⟨s, m, hsm, ?_, ?_, hmsq, ?_⟩
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqs := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hp, hqd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hqs
    have hpP := mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hpP.1
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).1 (hqp.dvd_of_dvd_pow hqd)
    subst hqeq
    have hv1 : 1 ≤ n.factorization q :=
      hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpP.1)
    have hv : 2 ≤ n.factorization q := by have := hpP.2; omega
    exact (pow_dvd_pow q hv).trans (dvd_prod_of_mem _ hp)
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    have hv : 2 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn).1 (by rw [sq]; exact hpp)
    have hpP : p ∈ P2 := mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, (dvd_mul_left p p).trans hpp,
      hn⟩, by omega⟩
    have hps : p ∣ s := (dvd_pow_self p (by omega)).trans (dvd_prod_of_mem _ hpP)
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hps)
  · rw [hs, hm, Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    have hpP := mem_filter.1 hp
    have hqP := mem_filter.1 hq
    have hne : p ≠ q := by rintro rfl; exact hpP.2 hqP.2
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpP.1)
      (Nat.prime_of_mem_primeFactors hqP.1)).2 hne)

theorem rad_mul_of_coprime {s m : ℕ} (hs : s ≠ 0) (hm : Squarefree m) (hsm : s.Coprime m) :
    rad (s * m) = rad s * m := by
  unfold rad
  rw [Nat.primeFactors_mul hs hm.ne_zero, prod_union hsm.disjoint_primeFactors,
    Nat.prod_primeFactors_of_squarefree hm]

theorem sq_dvd_of_squarefree {R s : ℕ} (hR : Squarefree R) (hs : s ≠ 0)
    (h : ∀ p, p.Prime → p ∣ R → p ^ 2 ∣ s) : R ^ 2 ∣ s := by
  have hR0 : R ≠ 0 := hR.ne_zero
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hR0) hs]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpR : p ∣ R
    · rw [Nat.factorization_eq_one_of_squarefree hR hp hpR, mul_one]
      exact (hp.pow_dvd_iff_le_factorization hs).1 (h p hp hpR)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpR]; simp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; simp

theorem rad_sq_dvd {s : ℕ} (hs0 : s ≠ 0) (hs : Squarefull s) : rad s ^ 2 ∣ s := by
  refine sq_dvd_of_squarefree (squarefree_rad s) hs0 fun p hp hpR => hs p ?_
  rw [← primeFactors_rad]
  exact Nat.mem_primeFactors.2 ⟨hp, hpR, rad_ne_zero s⟩

theorem rad_sq_le {s : ℕ} (hs0 : s ≠ 0) (hs : Squarefull s) : rad s ^ 2 ≤ s :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) (rad_sq_dvd hs0 hs)

/-- The prime `p = minFac s` of a squarefull `s > 1`, and `rad s = p r'` with `p ∤ r'`. -/
theorem rad_split {s : ℕ} (hs : 1 < s) :
    (s.minFac).Prime ∧ s.minFac ∣ s ∧ rad s = s.minFac * (rad s / s.minFac) ∧
      ¬ s.minFac ∣ rad s / s.minFac := by
  have hp : (s.minFac).Prime := Nat.minFac_prime (by omega)
  have hps : s.minFac ∣ s := Nat.minFac_dvd s
  have hpR : s.minFac ∣ rad s :=
    dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hps, by omega⟩)
  have hR : rad s = s.minFac * (rad s / s.minFac) := (Nat.mul_div_cancel' hpR).symm
  refine ⟨hp, hps, hR, fun h => ?_⟩
  have : s.minFac * s.minFac ∣ rad s := by
    rw [hR]; exact mul_dvd_mul_left _ h
  exact hp.not_isUnit (squarefree_rad s _ this)

/-- Every squarefull `s ≠ 0` is `c² a³`. -/
theorem squarefull_eq_sq_mul_cube {s : ℕ} (hs0 : s ≠ 0) (hs : Squarefull s) :
    ∃ c a, c ^ 2 * a ^ 3 = s := by
  obtain ⟨b, a, h, ha⟩ := exists_sq_mul_squarefree s
  have hb0 : b ≠ 0 := by rintro rfl; simp at h; exact hs0 h.symm
  have hab : a ∣ b := by
    rw [← Nat.prod_primeFactors_of_squarefree ha, Nat.prod_primeFactors_dvd_iff hb0]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    have hps : p ∣ s := h ▸ dvd_mul_of_dvd_right hpa _
    have h2 := hs p (Nat.mem_primeFactors.2 ⟨hpp, hps, hs0⟩)
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, hb0⟩
    by_contra hpb
    have hcop : Nat.Coprime (p ^ 2) (b ^ 2) :=
      Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpb)
    have : p ^ 2 ∣ a := hcop.dvd_of_dvd_mul_left (h ▸ h2)
    exact hpp.not_isUnit (ha p (by rw [← sq]; exact this))
  obtain ⟨c, rfl⟩ := hab
  exact ⟨c, a, by rw [← h]; ring⟩

theorem summable_rpow_inv {q : ℝ} (hq : 1 < q) : Summable (fun n : ℕ => ((n : ℝ) ^ q)⁻¹) :=
  Real.summable_nat_rpow_inv.2 hq

/-- `Σ_{s ≤ X squarefull} s^{-9/16}` is bounded. -/
theorem sum_squarefull_le (X : ℕ) :
    ∑ s ∈ (Icc 1 X).filter Squarefull, ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ ≤
      (∑' c : ℕ, ((c : ℝ) ^ (9 / 8 : ℝ))⁻¹) * ∑' a : ℕ, ((a : ℝ) ^ (27 / 16 : ℝ))⁻¹ := by
  set g : ℕ × ℕ → ℕ := fun q => q.1 ^ 2 * q.2 ^ 3
  have hsub : (Icc 1 X).filter Squarefull ⊆ (Icc 1 X ×ˢ Icc 1 X).image g := by
    intro s hs
    obtain ⟨hsX, hsf⟩ := mem_filter.1 hs
    have hs1 := (mem_Icc.1 hsX).1
    obtain ⟨c, a, hca⟩ := squarefull_eq_sq_mul_cube (by omega) hsf
    have hc : c ≠ 0 := by rintro rfl; simp at hca; omega
    have ha : a ≠ 0 := by rintro rfl; simp at hca; omega
    have hcs : c ≤ s := by
      rw [← hca]
      calc c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
        _ ≤ c ^ 2 * a ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
    have has : a ≤ s := by
      rw [← hca]
      calc a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
        _ ≤ c ^ 2 * a ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    have hsX' := (mem_Icc.1 hsX).2
    exact mem_image.2 ⟨(c, a), mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
      mem_Icc.2 ⟨by omega, by omega⟩⟩, hca⟩
  have hnn : ∀ s : ℕ, 0 ≤ ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ := fun s => by positivity
  calc ∑ s ∈ (Icc 1 X).filter Squarefull, ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹
      ≤ ∑ s ∈ (Icc 1 X ×ˢ Icc 1 X).image g, ((s : ℝ) ^ (9 / 16 : ℝ))⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => hnn s
    _ ≤ ∑ q ∈ Icc 1 X ×ˢ Icc 1 X, ((g q : ℝ) ^ (9 / 16 : ℝ))⁻¹ :=
        sum_image_le_of_nonneg fun s _ => hnn s
    _ = ∑ q ∈ Icc 1 X ×ˢ Icc 1 X, ((q.1 : ℝ) ^ (9 / 8 : ℝ))⁻¹ * ((q.2 : ℝ) ^ (27 / 16 : ℝ))⁻¹ := by
        refine sum_congr rfl fun q _ => ?_
        simp only [g]
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity), mul_inv,
          ← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
        norm_num
    _ = (∑ c ∈ Icc 1 X, ((c : ℝ) ^ (9 / 8 : ℝ))⁻¹) * ∑ a ∈ Icc 1 X, ((a : ℝ) ^ (27 / 16 : ℝ))⁻¹ := by
        rw [sum_product, sum_mul_sum]
    _ ≤ _ := by
        apply mul_le_mul
        · exact (summable_rpow_inv (by norm_num)).sum_le_tsum _ fun c _ => by positivity
        · exact (summable_rpow_inv (by norm_num)).sum_le_tsum _ fun a _ => by positivity
        · exact sum_nonneg fun a _ => by positivity
        · exact tsum_nonneg fun c => by positivity

/-- `φ(P) / P` can be made as small as we like. -/
theorem exists_totient_small {η : ℝ} (hη : 0 < η) : ∃ P : ℕ, 0 < P ∧ (P.totient : ℝ) ≤ η * P := by
  have hns := not_summable_one_div_on_primes
  set f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)
  have hf0 : 0 ≤ f := fun n => Set.indicator_nonneg (fun n _ => by positivity) n
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, Real.log (1 / η) < ∑ n ∈ T, f n := by
    by_contra h
    push Not at h
    exact hns (summable_of_sum_le hf0 h)
  set S := T.filter Nat.Prime
  have hST : ∑ n ∈ T, f n = ∑ q ∈ S, (1 : ℝ) / q := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Prime <;> simp [f, h]
  set P := ∏ q ∈ S, q
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (mem_filter.1 hq).2
  have hP0 : 0 < P := prod_pos fun q hq => (hSp q hq).pos
  have hPf : P.primeFactors = S := Nat.primeFactors_prod hSp
  have htot : (P.totient : ℝ) = ∏ q ∈ S, ((q : ℝ) - 1) := by
    have h := Nat.totient_mul_prod_primeFactors P
    rw [hPf] at h
    have h' : P.totient = ∏ q ∈ S, (q - 1) := Nat.eq_of_mul_eq_mul_right hP0 (by rw [h]; ring)
    rw [h']
    push_cast [Nat.cast_prod]
    refine prod_congr rfl fun q hq => ?_
    rw [Nat.cast_sub (hSp q hq).one_lt.le]; simp
  refine ⟨P, hP0, ?_⟩
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hratio : (P.totient : ℝ) / P ≤ Real.exp (-∑ q ∈ S, (1 : ℝ) / q) := by
    rw [htot, show (P : ℝ) = ∏ q ∈ S, (q : ℝ) by push_cast [P]; rfl, ← prod_div_distrib,
      Real.exp_neg, Real.exp_sum, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun q hq => ?_) fun q hq => ?_
    · have := (hSp q hq).one_lt
      have : (1 : ℝ) ≤ q := by exact_mod_cast this.le
      exact div_nonneg (by linarith) (by linarith)
    · have hq1 : (1 : ℝ) < q := by exact_mod_cast (hSp q hq).one_lt
      have hq0 : (0 : ℝ) < q := by linarith
      rw [div_le_iff₀ hq0]
      have h1 := Real.add_one_le_exp (-(1 / (q : ℝ)))
      have h2 : (Real.exp (1 / q))⁻¹ = Real.exp (-(1 / q)) := (Real.exp_neg _).symm
      rw [h2]
      have : ((q : ℝ) - 1) = (-(1 / (q : ℝ)) + 1) * q := by field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 hq0.le
  have hexp : Real.exp (-∑ q ∈ S, (1 : ℝ) / q) ≤ η := by
    rw [← hST]
    have : Real.exp (-∑ n ∈ T, f n) < Real.exp (-Real.log (1 / η)) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [Real.log_div (by norm_num) hη.ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log hη] at this
    exact this.le
  rw [div_le_iff₀ hPr] at hratio
  calc (P.totient : ℝ) ≤ Real.exp (-∑ q ∈ S, (1 : ℝ) / q) * P := hratio
    _ ≤ η * P := by gcongr

end

end Failing.Ford
