module

public import Failing.Pid.Step
public import Failing.Skel.Step

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# A Bézout step adds no finite elements (B5 §2.1, step (ii), last bullet)

Inside `ℝ*`: `A` is a `ℚ`-subalgebra whose finite elements are rational, `R ⊇ A` a subfield,
`θ ∈ (0, 1)` a real avoiding the residues of `R`, and `a, b ∈ A` relatively prime but not
comaximal. With `u = θ b` and `v = (1 - u a)/b`, every finite element of `A[u, v]` is rational.

B5 argues with a least-degree representative in `A[U, V]` and Gauss's lemma for binary forms.
We use one-variable polynomials instead: `x = g(u)/b^m` with `m` least, `x = h(v)/a^n`, and
compare the two in `A[X]`.
-/

namespace Failing.Pid

open Polynomial Failing.Skel Hyperreal

/-- Lower bound for a real-coefficient sum in `θ`: nonzero, and finite only if every
coefficient is finite. -/
lemma theta_sum (R : Subfield ℝ*) {θ : ℝ} (hθ : Avoids (Res R) θ) (d : ℕ) (c : ℕ → ℝ*)
    (hc : ∀ k, c k ∈ R) {i : ℕ} (hi : i ≤ d) (hci : c i ≠ 0) :
    (∑ k ∈ Finset.range (d + 1), c k * (θ : ℝ*) ^ k) ≠ 0 ∧
    (Bdd (∑ k ∈ Finset.range (d + 1), c k * (θ : ℝ*) ^ k) → ∀ k ≤ d, Bdd (c k)) := by
  obtain ⟨j, hj, hcj, hmax⟩ := exists_max d c hi hci
  obtain ⟨e, he, hle⟩ := residue R hθ d c hc hcj hmax hj
  have hpos : 0 < |∑ k ∈ Finset.range (d + 1), c k * (θ : ℝ*) ^ k| :=
    lt_of_lt_of_le (mul_pos (coe_pos.2 he) (abs_pos.2 hcj)) hle
  refine ⟨abs_pos.1 hpos, fun hS k hk => ?_⟩
  have hj' : Bdd (c j) := by
    have h1 : |c j| ≤ |((e⁻¹ : ℝ) : ℝ*) * ∑ k ∈ Finset.range (d + 1), c k * (θ : ℝ*) ^ k| := by
      rw [abs_mul, abs_of_pos (coe_pos.2 (inv_pos.2 he))]
      have he' : (0 : ℝ*) < (e : ℝ*) := coe_pos.2 he
      rw [coe_inv, ← div_eq_inv_mul, le_div_iff₀ he', mul_comm]; exact hle
    exact bdd_of_abs_le (bdd_mul (bdd_real _) hS) h1
  exact bdd_of_abs_le hj' (hmax k hk)

variable {A : Subalgebra ℚ ℝ*}

local notation "ι" => algebraMap A ℝ*

lemma aeval_theta (g : A[X]) (θ : ℝ) (b : ℝ*) :
    aeval ((θ : ℝ*) * b) g = ∑ k ∈ Finset.range (g.natDegree + 1),
      (ι (g.coeff k) * b ^ k) * (θ : ℝ*) ^ k := by
  rw [aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def]; ring

/-- `b ∣ a^n c` and `a, b` relatively prime give `b ∣ c`. -/
lemma dvd_of_dvd_pow_mul [DecompositionMonoid A] {a b c : A} (hab : IsRelPrime a b) :
    ∀ n : ℕ, b ∣ a ^ n * c → b ∣ c
  | 0, h => by simpa using h
  | n + 1, h => by
    apply dvd_of_dvd_pow_mul hab n
    rw [pow_succ, mul_comm (a ^ n), mul_assoc] at h
    exact hab.symm.dvd_of_dvd_mul_left h

/-- **No new finite elements.** -/
theorem finRat_bez (R : Subfield ℝ*) (hAR : ∀ y ∈ A, y ∈ R) (hfin : FinRat A)
    [DecompositionMonoid A]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Avoids (Res R) θ)
    (d : BezData A ℝ*) (hu : d.u = (θ : ℝ*) * ι d.b)
    (hrel : IsRelPrime d.a d.b) (hnc : ¬ IsCoprime d.a d.b) :
    ∀ x ∈ d.ring, Bdd x → ∃ q : ℚ, x = q := by
  classical
  intro x hx hxb
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  set a := d.a
  set b := d.b
  have hb0 : ι b ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A ℝ*)]; exact d.hb
  have ha0 : ι a ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A ℝ*)]; exact d.ha
  -- a nonzero rational element of `A` would make `a, b` comaximal
  have rat_unit : ∀ z : A, (∃ q : ℚ, (z : ℝ*) = q ∧ q ≠ 0) → IsUnit z := by
    rintro z ⟨q, hq, hq0⟩
    refine isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ A q⁻¹, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hq, Subalgebra.coe_one]
    rw [map_inv₀, eq_ratCast, mul_inv_cancel₀ (by exact_mod_cast hq0)]
  have not_unit_b : ¬ IsUnit b := fun h => by
    obtain ⟨w, hw⟩ := h.exists_left_inv
    exact hnc ⟨0, w, by rw [zero_mul, zero_add, hw]⟩
  -- the `u`-side, with least exponent
  have hex : ∃ m : ℕ, ∃ g : A[X], aeval d.u g = ι b ^ m * x := by
    obtain ⟨k, hk⟩ := d.absorb_ring' x hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨g, hg⟩ := hk
    exact ⟨k, g, hg⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ m' < Nat.find hex, ¬ ∃ g : A[X], aeval d.u g = ι b ^ m' * x :=
    fun m' h => Nat.find_min hex h
  generalize Nat.find hex = m at hspec hmin
  obtain ⟨g, hg⟩ := hspec
  -- the `v`-side
  obtain ⟨n0, hn0⟩ := d.absorb_ring x hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hn0
  obtain ⟨h0, hh0⟩ := hn0
  replace hh0 : aeval d.v h0 = ι d.a ^ n0 * x := hh0
  set N := h0.natDegree
  set n := n0 + N
  set h : A[X] := C (a ^ N) * h0
  have hh : aeval d.v h = ι a ^ n * x := by
    simp only [h, n]
    rw [map_mul, aeval_C, map_pow, hh0, pow_add]; ring
  have hNh : h.natDegree = N := by
    simp only [h]; rw [natDegree_C_mul (pow_ne_zero _ d.ha)]
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [map_zero] at hg
    exact hx0 ((mul_eq_zero.mp hg.symm).resolve_left (pow_ne_zero _ hb0))
  have hh0' : h ≠ 0 := by
    intro hz; rw [hz, map_zero] at hh
    exact hx0 ((mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ ha0))
  -- θ-coefficients of `x` are finite
  have hcoef : ∀ k, Bdd (ι (g.coeff k) * ι b ^ k / ι b ^ m) := by
    intro k
    by_cases hk : k ≤ g.natDegree
    · have hsum : x = ∑ i ∈ Finset.range (g.natDegree + 1),
          (ι (g.coeff i) * ι b ^ i / ι b ^ m) * (θ : ℝ*) ^ i := by
        have hg' : aeval ((θ : ℝ*) * ι b) g = ι b ^ m * x := by rw [← hu]; exact hg
        rw [aeval_theta] at hg'
        have hbm : ι b ^ m ≠ 0 := pow_ne_zero _ hb0
        have e : x = (∑ i ∈ Finset.range (g.natDegree + 1),
            (ι (g.coeff i) * ι b ^ i) * (θ : ℝ*) ^ i) / ι b ^ m := by
          rw [hg']; field_simp
        rw [e, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hR : ∀ i, ι (g.coeff i) * ι b ^ i / ι b ^ m ∈ R := fun i =>
        div_mem (mul_mem (hAR _ (g.coeff i).2) (pow_mem (hAR _ b.2) _)) (pow_mem (hAR _ b.2) _)
      have hlead : ι (g.coeff g.natDegree) * ι b ^ g.natDegree / ι b ^ m ≠ 0 := by
        refine div_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hb0)) (pow_ne_zero _ hb0)
        rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A ℝ*)]
        exact leadingCoeff_ne_zero.mpr hg0
      exact (theta_sum R hθ _ _ hR le_rfl hlead).2 (hsum ▸ hxb) k hk
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [bdd_zero]
  -- the comparison polynomial `H`
  set H : A[X] := ∑ j ∈ Finset.range (N + 1), C (h.coeff j * b ^ (N - j)) * (1 - C a * X) ^ j
  have hHu : aeval d.u H = ι b ^ N * aeval d.v h := by
    have h1 : aeval d.u (1 - C a * X) = ι b * d.v := by
      simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]
      linear_combination (-1 : ℝ*) * d.rel
    simp only [H, map_sum, map_mul, aeval_C, map_pow, h1]
    rw [aeval_eq_sum_range, hNh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := by simp at hj; omega
    simp only [Algebra.smul_def, mul_pow, map_mul, map_pow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjN
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  -- (★) `a^n b^N g = b^m H` in `A[X]`
  have star : C (a ^ n * b ^ N) * g = C (b ^ m) * H := by
    apply (transcendental_iff_injective.mp d.hu)
    simp only [map_mul, aeval_C, map_pow, hg, hHu, hh]; ring
  have hHN : H.coeff N = h.coeff N * (-a) ^ N := by
    simp only [H, finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self, pow_zero, mul_one]
    · have := coeff_pow_of_natDegree_le (p := 1 - C a * X) (n := 1) (m := N) (by
        compute_degree)
      have hc1 : (1 - C a * X).coeff 1 = -a := by
        rw [coeff_sub, coeff_C_mul, coeff_X_one, coeff_one]; simp
      rw [mul_one] at this; rw [this, hc1]
    · intro j hj
      simp at hj
      rw [coeff_eq_zero_of_natDegree_lt (p := (1 - C a * X) ^ j), mul_zero]
      refine lt_of_le_of_lt natDegree_pow_le ?_
      have : (1 - C a * X).natDegree ≤ 1 := by
        compute_degree
      nlinarith
  have hHdeg : H.natDegree ≤ N := by
    refine (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
    have hjN : j ≤ N := by simp at hj; omega
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have : (1 - C a * X).natDegree ≤ 1 := by
      compute_degree
    nlinarith
  have hhN : h.coeff N ≠ 0 := by rw [← hNh]; exact leadingCoeff_ne_zero.mpr hh0'
  have hHN0 : H.coeff N ≠ 0 := by
    rw [hHN]; exact mul_ne_zero hhN (pow_ne_zero _ (neg_ne_zero.mpr d.ha))
  have hHdeg' : H.natDegree = N := le_antisymm hHdeg (le_natDegree_of_ne_zero hHN0)
  have hgdeg : g.natDegree = N := by
    have e1 := congrArg natDegree star
    rw [natDegree_C_mul (mul_ne_zero (pow_ne_zero _ d.ha) (pow_ne_zero _ d.hb)),
      natDegree_C_mul (pow_ne_zero _ d.hb), hHdeg'] at e1
    exact e1
  -- case (a): `N > m` is impossible
  have hNm : N ≤ m := by
    by_contra hlt
    push Not at hlt
    have hc := hcoef N
    have heq : ι (g.coeff N) * ι b ^ N / ι b ^ m = ι (g.coeff N * b ^ (N - m)) := by
      rw [map_mul, map_pow]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [ht, Nat.add_sub_cancel_left, pow_add]
      field_simp
    rw [heq] at hc
    obtain ⟨q, hq⟩ := hfin _ (g.coeff N * b ^ (N - m)).2 hc
    have hq0 : q ≠ 0 := by
      rintro rfl
      have : (g.coeff N * b ^ (N - m) : A) = 0 := Subtype.ext (by simpa using hq)
      rcases mul_eq_zero.mp this with h1 | h1
      · rw [← hgdeg] at h1; exact hg0 (leadingCoeff_eq_zero.mp h1)
      · exact d.hb (pow_eq_zero_iff (by omega) |>.mp h1)
    have hU := rat_unit _ ⟨q, hq, hq0⟩
    apply not_unit_b
    have hp : b ^ (N - m) = b * b ^ (N - m - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hp] at hU
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hU)
  rcases lt_or_eq_of_le hNm with hlt | hEq
  · -- case (b1): `N < m` contradicts the least choice of `m`
    exfalso
    have hdiv : ∀ i, b ∣ g.coeff i := by
      intro i
      have e1 := congrArg (fun P => P.coeff i) star
      simp only [coeff_C_mul] at e1
      apply dvd_of_dvd_pow_mul hrel n
      have hbN : b ^ N * (a ^ n * g.coeff i) = b ^ N * (b * (b ^ (m - N - 1) * H.coeff i)) := by
        rw [show b ^ N * (b * (b ^ (m - N - 1) * H.coeff i)) = b ^ m * H.coeff i by
          rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]; congr 2; omega]
        rw [← e1]; ring
      exact ⟨_, mul_left_cancel₀ (pow_ne_zero _ d.hb) hbN⟩
    choose c hc using hdiv
    set g' : A[X] := ∑ i ∈ Finset.range (g.natDegree + 1), C (c i) * X ^ i
    have hgg : g = C b * g' := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow g]
      simp only [g', Finset.mul_sum, hc, C_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    apply hmin (m - 1) (by omega)
    refine ⟨g', ?_⟩
    apply mul_left_cancel₀ hb0
    have e := hg
    rw [hgg, map_mul, aeval_C] at e
    rw [e, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · -- case (b2): `N = m`
    rw [← hEq] at star
    have star' : C (a ^ n) * g = H := by
      have e1 : C (b ^ N) * (C (a ^ n) * g) = C (b ^ N) * H := by
        rw [← mul_assoc, ← C_mul, mul_comm (b ^ N)]; exact star
      exact mul_left_cancel₀ (by simpa using pow_ne_zero N d.hb) e1
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · -- `x ∈ A`
      have hgc : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (hgdeg.trans hN0)
      have hxA : x = ι (g.coeff 0) := by
        have := hg; rw [hgc, aeval_C, ← hEq, hN0, pow_zero, one_mul] at this; exact this.symm
      rw [hxA] at hxb ⊢
      exact hfin _ (g.coeff 0).2 hxb
    · exfalso
      -- the top coefficient is a nonzero rational
      have hc := hcoef N
      rw [← hEq, mul_div_assoc, div_self (pow_ne_zero _ hb0), mul_one] at hc
      obtain ⟨q, hq⟩ := hfin _ (g.coeff N).2 hc
      have hgN0 : g.coeff N ≠ 0 := by rw [← hgdeg]; exact leadingCoeff_ne_zero.mpr hg0
      have hqA : g.coeff N = algebraMap ℚ A q := Subtype.ext (by simpa using hq)
      have hq0 : q ≠ 0 := by rintro rfl; apply hgN0; rw [hqA, map_zero]
      -- top coefficient: `a^n q = h_N (-a)^N`
      have eN := congrArg (fun P => P.coeff N) star'
      simp only [coeff_C_mul, hHN] at eN
      -- constant coefficient: `a^n g_0 ≡ h_N (mod b)`
      have e0 := congrArg (fun P => P.coeff 0) star'
      simp only [coeff_C_mul] at e0
      have hH0 : ∃ r : A, H.coeff 0 = h.coeff N + b * r := by
        simp only [H, finsetSum_coeff, coeff_C_mul]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hc0 : ∀ j, ((1 - C a * X) ^ j).coeff 0 = 1 := by
          intro j; rw [coeff_zero_eq_eval_zero, eval_pow]; simp
        simp only [hc0, mul_one]
        have : b ∣ ∑ j ∈ Finset.range N, h.coeff j * b ^ (N - j) := by
          refine Finset.dvd_sum fun j hj => ?_
          simp at hj
          exact (dvd_pow_self b (by omega)).mul_left _
        obtain ⟨r, hr⟩ := this
        exact ⟨r, by rw [hr]; ring⟩
      obtain ⟨r, hr⟩ := hH0
      -- `h_N = (-1)^N a^(n-N) q`
      have hhN' : h.coeff N = (-1) ^ N * a ^ n0 * g.coeff N := by
        have : a ^ N * (h.coeff N * (-1) ^ N) = a ^ N * (a ^ n0 * g.coeff N) := by
          have e := eN
          rw [neg_pow] at e; simp only [n, pow_add] at e
          linear_combination -e
        have := mul_left_cancel₀ (pow_ne_zero N d.ha) this
        calc h.coeff N = h.coeff N * (-1) ^ N * (-1) ^ N := by
              rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
          _ = _ := by rw [this]; ring
      -- so `b ∣ a^N g_0 - (-1)^N q`
      have hdvd : b ∣ a ^ n0 * (a ^ N * g.coeff 0 - (-1) ^ N * g.coeff N) := by
        refine ⟨r, ?_⟩
        have : a ^ n * g.coeff 0 = (-1) ^ N * a ^ n0 * g.coeff N + b * r := by
          rw [e0, hr, hhN']
        simp only [n, pow_add] at this
        linear_combination this
      have hdvd' := dvd_of_dvd_pow_mul hrel n0 hdvd
      obtain ⟨s, hs⟩ := hdvd'
      -- `(-1)^N q ∈ (a, b)`, so `a, b` are comaximal
      apply hnc
      have hu' : IsUnit ((-1) ^ N * g.coeff N) := by
        refine (isUnit_neg_one.pow N).mul (rat_unit _ ⟨q, hq, hq0⟩)
      obtain ⟨w, hw⟩ := hu'.exists_right_inv
      refine ⟨a ^ (N - 1) * g.coeff 0 * w, -s * w, ?_⟩
      have hN1 : a ^ (N - 1) * a = a ^ N := by rw [← pow_succ]; congr 1; omega
      linear_combination (g.coeff 0 * w) * hN1 + w * hs + hw

end Failing.Pid
