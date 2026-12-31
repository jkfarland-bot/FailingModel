module

public import FailingPNT.Recipes.Sieve

@[expose] public section

/-!
# The two-form sieve

Selberg's upper-bound sieve for two linear forms, from the Selberg sieve of PrimeNumberTheoremAnd:
for `a₁, a₂ ≥ 1` and `a₁ b₂ ≠ a₂ b₁`, the `n < Y` with `|a₁ n + b₁|` and `|a₂ n + b₂|` both prime
number at most `C (E / φ(E))² Y / log² Y`, `E = a₁ a₂ |a₁ b₂ - a₂ b₁|`, with an absolute constant `C`
(`twoFormSieve`). With `brunTitchmarsh` this discharges both inputs of Theorem D′
(`densityZero_succ_of_divisorPair'`).

The sieve runs on the values of `G(n) = (a₁ n + b₁)(a₂ n + b₂)` by the primes `p ≤ z` not dividing
`2E`, with density `ν(d) = 2^Ω(d) / d`: at such a prime `G` has exactly two roots, and by the Chinese
remainder theorem `2^ω(d)` roots modulo a squarefree product `d` of them. The bounding sum is at least
`(∑_{a ≤ z^{1/4}, (a, 2E) = 1} 1/a)² ≫ (φ(2E) / 2E)² log² z`, since `2^Ω(m)` counts at least the
factorisations `m = a b`.
-/

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace Failing.Recipes

/-! ## Divisor counts and the density `2^Ω(n) / n` -/

lemma card_divisors_le_two_pow (m : ℕ) (hm : m ≠ 0) : #m.divisors ≤ 2 ^ Ω m := by
  rw [Nat.card_divisors hm, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun _ _ => Nat.lt_two_pow_self

/-- `ν(n) = 2^Ω(n) / n`. -/
noncomputable def nu2 : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (2 : ℝ) ^ Ω n / n, by simp⟩

lemma nu2_apply {n : ℕ} (hn : n ≠ 0) : nu2 n = (2 : ℝ) ^ Ω n / n := by
  simp [nu2, hn]

lemma nu2_nonneg (n : ℕ) : 0 ≤ nu2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [nu2]
  · rw [nu2_apply hn]; positivity

lemma nu2_completelyMultiplicative : Sieve.CompletelyMultiplicative nu2 := by
  refine ⟨by simp [nu2], fun a b => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [nu2]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [nu2]
  rw [nu2_apply ha, nu2_apply hb, nu2_apply (mul_ne_zero ha hb),
    ArithmeticFunction.cardFactors_mul ha hb, pow_add]
  push_cast
  field_simp

lemma nu2_prime {p : ℕ} (hp : p.Prime) : nu2 p = 2 / p := by
  rw [nu2_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]

lemma nu2_squarefree {d : ℕ} (hd : Squarefree d) : nu2 d = (2 : ℝ) ^ ω d / d := by
  rw [nu2_apply hd.ne_zero,
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hd.ne_zero).2 hd]

/-- `(∑_{a ≤ N, (a, q) = 1} 1/a)² ≤ ∑_{m ≤ M, (m, q) = 1} 2^Ω(m) / m` for `N² ≤ M`. -/
lemma sq_harmonic_le (q N M : ℕ) (hNM : N * N ≤ M) :
    (∑ a ∈ Icc 1 N with a.Coprime q, (1 : ℝ) / a) ^ 2 ≤
      ∑ m ∈ Icc 1 M with m.Coprime q, (2 : ℝ) ^ Ω m / m := by
  classical
  set A := (Icc 1 N).filter (fun a => a.Coprime q)
  set B := (Icc 1 M).filter (fun m => m.Coprime q)
  have hmaps : ∀ x ∈ A ×ˢ A, x.1 * x.2 ∈ B := by
    intro x hx
    simp only [A, B, mem_product, mem_filter, mem_Icc] at hx ⊢
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩,
      Nat.coprime_mul_iff_left.2 ⟨hx.1.2, hx.2.2⟩⟩
    exact (Nat.mul_le_mul hx.1.1.2 hx.2.1.2).trans hNM
  calc (∑ a ∈ A, (1 : ℝ) / a) ^ 2 = ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
        rw [sq, sum_mul_sum, ← sum_product']
        refine sum_congr rfl fun x _ => ?_
        push_cast
        rw [one_div_mul_one_div]
    _ = ∑ m ∈ B, ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 * x.2 = m), (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ m ∈ B, (#((A ×ˢ A).filter (fun x => x.1 * x.2 = m)) : ℝ) * (1 / m) := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ B, (2 : ℝ) ^ Ω m / m := by
        refine sum_le_sum fun m hm => ?_
        have hm0 : m ≠ 0 := by simp only [B, mem_filter, mem_Icc] at hm; omega
        have hcard : #((A ×ˢ A).filter (fun x => x.1 * x.2 = m)) ≤ 2 ^ Ω m := by
          refine le_trans ?_ (card_divisors_le_two_pow m hm0)
          refine card_le_card_of_injOn (fun x => x.1) ?_ ?_
          · intro x hx
            simp only [coe_filter, Set.mem_ofPred_eq] at hx
            rw [mem_coe, Nat.mem_divisors]
            exact ⟨⟨x.2, hx.2.symm⟩, hm0⟩
          · intro x hx y hy hxy
            simp only [A, coe_filter, Set.mem_ofPred_eq, mem_product, mem_filter, mem_Icc] at hx hy
            simp only at hxy
            have h1 : x.1 ≠ 0 := by omega
            have : x.2 = y.2 := by
              have e := hx.2.trans hy.2.symm
              rw [hxy] at e
              exact Nat.eq_of_mul_eq_mul_left (by omega) e
            exact Prod.ext hxy this
        have : (#((A ×ˢ A).filter (fun x => x.1 * x.2 = m)) : ℝ) ≤ (2 : ℝ) ^ Ω m := by
          exact_mod_cast hcard
        have hm1 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        calc (#((A ×ˢ A).filter (fun x => x.1 * x.2 = m)) : ℝ) * (1 / m) ≤ (2 : ℝ) ^ Ω m * (1 / m) :=
              mul_le_mul_of_nonneg_right this hm1
          _ = (2 : ℝ) ^ Ω m / m := by ring

/-! ## Roots modulo `d` -/

lemma eval_map_eq_aeval {R : Type*} [CommRing R] (G : Polynomial ℤ) (x : R) :
    (G.map (Int.castRingHom R)).eval x = Polynomial.aeval x G := by
  rw [Polynomial.aeval_def, Polynomial.eval_map, algebraMap_int_eq]

/-- Root counts are multiplicative (Chinese remainder theorem). -/
lemma rootCount_mul (G : Polynomial ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    rootCount G (m * n) = rootCount G m * rootCount G n := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [rootCount_eq_card, rootCount_eq_card, rootCount_eq_card]
  simp only [eval_map_eq_aeval]
  set e := ZMod.chineseRemainder h
  have key : ∀ x : ZMod (m * n), Polynomial.aeval x G = 0 ↔
      Polynomial.aeval (e x).1 G = 0 ∧ Polynomial.aeval (e x).2 G = 0 := by
    intro x
    have h1 : Polynomial.aeval (e x) G = e (Polynomial.aeval x G) :=
      Polynomial.aeval_algHom_apply (e : ZMod (m * n) →+* ZMod m × ZMod n).toIntAlgHom x G
    have h2 : Polynomial.aeval (e x).1 G = (Polynomial.aeval (e x) G).1 :=
      Polynomial.aeval_algHom_apply (AlgHom.fst ℤ (ZMod m) (ZMod n)) (e x) G
    have h3 : Polynomial.aeval (e x).2 G = (Polynomial.aeval (e x) G).2 :=
      Polynomial.aeval_algHom_apply (AlgHom.snd ℤ (ZMod m) (ZMod n)) (e x) G
    rw [h2, h3, h1]
    constructor
    · intro hx
      rw [hx, map_zero]
      exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hb⟩
      apply e.injective
      rw [map_zero]
      exact Prod.ext ha hb
  calc #(univ.filter fun x : ZMod (m * n) => Polynomial.aeval x G = 0)
      = #(univ.filter fun y : ZMod m × ZMod n =>
          Polynomial.aeval y.1 G = 0 ∧ Polynomial.aeval y.2 G = 0) := by
        refine card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact (key x).1 hx
        · intro x _ y _ hxy
          exact e.injective hxy
        · intro y hy
          refine ⟨e.symm y, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and] at hy ⊢
          rw [key]
          simpa using hy
    _ = #((univ.filter fun a : ZMod m => Polynomial.aeval a G = 0) ×ˢ
          (univ.filter fun b : ZMod n => Polynomial.aeval b G = 0)) := by
        rw [← filter_product, univ_product_univ]
    _ = _ := card_product _ _

/-- The product of the two forms, `(a₁ X + b₁)(a₂ X + b₂)`. -/
noncomputable def formProd (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) : Polynomial ℤ :=
  (Polynomial.C (a₁ : ℤ) * Polynomial.X + Polynomial.C b₁) *
    (Polynomial.C (a₂ : ℤ) * Polynomial.X + Polynomial.C b₂)

lemma formProd_eval (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (n : ℤ) :
    (formProd a₁ a₂ b₁ b₂).eval n = (a₁ * n + b₁) * (a₂ * n + b₂) := by
  simp [formProd]

/-- At a prime not dividing `a₁ a₂ (a₁ b₂ - a₂ b₁)` the product of the forms has two roots. -/
lemma rootCount_formProd_prime {a₁ a₂ : ℕ} {b₁ b₂ : ℤ} {p : ℕ} (hp : p.Prime) (h1 : ¬ p ∣ a₁)
    (h2 : ¬ p ∣ a₂) (h12 : ¬ (p : ℤ) ∣ a₁ * b₂ - a₂ * b₁) :
    rootCount (formProd a₁ a₂ b₁ b₂) p = 2 := by
  classical
  have := Fact.mk hp
  rw [rootCount_eq_card]
  have ha₁ : (a₁ : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h1
  have ha₂ : (a₂ : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h2
  set r₁ : ZMod p := -(b₁ : ZMod p) / a₁
  set r₂ : ZMod p := -(b₂ : ZMod p) / a₂
  have hne : r₁ ≠ r₂ := by
    intro h
    apply h12
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [r₁, r₂] at h
    rw [div_eq_div_iff ha₁ ha₂] at h
    linear_combination h
  have e : (univ.filter fun x : ZMod p =>
      ((formProd a₁ a₂ b₁ b₂).map (Int.castRingHom (ZMod p))).eval x = 0) = {r₁, r₂} := by
    ext x
    simp only [formProd, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_natCast, Polynomial.map_intCast, Polynomial.eval_natCast, Polynomial.eval_intCast,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, eq_intCast,
      Int.cast_natCast, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero]
    have k1 : (a₁ : ZMod p) * x + b₁ = 0 ↔ x = r₁ := by
      simp only [r₁]; rw [eq_div_iff ha₁]; constructor <;> intro h <;> linear_combination h
    have k2 : (a₂ : ZMod p) * x + b₂ = 0 ↔ x = r₂ := by
      simp only [r₂]; rw [eq_div_iff ha₂]; constructor <;> intro h <;> linear_combination h
    rw [k1, k2]
  rw [e, card_pair hne]

/-- Over a squarefree product of good primes, `2^ω` roots. -/
lemma rootCount_prod (G : Polynomial ℤ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (h2 : ∀ p ∈ T, rootCount G p = 2) : rootCount G (∏ p ∈ T, p) = 2 ^ #T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [rootCount]
  | insert p T hpT ih =>
    have hp := hT p (mem_insert_self p T)
    have hTp : ∀ r ∈ T, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
    rw [prod_insert hpT, card_insert_of_notMem hpT, rootCount_mul G hp.pos
      (prod_pos fun r hr => (hTp r hr).pos), h2 p (mem_insert_self p T),
      ih hTp fun r hr => h2 r (mem_insert_of_mem hr), pow_succ, mul_comm]
    refine Nat.coprime_prod_right_iff.2 fun r hr => (Nat.coprime_primes hp (hTp r hr)).2 ?_
    rintro rfl
    exact hpT hr


/-! ## The sieve on the values of the two forms -/

section FormSieve

open SelbergSieve BoundingSieve Sieve

/-- `E = a₁ a₂ |a₁ b₂ - a₂ b₁|`. -/
def formDisc (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) : ℕ := a₁ * a₂ * ((a₁ : ℤ) * b₂ - a₂ * b₁).natAbs

/-- The values `|(a₁ n + b₁)(a₂ n + b₂)|`. -/
noncomputable def formVal (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (n : ℕ) : ℕ :=
  ((formProd a₁ a₂ b₁ b₂).eval (n : ℤ)).natAbs

variable {a₁ a₂ : ℕ} {b₁ b₂ : ℤ}

lemma not_dvd_of_dvd_formPrimes {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime)
    (hpP : p ∣ apPrimes (2 * formDisc a₁ a₂ b₁ b₂) z) :
    p ≠ 2 ∧ ¬ p ∣ a₁ ∧ ¬ p ∣ a₂ ∧ ¬ (p : ℤ) ∣ a₁ * b₂ - a₂ * b₁ := by
  have h := ((prime_dvd_apPrimes hz hp).1 hpP).2
  unfold formDisc at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact h (dvd_mul_right 2 _)
  · intro h1; exact h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _)
  · intro h1; exact h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _)
  · intro h1
    exact h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.1 h1) _) _)

lemma nu2_lt_one_of_formPrimes {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime)
    (hpP : p ∣ apPrimes (2 * formDisc a₁ a₂ b₁ b₂) z) : nu2 p < 1 := by
  rw [nu2_prime hp, div_lt_one (by exact_mod_cast hp.pos)]
  have h2 := (not_dvd_of_dvd_formPrimes hz hp hpP).1
  have : 3 ≤ p := by have := hp.two_le; omega
  exact_mod_cast (show 2 < p by omega)

/-- The sieve on the values of `(a₁ n + b₁)(a₂ n + b₂)`, `n < Y`, by the primes `p ≤ z`, `p ∤ 2E`. -/
noncomputable abbrev formSieve (a₁ a₂ : ℕ) (b₁ b₂ : ℤ) (Y : ℕ) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve :=
  valueSieve (formVal a₁ a₂ b₁ b₂) Y (apPrimes (2 * formDisc a₁ a₂ b₁ b₂) z)
    (apPrimes_squarefree _ _) nu2 nu2_completelyMultiplicative.isMultiplicative
    (fun p hp _ => by rw [nu2_prime hp]; have := hp.pos; positivity)
    (fun p hp hpP => nu2_lt_one_of_formPrimes (by linarith) hp hpP) z hz

lemma formSieve_rem_le (Y : ℕ) (z : ℝ) (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ apPrimes (2 * formDisc a₁ a₂ b₁ b₂) z) :
    |rem (s := (formSieve a₁ a₂ b₁ b₂ Y z hz).toBoundingSieve) d| ≤ (2 : ℝ) ^ ω d := by
  classical
  have hsq : Squarefree d := (apPrimes_squarefree _ _).squarefree_of_dvd hd
  have hd0 : d ≠ 0 := hsq.ne_zero
  rw [valueSieve_rem]
  have hroot : rootCount (formProd a₁ a₂ b₁ b₂) d = 2 ^ ω d := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [rootCount_prod _ _ (fun p hp => Nat.prime_of_mem_primeFactors hp),
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨-, h1, h2, h3⟩ := not_dvd_of_dvd_formPrimes (by linarith) hpp (hpd.trans hd)
    exact rootCount_formProd_prime hpp h1 h2 h3
  have h := card_dvd_eval_sub_le (formProd a₁ a₂ b₁ b₂) d Y (Nat.pos_of_ne_zero hd0)
  rw [hroot] at h
  have e : ((range Y).filter fun n : ℕ => (d : ℤ) ∣ (formProd a₁ a₂ b₁ b₂).eval (n : ℤ)) =
      (range Y).filter fun n => d ∣ formVal a₁ a₂ b₁ b₂ n := by
    refine filter_congr fun n _ => ?_
    exact Int.ofNat_dvd_left
  rw [e] at h
  rw [nu2_squarefree hsq]
  convert h using 3
  · push_cast; field_simp
  · push_cast; rfl

end FormSieve


section FormBound

open SelbergSieve BoundingSieve Sieve

variable {a₁ a₂ : ℕ} {b₁ b₂ : ℤ}

/-- **The sieve bound for two forms.** With `E' = 2E`, the `n < Y` whose value
`|(a₁ n + b₁)(a₂ n + b₂)|` is free of the primes `p ≤ z`, `p ∤ E'`, number at most
`16 Y (E' / φ(E'))² / log² z + z (1 + log z)⁶`. -/
theorem formSieve_bound (Y : ℕ) (z : ℝ) (hz : 1 < z) (hE : formDisc a₁ a₂ b₁ b₂ ≠ 0) :
    (#((range Y).filter fun n =>
        Nat.Coprime (apPrimes (2 * formDisc a₁ a₂ b₁ b₂) z) (formVal a₁ a₂ b₁ b₂ n)) : ℝ) ≤
      16 * Y * (((2 * formDisc a₁ a₂ b₁ b₂ : ℕ) : ℝ) / (2 * formDisc a₁ a₂ b₁ b₂).totient) ^ 2 /
        Real.log z ^ 2 + z * (1 + Real.log z) ^ 6 := by
  classical
  set E' := 2 * formDisc a₁ a₂ b₁ b₂ with hE'
  have hE'0 : E' ≠ 0 := by rw [hE']; omega
  set s := formSieve a₁ a₂ b₁ b₂ Y z hz.le with hs
  have hbound := SelbergSieve.selberg_bound_simple s
  have hsift : siftedSum (s := s.toBoundingSieve) =
      #((range Y).filter fun n => Nat.Coprime (apPrimes E' z) (formVal a₁ a₂ b₁ b₂ n)) :=
    valueSieve_siftedSum
  rw [hsift] at hbound
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hφ : (0 : ℝ) < E'.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hE'0)
  have hE'R : (0 : ℝ) < E' := by exact_mod_cast Nat.pos_of_ne_zero hE'0
  set c : ℝ := E'.totient / E' with hc
  have hc0 : 0 < c := by positivity
  -- the bounding sum
  have hS : (c * (Real.log z / 4)) ^ 2 ≤ s.selbergBoundingSum := by
    have h1 := boundingSum_ge_sum_filter s nu2_completelyMultiplicative nu2_nonneg
      (fun p hp hpP => nu2_lt_one_of_formPrimes hz0 hp hpP)
    set N := ⌊√(√z)⌋₊ with hN
    have hNM : N * N ≤ ⌊√s.level⌋₊ := by
      have h1 : (N : ℝ) ≤ √(√z) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : ((N * N : ℕ) : ℝ) ≤ √z := by
        push_cast
        calc (N : ℝ) * N ≤ √(√z) * √(√z) := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
          _ = √z := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      exact Nat.le_floor h2
    have h2 : ∑ m ∈ Icc 1 ⌊√s.level⌋₊ with m.Coprime E', (2 : ℝ) ^ Ω m / m ≤
        ∑ m ∈ (Icc 1 ⌊√s.level⌋₊).filter
          (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes), s.nu m := by
      rw [sum_filter, sum_filter]
      refine sum_le_sum fun m hm => ?_
      simp only [mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      split_ifs with hcop hP hP
      · exact le_of_eq (nu2_apply hm0).symm
      · exfalso
        apply hP
        intro p hp hpm
        show p ∣ apPrimes E' z
        rw [prime_dvd_apPrimes hz0 hp]
        refine ⟨?_, fun hpq => ?_⟩
        · have hpm' : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega) hpm
          have hmz : (m : ℝ) ≤ √z := (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 hm.2
          have hsz : √z ≤ z := sqrt_le_self z hz.le
          linarith
        · exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpq))
      · exact nu2_nonneg m
      · exact le_rfl
    have h3 := sq_harmonic_le E' N ⌊√s.level⌋₊ hNM
    have h4 := coprime_harmonic_ge E' N hE'0
    have h5 : Real.log z / 4 ≤ Real.log (N + 1) := by
      have e : Real.log (√(√z)) = Real.log z / 4 := by
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hz0]; ring
      rw [← e]
      exact Real.log_le_log (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith)))
        (Nat.lt_floor_add_one _).le
    have hlogN : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by have := N.cast_nonneg (α := ℝ); linarith)
    calc (c * (Real.log z / 4)) ^ 2 ≤ (c * Real.log (N + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h5 hc0.le) 2
      _ ≤ (∑ a ∈ Icc 1 N with a.Coprime E', (1 : ℝ) / a) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4 2
      _ ≤ _ := h3
      _ ≤ _ := h2
      _ ≤ _ := h1
  -- the remainder sum
  have hR : ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d *
      |rem (s := s.toBoundingSieve) d| else 0) ≤ z * (1 + Real.log z) ^ 6 := by
    calc _ ≤ ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then ((6 : ℕ) : ℝ) ^ ω d else 0) := by
          refine sum_le_sum fun d hd => ?_
          split_ifs
          · have := formSieve_rem_le (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) Y z hz.le
              (Nat.dvd_of_mem_divisors hd)
            calc (3 : ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| ≤ (3 : ℝ) ^ ω d * 2 ^ ω d :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = ((6 : ℕ) : ℝ) ^ ω d := by rw [← mul_pow]; norm_num
          · exact le_rfl
      _ ≤ s.level * (1 + Real.log s.level) ^ 6 :=
          Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow _ s.one_le_level s.prodPrimes_squarefree
      _ = z * (1 + Real.log z) ^ 6 := rfl
  have hX : s.totalMass = Y := rfl
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      16 * Y * ((E' : ℝ) / E'.totient) ^ 2 / Real.log z ^ 2 := by
    rw [hX]
    calc (Y : ℝ) / s.selbergBoundingSum ≤ Y / (c * (Real.log z / 4)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = 16 * Y * ((E' : ℝ) / E'.totient) ^ 2 / Real.log z ^ 2 := by
          rw [hc]; field_simp; norm_num
  linarith

end FormBound


/-! ## The two-form sieve -/

lemma one_add_log_pow_le (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 1 ≤ t) :
    (1 + Real.log t) ^ k ≤ (2 * k + 1) ^ k * √t := by
  have ht0 : 0 ≤ t := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set ε : ℝ := 1 / (2 * k) with hε
  have hε0 : 0 < ε := by positivity
  set a := t ^ ε with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow ht hε0.le
  have hL : Real.log t ≤ 2 * k * a := by
    have := Real.log_le_rpow_div ht0 hε0
    have e : t ^ ε / ε = 2 * k * a := by rw [ha, hε]; field_simp
    linarith
  have hL0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : 1 + Real.log t ≤ (2 * k + 1) * a := by nlinarith
  have hak : a ^ k = √t := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul ht0, Real.sqrt_eq_rpow, hε]
    congr 1
    field_simp
  calc (1 + Real.log t) ^ k ≤ ((2 * k + 1) * a) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = (2 * k + 1) ^ k * a ^ k := mul_pow _ _ _
    _ = _ := by rw [hak]

/-- A linear form `a n + b` (`a ≥ 1`) has at most `2z + 1` values of size at most `z`. -/
lemma card_small_values (a : ℕ) (ha : 1 ≤ a) (b : ℤ) (Y : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (#((range Y).filter fun n : ℕ => ((((a : ℤ) * n + b).natAbs : ℕ) : ℝ) ≤ z) : ℝ) ≤ 2 * z + 1 := by
  classical
  set k := ⌊z⌋₊ with hk
  set S := (range Y).filter fun n : ℕ => ((((a : ℤ) * n + b).natAbs : ℕ) : ℝ) ≤ z with hS
  have h : #S ≤ #(Icc (-(k : ℤ)) k) := by
    refine card_le_card_of_injOn (fun n : ℕ => (a : ℤ) * n + b) ?_ ?_
    · intro n hn
      simp only [hS, coe_filter, mem_range, Set.mem_ofPred_eq] at hn
      simp only [coe_Icc, Set.mem_Icc]
      have h1 : ((a : ℤ) * n + b).natAbs ≤ k := Nat.le_floor hn.2
      have h2 : |(a : ℤ) * n + b| ≤ k := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      exact abs_le.1 h2
    · intro n _ n' _ h
      simp only at h
      have h' : (a : ℤ) * n = a * n' := by linarith
      have := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast (show a ≠ 0 by omega)) h'
      exact_mod_cast this
  rw [Int.card_Icc] at h
  have e : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
  rw [e] at h
  have hkz : (k : ℝ) ≤ z := Nat.floor_le hz
  have : (#S : ℝ) ≤ 2 * k + 1 := by exact_mod_cast h
  linarith

/-- **The two-form sieve** (Selberg; Halberstam–Richert, *Sieve Methods*, Thm 5.7, with a worse
constant): `TwoFormBound` holds with an absolute constant. -/
theorem twoFormBound : TwoFormBound (256 + 7 * 17 ^ 8) := by
  intro a₁ a₂ b₁ b₂ ha₁ ha₂ hne Y hY
  classical
  set E := formDisc a₁ a₂ b₁ b₂ with hEdef
  have hdisc : ((a₁ : ℤ) * b₂ - a₂ * b₁).natAbs ≠ 0 := by
    rw [Ne, Int.natAbs_eq_zero]; exact sub_ne_zero.2 hne
  have hE0 : E ≠ 0 := by
    rw [hEdef, formDisc]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) hdisc
  have hYR : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  set L := Real.log Y with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set z := √(Y : ℝ) with hz
  have hz1 : 1 < z := by rw [hz, Real.lt_sqrt (by norm_num)]; linarith
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hlogz : Real.log z = L / 2 := Real.log_sqrt (by linarith)
  set P := apPrimes (2 * E) z with hP
  set T := (range Y).filter fun n : ℕ => ((a₁ : ℤ) * (n : ℕ) + b₁).natAbs.Prime ∧
    ((a₂ : ℤ) * (n : ℕ) + b₂).natAbs.Prime with hT
  set A₀ := (range Y).filter fun n => Nat.Coprime P (formVal a₁ a₂ b₁ b₂ n) with hA₀
  set A₁ := (range Y).filter fun n : ℕ => ((((a₁ : ℤ) * n + b₁).natAbs : ℕ) : ℝ) ≤ z with hA₁
  set A₂ := (range Y).filter fun n : ℕ => ((((a₂ : ℤ) * n + b₂).natAbs : ℕ) : ℝ) ≤ z with hA₂
  have hsplit : T ⊆ A₀ ∪ A₁ ∪ A₂ := by
    intro n hn
    simp only [hT, mem_filter, mem_range] at hn
    simp only [hA₀, hA₁, hA₂, mem_union, mem_filter, mem_range]
    by_cases h1 : ((((a₁ : ℤ) * n + b₁).natAbs : ℕ) : ℝ) ≤ z
    · left; right; exact ⟨hn.1, h1⟩
    by_cases h2 : ((((a₂ : ℤ) * n + b₂).natAbs : ℕ) : ℝ) ≤ z
    · right; exact ⟨hn.1, h2⟩
    left; left
    refine ⟨hn.1, ?_⟩
    have hv : formVal a₁ a₂ b₁ b₂ n = ((a₁ : ℤ) * n + b₁).natAbs * ((a₂ : ℤ) * n + b₂).natAbs := by
      rw [formVal, formProd_eval, Int.natAbs_mul]
    rw [hv]
    have cop : ∀ p : ℕ, p.Prime → ¬ (p : ℝ) ≤ z → Nat.Coprime P p := by
      intro p hp hpz
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      exact hpz ((prime_dvd_apPrimes hz0 hp).1 hdvd).1
    exact Nat.Coprime.mul_right (cop _ hn.2.1 h1) (cop _ hn.2.2 h2)
  have hcard : (#T : ℝ) ≤ #A₀ + #A₁ + #A₂ := by
    have := (card_le_card hsplit).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  have hsieve := formSieve_bound (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) Y z hz1 hE0
  have hs1 := card_small_values a₁ ha₁ b₁ Y z hz0
  have hs2 := card_small_values a₂ ha₂ b₂ Y z hz0
  -- the ratio `E / φ(E)`
  have hφ : (0 : ℝ) < E.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hE0)
  set ρ := (E : ℝ) / E.totient with hρ
  have hρ1 : 1 ≤ ρ := by
    rw [hρ, le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le E
  have hρ' : ((2 * E : ℕ) : ℝ) / (2 * E).totient ≤ 2 * ρ := by
    have h := Nat.totient_super_multiplicative 2 E
    rw [Nat.totient_two, one_mul] at h
    have hφ2 : (E.totient : ℝ) ≤ (2 * E).totient := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith)]
    push_cast
    calc (2 : ℝ) * E = 2 * ρ * E.totient := by rw [hρ]; field_simp
      _ ≤ 2 * ρ * (2 * E).totient := mul_le_mul_of_nonneg_left hφ2 (by positivity)
  -- the main term
  have hmain : 16 * Y * (((2 * E : ℕ) : ℝ) / (2 * E).totient) ^ 2 / Real.log z ^ 2 ≤
      256 * ρ ^ 2 * Y / L ^ 2 := by
    rw [hlogz]
    have h0 : 0 ≤ ((2 * E : ℕ) : ℝ) / (2 * E).totient := by positivity
    have hsq : (((2 * E : ℕ) : ℝ) / (2 * E).totient) ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith
    calc 16 * Y * (((2 * E : ℕ) : ℝ) / (2 * E).totient) ^ 2 / (L / 2) ^ 2
        = 64 * Y * (((2 * E : ℕ) : ℝ) / (2 * E).totient) ^ 2 / L ^ 2 := by field_simp; ring
      _ ≤ 256 * ρ ^ 2 * Y / L ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
  -- the error terms
  have herr : z * (1 + Real.log z) ^ 6 + (2 * z + 1) + (2 * z + 1) ≤ 7 * 17 ^ 8 * ρ ^ 2 * Y / L ^ 2 := by
    have hlz0 : 0 ≤ Real.log z := by rw [hlogz]; linarith
    have hlz : Real.log z ≤ L := by rw [hlogz]; linarith
    have hp6 : 1 ≤ (1 + L) ^ 6 := one_le_pow₀ (by linarith)
    have h6 : (1 + Real.log z) ^ 6 ≤ (1 + L) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    have hE1 : z * (1 + Real.log z) ^ 6 + (2 * z + 1) + (2 * z + 1) ≤ 7 * z * (1 + L) ^ 6 := by
      nlinarith
    have h8' : (1 + L) ^ 8 ≤ 17 ^ 8 * z := by
      have := one_add_log_pow_le 8 (by norm_num) (Y : ℝ) (by linarith)
      rw [hL, hz]; norm_num at this ⊢; linarith
    have hzz : z * z = Y := Real.mul_self_sqrt (by linarith)
    have hkey : 7 * z * (1 + L) ^ 6 * L ^ 2 ≤ 7 * 17 ^ 8 * Y := by
      have hL2 : L ^ 2 ≤ (1 + L) ^ 2 := by nlinarith
      calc 7 * z * (1 + L) ^ 6 * L ^ 2 ≤ 7 * z * (1 + L) ^ 6 * (1 + L) ^ 2 :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = 7 * z * (1 + L) ^ 8 := by ring
        _ ≤ 7 * z * (17 ^ 8 * z) := mul_le_mul_of_nonneg_left h8' (by positivity)
        _ = 7 * 17 ^ 8 * Y := by rw [← hzz]; ring
    have hfin : 7 * z * (1 + L) ^ 6 ≤ 7 * 17 ^ 8 * ρ ^ 2 * Y / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
      have hY0 : (0 : ℝ) ≤ Y := by linarith
      nlinarith
    linarith
  have htot : (#T : ℝ) ≤ (256 + 7 * 17 ^ 8) * ρ ^ 2 * Y / L ^ 2 := by
    calc (#T : ℝ) ≤ #A₀ + #A₁ + #A₂ := hcard
      _ ≤ 256 * ρ ^ 2 * Y / L ^ 2 + 7 * 17 ^ 8 * ρ ^ 2 * Y / L ^ 2 := by linarith
      _ = _ := by ring
  exact htot

/-- The two-form input of Theorem D′ holds. -/
theorem twoFormSieve : TwoFormSieve := ⟨256 + 7 * 17 ^ 8, by positivity, twoFormBound⟩

/-- **Theorem D′, unconditional.** Every divisor-pair recipe has a density-zero success set. -/
theorem densityZero_succ_of_divisorPair' {t : ℕ → ℕ} {shapes : List Shape}
    (ht : IsDivisorPairRecipe t shapes) : DensityZero (Succ t) :=
  densityZero_succ_of_divisorPair twoFormSieve brunTitchmarsh ht

/-- **Corollary, unconditional.** Finitely many divisor-pair recipes fail together at infinitely
many `x`. -/
theorem failTogether_of_divisorPair' (ts : List (ℕ → ℕ))
    (h : ∀ t ∈ ts, ∃ shapes : List Shape, IsDivisorPairRecipe t shapes) : FailTogether ts :=
  failTogether_of_divisorPair twoFormSieve brunTitchmarsh ts h

end Failing.Recipes
