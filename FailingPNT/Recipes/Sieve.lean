module

public import FailingPNT.Recipes.DivisorPair
public import PrimeNumberTheoremAnd.BrunTitchmarsh
public import Mathlib.Data.Int.CardIntervalMod

@[expose] public section

/-!
# Sieve tools for the recipe inputs

Tools for proving the two sieve inputs of Theorem D′ from the Selberg sieve of
PrimeNumberTheoremAnd (Arend Mellendijk's `SelbergSieve`).

* `hsum_ge`: the harmonic sum over `m ≤ N` free of a finite set of primes `T` is at least
  `∏_{p ∈ T} (1 - 1/p)` times the full harmonic sum; so `∑_{m ≤ N, (m, q) = 1} 1/m ≥ (φ(q)/q) log(N+1)`.
* `boundingSum_ge_sum_filter`: the Selberg bounding sum is at least `∑ ν(m)` over `m ≤ √level` whose
  prime factors are all sifted (the generalisation proposed in PrimeNumberTheoremAnd's
  `SelbergBounds.lean`).
-/

open Finset Real
open scoped ArithmeticFunction.omega

namespace Failing.Recipes

/-! ## Harmonic sums free of a set of primes -/

/-- `∑ 1/m` over `1 ≤ m ≤ N` with no prime factor in `T`. -/
noncomputable def hsum (T : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 N with ∀ p ∈ T, ¬ p ∣ m, (1 : ℝ) / m

lemma hsum_nonneg (T : Finset ℕ) (N : ℕ) : 0 ≤ hsum T N :=
  sum_nonneg fun _ _ => by positivity

lemma hsum_mono (T : Finset ℕ) {M N : ℕ} (h : M ≤ N) : hsum T M ≤ hsum T N := by
  unfold hsum
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro m hm
  simp only [mem_filter, mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩

/-- Splitting off the multiples of a new prime `p`. -/
lemma hsum_split {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) {p : ℕ} (hp : p.Prime) (hpT : p ∉ T)
    (N : ℕ) : hsum T N = hsum (insert p T) N + (1 / p) * hsum T (N / p) := by
  classical
  unfold hsum
  rw [← sum_filter_add_sum_filter_not _ (fun m => ¬ p ∣ m)]
  congr 1
  · rw [filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [mem_filter, mem_insert, forall_eq_or_imp]
    tauto
  · rw [filter_filter, mul_sum]
    have hp0 : 0 < p := hp.pos
    have e : ({m ∈ Icc 1 N | (∀ r ∈ T, ¬ r ∣ m) ∧ ¬ ¬ p ∣ m} : Finset ℕ) =
        ({m ∈ Icc 1 (N / p) | ∀ r ∈ T, ¬ r ∣ m}).map ⟨(p * ·), fun a b h => by
          simpa [hp0.ne'] using h⟩ := by
      ext m
      simp only [mem_filter, mem_Icc, mem_map, not_not]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, hmT, k, rfl⟩
        refine ⟨k, ⟨⟨?_, ?_⟩, fun r hr hrk => hmT r hr (hrk.mul_left p)⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with rfl | h
          · simp at hm1
          · exact h
        · exact (Nat.le_div_iff_mul_le hp0).2 (by rw [mul_comm]; exact hmN)
      · rintro ⟨k, ⟨⟨hk1, hkN⟩, hkT⟩, rfl⟩
        refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hp0 hk1).ne', ?_⟩, ?_, dvd_mul_right _ _⟩
        · have := (Nat.le_div_iff_mul_le hp0).1 hkN
          show p * k ≤ N
          rw [mul_comm]; exact this
        · intro r hr hrpk
          rcases (Nat.Prime.dvd_mul (hT r hr)).1 hrpk with h | h
          · have : r = p := (Nat.prime_dvd_prime_iff_eq (hT r hr) hp).1 h
            exact hpT (this ▸ hr)
          · exact hkT r hr h
    rw [e, sum_map]
    refine sum_congr rfl fun k _ => ?_
    show (1 : ℝ) / ((p * k : ℕ) : ℝ) = 1 / p * (1 / k)
    push_cast
    rw [one_div_mul_one_div]

/-- Removing one more prime `p` loses at most the factor `1 - 1/p`. -/
lemma hsum_le_insert {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) {p : ℕ} (hp : p.Prime) (hpT : p ∉ T)
    (N : ℕ) : hsum T N ≤ (p / (p - 1 : ℝ)) * hsum (insert p T) N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : (0 : ℝ) < p - 1 := by linarith
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hsum]
    have hlt : N / p < N := Nat.div_lt_self hN hp.one_lt
    have h1 := ih (N / p) hlt
    have h2 := hsum_mono (insert p T) (Nat.div_le_self N p)
    rw [hsum_split hT hp hpT N]
    have h0 := hsum_nonneg (insert p T) N
    have hpos : (0 : ℝ) < p := by linarith
    have key : (1 / (p : ℝ)) * hsum T (N / p) ≤ (1 / (p - 1 : ℝ)) * hsum (insert p T) N := by
      calc (1 / (p : ℝ)) * hsum T (N / p) ≤ (1 / p) * ((p / (p - 1)) * hsum (insert p T) (N / p)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / (p - 1 : ℝ)) * hsum (insert p T) (N / p) := by field_simp
        _ ≤ (1 / (p - 1 : ℝ)) * hsum (insert p T) N := mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : (p / (p - 1 : ℝ)) * hsum (insert p T) N =
        hsum (insert p T) N + (1 / (p - 1 : ℝ)) * hsum (insert p T) N := by
      field_simp; ring
    rw [e]
    linarith

/-- `∑_{m ≤ N, m free of T} 1/m ≥ ∏_{p ∈ T} (1 - 1/p) · ∑_{m ≤ N} 1/m`. -/
lemma hsum_ge (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime) (N : ℕ) :
    (∏ p ∈ T, (1 - 1 / (p : ℝ))) * hsum ∅ N ≤ hsum T N := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hTp : ∀ r ∈ T, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
    have hp : p.Prime := hT p (mem_insert_self p T)
    have h := hsum_le_insert hTp hp hpT N
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hfac : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    rw [prod_insert hpT, mul_assoc]
    calc (1 - 1 / (p : ℝ)) * ((∏ r ∈ T, (1 - 1 / (r : ℝ))) * hsum ∅ N)
        ≤ (1 - 1 / (p : ℝ)) * hsum T N := mul_le_mul_of_nonneg_left (ih hTp) hfac
      _ ≤ (1 - 1 / (p : ℝ)) * ((p / (p - 1 : ℝ)) * hsum (insert p T) N) :=
          mul_le_mul_of_nonneg_left h hfac
      _ = hsum (insert p T) N := by
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp

lemma hsum_empty_ge (N : ℕ) : Real.log (N + 1) ≤ hsum ∅ N := by
  have h := log_add_one_le_harmonic N
  have e : hsum ∅ N = (harmonic N : ℝ) := by
    rw [hsum, filter_true_of_mem (fun _ _ => by simp)]
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [e]
  push_cast at h
  exact h

lemma prod_primeFactors_one_sub_inv (q : ℕ) (hq : q ≠ 0) :
    ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) = q.totient / q := by
  have h := Nat.totient_eq_mul_prod_factors q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h' : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at this
    simpa [one_div] using this
  rw [h']
  field_simp

/-- `∑_{m ≤ N, (m, q) = 1} 1/m ≥ (φ(q)/q) log(N + 1)`. -/
theorem coprime_harmonic_ge (q N : ℕ) (hq : q ≠ 0) :
    (q.totient / q : ℝ) * Real.log (N + 1) ≤ ∑ m ∈ Icc 1 N with m.Coprime q, (1 : ℝ) / m := by
  have h := hsum_ge q.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr) N
  rw [prod_primeFactors_one_sub_inv q hq] at h
  have e : hsum q.primeFactors N = ∑ m ∈ Icc 1 N with m.Coprime q, (1 : ℝ) / m := by
    unfold hsum
    refine sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [mem_filter, mem_Icc, and_congr_right_iff]
    intro _
    rw [Nat.coprime_comm, Nat.Coprime, ← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro hT
      refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpm hpq => ?_)
      exact hT p (Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩) hpm
    · intro hc p hp hpm
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact hp'.one_lt.ne' (Nat.dvd_one.1 (by
        have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpm
        rwa [hc] at this))
  rw [← e]
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (hsum_empty_ge N) (by positivity)

/-! ## Counting in residue classes -/

/-- A set of period `d` meets `[0, K)` in `ρ K / d + O(ρ)` points, `ρ` its count in `[0, d)`. -/
lemma card_periodic_sub_le (S : ℕ → Prop) [DecidablePred S] (d K : ℕ) (hd : 0 < d)
    (hS : ∀ n, S (n + d) ↔ S n) :
    |(#{n ∈ range K | S n} : ℝ) - #{r ∈ range d | S r} * ((K : ℝ) / d)| ≤ #{r ∈ range d | S r} := by
  classical
  have hk : ∀ k r, S (r + d * k) ↔ S r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro r; rw [mul_add, mul_one, ← add_assoc, hS, ih]
  have hmod : ∀ n, S n ↔ S (n % d) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n d]
    exact hk _ _
  have hsplit : #{n ∈ range K | S n} =
      ∑ r ∈ range d with S r, #{n ∈ range K | n % d = r} := by
    rw [card_eq_sum_card_fiberwise (f := (· % d)) (t := (range d).filter S)]
    · refine sum_congr rfl fun r hr => ?_
      simp only [mem_filter, mem_range] at hr
      congr 1
      ext n
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (hmod n).2 (h2 ▸ hr.2)⟩, h2⟩
    · intro n hn
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn ⊢
      exact ⟨Nat.mod_lt _ hd, (hmod n).1 hn.2⟩
  have hone : ∀ r < d, |(#{n ∈ range K | n % d = r} : ℝ) - (K : ℝ) / d| ≤ 1 := by
    intro r hr
    have hc : #{n ∈ range K | n % d = r} = K / d + if r % d < K % d then 1 else 0 := by
      rw [← Nat.count_modEq_card _ hd r, Nat.count_eq_card_filter_range]
      congr 1
      ext n
      simp only [mem_filter, mem_range, Nat.ModEq, Nat.mod_eq_of_lt hr]
    rw [hc]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / d := Nat.cast_div_le
    have h2 : (K : ℝ) / d < ((K / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hdR]
      have := Nat.lt_div_mul_add (a := K) hd
      have : (K : ℝ) < (K / d : ℕ) * d + d := by exact_mod_cast this
      linarith
    rw [abs_le]
    split_ifs <;> push_cast <;> constructor <;> linarith
  rw [hsplit]
  push_cast
  have e : (#{r ∈ range d | S r} : ℝ) * ((K : ℝ) / d) = ∑ r ∈ range d with S r, (K : ℝ) / d := by
    rw [sum_const, nsmul_eq_mul]
  rw [e, ← sum_sub_distrib]
  calc |∑ r ∈ range d with S r, ((#{n ∈ range K | n % d = r} : ℝ) - (K : ℝ) / d)|
      ≤ ∑ r ∈ range d with S r, |(#{n ∈ range K | n % d = r} : ℝ) - (K : ℝ) / d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ range d with S r, (1 : ℝ) := by
        refine sum_le_sum fun r hr => hone r ?_
        simp only [mem_filter, mem_range] at hr
        exact hr.1
    _ = #{r ∈ range d | S r} := by rw [sum_const, nsmul_eq_mul, mul_one]

/-! ## Roots of integer polynomials modulo `d` -/

/-- The number of residues `r < d` with `d ∣ G(r)`. -/
noncomputable def rootCount (G : Polynomial ℤ) (d : ℕ) : ℕ :=
  #((range d).filter fun r : ℕ => (d : ℤ) ∣ G.eval (r : ℤ))

/-- The values of `G` on `[0, K)` divisible by `d` number `rootCount G d · K / d + O(rootCount G d)`. -/
lemma card_dvd_eval_sub_le (G : Polynomial ℤ) (d K : ℕ) (hd : 0 < d) :
    |(#((range K).filter fun n : ℕ => (d : ℤ) ∣ G.eval (n : ℤ)) : ℝ) - rootCount G d * ((K : ℝ) / d)| ≤
      rootCount G d := by
  classical
  refine card_periodic_sub_le (fun n => (d : ℤ) ∣ G.eval (n : ℤ)) d K hd fun n => ?_
  have h := Polynomial.sub_dvd_eval_sub ((n + d : ℕ) : ℤ) (n : ℤ) G
  have e : ((n + d : ℕ) : ℤ) - (n : ℤ) = d := by push_cast; ring
  rw [e] at h
  constructor
  · intro h1
    have := dvd_sub h1 h
    simpa using this
  · intro h1
    have := dvd_add h1 h
    simpa using this

/-- `rootCount` counts the roots of `G` in `ZMod d`. -/
lemma rootCount_eq_card (G : Polynomial ℤ) (d : ℕ) [NeZero d] :
    rootCount G d = #{x : ZMod d | (G.map (Int.castRingHom (ZMod d))).eval x = 0} := by
  classical
  unfold rootCount
  refine card_bij (fun r _ => (r : ZMod d)) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    simp only [mem_filter, mem_univ, true_and]
    rw [Polynomial.eval_natCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hr.2
  · intro r₁ h₁ r₂ h₂ h
    simp only [mem_filter, mem_range] at h₁ h₂
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] at h
    exact h
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod d)),
      ← Polynomial.eval_natCast_map, ZMod.natCast_zmod_val]
    exact hx

/-- A linear form `q X + r` with `q` prime to `d` has one root modulo `d`. -/
lemma rootCount_linear (q r d : ℕ) [NeZero d] (hq : q.Coprime d) :
    rootCount (Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (r : ℤ)) d = 1 := by
  classical
  rw [rootCount_eq_card, card_eq_one]
  set u := ZMod.unitOfCoprime q hq
  refine ⟨-(r : ZMod d) * (u⁻¹ : (ZMod d)ˣ), ?_⟩
  ext x
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_natCast, Polynomial.eval_natCast, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, eq_intCast, Int.cast_natCast, mem_filter, mem_univ, true_and, mem_singleton]
  have hu : (u : ZMod d) = q := ZMod.coe_unitOfCoprime q hq
  rw [← hu]
  constructor
  · intro h
    have : (u : ZMod d) * x = -(r : ZMod d) := by linear_combination h
    calc x = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [this, mul_comm]
  · rintro rfl
    rw [mul_comm (-(r : ZMod d)), ← mul_assoc, Units.mul_inv, one_mul]
    ring


/-! ## Sieving the values of a function -/

section ValueSieve

open SelbergSieve BoundingSieve

/-- The Selberg sieve on the values `f 0, …, f (K - 1)`, each counted with multiplicity. -/
noncomputable def valueSieve (f : ℕ → ℕ) (K P : ℕ) (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative) (hν0 : ∀ p, p.Prime → p ∣ P → 0 < ν p)
    (hν1 : ∀ p, p.Prime → p ∣ P → ν p < 1) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := (range K).image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun m => (#((range K).filter fun n => f n = m) : ℝ)
  weights_nonneg := fun _ => by positivity
  totalMass := K
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hν0
  nu_lt_one_of_prime := hν1
  level := z
  one_le_level := hz

lemma sum_image_weights (f : ℕ → ℕ) (K : ℕ) (c : ℕ → Prop) [DecidablePred c] :
    ∑ m ∈ (range K).image f, (if c m then (#((range K).filter fun n => f n = m) : ℝ) else 0) =
      #((range K).filter fun n => c (f n)) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := f) (t := (range K).image f)]
  · push_cast
    refine sum_congr rfl fun m _ => ?_
    split_ifs with h
    · congr 2
      ext n
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ h⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · symm
      norm_cast
      rw [card_eq_zero, filter_eq_empty_iff]
      intro n hn hfm
      simp only [mem_filter] at hn
      exact h (hfm ▸ hn.2)
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    exact mem_image_of_mem f (mem_range.2 hn.1)

variable {f : ℕ → ℕ} {K P : ℕ} {hP : Squarefree P} {ν : ArithmeticFunction ℝ}
  {hν : ν.IsMultiplicative} {hν0 : ∀ p, p.Prime → p ∣ P → 0 < ν p}
  {hν1 : ∀ p, p.Prime → p ∣ P → ν p < 1} {z : ℝ} {hz : 1 ≤ z}

lemma valueSieve_siftedSum :
    siftedSum (s := (valueSieve f K P hP ν hν hν0 hν1 z hz).toBoundingSieve) =
      #((range K).filter fun n => Nat.Coprime P (f n)) := by
  classical
  unfold siftedSum
  exact sum_image_weights f K (fun m => Nat.Coprime P m)

lemma valueSieve_multSum (d : ℕ) :
    multSum (s := (valueSieve f K P hP ν hν hν0 hν1 z hz).toBoundingSieve) d =
      #((range K).filter fun n => d ∣ f n) := by
  classical
  unfold multSum
  exact sum_image_weights f K (fun m => d ∣ m)

lemma valueSieve_rem (d : ℕ) :
    rem (s := (valueSieve f K P hP ν hν hν0 hν1 z hz).toBoundingSieve) d =
      #((range K).filter fun n => d ∣ f n) - ν d * K := by
  unfold rem
  rw [valueSieve_multSum]
  rfl

end ValueSieve

/-! ## The Selberg bounding sum -/

section BoundingSum

open scoped Classical
open SelbergSieve BoundingSieve Sieve

/-- The bounding sum is at least `∑ ν(m)` over the `m ≤ √level` whose prime factors are all
sifted. This is the generalisation of `Sieve.selbergBoundingSum_ge_sum_div` proposed in
PrimeNumberTheoremAnd's `SelbergBounds.lean`; the proof is the same. -/
theorem boundingSum_ge_sum_filter (s : SelbergSieve)
    (hnu : Sieve.CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n)
    (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1) :
    s.selbergBoundingSum ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter
      (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter
        (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes), s.nu m := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_filter] at hm
    obtain ⟨hm, hmP⟩ := hm
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · exact hmP p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi


end BoundingSum

/-! ## Primes in a progression: the sieve bound -/

section Progression

open SelbergSieve BoundingSieve Sieve

/-- The primes up to `z` that do not divide `q`, multiplied. -/
noncomputable def apPrimes (q : ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ q), p

lemma apPrimes_squarefree (q : ℕ) (z : ℝ) : Squarefree (apPrimes q z) :=
  prodDistinctPrimes_squarefree _ fun _ hp => (mem_filter.1 hp).2.1

lemma prime_dvd_apPrimes {q : ℕ} {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime) :
    p ∣ apPrimes q z ↔ (p : ℝ) ≤ z ∧ ¬ p ∣ q := by
  unfold apPrimes
  constructor
  · intro h
    obtain ⟨a, ha, hpa⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
    simp only [mem_filter, mem_range] at ha
    have : p = a := (Nat.prime_dvd_prime_iff_eq hp ha.2.1).1 hpa
    subst this
    exact ⟨(Nat.le_floor_iff hz).1 (Nat.lt_succ_iff.1 ha.1), ha.2.2⟩
  · rintro ⟨h1, h2⟩
    refine dvd_prod_of_mem _ ?_
    simp only [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h1), hp, h2⟩

lemma coprime_of_dvd_apPrimes {q : ℕ} {z : ℝ} (hz : 0 ≤ z) {d : ℕ} (hd : d ∣ apPrimes q z) :
    d.Coprime q :=
  Nat.coprime_of_dvd fun _ hp hpd => ((prime_dvd_apPrimes hz hp).1 (hpd.trans hd)).2

/-- `ν(n) = 1/n`. -/
noncomputable def invNu : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id

lemma invNu_apply {n : ℕ} (hn : n ≠ 0) : invNu n = 1 / n := by
  simp [invNu, ArithmeticFunction.pdiv_apply, hn]

lemma invNu_nonneg (n : ℕ) : 0 ≤ invNu n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [invNu_apply hn]; positivity

lemma invNu_completelyMultiplicative : CompletelyMultiplicative invNu :=
  CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id

lemma invNu_pos_of_prime (p : ℕ) (hp : p.Prime) : 0 < invNu p := by
  rw [invNu_apply hp.ne_zero]; have := hp.pos; positivity

lemma invNu_lt_one_of_prime (p : ℕ) (hp : p.Prime) : invNu p < 1 := by
  rw [invNu_apply hp.ne_zero, div_lt_one (by exact_mod_cast hp.pos)]
  exact_mod_cast hp.one_lt

/-- The sieve of the progression `q k + r`, `k < K`, by the primes up to `z` not dividing `q`. -/
noncomputable abbrev apSieve (q r K : ℕ) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve :=
  valueSieve (fun k => q * k + r) K (apPrimes q z) (apPrimes_squarefree q z) invNu
    invNu_completelyMultiplicative.isMultiplicative (fun p hp _ => invNu_pos_of_prime p hp)
    (fun p hp _ => invNu_lt_one_of_prime p hp) z hz

/-- The remainder of the progression sieve is at most `1` at sifted moduli. -/
lemma apSieve_rem_le (q r K : ℕ) (z : ℝ) (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ apPrimes q z) :
    |rem (s := (apSieve q r K z hz).toBoundingSieve) d| ≤ 1 := by
  classical
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (apPrimes_squarefree q z).ne_zero hd
  have : NeZero d := ⟨hd0⟩
  rw [valueSieve_rem]
  have hc := coprime_of_dvd_apPrimes (by linarith) hd
  have h := card_dvd_eval_sub_le (Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (r : ℤ)) d K
    (Nat.pos_of_ne_zero hd0)
  rw [rootCount_linear q r d hc.symm] at h
  have e : ((range K).filter fun n : ℕ => (d : ℤ) ∣ (Polynomial.C (q : ℤ) * Polynomial.X +
      Polynomial.C (r : ℤ)).eval (n : ℤ)) = (range K).filter fun k => d ∣ q * k + r := by
    refine filter_congr fun k _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact_mod_cast Int.natCast_dvd_natCast
  rw [e] at h
  simp only [Nat.cast_one, one_mul] at h
  rw [invNu_apply hd0]
  convert h using 2
  field_simp

/-- **The sieve bound for a progression.** For `r` prime to `q` and `z > 1`, the `k < K` with `q k + r`
free of primes `≤ z` (other than those dividing `q`) number at most
`2 K q / (φ(q) log z) + z (1 + log z)³`. -/
theorem apSieve_bound (q r K : ℕ) (hq : 1 ≤ q) (z : ℝ) (hz : 1 < z) :
    (#((range K).filter fun k => Nat.Coprime (apPrimes q z) (q * k + r)) : ℝ) ≤
      2 * K * q / (q.totient * Real.log z) + z * (1 + Real.log z) ^ 3 := by
  classical
  set s := apSieve q r K z hz.le with hs
  have hbound := SelbergSieve.selberg_bound_simple s
  have hsift : siftedSum (s := s.toBoundingSieve) =
      #((range K).filter fun k => Nat.Coprime (apPrimes q z) (q * k + r)) :=
    valueSieve_siftedSum
  rw [hsift] at hbound
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hq0 : q ≠ 0 := by omega
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  -- the bounding sum
  have hS : (q.totient / q : ℝ) * (Real.log z / 2) ≤ s.selbergBoundingSum := by
    have h1 := boundingSum_ge_sum_filter s invNu_completelyMultiplicative invNu_nonneg
      (fun p hp _ => invNu_lt_one_of_prime p hp)
    have h2 : ∑ m ∈ Icc 1 ⌊√s.level⌋₊ with m.Coprime q, (1 : ℝ) / m ≤
        ∑ m ∈ (Icc 1 ⌊√s.level⌋₊).filter
          (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes), s.nu m := by
      rw [sum_filter, sum_filter]
      refine sum_le_sum fun m hm => ?_
      simp only [mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      split_ifs with hc hP hP
      · exact le_of_eq (invNu_apply hm0).symm
      · exfalso
        apply hP
        intro p hp hpm
        show p ∣ apPrimes q z
        rw [prime_dvd_apPrimes hz0 hp]
        refine ⟨?_, fun hpq => ?_⟩
        · have hpm' : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega) hpm
          have hmz : (m : ℝ) ≤ √z := by
            have := hm.2
            exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 this
          have hsz : √z ≤ z := sqrt_le_self z hz.le
          linarith
        · exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd hpm hpq))
      · exact invNu_nonneg m
      · exact le_rfl
    have h3 := coprime_harmonic_ge q ⌊√z⌋₊ hq0
    have h4 : Real.log z / 2 ≤ Real.log (⌊√z⌋₊ + 1) := by
      rw [← Real.log_sqrt hz0]
      exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) (Nat.lt_floor_add_one _).le
    calc (q.totient / q : ℝ) * (Real.log z / 2) ≤ (q.totient / q : ℝ) * Real.log (⌊√z⌋₊ + 1) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := h3
      _ ≤ _ := h2
      _ ≤ _ := h1
  -- the remainder sum
  have hR : ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d *
      |rem (s := s.toBoundingSieve) d| else 0) ≤ z * (1 + Real.log z) ^ 3 := by
    calc _ ≤ ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then ((3 : ℕ) : ℝ) ^ ω d else 0) := by
          refine sum_le_sum fun d hd => ?_
          split_ifs
          · have := apSieve_rem_le q r K z hz.le (Nat.dvd_of_mem_divisors hd)
            push_cast
            calc (3 : ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| ≤ (3 : ℝ) ^ ω d * 1 :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = _ := mul_one _
          · exact le_rfl
      _ ≤ s.level * (1 + Real.log s.level) ^ 3 :=
          Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow _ s.one_le_level s.prodPrimes_squarefree
      _ = z * (1 + Real.log z) ^ 3 := rfl
  have hX : s.totalMass = K := rfl
  have hmain : s.totalMass / s.selbergBoundingSum ≤ 2 * K * q / (q.totient * Real.log z) := by
    rw [hX]
    calc (K : ℝ) / s.selbergBoundingSum ≤ K / ((q.totient / q : ℝ) * (Real.log z / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = 2 * K * q / (q.totient * Real.log z) := by field_simp
  linarith

end Progression

/-! ## The Brun–Titchmarsh inequality -/

lemma one_add_log_pow_four_le (t : ℝ) (ht : 1 ≤ t) : (1 + Real.log t) ^ 4 ≤ 6561 * √t := by
  have ht0 : 0 ≤ t := by linarith
  set a := t ^ ((1 : ℝ) / 8) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow ht (by norm_num)
  have hL : Real.log t ≤ 8 * a := by
    have := Real.log_le_rpow_div ht0 (show (0 : ℝ) < 1 / 8 by norm_num)
    rw [ha]; linarith [show t ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * t ^ ((1 : ℝ) / 8) by ring]
  have hL0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : 1 + Real.log t ≤ 9 * a := by linarith
  have ha4 : a ^ 4 = √t := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul ht0, Real.sqrt_eq_rpow]
    norm_num
  calc (1 + Real.log t) ^ 4 ≤ (9 * a) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    _ = 6561 * a ^ 4 := by ring
    _ = 6561 * √t := by rw [ha4]

/-- **The Brun–Titchmarsh inequality** (with constant `19691`), from the Selberg sieve: for `1 ≤ q < y`
and `u` prime to `q`, the primes `p ≤ y` with `p ≡ -u (mod q)` number at most
`19691 y / (φ(q) log(y / q))`. -/
theorem brunTitchmarshBound : BrunTitchmarshBound 19691 := by
  intro q u y hq hu hy
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set t := y / (q : ℝ) with ht
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ hqR]; linarith
  have hy0 : 0 < y := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  set A := (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ q ∣ p + u) with hA
  have hRHS : 0 ≤ 19691 * y / (q.totient * Real.log t) := by positivity
  rcases A.eq_empty_or_nonempty with hAe | ⟨p₀, hp₀⟩
  · rw [hAe, card_empty, Nat.cast_zero]; exact hRHS
  simp only [hA, mem_filter, mem_range] at hp₀
  set r := p₀ % q with hrdef
  have hr : ∀ p ∈ A, p % q = r := by
    intro p hp
    simp only [hA, mem_filter, mem_range] at hp
    have h1 : p + u ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.2 hp.2.2
    have h2 : p₀ + u ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.2 hp₀.2.2
    exact Nat.ModEq.add_right_cancel' u (h1.trans h2.symm)
  set K := ⌊y⌋₊ / q + 1 with hK
  -- primes in the class are values `q k + r`, `k < K`
  have h1 : #A ≤ #((range K).filter fun k => (q * k + r).Prime) := by
    refine card_le_card_of_injOn (fun p => p / q) ?_ ?_
    · intro p hp
      have hpr := hr p hp
      simp only [hA, coe_filter, mem_range, Set.mem_ofPred_eq] at hp
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.1 hp.1)), ?_⟩
      rw [← hpr, Nat.div_add_mod]
      exact hp.2.1
    · intro p hp p' hp' h
      have e1 := Nat.div_add_mod p q
      have e2 := Nat.div_add_mod p' q
      rw [hr p hp] at e1
      rw [hr p' hp'] at e2
      simp only at h
      rw [← e1, ← e2, h]
  -- the sieve level `z = √t`
  set z := √t with hz
  have hz1 : 1 < z := by rw [hz, Real.lt_sqrt (by norm_num)]; linarith
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have h2 : #((range K).filter fun k => (q * k + r).Prime) ≤
      #((range K).filter fun k => Nat.Coprime (apPrimes q z) (q * k + r)) + (⌊z⌋₊ + 1) := by
    calc _ ≤ #(((range K).filter fun k => Nat.Coprime (apPrimes q z) (q * k + r)) ∪
          range (⌊z⌋₊ + 1)) := by
          refine card_le_card fun k hk => ?_
          simp only [mem_filter, mem_range, mem_union] at hk ⊢
          by_cases hkz : ((q * k + r : ℕ) : ℝ) ≤ z
          · right
            refine Nat.lt_succ_of_le (Nat.le_floor ?_)
            have : (k : ℝ) ≤ ((q * k + r : ℕ) : ℝ) := by
              exact_mod_cast (show k ≤ q * k + r by nlinarith)
            linarith
          · left
            refine ⟨hk.1, Nat.Coprime.symm ?_⟩
            rw [Nat.Prime.coprime_iff_not_dvd hk.2]
            intro hdvd
            exact hkz ((prime_dvd_apPrimes hz0 hk.2).1 hdvd).1
      _ ≤ _ := by
          refine (card_union_le _ _).trans ?_
          rw [card_range]
  have h3 := apSieve_bound q r K hq z hz1
  have hfloor : ((⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ z + 1 := by
    push_cast; linarith [Nat.floor_le hz0]
  have hA_le : (#A : ℝ) ≤ 2 * K * q / (q.totient * Real.log z) + z * (1 + Real.log z) ^ 3 + (z + 1) := by
    have : (#A : ℝ) ≤ #((range K).filter fun k => Nat.Coprime (apPrimes q z) (q * k + r)) +
        ((⌊z⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    linarith
  -- the main term
  have hlogz : Real.log z = Real.log t / 2 := Real.log_sqrt (by linarith)
  have hKt : (K : ℝ) ≤ 2 * t := by
    have h : ((⌊y⌋₊ / q : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) / q := Nat.cast_div_le
    have h' : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
    have : (⌊y⌋₊ : ℝ) / q ≤ t := by rw [ht]; exact div_le_div_of_nonneg_right h' hqR.le
    rw [hK]; push_cast; linarith
  have htq : t * q = y := by rw [ht]; field_simp
  have hmain : 2 * K * q / (q.totient * Real.log z) ≤ 8 * y / (q.totient * Real.log t) := by
    rw [hlogz, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (K : ℝ) * q ≤ 2 * y := by rw [← htq]; nlinarith
    nlinarith [mul_pos hφ hL]
  -- the error terms
  have herr : z * (1 + Real.log z) ^ 3 + (z + 1) ≤ 19683 * y / (q.totient * Real.log t) := by
    have hlz : Real.log z ≤ Real.log t := by rw [hlogz]; linarith
    have hlz0 : 0 ≤ Real.log z := by rw [hlogz]; linarith
    have hpow : 1 ≤ (1 + Real.log t) ^ 3 := one_le_pow₀ (by linarith)
    have hE : z * (1 + Real.log z) ^ 3 + (z + 1) ≤ 3 * z * (1 + Real.log t) ^ 3 := by
      have : (1 + Real.log z) ^ 3 ≤ (1 + Real.log t) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      nlinarith
    have h4 := one_add_log_pow_four_le t ht1.le
    have hzz : z * z = t := Real.mul_self_sqrt (by linarith)
    have hEL : 3 * z * (1 + Real.log t) ^ 3 * Real.log t ≤ 19683 * t := by
      have : (1 + Real.log t) ^ 3 * Real.log t ≤ (1 + Real.log t) ^ 4 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc 3 * z * (1 + Real.log t) ^ 3 * Real.log t ≤ 3 * z * (1 + Real.log t) ^ 4 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ 3 * z * (6561 * z) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 19683 * t := by rw [← hzz]; ring
    have hfin : 3 * z * (1 + Real.log t) ^ 3 ≤ 19683 * y / (q.totient * Real.log t) := by
      rw [le_div_iff₀ (by positivity)]
      have : 19683 * t * q.totient ≤ 19683 * y := by
        rw [← htq]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hEL hφ.le]
    linarith
  calc (#A : ℝ) ≤ _ := hA_le
    _ ≤ 8 * y / (q.totient * Real.log t) + 19683 * y / (q.totient * Real.log t) := by linarith
    _ = 19691 * y / (q.totient * Real.log t) := by ring

/-- The Brun–Titchmarsh input of Theorem D′ holds. -/
theorem brunTitchmarsh : BrunTitchmarsh := ⟨19691, by norm_num, brunTitchmarshBound⟩

end Failing.Recipes
