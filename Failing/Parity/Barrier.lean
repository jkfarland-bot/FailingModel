module

public import Mathlib

@[expose] public section

/-!
# A machine-checked parity barrier for sieve proofs

The abstract framework, Selberg's parity example and the Goldbach instances.
See `notes/parity-barrier.md` and Part II of the companion preprint for the statements.
-/

open Finset ArithmeticFunction

namespace Failing.Parity

noncomputable section

/-! ## 1. Type I data and sieve lower-bound statements -/

/-- The class sum of a weight `a` over the finite support `S` in the residue class `r mod q`.
With `r = 0` this is the divisor sum `∑_{n ∈ S, q ∣ n} a n` (Mathlib's `BoundingSieve.multSum`). -/
def apSum (S : Finset ℕ) (a : ℕ → ℝ) (i : ℕ × ℕ) : ℝ :=
  ∑ n ∈ S, if n ≡ i.2 [MOD i.1] then a n else 0

/-- The information a type I sieve argument is allowed to use: the support `S`, a pointwise
upper envelope `U` (upper-bound information), a finite set `Q` of (modulus, residue) pairs whose
class sums are known, main terms `M`, and an acceptance region `Adm` for the remainder vector
`(apSum S a i - M i)_{i ∈ Q}`. -/
structure TypeIInput where
  S : Finset ℕ
  U : ℕ → ℝ
  Q : Finset (ℕ × ℕ)
  M : ℕ × ℕ → ℝ
  Adm : (ℕ × ℕ → ℝ) → Prop
  /-- the acceptance region only looks at the coordinates in `Q` (type I data at level `Q`). -/
  adm_local : ∀ ρ ρ' : ℕ × ℕ → ℝ, (∀ i ∈ Q, ρ i = ρ' i) → (Adm ρ ↔ Adm ρ')

namespace TypeIInput

variable (C : TypeIInput)

/-- The remainder vector of a weight. -/
def rem (a : ℕ → ℝ) : ℕ × ℕ → ℝ := fun i => apSum C.S a i - C.M i

/-- `a` is consistent with the type I input: nonnegative, under the envelope, supported on `S`,
and its type I remainders lie in the acceptance region. -/
def Consistent (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ (∀ n, a n ≤ C.U n) ∧ (∀ n, n ∉ C.S → a n = 0) ∧ C.Adm (C.rem a)

/-- A sieve lower-bound theorem with this input for the target functional `T`:
every weight consistent with the input has `T a ≥ c`. Every sieve lower bound
(Rosser–Iwaniec, Selberg's Λ² lower sieve, the fundamental lemma, Chen's weighted sieve
with only type I input, ...) has this logical form. -/
def LowerBound (T : (ℕ → ℝ) → ℝ) (c : ℝ) : Prop :=
  ∀ a, C.Consistent a → c ≤ T a

/-- **Abstract barrier.** A consistent fake with target `0` caps every sieve lower bound at `0`. -/
theorem barrier {T : (ℕ → ℝ) → ℝ} {c : ℝ} {b : ℕ → ℝ} (hb : C.Consistent b) (hT : T b = 0)
    (h : C.LowerBound T c) : c ≤ 0 := hT ▸ h b hb

/-- The remainder vector only matters on `Q`: two weights with the same class sums on `Q`
are simultaneously consistent or not (given the pointwise conditions). -/
theorem adm_iff_of_data_eq {a b : ℕ → ℝ} (h : ∀ i ∈ C.Q, apSum C.S a i = apSum C.S b i) :
    C.Adm (C.rem a) ↔ C.Adm (C.rem b) :=
  C.adm_local _ _ (fun i hi => by simp [rem, h i hi])

end TypeIInput

/-- **Exact form: no function of the type I data decides the target.** If two weights have the
same class sums on `Q` but the target is positive on one and zero on the other, then no
predicate `F` of the data vector can be a sound and complete test for positivity. -/
theorem no_data_decider (S : Finset ℕ) (Q : Finset (ℕ × ℕ)) (T : (ℕ → ℝ) → ℝ)
    (a b : ℕ → ℝ) (hdata : ∀ i ∈ Q, apSum S a i = apSum S b i) (ha : 0 < T a) (hb : T b = 0)
    (F : (Q → ℝ) → Prop) :
    ¬ (F (fun i => apSum S a i) ↔ 0 < T a) ∨ ¬ (F (fun i => apSum S b i) ↔ 0 < T b) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have : (fun i : Q => apSum S a i) = (fun i : Q => apSum S b i) := by
    funext i; exact hdata i i.2
  rw [this] at h1
  have := h2.mp (h1.mpr ha)
  linarith

/-! ## 2. Twisting by a sign -/

/-- Twisting a weight by `1 + σ` adds the `σ`-twisted class sums to the data. -/
theorem apSum_twist (S : Finset ℕ) (a σ : ℕ → ℝ) (i : ℕ × ℕ) :
    apSum S (fun n => a n * (1 + σ n)) i = apSum S a i + apSum S (fun n => a n * σ n) i := by
  unfold apSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

/-! ## 3. The Liouville function -/

/-- Liouville's `λ` as a real function. -/
def lam (n : ℕ) : ℝ := (liouville n : ℝ)

theorem lam_mul (m n : ℕ) : lam (m * n) = lam m * lam n := by
  simp [lam, liouville_apply_mul]

theorem lam_prime {p : ℕ} (hp : p.Prime) : lam p = -1 := by
  simp [lam, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]

theorem lam_of_odd {n : ℕ} (hn : n ≠ 0) (h : Odd (cardFactors n)) : lam n = -1 := by
  simp [lam, liouville_apply hn, h.neg_one_pow]

theorem lam_of_even {n : ℕ} (hn : n ≠ 0) (h : Even (cardFactors n)) : lam n = 1 := by
  simp [lam, liouville_apply hn, h.neg_one_pow]

theorem lam_eq_or {n : ℕ} (hn : n ≠ 0) : lam n = 1 ∨ lam n = -1 := by
  rcases Nat.even_or_odd (cardFactors n) with h | h
  · exact Or.inl (lam_of_even hn h)
  · exact Or.inr (lam_of_odd hn h)

theorem abs_lam_le (n : ℕ) : |lam n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lam]
  · rcases lam_eq_or hn with h | h <;> simp [h]

theorem lam_mul_self {n : ℕ} (hn : n ≠ 0) : lam n * lam n = 1 := by
  rcases lam_eq_or hn with h | h <;> simp [h]

/-- Summatory Liouville function `L(y) = ∑_{m ≤ y} λ(m)`. -/
def L (y : ℕ) : ℝ := ∑ m ∈ Icc 1 y, lam m

/-! ## 4. Selberg's identity: divisor sums of a completely multiplicative function -/

theorem filter_dvd_Icc_eq_image (X d : ℕ) (hd : 0 < d) :
    (Icc 1 X).filter (d ∣ ·) = (Icc 1 (X / d)).image (d * ·) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, m, rfl⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at h1
      · exact hm
    · exact (Nat.le_div_iff_mul_le hd).2 (by linarith [Nat.mul_comm d m])
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd.ne' (by omega))
    · have := (Nat.le_div_iff_mul_le hd).1 h2
      linarith [Nat.mul_comm d m]

/-- Sum over the multiples of `d` in `[1, X]`. -/
theorem sum_dvd_Icc (X d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, if d ∣ n then f n else 0) = ∑ m ∈ Icc 1 (X / d), f (d * m) := by
  rw [← sum_filter, filter_dvd_Icc_eq_image X d hd, sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hd h

/-- **Selberg's identity.** `∑_{n ≤ X, d ∣ n} λ(n) = λ(d) · L(⌊X/d⌋)`. -/
theorem selberg_identity (X d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Icc 1 X, if d ∣ n then lam n else 0) = lam d * L (X / d) := by
  rw [sum_dvd_Icc X d hd, L, mul_sum]
  exact sum_congr rfl fun m _ => lam_mul d m

theorem apSum_zero_eq (S : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    apSum S a (d, 0) = ∑ n ∈ S, if d ∣ n then a n else 0 := by
  unfold apSum
  refine sum_congr rfl fun n _ => ?_
  simp [Nat.modEq_zero_iff_dvd]

/-! ## 5. Two standard acceptance regions -/

/-- Pointwise remainder bounds `|R_i| ≤ R i` for `i ∈ Q` (the shape of a single-modulus
input such as Siegel–Walfisz, or of `|rem d| ≤ R d` in Mathlib's `BoundingSieve`). -/
def TypeIInput.pointwise (S : Finset ℕ) (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M R : ℕ × ℕ → ℝ) :
    TypeIInput where
  S := S
  U := U
  Q := Q
  M := M
  Adm ρ := ∀ i ∈ Q, |ρ i| ≤ R i
  adm_local ρ ρ' h := by
    constructor
    · intro h' i hi; rw [← h i hi]; exact h' i hi
    · intro h' i hi; rw [h i hi]; exact h' i hi

/-- Aggregate remainder bound `∑_{i ∈ Q} |R_i| ≤ E` (the shape of a Bombieri–Vinogradov input,
and of Mathlib's `errSum`). -/
def TypeIInput.l1 (S : Finset ℕ) (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M : ℕ × ℕ → ℝ) (E : ℝ) :
    TypeIInput where
  S := S
  U := U
  Q := Q
  M := M
  Adm ρ := ∑ i ∈ Q, |ρ i| ≤ E
  adm_local ρ ρ' h := by
    rw [sum_congr rfl fun i hi => by rw [h i hi]]

/-! ## 6. The generic sign-twist fake -/

section Twist

variable (S : Finset ℕ) (a σ : ℕ → ℝ) (G : ℕ → Prop) [DecidablePred G]

/-- The fake `a · (1 + σ)`. -/
def fake : ℕ → ℝ := fun n => a n * (1 + σ n)

/-- The target "mass of `w` on the good set `G` inside `S`" (primes, Goldbach pairs, ...). -/
def target (w : ℕ → ℝ) : ℝ := ∑ n ∈ S with G n, w n

variable {S a σ G}

theorem fake_nonneg (ha : ∀ n, 0 ≤ a n) (hσ : ∀ n, |σ n| ≤ 1) (n : ℕ) : 0 ≤ fake a σ n :=
  mul_nonneg (ha n) (by linarith [neg_abs_le (σ n), hσ n])

theorem fake_le (ha : ∀ n, 0 ≤ a n) (hσ : ∀ n, |σ n| ≤ 1) (n : ℕ) : fake a σ n ≤ 2 * a n := by
  unfold fake
  have : σ n ≤ 1 := le_trans (le_abs_self _) (hσ n)
  nlinarith [ha n]

theorem target_fake (hG : ∀ n ∈ S, G n → σ n = -1) : target S G (fake a σ) = 0 := by
  unfold target fake
  refine sum_eq_zero fun n hn => ?_
  rw [mem_filter] at hn
  rw [hG n hn.1 hn.2]; ring

theorem rem_fake (C : TypeIInput) (hS : C.S = S) (i : ℕ × ℕ) :
    C.rem (fake a σ) i = C.rem a i + apSum S (fun n => a n * σ n) i := by
  simp only [TypeIInput.rem, hS]
  rw [show fake a σ = fun n => a n * (1 + σ n) from rfl, apSum_twist]; ring

/-- **Generic parity barrier, pointwise form.** Let `a ≥ 0` be the true weight on `S`, `σ` a
sign-like twist (`|σ| ≤ 1`) equal to `-1` on the good set. If the remainder tolerance `R` covers
the true remainder plus the twisted class sums, then (i) the true weight is consistent, (ii) the
fake `a(1+σ)` is consistent and has target `0`, so (iii) every sieve lower bound for the target
with this input is `≤ 0`. -/
theorem twist_barrier_pointwise (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M R : ℕ × ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (haS : ∀ n, n ∉ S → a n = 0) (hσ : ∀ n, |σ n| ≤ 1)
    (hG : ∀ n ∈ S, G n → σ n = -1) (hU : ∀ n, 2 * a n ≤ U n)
    (hR : ∀ i ∈ Q, |apSum S a i - M i| + |apSum S (fun n => a n * σ n) i| ≤ R i) :
    (TypeIInput.pointwise S U Q M R).Consistent a ∧
    (TypeIInput.pointwise S U Q M R).Consistent (fake a σ) ∧
    target S G (fake a σ) = 0 ∧
    ∀ c, (TypeIInput.pointwise S U Q M R).LowerBound (target S G) c → c ≤ 0 := by
  set C := TypeIInput.pointwise S U Q M R
  have hfake : C.Consistent (fake a σ) := by
    refine ⟨fake_nonneg ha hσ, fun n => (fake_le ha hσ n).trans (hU n), fun n hn => ?_, ?_⟩
    · simp [fake, haS n hn]
    · intro i hi
      show |C.rem (fake a σ) i| ≤ R i
      rw [rem_fake C rfl i]
      exact (abs_add_le _ _).trans (hR i hi)
  refine ⟨⟨ha, fun n => by show a n ≤ U n; linarith [ha n, hU n], haS, fun i hi => ?_⟩, hfake,
    target_fake hG, fun c h => C.barrier hfake (target_fake hG) h⟩
  show |apSum S a i - M i| ≤ R i
  exact le_trans (by linarith [abs_nonneg (apSum S (fun n => a n * σ n) i)]) (hR i hi)

/-- **Generic parity barrier, aggregate (Bombieri–Vinogradov) form.** -/
theorem twist_barrier_l1 (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M : ℕ × ℕ → ℝ) (E : ℝ)
    (ha : ∀ n, 0 ≤ a n) (haS : ∀ n, n ∉ S → a n = 0) (hσ : ∀ n, |σ n| ≤ 1)
    (hG : ∀ n ∈ S, G n → σ n = -1) (hU : ∀ n, 2 * a n ≤ U n)
    (hE : ∑ i ∈ Q, (|apSum S a i - M i| + |apSum S (fun n => a n * σ n) i|) ≤ E) :
    (TypeIInput.l1 S U Q M E).Consistent a ∧
    (TypeIInput.l1 S U Q M E).Consistent (fake a σ) ∧
    target S G (fake a σ) = 0 ∧
    ∀ c, (TypeIInput.l1 S U Q M E).LowerBound (target S G) c → c ≤ 0 := by
  set C := TypeIInput.l1 S U Q M E
  have hfake : C.Consistent (fake a σ) := by
    refine ⟨fake_nonneg ha hσ, fun n => (fake_le ha hσ n).trans (hU n), fun n hn => ?_, ?_⟩
    · simp [fake, haS n hn]
    · show ∑ i ∈ Q, |C.rem (fake a σ) i| ≤ E
      simp_rw [rem_fake C rfl]
      exact (sum_le_sum fun i _ => abs_add_le _ _).trans hE
  refine ⟨⟨ha, fun n => by show a n ≤ U n; linarith [ha n, hU n], haS, ?_⟩, hfake,
    target_fake hG, fun c h => C.barrier hfake (target_fake hG) h⟩
  show ∑ i ∈ Q, |apSum S a i - M i| ≤ E
  refine le_trans (sum_le_sum fun i _ => ?_) hE
  linarith [abs_nonneg (apSum S (fun n => a n * σ n) i)]

end Twist

/-! ## 7. Selberg's parity example (primes), conditional on PNT for `λ` -/

/-- Indicator of a finset as a real weight. -/
def ind (S : Finset ℕ) : ℕ → ℝ := fun n => if n ∈ S then 1 else 0

theorem ind_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ ind S n := by unfold ind; split_ifs <;> norm_num

theorem ind_out (S : Finset ℕ) (n : ℕ) (h : n ∉ S) : ind S n = 0 := by simp [ind, h]

theorem apSum_ind (S : Finset ℕ) (f : ℕ → ℝ) (i : ℕ × ℕ) :
    apSum S (fun n => ind S n * f n) i = apSum S f i := by
  unfold apSum
  exact sum_congr rfl fun n hn => by simp [ind, hn]

/-- Number of multiples of `d` in `[1, X]`. -/
theorem apSum_one_dvd (X d : ℕ) (hd : 0 < d) :
    apSum (Icc 1 X) (ind (Icc 1 X)) (d, 0) = ((X / d : ℕ) : ℝ) := by
  have := apSum_ind (Icc 1 X) (fun _ => 1) (d, 0)
  simp only [mul_one] at this
  rw [show (fun n => ind (Icc 1 X) n) = ind (Icc 1 X) from rfl] at this
  rw [this, apSum_zero_eq, sum_dvd_Icc X d hd]
  simp

/-- The twisted divisor data of the Selberg fake, by Selberg's identity. -/
theorem apSum_lam_dvd (X d : ℕ) (hd : 0 < d) :
    apSum (Icc 1 X) (fun n => ind (Icc 1 X) n * lam n) (d, 0) = lam d * L (X / d) := by
  rw [apSum_ind, apSum_zero_eq, selberg_identity X d hd]

/-- The divisor moduli `d ∈ [1, D]` (residue `0`). -/
def divQ (D : ℕ) : Finset (ℕ × ℕ) := (Icc 1 D) ×ˢ {0}

/-- Selberg's sieve input on `[1, X]` at level `D`: divisor data `A_d` for `d ≤ D`, main term
`⌊X/d⌋`, tolerance `ε X / d`, envelope `2`. -/
def selbergInput (X D : ℕ) (ε : ℝ) : TypeIInput :=
  TypeIInput.pointwise (Icc 1 X) (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ))
    (fun i => ε * X / i.1)

/-- The hypothesis "PNT for `λ`" in effective form: `|L(y)| ≤ ε y` for `y ≥ y₀`.
For every `ε > 0` such a `y₀` exists (Landau: equivalent to the prime number theorem);
this is proved as `Failing.Parity.liouvillePNT` in `FailingPNT/Discharge.lean`. -/
def PNTLiouville (ε : ℝ) (y₀ : ℕ) : Prop := ∀ y : ℕ, y₀ ≤ y → |L y| ≤ ε * y

/-- The remainder bound behind Selberg's example: true remainder `0`, twisted data
`λ(d) L(⌊X/d⌋)`, bounded by `ε X / d` for `d ≤ D`. -/
theorem selberg_bound (X D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hlev : D * y₀ ≤ X)
    (hPNT : PNTLiouville ε y₀) : ∀ i ∈ divQ D,
    |apSum (Icc 1 X) (ind (Icc 1 X)) i - ((X / i.1 : ℕ) : ℝ)| +
      |apSum (Icc 1 X) (fun n => ind (Icc 1 X) n * lam n) i| ≤ ε * X / i.1 := by
  intro i hi
  simp only [divQ, mem_product, mem_Icc, mem_singleton] at hi
  obtain ⟨⟨hd1, hdD⟩, hr⟩ := hi
  obtain ⟨d, r⟩ := i
  simp only at hd1 hdD hr
  subst hr
  have hd : 0 < d := hd1
  rw [apSum_one_dvd X d hd, apSum_lam_dvd X d hd, sub_self, abs_zero, zero_add, abs_mul]
  have hy : y₀ ≤ X / d := (Nat.le_div_iff_mul_le hd).2 (by nlinarith)
  have h1 := hPNT _ hy
  have h2 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
  calc |lam d| * |L (X / d)| ≤ 1 * (ε * ((X / d : ℕ) : ℝ)) :=
        mul_le_mul (abs_lam_le d) h1 (abs_nonneg _) zero_le_one
    _ ≤ ε * X / d := by rw [one_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hε


/-- **Selberg's parity barrier (primes).** Assume `|L(y)| ≤ ε y` for `y ≥ y₀`, and let the level
be `D` with `D y₀ ≤ X` (so the level can be `X^{1-o(1)}`). Let `G` be any property forcing an odd
number of prime factors (e.g. primality). Then the indicator of `[1, X]` and the fake
`1 + λ` are both consistent with the divisor data to level `D` at relative tolerance `ε`,
the fake has no mass on `G`, and hence every sieve lower bound for `∑_{n ≤ X, G n} a n`
from this input is `≤ 0`. -/
theorem selberg_parity (X D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hlev : D * y₀ ≤ X)
    (hPNT : PNTLiouville ε y₀) (G : ℕ → Prop) [DecidablePred G]
    (hG : ∀ n, G n → n ≠ 0 → Odd (cardFactors n)) :
    (selbergInput X D ε).Consistent (ind (Icc 1 X)) ∧
    (selbergInput X D ε).Consistent (fake (ind (Icc 1 X)) lam) ∧
    target (Icc 1 X) G (fake (ind (Icc 1 X)) lam) = 0 ∧
    ∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) G) c → c ≤ 0 := by
  apply twist_barrier_pointwise
  · exact ind_nonneg _
  · exact ind_out _
  · exact abs_lam_le
  · intro n hn hGn
    have hn0 : n ≠ 0 := by simp at hn; omega
    exact lam_of_odd hn0 (hG n hGn hn0)
  · intro n; unfold ind; split_ifs <;> norm_num
  · exact selberg_bound X D y₀ ε hε hlev hPNT

/-- Primes are a good set for `selberg_parity`. -/
theorem selberg_parity_primes (X D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hlev : D * y₀ ≤ X)
    (hPNT : PNTLiouville ε y₀) :
    ∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) Nat.Prime) c → c ≤ 0 :=
  (selberg_parity X D y₀ ε hε hlev hPNT Nat.Prime fun n hp _ => by
    rw [cardFactors_apply_prime hp]; exact odd_one).2.2.2

/-- The true weight's prime mass is the prime count `π(X)`: the class contains weights with
positive target, so the barrier is not vacuous. -/
theorem target_ind_primes (X : ℕ) :
    target (Icc 1 X) Nat.Prime (ind (Icc 1 X)) = ((Icc 1 X).filter Nat.Prime).card := by
  unfold target
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  simp [ind, (mem_filter.1 hn).1]

/-- **Mirror fake `1 - λ`:** it kills every `n` with an even number of prime factors
(e.g. all semiprimes `pq`, the `P₂` of Chen's theorem), with the same tolerance.
So type I data cannot separate primes from semiprimes. -/
theorem selberg_parity_mirror (X D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hlev : D * y₀ ≤ X)
    (hPNT : PNTLiouville ε y₀) (G : ℕ → Prop) [DecidablePred G]
    (hG : ∀ n, G n → n ≠ 0 → Even (cardFactors n)) :
    (selbergInput X D ε).Consistent (fake (ind (Icc 1 X)) (fun n => -lam n)) ∧
    target (Icc 1 X) G (fake (ind (Icc 1 X)) (fun n => -lam n)) = 0 ∧
    ∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) G) c → c ≤ 0 := by
  have := twist_barrier_pointwise (S := Icc 1 X) (a := ind (Icc 1 X)) (σ := fun n => -lam n)
    (G := G) (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ)) (fun i => ε * X / i.1)
    (ind_nonneg _) (ind_out _) (fun n => by rw [abs_neg]; exact abs_lam_le n)
    (fun n hn hGn => by
      have hn0 : n ≠ 0 := by simp at hn; omega
      rw [lam_of_even hn0 (hG n hGn hn0)])
    (fun n => by unfold ind; split_ifs <;> norm_num)
    (fun i hi => by
      have h := selberg_bound X D y₀ ε hε hlev hPNT i hi
      have hneg : apSum (Icc 1 X) (fun n => ind (Icc 1 X) n * -lam n) i =
          - apSum (Icc 1 X) (fun n => ind (Icc 1 X) n * lam n) i := by
        unfold apSum; rw [← sum_neg_distrib]
        exact sum_congr rfl fun n _ => by split_ifs <;> ring
      rw [hneg, abs_neg]; exact h)
  exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩

/-! ## 8. Bridge to Mathlib's `BoundingSieve` -/

/-- Mathlib's `multSum` is the residue-0 class sum. -/
theorem multSum_eq_apSum (s : BoundingSieve) (d : ℕ) :
    s.multSum d = apSum s.support s.weights (d, 0) := by
  rw [apSum_zero_eq]; rfl

/-- The density `ν(d) = 1/d` as a multiplicative arithmetic function. -/
def nuInv : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ)⁻¹, by simp⟩

theorem nuInv_apply (d : ℕ) : nuInv d = (d : ℝ)⁻¹ := rfl

theorem nuInv_mult : nuInv.IsMultiplicative :=
  ⟨by simp [nuInv_apply], fun {m n} _ => by simp only [nuInv_apply, Nat.cast_mul, mul_inv]⟩

/-- A sifted number `2 ≤ n ≤ z²` coprime to `z#` is prime (all its prime factors exceed `z`). -/
theorem prime_of_coprime_primorial {z n : ℕ} (hn : 2 ≤ n) (hnz : n ≤ z * z)
    (hc : Nat.Coprime (primorial z) n) : n.Prime := by
  by_contra hnp
  have hmin := (n.minFac_prime (by omega))
  have hgt : z < n.minFac := by
    by_contra hle
    push Not at hle
    have h1 : n.minFac ∣ primorial z := (hmin.dvd_primorial_iff).2 hle
    have h2 : n.minFac ∣ Nat.gcd (primorial z) n := Nat.dvd_gcd h1 (n.minFac_dvd)
    rw [hc] at h2
    exact hmin.one_lt.ne' (Nat.dvd_one.1 h2)
  have := Nat.minFac_sq_le_self (by omega) hnp
  nlinarith

/-- The Selberg fake packaged as a Mathlib `BoundingSieve` on `[1, X]` sifting by `z#`. -/
def selbergFakeSieve (X z : ℕ) : BoundingSieve where
  support := Icc 1 X
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fake (ind (Icc 1 X)) lam
  weights_nonneg := fake_nonneg (ind_nonneg _) abs_lam_le
  totalMass := X
  nu := nuInv
  nu_mult := nuInv_mult
  nu_pos_of_prime p hp _ := by simp [nuInv_apply, hp.pos]
  nu_lt_one_of_prime p hp _ := by
    rw [nuInv_apply]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

/-- In the fake sieve, the only sifted element with nonzero weight is `n = 1` (weight `2`). -/
theorem selbergFakeSieve_siftedSum (X z : ℕ) (hX : 1 ≤ X) (hz : X ≤ z * z) :
    (selbergFakeSieve X z).siftedSum = 2 := by
  unfold BoundingSieve.siftedSum
  simp only [selbergFakeSieve]
  rw [sum_eq_single 1]
  · simp [fake, ind, lam, hX, liouville_apply_one]; norm_num
  · intro n hn hn1
    split_ifs with hc
    · have hn' := mem_Icc.1 hn
      have hp := prime_of_coprime_primorial (by omega) (by omega) hc
      simp [fake, lam_prime hp]
    · simp [hc]
  · intro h; simp at h; omega

/-- The remainder of the fake in Mathlib's sense: `⌊X/d⌋ - X/d + λ(d) L(⌊X/d⌋)`. -/
theorem selbergFakeSieve_rem (X z d : ℕ) (hd : 0 < d) :
    (selbergFakeSieve X z).rem d = ((X / d : ℕ) : ℝ) - (d : ℝ)⁻¹ * X + lam d * L (X / d) := by
  unfold BoundingSieve.rem
  rw [multSum_eq_apSum]
  simp only [selbergFakeSieve, nuInv_apply]
  rw [show fake (ind (Icc 1 X)) lam = fun n => ind (Icc 1 X) n * (1 + lam n) from rfl,
    apSum_twist, apSum_one_dvd X d hd, apSum_lam_dvd X d hd]
  ring

/-- **Parity barrier in Mathlib's `BoundingSieve` language.** Fix `X ≤ z²` (so the sifted
elements of `[2, X]` are exactly the primes in `(z, X]`). Consider any lower-bound sieve
theorem of the form: for every `BoundingSieve` with support `[1, X]`, sifting primes `z#`,
density `ν(d) = 1/d`, total mass `X`, weights `≤ 2`, and remainders `|rem d| ≤ 1 + ε X/d` for
`d ∣ z#`, `d ≤ D`, the sifted sum is `≥ c`. If `|L(y)| ≤ ε y` for `y ≥ y₀` and `D y₀ ≤ X`,
then `c ≤ 2`. The value `2` is the weight that `1 + λ` puts on the sifted element `1`; it puts
weight `0` on every prime in `(z, X]`. (Lowering the weight at `1` to `1` gives `c ≤ 1`; that
sharpening is not formalized.) -/
theorem boundingSieve_parity (X z D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hX : 1 ≤ X)
    (hz : X ≤ z * z) (hlev : D * y₀ ≤ X) (hPNT : PNTLiouville ε y₀) (c : ℝ)
    (hLB : ∀ s : BoundingSieve, s.support = Icc 1 X → s.prodPrimes = primorial z →
      s.nu = nuInv → s.totalMass = X → (∀ n, s.weights n ≤ 2) →
      (∀ d ∈ Icc 1 D, d ∣ s.prodPrimes → |s.rem d| ≤ 1 + ε * X / d) → c ≤ s.siftedSum) :
    c ≤ 2 := by
  rw [← selbergFakeSieve_siftedSum X z hX hz]
  refine hLB _ rfl rfl rfl rfl (fun n => ?_) (fun d hd _ => ?_)
  · exact (fake_le (ind_nonneg _) abs_lam_le n).trans (by unfold ind; split_ifs <;> norm_num)
  · have hd1 : 0 < d := (mem_Icc.1 hd).1
    rw [selbergFakeSieve_rem X z d hd1]
    have hb := selberg_bound X D y₀ ε hε hlev hPNT (d, 0) (by simp only [divQ, mem_product, mem_singleton, and_true]; exact hd)
    rw [apSum_one_dvd X d hd1, apSum_lam_dvd X d hd1, sub_self, abs_zero, zero_add] at hb
    have hfl : |((X / d : ℕ) : ℝ) - (d : ℝ)⁻¹ * X| ≤ 1 := by
      rw [abs_le]
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
      have e1 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
      have hq : (X : ℝ) < ((X / d : ℕ) : ℝ) * d + d := by
        have h1' : (d : ℝ) * ((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) = X := by
          exact_mod_cast Nat.div_add_mod X d
        have h2' : ((X % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt X hd1
        nlinarith
      have e2 : (X : ℝ) / d - 1 < ((X / d : ℕ) : ℝ) := by
        rw [div_sub_one hdR.ne', div_lt_iff₀ hdR]; linarith
      rw [← div_eq_inv_mul]
      constructor <;> linarith
    calc |((X / d : ℕ) : ℝ) - (d : ℝ)⁻¹ * X + lam d * L (X / d)|
        ≤ |((X / d : ℕ) : ℝ) - (d : ℝ)⁻¹ * X| + |lam d * L (X / d)| := abs_add_le _ _
      _ ≤ 1 + ε * X / d := add_le_add hfl hb

/-! ## 9. The mirror fake: same data up to sign, double the target -/

section Mirror

variable {S : Finset ℕ} {a σ : ℕ → ℝ} {G : ℕ → Prop} [DecidablePred G]

theorem apSum_neg_twist (i : ℕ × ℕ) :
    apSum S (fun n => a n * -σ n) i = - apSum S (fun n => a n * σ n) i := by
  unfold apSum; rw [← sum_neg_distrib]
  exact sum_congr rfl fun n _ => by split_ifs <;> ring

/-- The fake and its mirror average to the true weight. -/
theorem fake_add_mirror (n : ℕ) : fake a σ n + fake a (fun n => -σ n) n = 2 * a n := by
  simp only [fake]; ring

/-- The mirror doubles the target. -/
theorem target_mirror (hG : ∀ n ∈ S, G n → σ n = -1) :
    target S G (fake a (fun n => -σ n)) = 2 * target S G a := by
  unfold target fake
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_filter] at hn
  simp only [hG n hn.1 hn.2]; ring

/-- **The G2 world as a theorem.** Under the pointwise tolerance hypothesis, the true weight,
the fake `a(1+σ)` and the mirror `a(1-σ)` are all consistent with the same type I input;
the fake has target `0` and the mirror has target `2 × (true target)`. -/
theorem twist_world_pointwise (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M R : ℕ × ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (haS : ∀ n, n ∉ S → a n = 0) (hσ : ∀ n, |σ n| ≤ 1)
    (hG : ∀ n ∈ S, G n → σ n = -1) (hU : ∀ n, 2 * a n ≤ U n)
    (hR : ∀ i ∈ Q, |apSum S a i - M i| + |apSum S (fun n => a n * σ n) i| ≤ R i) :
    (TypeIInput.pointwise S U Q M R).Consistent a ∧
    (TypeIInput.pointwise S U Q M R).Consistent (fake a σ) ∧
    (TypeIInput.pointwise S U Q M R).Consistent (fake a (fun n => -σ n)) ∧
    target S G (fake a σ) = 0 ∧
    target S G (fake a (fun n => -σ n)) = 2 * target S G a ∧
    ∀ c, (TypeIInput.pointwise S U Q M R).LowerBound (target S G) c → c ≤ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := twist_barrier_pointwise (G := G) U Q M R ha haS hσ hG hU hR
  refine ⟨h1, h2, ?_, h3, target_mirror hG, h4⟩
  have hm := twist_barrier_pointwise (S := S) (a := a) (σ := fun n => -σ n)
    (G := fun _ => False) U Q M R ha haS (fun n => by rw [abs_neg]; exact hσ n)
    (fun _ _ h => h.elim) hU (fun i hi => by rw [apSum_neg_twist, abs_neg]; exact hR i hi)
  exact hm.2.1

end Mirror

/-! ## 10. Goldbach instances -/

/-- `n` and `N - n` are both prime. -/
def GPair (N n : ℕ) : Prop := n.Prime ∧ (N - n).Prime

instance (N : ℕ) : DecidablePred (GPair N) := fun n => by unfold GPair; infer_instance

/-- **Goldbach, two-dimensional sieve on `{n (N - n) : 1 ≤ n ≤ N - 1}`.** The input is the full
class-sum data of the weight on `[1, N-1]` for any finite set `Q` of (modulus, residue) pairs
(this contains all divisor data for `n`, for `N - n`, and by CRT for both). If the tolerance `R`
covers the true remainder plus the Liouville class sums `∑_{n ≤ N-1, n ≡ r (q)} λ(n)`
(small to level `N^{1/2-ε}` on average by the Bombieri–Vinogradov theorem for `λ`, a cited
input), then the fake `1 + λ(n)` has no Goldbach pairs at all, and no sieve lower bound for the
Goldbach count from this input is positive. -/
theorem goldbach_parity_2dim (N : ℕ) (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M R : ℕ × ℕ → ℝ)
    (hU : ∀ n, 2 * ind (Icc 1 (N - 1)) n ≤ U n)
    (hR : ∀ i ∈ Q, |apSum (Icc 1 (N - 1)) (ind (Icc 1 (N - 1))) i - M i| +
      |apSum (Icc 1 (N - 1)) lam i| ≤ R i) :
    (TypeIInput.pointwise (Icc 1 (N - 1)) U Q M R).Consistent (ind (Icc 1 (N - 1))) ∧
    (TypeIInput.pointwise (Icc 1 (N - 1)) U Q M R).Consistent (fake (ind (Icc 1 (N - 1))) lam) ∧
    target (Icc 1 (N - 1)) (GPair N) (fake (ind (Icc 1 (N - 1))) lam) = 0 ∧
    ∀ c, (TypeIInput.pointwise (Icc 1 (N - 1)) U Q M R).LowerBound
      (target (Icc 1 (N - 1)) (GPair N)) c → c ≤ 0 :=
  twist_barrier_pointwise U Q M R (ind_nonneg _) (ind_out _) abs_lam_le
    (fun n _ h => lam_prime h.1) hU (fun i hi => by rw [apSum_ind]; exact hR i hi)

/-- Same, aggregate (Bombieri–Vinogradov-shaped) tolerance. -/
theorem goldbach_parity_2dim_l1 (N : ℕ) (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M : ℕ × ℕ → ℝ) (E : ℝ)
    (hU : ∀ n, 2 * ind (Icc 1 (N - 1)) n ≤ U n)
    (hE : ∑ i ∈ Q, (|apSum (Icc 1 (N - 1)) (ind (Icc 1 (N - 1))) i - M i| +
      |apSum (Icc 1 (N - 1)) lam i|) ≤ E) :
    ∀ c, (TypeIInput.l1 (Icc 1 (N - 1)) U Q M E).LowerBound
      (target (Icc 1 (N - 1)) (GPair N)) c → c ≤ 0 :=
  (twist_barrier_l1 U Q M E (ind_nonneg _) (ind_out _) abs_lam_le
    (fun n _ h => lam_prime h.1) hU
    (by simp_rw [apSum_ind]; exact hE)).2.2.2

/-- The Goldbach target of the Chen-type set-up: `p` prime below `N` with `N - p` prime. -/
def NPrime (N p : ℕ) : Prop := (N - p).Prime

instance (N : ℕ) : DecidablePred (NPrime N) := fun p => by unfold NPrime; infer_instance

/-- **Goldbach, Chen-type set-up (sieve the set `{N - p}`): the project's G2 world.**
The objects are the primes `p < N` (so the input includes the *exact* information that every
object is prime), with class sums in any residue classes `(q, r) ∈ Q` (`r ≡ N` gives the
divisor data `q ∣ N - p`). Weights: the true `ν = 1_P`, the fake `ν⁻ = 1_P (1 + λ(N - p))` and the
mirror `ν⁺ = 1_P (1 - λ(N - p))`. If the tolerance covers the true remainder plus
`∑_{p < N, p ≡ r (q)} λ(N - p)` (conjectural: Liouville on shifted primes in progressions),
then all three are consistent, `ν⁻` has Goldbach count `0`, `ν⁺` has twice the true count,
and every sieve lower bound for the Goldbach count from this input is `≤ 0`. -/
theorem goldbach_parity_G2 (N : ℕ) (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M R : ℕ × ℕ → ℝ)
    (hU : ∀ n, 2 * ind (Nat.primesBelow N) n ≤ U n)
    (hR : ∀ i ∈ Q, |apSum (Nat.primesBelow N) (ind (Nat.primesBelow N)) i - M i| +
      |apSum (Nat.primesBelow N) (fun p => lam (N - p)) i| ≤ R i) :
    let C := TypeIInput.pointwise (Nat.primesBelow N) U Q M R
    let ν := ind (Nat.primesBelow N)
    C.Consistent ν ∧ C.Consistent (fake ν (fun p => lam (N - p))) ∧
    C.Consistent (fake ν (fun p => -lam (N - p))) ∧
    target (Nat.primesBelow N) (NPrime N) (fake ν (fun p => lam (N - p))) = 0 ∧
    target (Nat.primesBelow N) (NPrime N) (fake ν (fun p => -lam (N - p))) =
      2 * target (Nat.primesBelow N) (NPrime N) ν ∧
    ∀ c, C.LowerBound (target (Nat.primesBelow N) (NPrime N)) c → c ≤ 0 :=
  twist_world_pointwise U Q M R (ind_nonneg _) (ind_out _) (fun p => abs_lam_le (N - p))
    (fun p _ h => lam_prime h) hU
    (fun i hi => by rw [apSum_ind (Nat.primesBelow N) (fun p => lam (N - p))]; exact hR i hi)

/-- The true Chen-type target is the number of primes `p < N` with `N - p` prime. -/
theorem target_ind_G2 (N : ℕ) :
    target (Nat.primesBelow N) (NPrime N) (ind (Nat.primesBelow N)) =
      ((Nat.primesBelow N).filter (NPrime N)).card := by
  unfold target
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  simp [ind, (mem_filter.1 hn).1]

/-! ## 11. What breaks the barrier: one bilinear (type II) form exposes the fake -/

/-- **Type II exposure.** For `A, B` sets of positive integers,
`∑_{m ∈ A, n ∈ B} λ(m) λ(n) (1 + λ(mn)) = (∑_A λ)(∑_B λ) + |A| |B|`.
For the true weight `1` the same bilinear form is `(∑_A λ)(∑_B λ)`, which is `o(|A||B|)` for long
intervals by PNT; so a single type II sum with coefficients `α = λ 1_A`, `β = λ 1_B` separates
the fake `1 + λ` from `1`. The barrier above is a barrier for type I information only. -/
theorem typeII_exposes (A B : Finset ℕ) (hA : 0 ∉ A) (hB : 0 ∉ B) :
    ∑ m ∈ A, ∑ n ∈ B, lam m * lam n * (1 + lam (m * n)) =
      (∑ m ∈ A, lam m) * (∑ n ∈ B, lam n) + (A.card : ℝ) * B.card := by
  have key : ∀ m ∈ A, ∀ n ∈ B, lam m * lam n * (1 + lam (m * n)) = lam m * lam n + 1 := by
    intro m hm n hn
    have hm0 : m ≠ 0 := fun h => hA (h ▸ hm)
    have hn0 : n ≠ 0 := fun h => hB (h ▸ hn)
    rw [lam_mul]
    have h1 := lam_mul_self hm0
    have h2 := lam_mul_self hn0
    calc lam m * lam n * (1 + lam m * lam n)
        = lam m * lam n + (lam m * lam m) * (lam n * lam n) := by ring
      _ = lam m * lam n + 1 := by rw [h1, h2, one_mul]
  rw [sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product']
  rw [Finset.sum_congr rfl (fun x hx => key x.1 (mem_product.1 hx).1 x.2 (mem_product.1 hx).2),
    sum_add_distrib]
  simp [card_product]

/-! ## 12. Unconditional corner: the trivial bound `|L(y)| ≤ y` -/

theorem abs_L_le (y : ℕ) : |L y| ≤ y := by
  unfold L
  calc |∑ m ∈ Icc 1 y, lam m| ≤ ∑ m ∈ Icc 1 y, |lam m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Icc 1 y, (1 : ℝ) := sum_le_sum fun m _ => abs_lam_le m
    _ = y := by simp

theorem pntLiouville_one : PNTLiouville 1 0 := fun y _ => by rw [one_mul]; exact abs_L_le y

/-- Unconditional instance (tolerance `X/d`, i.e. 100% relative error, at every level `D`):
proved with no cited input. **Caveat:** at `ε = 1` the zero weight is already
consistent (`zero_consistent_of_one_le` in `Extensions.lean`), so this instance has no parity
content. The non-trivial unconditional instance is `classBlind_barrier` (`Extensions.lean`). -/
theorem selberg_parity_unconditional (X D : ℕ) :
    ∀ c, (selbergInput X D 1).LowerBound (target (Icc 1 X) Nat.Prime) c → c ≤ 0 :=
  selberg_parity_primes X D 0 1 zero_le_one (by simp) pntLiouville_one

end

end Failing.Parity
