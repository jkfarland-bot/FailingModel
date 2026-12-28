module

public import Failing.Parity.Barrier

@[expose] public section

/-!
# Parity barrier, round 2: sanity lemmas, completely multiplicative twists, G1, headlines

* §A  hypothesis-consistency / non-triviality: the Selberg input is informative (it certifies the
  total mass to relative error `ε`), it is *not* trivially satisfied by the zero weight when
  `ε < 1`, and it *is* trivially satisfied by the zero weight when `ε ≥ 1` (so
  `selberg_parity_unconditional` carries no content).
* §B  the twist barrier for any completely multiplicative `σ` with `|σ| ≤ 1` and mean value `0`.
* §C  the G1 mod-3 fake `g₁ = λ · χ₃(3-free part)` and its sign `h₃ = χ₃(3-free part)`;
  an *unconditional* class-blind barrier with tolerance `log₃ X + 1` (absolute, every level).
* §D  aggregate (Bombieri–Vinogradov-shaped) forms of the Selberg and G2 barriers.
* §E  headline theorems.
-/

open Finset ArithmeticFunction

namespace Failing.Parity

noncomputable section

/-! ## A. Non-triviality of the Selberg input -/

theorem apSum_one (S : Finset ℕ) (a : ℕ → ℝ) : apSum S a (1, 0) = ∑ n ∈ S, a n := by
  unfold apSum; simp [Nat.modEq_one]

theorem one_mem_divQ {D : ℕ} (hD : 1 ≤ D) : ((1 : ℕ), (0 : ℕ)) ∈ divQ D := by
  simp [divQ, hD]

/-- **The Selberg input is informative.** For `D ≥ 1` every consistent weight has total mass
at least `(1 - ε) X`: the same data that cannot certify a single prime certifies the mass. -/
theorem selbergInput_mass_lowerBound (X D : ℕ) (ε : ℝ) (hD : 1 ≤ D) :
    (selbergInput X D ε).LowerBound (fun a => ∑ n ∈ Icc 1 X, a n) ((1 - ε) * X) := by
  rintro a ⟨-, -, -, hadm⟩
  have h := hadm (1, 0) (one_mem_divQ hD)
  simp only [TypeIInput.rem, selbergInput, TypeIInput.pointwise, apSum_one, Nat.div_one,
    Nat.cast_one, div_one] at h
  have := (abs_le.1 h).1
  show (1 - ε) * X ≤ ∑ n ∈ Icc 1 X, a n
  linarith

/-- For `ε < 1` (and `X, D ≥ 1`) the zero weight is **not** consistent with the Selberg input. -/
theorem zero_not_consistent (X D : ℕ) (ε : ℝ) (hε : ε < 1) (hX : 1 ≤ X) (hD : 1 ≤ D) :
    ¬ (selbergInput X D ε).Consistent (fun _ => 0) := by
  intro h
  have := selbergInput_mass_lowerBound X D ε hD _ h
  simp only [sum_const_zero] at this
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

/-- **Defect flag for `selberg_parity_unconditional`.** For `ε ≥ 1` the zero weight is already
consistent, so the `ε = 1` barrier holds for a trivial reason (no parity phenomenon involved). -/
theorem zero_consistent_of_one_le (X D : ℕ) (ε : ℝ) (hε : 1 ≤ ε) :
    (selbergInput X D ε).Consistent (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, fun _ => show (0 : ℝ) ≤ 2 by norm_num, fun _ _ => rfl, ?_⟩
  intro i hi
  simp only [divQ, mem_product, mem_Icc, mem_singleton] at hi
  show |apSum (Icc 1 X) (fun _ => 0) i - ((X / i.1 : ℕ) : ℝ)| ≤ ε * X / i.1
  have h0 : apSum (Icc 1 X) (fun _ => (0 : ℝ)) i = 0 := by unfold apSum; simp
  have hd : (0 : ℝ) < i.1 := by exact_mod_cast hi.1.1
  rw [h0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  calc ((X / i.1 : ℕ) : ℝ) ≤ X / i.1 := Nat.cast_div_le
    _ ≤ ε * X / i.1 := by
      apply div_le_div_of_nonneg_right _ hd.le
      nlinarith [(Nat.cast_nonneg X : (0 : ℝ) ≤ X)]

/-! ## B. Completely multiplicative twists -/

/-- Partial sums `∑_{m ≤ y} σ(m)`. -/
def psum (σ : ℕ → ℝ) (y : ℕ) : ℝ := ∑ m ∈ Icc 1 y, σ m

/-- Selberg's identity for any completely multiplicative `σ`. -/
theorem cm_identity (σ : ℕ → ℝ) (hσ : ∀ m n, σ (m * n) = σ m * σ n) (X d : ℕ) (hd : 0 < d) :
    apSum (Icc 1 X) (fun n => ind (Icc 1 X) n * σ n) (d, 0) = σ d * psum σ (X / d) := by
  rw [apSum_ind, apSum_zero_eq, sum_dvd_Icc X d hd, psum, mul_sum]
  exact sum_congr rfl fun m _ => hσ d m

/-- Remainder bound for a completely multiplicative twist whose partial sums are `≤ B(y)`,
`B` monotone. -/
theorem cm_bound (σ : ℕ → ℝ) (hσ : ∀ m n, σ (m * n) = σ m * σ n) (hσ1 : ∀ n, |σ n| ≤ 1)
    (X D : ℕ) (R : ℕ → ℝ) (hB : ∀ d, 1 ≤ d → d ≤ D → |psum σ (X / d)| ≤ R d) :
    ∀ i ∈ divQ D,
    |apSum (Icc 1 X) (ind (Icc 1 X)) i - ((X / i.1 : ℕ) : ℝ)| +
      |apSum (Icc 1 X) (fun n => ind (Icc 1 X) n * σ n) i| ≤ R i.1 := by
  intro i hi
  simp only [divQ, mem_product, mem_Icc, mem_singleton] at hi
  obtain ⟨⟨hd1, hdD⟩, hr⟩ := hi
  obtain ⟨d, r⟩ := i
  simp only at hd1 hdD hr
  subst hr
  rw [apSum_one_dvd X d hd1, cm_identity σ hσ X d hd1, sub_self, abs_zero, zero_add, abs_mul]
  calc |σ d| * |psum σ (X / d)| ≤ 1 * |psum σ (X / d)| :=
        mul_le_mul_of_nonneg_right (hσ1 d) (abs_nonneg _)
    _ ≤ R d := by rw [one_mul]; exact hB d hd1 hdD

/-- Mean value `0` for `σ`, effective form: `|∑_{m ≤ y} σ(m)| ≤ ε y` for `y ≥ y₀`. -/
def MeanZero (σ : ℕ → ℝ) (ε : ℝ) (y₀ : ℕ) : Prop := ∀ y : ℕ, y₀ ≤ y → |psum σ y| ≤ ε * y

theorem meanZero_lam_iff (ε : ℝ) (y₀ : ℕ) : MeanZero lam ε y₀ ↔ PNTLiouville ε y₀ := Iff.rfl

/-- **Barrier for completely multiplicative twists.** Selberg's argument works verbatim for any
completely multiplicative `σ` with `|σ| ≤ 1` and mean value `0`: the fake `1 + σ` kills every
`n` with `σ(n) = -1`, and the mirror `1 - σ` kills every `n` with `σ(n) = 1`. -/
theorem cm_parity (σ : ℕ → ℝ) (hσ : ∀ m n, σ (m * n) = σ m * σ n) (hσ1 : ∀ n, |σ n| ≤ 1)
    (X D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hlev : D * y₀ ≤ X) (hmean : MeanZero σ ε y₀)
    (G : ℕ → Prop) [DecidablePred G] (hG : ∀ n, 1 ≤ n → G n → σ n = -1) :
    (selbergInput X D ε).Consistent (ind (Icc 1 X)) ∧
    (selbergInput X D ε).Consistent (fake (ind (Icc 1 X)) σ) ∧
    (selbergInput X D ε).Consistent (fake (ind (Icc 1 X)) (fun n => -σ n)) ∧
    target (Icc 1 X) G (fake (ind (Icc 1 X)) σ) = 0 ∧
    ∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) G) c → c ≤ 0 := by
  have hR := cm_bound σ hσ hσ1 X D (fun d => ε * X / d) (fun d hd1 hdD => by
    have hd : 0 < d := hd1
    have hy : y₀ ≤ X / d := (Nat.le_div_iff_mul_le hd).2 (by nlinarith)
    have h2 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
    calc |psum σ (X / d)| ≤ ε * ((X / d : ℕ) : ℝ) := hmean _ hy
      _ ≤ ε * X / d := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hε)
  have h := twist_world_pointwise (S := Icc 1 X) (a := ind (Icc 1 X)) (σ := σ) (G := G)
    (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ)) (fun i => ε * X / i.1)
    (ind_nonneg _) (ind_out _) hσ1 (fun n hn hGn => hG n (mem_Icc.1 hn).1 hGn)
    (fun n => by unfold ind; split_ifs <;> norm_num) hR
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-! ## C. The G1 mod-3 fake -/

/-- The non-principal character mod 3, on `ℕ`. -/
def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem chi3_mul (m n : ℕ) : chi3 (m * n) = chi3 m * chi3 n := by
  unfold chi3
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (show 0 < 3 by norm_num)
  have hn := Nat.mod_lt n (show 0 < 3 by norm_num)
  interval_cases (m % 3) <;> interval_cases (n % 3) <;> norm_num

theorem abs_chi3_le (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3; split_ifs <;> norm_num

/-- `h₃(n) = χ₃(3-free part of n)`: completely multiplicative, `h₃(3) = 1`, `h₃(p) = χ₃(p)`. -/
def h3 (n : ℕ) : ℝ := chi3 (ordCompl[3] n)

theorem h3_mul (m n : ℕ) : h3 (m * n) = h3 m * h3 n := by
  unfold h3; rw [Nat.ordCompl_mul, chi3_mul]

theorem abs_h3_le (n : ℕ) : |h3 n| ≤ 1 := abs_chi3_le _

theorem h3_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : h3 n = chi3 n := by
  unfold h3
  rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero, Nat.div_one]

theorem h3_three : h3 3 = 1 := by
  unfold h3
  rw [Nat.Prime.factorization_self Nat.prime_three]; norm_num [chi3]

/-- **The G1 fake** `g₁ = λ · χ₃(3-free part)` (f1_push/FRAME.md, gate G1). -/
def g1 (n : ℕ) : ℝ := lam n * h3 n

theorem g1_mul (m n : ℕ) : g1 (m * n) = g1 m * g1 n := by
  unfold g1; rw [lam_mul, h3_mul]; ring

theorem abs_g1_le (n : ℕ) : |g1 n| ≤ 1 := by
  unfold g1; rw [abs_mul]
  calc |lam n| * |h3 n| ≤ 1 * 1 :=
        mul_le_mul (abs_lam_le n) (abs_h3_le n) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem g1_prime_one {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) : g1 p = -1 := by
  have h : ¬ 3 ∣ p := by omega
  simp [g1, lam_prime hp, h3_of_not_dvd h, chi3, h1]

theorem g1_prime_two {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) : g1 p = 1 := by
  have h : ¬ 3 ∣ p := by omega
  simp [g1, lam_prime hp, h3_of_not_dvd h, chi3, h2]

theorem g1_three : g1 3 = -1 := by simp [g1, lam_prime Nat.prime_three, h3_three]

/-- Primes in a class mod 3. -/
def PrimeMod3 (r p : ℕ) : Prop := p.Prime ∧ p % 3 = r

instance (r : ℕ) : DecidablePred (PrimeMod3 r) := fun p => by unfold PrimeMod3; infer_instance

/-- **G1 as an instance.** Assume mean value `0` for `g₁` (KNOWN: equivalent to the prime
number theorem for the progressions mod 3, by Halász / Wirsing since `g₁(p) χ₃(p) = -1`).
Then the G1 fake `1 + g₁` (kills primes `≡ 1 mod 3`) and its mirror `1 - g₁`
(kills primes `≡ 2 mod 3`) are consistent with the Selberg divisor input, so no type I lower
bound for primes in either class mod 3 is positive. -/
theorem g1_parity (X D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hlev : D * y₀ ≤ X)
    (hmean : MeanZero g1 ε y₀) :
    (selbergInput X D ε).Consistent (fake (ind (Icc 1 X)) g1) ∧
    (selbergInput X D ε).Consistent (fake (ind (Icc 1 X)) (fun n => -g1 n)) ∧
    (∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) (PrimeMod3 1)) c → c ≤ 0) ∧
    (∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) (PrimeMod3 2)) c → c ≤ 0) := by
  have h1 := cm_parity g1 g1_mul abs_g1_le X D y₀ ε hε hlev hmean (PrimeMod3 1)
    (fun n _ h => g1_prime_one h.1 h.2)
  have hT2 : target (Icc 1 X) (PrimeMod3 2) (fake (ind (Icc 1 X)) (fun n => -g1 n)) = 0 :=
    target_fake (fun n _ h => by rw [g1_prime_two h.1 h.2])
  exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.2,
    fun c h => TypeIInput.barrier _ h1.2.2.1 hT2 h⟩

/-! ### Unconditional: `h₃` has bounded-by-`log` partial sums -/

theorem psum_chi3 (y : ℕ) : psum chi3 y = if y % 3 = 1 then 1 else 0 := by
  induction y with
  | zero => simp [psum]
  | succ y ih =>
    rw [psum, sum_Icc_succ_top (by omega), ← psum, ih]
    unfold chi3
    have := Nat.mod_lt y (show 0 < 3 by norm_num)
    have e : (y + 1) % 3 = (y % 3 + 1) % 3 := by omega
    rw [e]
    interval_cases (y % 3) <;> norm_num

/-- `H(y) = C(y) + H(⌊y/3⌋)`, where `C(y) = ∑_{m ≤ y} χ₃(m) ∈ {0, 1}`. -/
theorem psum_h3_rec (y : ℕ) : psum h3 y = psum chi3 y + psum h3 (y / 3) := by
  have hsplit : psum h3 y = (∑ m ∈ Icc 1 y, if 3 ∣ m then h3 m else 0) +
      ∑ m ∈ Icc 1 y, if 3 ∣ m then 0 else h3 m := by
    unfold psum; rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => by split_ifs <;> ring
  have h1 : (∑ m ∈ Icc 1 y, if 3 ∣ m then h3 m else 0) = psum h3 (y / 3) := by
    rw [sum_dvd_Icc y 3 (by norm_num), psum]
    exact sum_congr rfl fun m _ => by rw [h3_mul, h3_three, one_mul]
  have h2 : (∑ m ∈ Icc 1 y, if 3 ∣ m then 0 else h3 m) = psum chi3 y := by
    unfold psum
    refine sum_congr rfl fun m _ => ?_
    split_ifs with h
    · unfold chi3; have : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h; simp [this]
    · exact h3_of_not_dvd h
  rw [hsplit, h1, h2]; ring

/-- **Bounded partial sums:** `0 ≤ ∑_{m ≤ y} h₃(m) ≤ log₃ y + 1`. Unconditional. -/
theorem psum_h3_bound (y : ℕ) : 0 ≤ psum h3 y ∧ psum h3 y ≤ Nat.log 3 y + 1 := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [psum]
    · have hlt : y / 3 < y := Nat.div_lt_self hy (by norm_num)
      obtain ⟨ih1, ih2⟩ := ih _ hlt
      have hC0 : 0 ≤ psum chi3 y := by rw [psum_chi3]; split_ifs <;> norm_num
      have hC1 : psum chi3 y ≤ 1 := by rw [psum_chi3]; split_ifs <;> norm_num
      rw [psum_h3_rec]
      refine ⟨by linarith, ?_⟩
      rcases Nat.lt_or_ge y 3 with hy3 | hy3
      · have : y / 3 = 0 := Nat.div_eq_of_lt hy3
        have hz : psum h3 0 = 0 := by simp [psum]
        rw [this, hz]
        have : (0 : ℝ) ≤ Nat.log 3 y := Nat.cast_nonneg _
        linarith
      · have hl : Nat.log 3 (y / 3) + 1 = Nat.log 3 y := by
          rw [Nat.log_div_base]
          have : 1 ≤ Nat.log 3 y := Nat.le_log_of_pow_le (by norm_num) (by simpa using hy3)
          omega
        have : ((Nat.log 3 (y / 3) : ℕ) : ℝ) + 1 = Nat.log 3 y := by exact_mod_cast hl
        linarith

/-- The class-blind input: divisor data on `[1, X]` for `d ≤ D`, main term `⌊X/d⌋`,
**absolute** tolerance `log₃ X + 1` for every `d`, envelope `2`. -/
def classBlindInput (X D : ℕ) : TypeIInput :=
  TypeIInput.pointwise (Icc 1 X) (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ))
    (fun _ => (Nat.log 3 X : ℝ) + 1)

/-- **Unconditional class-blind barrier.** Divisor data at *any* level `D` (even `D = X`), with
absolute error `log₃ X + 1` per modulus (so `∑_{d ≤ D} |r_d| = O(D log X) = o(X)` for
`D = o(X / log X)`), is satisfied by the true weight `1_{[1,X]}`, by the fake `1 + h₃` (zero on
primes `≡ 2 mod 3`) and by the mirror `1 - h₃` (zero on `3` and on primes `≡ 1 mod 3`).
Hence no sieve lower bound for primes in a fixed class mod 3 is positive from this input.
No cited input: this is the "type I data is blind to residue classes" half of the
parity phenomenon (cf. G1), proved outright. -/
theorem classBlind_barrier (X D : ℕ) :
    (classBlindInput X D).Consistent (ind (Icc 1 X)) ∧
    (classBlindInput X D).Consistent (fake (ind (Icc 1 X)) h3) ∧
    (classBlindInput X D).Consistent (fake (ind (Icc 1 X)) (fun n => -h3 n)) ∧
    (∀ c, (classBlindInput X D).LowerBound (target (Icc 1 X) (PrimeMod3 2)) c → c ≤ 0) ∧
    (∀ c, (classBlindInput X D).LowerBound (target (Icc 1 X) (PrimeMod3 1)) c → c ≤ 0) := by
  have hR := cm_bound h3 h3_mul abs_h3_le X D (fun _ => (Nat.log 3 X : ℝ) + 1)
    (fun d hd1 _ => by
      obtain ⟨h0, h1⟩ := psum_h3_bound (X / d)
      rw [abs_of_nonneg h0]
      have : Nat.log 3 (X / d) ≤ Nat.log 3 X := Nat.log_mono_right (Nat.div_le_self _ _)
      have : ((Nat.log 3 (X / d) : ℕ) : ℝ) ≤ Nat.log 3 X := by exact_mod_cast this
      linarith)
  have hU : ∀ n, 2 * ind (Icc 1 X) n ≤ (fun _ => (2 : ℝ)) n := fun n => by
    unfold ind; split_ifs <;> norm_num
  have hA := twist_world_pointwise (S := Icc 1 X) (a := ind (Icc 1 X)) (σ := h3)
    (G := PrimeMod3 2) (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ))
    (fun _ => (Nat.log 3 X : ℝ) + 1) (ind_nonneg _) (ind_out _) abs_h3_le
    (fun n _ h => by
      have : ¬ 3 ∣ n := by have := h.2; omega
      rw [h3_of_not_dvd this]; simp [chi3, h.2]) hU hR
  have hB := twist_barrier_pointwise (S := Icc 1 X) (a := ind (Icc 1 X)) (σ := fun n => -h3 n)
    (G := PrimeMod3 1) (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ))
    (fun _ => (Nat.log 3 X : ℝ) + 1) (ind_nonneg _) (ind_out _)
    (fun n => by rw [abs_neg]; exact abs_h3_le n)
    (fun n _ h => by
      have : ¬ 3 ∣ n := by have := h.2; omega
      rw [h3_of_not_dvd this]; simp [chi3, h.2]) hU
    (fun i hi => by rw [apSum_neg_twist, abs_neg]; exact hR i hi)
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.2.2, hB.2.2.2⟩

/-- The class-blind input is informative: for `D ≥ 1` it certifies total mass
`≥ X - log₃ X - 1`. -/
theorem classBlind_mass_lowerBound (X D : ℕ) (hD : 1 ≤ D) :
    (classBlindInput X D).LowerBound (fun a => ∑ n ∈ Icc 1 X, a n)
      (X - (Nat.log 3 X : ℝ) - 1) := by
  rintro a ⟨-, -, -, hadm⟩
  have h := hadm (1, 0) (one_mem_divQ hD)
  simp only [TypeIInput.rem, classBlindInput, TypeIInput.pointwise, apSum_one, Nat.div_one] at h
  have := (abs_le.1 h).1
  show (X : ℝ) - Nat.log 3 X - 1 ≤ ∑ n ∈ Icc 1 X, a n
  linarith

/-! ## D. Aggregate (Bombieri–Vinogradov-shaped) forms -/

/-- Selberg's barrier with the aggregate tolerance `∑_{d ≤ D} |r_d| ≤ ∑_{d ≤ D} ε X / d`
(`≈ ε X log D`). For this to be a *standard* sieve axiom (`∑ |r_d| = o(X / log X)`) one takes
`ε = ε(X) = o(1 / log² X)` and `y₀ = X / D`; that needs PNT for `λ` *with an error term*
(de la Vallée Poussin: `L(y) ≪ y exp(-c √log y)`), KNOWN. -/
theorem selberg_parity_l1 (X D y₀ : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hlev : D * y₀ ≤ X)
    (hPNT : PNTLiouville ε y₀) :
    let C := TypeIInput.l1 (Icc 1 X) (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ))
      (∑ i ∈ divQ D, ε * X / i.1)
    C.Consistent (ind (Icc 1 X)) ∧ C.Consistent (fake (ind (Icc 1 X)) lam) ∧
    ∀ c, C.LowerBound (target (Icc 1 X) Nat.Prime) c → c ≤ 0 := by
  have h := twist_barrier_l1 (S := Icc 1 X) (a := ind (Icc 1 X)) (σ := lam) (G := Nat.Prime)
    (fun _ => 2) (divQ D) (fun i => ((X / i.1 : ℕ) : ℝ)) (∑ i ∈ divQ D, ε * X / i.1)
    (ind_nonneg _) (ind_out _) abs_lam_le
    (fun n _ hp => lam_prime hp) (fun n => by unfold ind; split_ifs <;> norm_num)
    (sum_le_sum (selberg_bound X D y₀ ε hε hlev hPNT))
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- G2 with the aggregate (Bombieri–Vinogradov-shaped) tolerance. The twisted input
`∑_{(q,r) ∈ Q} |∑_{p < N, p ≡ r (q)} λ(N - p)| ≤ …` remains CONJ. -/
theorem goldbach_parity_G2_l1 (N : ℕ) (U : ℕ → ℝ) (Q : Finset (ℕ × ℕ)) (M : ℕ × ℕ → ℝ) (E : ℝ)
    (hU : ∀ n, 2 * ind (Nat.primesBelow N) n ≤ U n)
    (hE : ∑ i ∈ Q, (|apSum (Nat.primesBelow N) (ind (Nat.primesBelow N)) i - M i| +
      |apSum (Nat.primesBelow N) (fun p => lam (N - p)) i|) ≤ E) :
    let C := TypeIInput.l1 (Nat.primesBelow N) U Q M E
    C.Consistent (ind (Nat.primesBelow N)) ∧
    C.Consistent (fake (ind (Nat.primesBelow N)) (fun p => lam (N - p))) ∧
    ∀ c, C.LowerBound (target (Nat.primesBelow N) (NPrime N)) c → c ≤ 0 := by
  have h := twist_barrier_l1 (S := Nat.primesBelow N) (a := ind (Nat.primesBelow N))
    (σ := fun p => lam (N - p)) (G := NPrime N) U Q M E (ind_nonneg _) (ind_out _)
    (fun p => abs_lam_le (N - p)) (fun p _ h => lam_prime h) hU
    (by simp_rw [apSum_ind (Nat.primesBelow N) (fun p => lam (N - p))]; exact hE)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ## E. Headline theorems -/

/-- The prime number theorem for the Liouville function: `L(y) = o(y)`. KNOWN (Landau:
equivalent to PNT). Proved unconditionally as `Failing.Parity.liouvillePNT` in the `FailingPNT`
library (Landau's step in `LiouvilleFromMoebius.lean` + `mu_pnt` from PrimeNumberTheoremAnd). -/
def LiouvillePNT : Prop := ∀ ε > 0, ∃ y₀ : ℕ, PNTLiouville ε y₀

/-- **Headline (Selberg's parity barrier).** Assume PNT for `λ`. For every `ε > 0` there is `y₀`
such that for all `X` and all levels `D ≥ 1` with `D y₀ ≤ X`, the type I input
"divisor sums `A_d` of a weight `0 ≤ a ≤ 2` on `[1, X]` equal `⌊X/d⌋` up to `ε X / d`
for every `d ≤ D`"
* is satisfied by the true weight `1_{[1,X]}`,
* proves that the total mass is at least `(1 - ε) X`, yet
* proves **no** positive lower bound for the number of primes. -/
theorem parity_barrier_headline (hPNT : LiouvillePNT) {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ : ℕ, ∀ X D : ℕ, 1 ≤ D → D * y₀ ≤ X →
      (selbergInput X D ε).Consistent (ind (Icc 1 X)) ∧
      (selbergInput X D ε).LowerBound (fun a => ∑ n ∈ Icc 1 X, a n) ((1 - ε) * X) ∧
      ∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) Nat.Prime) c → c ≤ 0 := by
  obtain ⟨y₀, hy₀⟩ := hPNT ε hε
  refine ⟨y₀, fun X D hD hlev => ⟨?_, selbergInput_mass_lowerBound X D ε hD,
    selberg_parity_primes X D y₀ ε hε.le hlev hy₀⟩⟩
  exact (selberg_parity X D y₀ ε hε.le hlev hy₀ Nat.Prime fun n hp _ => by
    rw [cardFactors_apply_prime hp]; exact odd_one).1

/-- **Headline (unconditional, no cited input).** For all `X` and every level `1 ≤ D`, the input
"divisor sums `A_d` of a weight `0 ≤ a ≤ 2` on `[1, X]` equal `⌊X/d⌋` up to `log₃ X + 1`
for every `d ≤ D`" is satisfied by `1_{[1,X]}`, proves total mass `≥ X - log₃ X - 1`,
and proves no positive lower bound for the primes `≡ 1 (mod 3)`, nor for the primes
`≡ 2 (mod 3)`. -/
theorem classBlind_headline (X D : ℕ) (hD : 1 ≤ D) :
    (classBlindInput X D).Consistent (ind (Icc 1 X)) ∧
    (classBlindInput X D).LowerBound (fun a => ∑ n ∈ Icc 1 X, a n) (X - (Nat.log 3 X : ℝ) - 1) ∧
    (∀ c, (classBlindInput X D).LowerBound (target (Icc 1 X) (PrimeMod3 1)) c → c ≤ 0) ∧
    (∀ c, (classBlindInput X D).LowerBound (target (Icc 1 X) (PrimeMod3 2)) c → c ≤ 0) :=
  let h := classBlind_barrier X D
  ⟨h.1, classBlind_mass_lowerBound X D hD, h.2.2.2.2, h.2.2.2.1⟩

end

end Failing.Parity
