module

public import Failing.PortImports

@[expose] public section

/-!
# The no-sum step of the failing Goldbach model (UFD rung)

Source: constraint_run/r6/b4_logic.md §2.4 (proof, "No representation"), cold read r7/critic_c5.md §4.2.

We work in `P = ℚ[x₀, x₁, …]`.  The model `M = R_τ` sits inside `P`, and its non-constant primes are
`±π_n`, where `π_n = t_n / c(t_n)`.  The freezing construction delivers, for each `n`, an odd prime `ℓ n`
(the fresh prime of `t_n`) such that

* `π_n` has a coefficient with `ℓ n` in the denominator (`t_n` is primitive and `ℓ n ∣ c(t_n)`), and
* every `π_m` frozen earlier (`m < n`) has all coefficients `ℓ n`-integral (the freezing promise).

This file proves, from exactly these two properties, the stronger form of Theorem 2.4:
if `A, B` are primes of `M` and `A + B ∈ ℤ[x₀, x₁, …]`, then `A, B` are both standard or `B = -A`.
-/

open MvPolynomial

namespace Failing

/-- The skeleton ring `ℚ[x₀, x₁, …]`. -/
abbrev P := MvPolynomial ℕ ℚ

/-- Integer polynomials, viewed inside `P`. -/
noncomputable def IntPoly : Set P := Set.range (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ℕ ℤ → P)

/-- `f` is `ℓ`-integral: every coefficient has `ℓ`-adic norm at most `1`. -/
def Integral (ℓ : ℕ) [Fact ℓ.Prime] : AddSubgroup P where
  carrier := {f | ∀ m, padicNorm ℓ (f.coeff m) ≤ 1}
  zero_mem' := by intro m; simp
  add_mem' := by
    intro f g hf hg m
    rw [MvPolynomial.coeff_add]
    exact (padicNorm.nonarchimedean).trans (max_le (hf m) (hg m))
  neg_mem' := by
    intro f hf m
    rw [MvPolynomial.coeff_neg, padicNorm.neg]
    exact hf m

section

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

lemma intPoly_integral {f : P} (hf : f ∈ IntPoly) : f ∈ Integral ℓ := by
  obtain ⟨g, rfl⟩ := hf
  intro m
  rw [coeff_map]
  exact padicNorm.of_int _

lemma natCast_integral (p : ℕ) : (p : P) ∈ Integral ℓ :=
  intPoly_integral ℓ ⟨(p : MvPolynomial ℕ ℤ), by simp⟩

/-- For an odd prime `ℓ`, `2 • f` is `ℓ`-integral only if `f` is. -/
lemma integral_of_two_smul (hodd : ℓ ≠ 2) {f : P} (h : f + f ∈ Integral ℓ) : f ∈ Integral ℓ := by
  intro m
  have hm := h m
  rw [MvPolynomial.coeff_add, ← two_mul, padicNorm.mul] at hm
  have h2 : padicNorm ℓ (2 : ℚ) = 1 := by
    have := padicNorm.padicNorm_of_prime_of_ne (p := ℓ) (q := 2) hodd
    simpa using this
  rwa [h2, one_mul] at hm

end

/-- The output of the freezing construction, as far as the no-sum step uses it. -/
structure FreezeData where
  /-- `π n` is the normalised prime `t_n / c(t_n)` of the model. -/
  π : ℕ → P
  /-- `ℓ n` is the fresh prime at which `t_n` was hit. -/
  ℓ : ℕ → ℕ
  prime : ∀ n, (ℓ n).Prime
  odd : ∀ n, ℓ n ≠ 2
  /-- `π n` has a coefficient with `ℓ n` in the denominator. -/
  bad : ∀ n, haveI := Fact.mk (prime n); π n ∉ Integral (ℓ n)
  /-- The freezing promise: primes frozen before `n` stay `ℓ n`-integral. -/
  good : ∀ m n, m < n → haveI := Fact.mk (prime n); π m ∈ Integral (ℓ n)

variable (D : FreezeData)

/-- Standard primes `±p`. -/
def StdPrime (A : P) : Prop := ∃ p : ℕ, p.Prime ∧ (A = p ∨ A = -p)

/-- Non-standard primes `±π n`. -/
def NonstdPrime (A : P) : Prop := ∃ n, A = D.π n ∨ A = -D.π n

/-- The primes of the model (Lemma C classifies them as exactly these). -/
def ModelPrime (A : P) : Prop := StdPrime A ∨ NonstdPrime D A

lemma std_integral (ℓ : ℕ) [Fact ℓ.Prime] {A : P} (h : StdPrime A) : A ∈ Integral ℓ := by
  obtain ⟨p, -, rfl | rfl⟩ := h
  · exact natCast_integral ℓ p
  · exact neg_mem (natCast_integral ℓ p)

/-- `±π n` is not `ℓ n`-integral. -/
lemma nonstd_bad (n : ℕ) {A : P} (h : A = D.π n ∨ A = -D.π n) :
    haveI := Fact.mk (D.prime n); A ∉ Integral (D.ℓ n) := by
  haveI := Fact.mk (D.prime n)
  rcases h with rfl | rfl
  · exact D.bad n
  · intro hA; exact D.bad n (by simpa using neg_mem hA)

lemma nonstd_good {m n : ℕ} (hmn : m < n) {A : P} (h : A = D.π m ∨ A = -D.π m) :
    haveI := Fact.mk (D.prime n); A ∈ Integral (D.ℓ n) := by
  haveI := Fact.mk (D.prime n)
  rcases h with rfl | rfl
  · exact D.good m n hmn
  · exact neg_mem (D.good m n hmn)

/-- Key case: a non-standard prime frozen at stage `n` plus a prime that is `ℓ n`-integral
is never an integer polynomial. -/
lemma not_intPoly_of_bad_good (n : ℕ) {A B : P} (hB : B = D.π n ∨ B = -D.π n)
    (hA : haveI := Fact.mk (D.prime n); A ∈ Integral (D.ℓ n)) : A + B ∉ IntPoly := by
  haveI := Fact.mk (D.prime n)
  intro hS
  have hS' := intPoly_integral (D.ℓ n) hS
  have : B ∈ Integral (D.ℓ n) := by
    have := sub_mem hS' hA
    simpa using this
  exact nonstd_bad D n hB this

/-- **Theorem (no-sum step, stronger form of B4 Thm 2.4 / C5 §4.2).**
If `A, B` are primes of the model and `A + B` is an integer polynomial, then either both are
standard or `B = -A`. -/
theorem no_sum {A B : P} (hA : ModelPrime D A) (hB : ModelPrime D B) (hS : A + B ∈ IntPoly) :
    (StdPrime A ∧ StdPrime B) ∨ B = -A := by
  rcases hA with hA | ⟨m, hm⟩ <;> rcases hB with hB | ⟨n, hn⟩
  · exact Or.inl ⟨hA, hB⟩
  · -- A standard, B = ±π n
    exact absurd hS (not_intPoly_of_bad_good D n hn (by haveI := Fact.mk (D.prime n); exact std_integral _ hA))
  · -- A = ±π m, B standard
    rw [add_comm] at hS
    exact absurd hS (not_intPoly_of_bad_good D m hm (by haveI := Fact.mk (D.prime m); exact std_integral _ hB))
  · rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact absurd hS (not_intPoly_of_bad_good D n hn (nonstd_good D hmn hm))
    · -- same index: A, B ∈ {π m, -π m}
      haveI := Fact.mk (D.prime m)
      have h2 : ∀ C : P, (C = D.π m ∨ C = -D.π m) → C + C ∉ IntPoly := by
        intro C hC hCC
        exact nonstd_bad D m hC (integral_of_two_smul _ (D.odd m) (intPoly_integral _ hCC))
      rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
      · exact absurd hS (h2 _ (Or.inl rfl))
      · exact Or.inr rfl
      · exact Or.inr (neg_neg _).symm
      · exact absurd hS (h2 _ (Or.inr rfl))
    · rw [add_comm] at hS
      exact absurd hS (not_intPoly_of_bad_good D m hm (nonstd_good D hmn hn))

/-- The target `2x₀ + 2k`. -/
noncomputable def target (k : ℤ) : P := 2 * X 0 + C (2 * (k : ℚ))

lemma target_intPoly (k : ℤ) : target k ∈ IntPoly :=
  ⟨2 * X 0 + MvPolynomial.C (2 * k), by simp [target]; exact Or.inl (map_ofNat C 2).symm⟩

lemma target_coeff (k : ℤ) : (target k).coeff (Finsupp.single 0 1) = 2 := by
  have h : (Finsupp.single 0 1 : ℕ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [target, MvPolynomial.coeff_add, coeff_C, if_neg (Ne.symm h)]
  rw [show (2 : P) = C 2 from rfl, coeff_C_mul, coeff_X]
  norm_num

lemma natCast_eq_C (p : ℕ) : (p : P) = C (p : ℚ) := (map_natCast C p).symm

lemma std_coeff_X0 {A : P} (h : StdPrime A) : A.coeff (Finsupp.single 0 1) = 0 := by
  have hne : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 0 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  obtain ⟨p, -, rfl | rfl⟩ := h
  · rw [natCast_eq_C, coeff_C, if_neg hne]
  · rw [MvPolynomial.coeff_neg, natCast_eq_C, coeff_C, if_neg hne, neg_zero]

/-- **Corollary.** No `2x₀ + 2k` (`k ∈ ℤ`) is a sum of two primes of the model. -/
theorem goldbach_fails (k : ℤ) {A B : P} (hA : ModelPrime D A) (hB : ModelPrime D B) :
    A + B ≠ target k := by
  intro hS
  have hc := congrArg (fun f : P => f.coeff (Finsupp.single 0 1)) hS
  simp only [target_coeff] at hc
  rcases no_sum D hA hB (hS ▸ target_intPoly k) with ⟨hA', hB'⟩ | hBA
  · rw [MvPolynomial.coeff_add, std_coeff_X0 hA', std_coeff_X0 hB'] at hc
    norm_num at hc
  · subst hBA
    simp at hc

end Failing
