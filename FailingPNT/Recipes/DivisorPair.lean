module

public import Failing.Recipes.Basic
public import FailingPNT.Recipes.Totient
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# Divisor-pair recipes have density-zero success sets (Theorem D′)

A *shape* is `(a, b, c, m, j)` with `a, b, j ≥ 0`,
`c ∈ ℤ`, `m ≥ 1`. A recipe `t` is a *divisor-pair recipe* for a list of shapes if at every success `x`
the value `t x` equals `(a e + b d + c) / m` for one of the shapes and some factorisation `x + j = d e`
with `d ≤ e`; the rule that picks the factorisation is arbitrary. Examples: the Fermat recipe
`(d + e) / 2` (shape `(1, 1, 0, 2, 0)`), "the least divisor above a bound" (shapes `(0, 1, 0, 1, 0)`
and `(1, 0, 0, 1, 0)`), "the cofactor plus 3" (shape `(1, 0, 3, 1, 0)`), and their shifts.

**Theorem D′** (`densityZero_succ_of_divisorPair`): every divisor-pair recipe has a success set of
density zero, so every finite list of divisor-pair recipes fails together infinitely often.

The proof counts pairs `(d, e)` (first moment): it does not see the rule. For fixed `d` the value
`v = (a e + B) / m` and the mirror `w = 2 (d e - j) - v` are linear in `e` (`B = b d + c`). Two classical
sieve bounds enter as named hypotheses:

* `TwoFormSieve`: Selberg's upper-bound sieve for two linear forms (Halberstam–Richert, *Sieve
  Methods*, Thm 5.7): `#{n < Y : |a₁ n + b₁|, |a₂ n + b₂| prime} ≤ C (E / φ(E))² Y / log² Y` with
  `E = a₁ a₂ |a₁ b₂ - a₂ b₁| ≠ 0`, uniformly in the coefficients.
* `BrunTitchmarsh`: `π(y; q, l) ≤ C y / (φ(q) log(y / q))` for `q < y` and `l` prime to `q`, with some
  constant `C` (Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973), Thm 2: `C = 2`).

Mertens' theorems (PrimeNumberTheoremAnd) give `n / φ(n) ≪ log log n` (`Totient.lean`) and
`∑_{p ≤ x} 1/p ≪ log log x`. The resulting bound is `|Succ ∩ [0, N)| ≪ N (log log N)² / log N`, a
factor `log log N` weaker than the note's (which averages the singular series); density zero is
what the recipe criterion needs.
-/

open Finset Filter Topology Real

namespace Failing.Recipes

/-! ## Shapes, divisor-pair recipes, and the two sieve inputs -/

/-- A shape `(a, b, c, m, j)`: the value `(a e + b d + c) / m` read off a factorisation `x + j = d e`. -/
structure Shape where
  a : ℕ
  b : ℕ
  c : ℤ
  m : ℕ
  j : ℕ
  hm : 0 < m

/-- `t` is a divisor-pair recipe for the list of shapes: at every success the value comes from one of
the shapes and some factorisation `x + j = d e` with `d ≤ e`. -/
def IsDivisorPairRecipe (t : ℕ → ℕ) (shapes : List Shape) : Prop :=
  ∀ x ∈ Succ t, ∃ s ∈ shapes, ∃ d e : ℕ, d * e = x + s.j ∧ d ≤ e ∧
    (s.m : ℤ) * t x = s.a * e + s.b * d + s.c

/-- The `x` at which some factorisation of `x + j` gives, through the shape `s`, a prime value `v` with
prime mirror `2x - v`. -/
def PairSucc (s : Shape) : Set ℕ :=
  {x | ∃ d e v : ℕ, d * e = x + s.j ∧ d ≤ e ∧ (s.m : ℤ) * v = s.a * e + s.b * d + s.c ∧
    v.Prime ∧ (2 * x - v).Prime}

lemma succ_subset_pairSucc {t : ℕ → ℕ} {shapes : List Shape} (ht : IsDivisorPairRecipe t shapes) :
    Succ t ⊆ ⋃ s ∈ shapes, PairSucc s := by
  intro x hx
  obtain ⟨s, hs, d, e, hde, hle, hv⟩ := ht x hx
  simp only [Set.mem_iUnion]
  exact ⟨s, hs, d, e, t x, hde, hle, hv, hx.1, hx.2⟩

/-- The bound of the two-form sieve with constant `C`: for `a₁, a₂ ≥ 1` and `a₁ b₂ ≠ a₂ b₁`, the number
of `n < Y` with `|a₁ n + b₁|` and `|a₂ n + b₂|` both prime is at most `C (E / φ(E))² Y / log² Y`, where
`E = a₁ a₂ |a₁ b₂ - a₂ b₁|`. -/
def TwoFormBound (C : ℝ) : Prop :=
  ∀ (a₁ a₂ : ℕ) (b₁ b₂ : ℤ), 1 ≤ a₁ → 1 ≤ a₂ → (a₁ : ℤ) * b₂ ≠ a₂ * b₁ →
    ∀ Y : ℕ, 2 ≤ Y →
      (#{n ∈ range Y | ((a₁ : ℤ) * (n : ℕ) + b₁).natAbs.Prime ∧
          ((a₂ : ℤ) * (n : ℕ) + b₂).natAbs.Prime} : ℝ) ≤
        C * (((a₁ * a₂ * ((a₁ : ℤ) * b₂ - a₂ * b₁).natAbs : ℕ) : ℝ) /
          (a₁ * a₂ * ((a₁ : ℤ) * b₂ - a₂ * b₁).natAbs).totient) ^ 2 * Y / Real.log Y ^ 2

/-- The two-form upper-bound sieve (Selberg; Halberstam–Richert, *Sieve Methods*, Thm 5.7), uniform in
the coefficients: `TwoFormBound C` for some constant `C`. -/
def TwoFormSieve : Prop := ∃ C : ℝ, 0 ≤ C ∧ TwoFormBound C

/-- The Brun–Titchmarsh inequality with constant `C`, for primes up to `y`: if `1 ≤ q < y` and `u` is
prime to `q`, the primes `p ≤ y` with `p ≡ -u (mod q)` number at most `C y / (φ(q) log(y / q))`.
Montgomery and Vaughan (*Mathematika* 20 (1973), Thm 2) prove it with `C = 2`. -/
def BrunTitchmarshBound (C : ℝ) : Prop :=
  ∀ (q u : ℕ) (y : ℝ), 1 ≤ q → Nat.Coprime u q → (q : ℝ) < y →
    (#{p ∈ range (⌊y⌋₊ + 1) | p.Prime ∧ q ∣ p + u} : ℝ) ≤ C * y / (q.totient * Real.log (y / q))

/-- The Brun–Titchmarsh inequality: `BrunTitchmarshBound C` for some constant `C`. -/
def BrunTitchmarsh : Prop := ∃ C : ℝ, 0 ≤ C ∧ BrunTitchmarshBound C

/-! ## Counting tools -/

/-- Count `S` by a parameter `d < B`. -/
lemma cnt_le_sum {S : Set ℕ} (T : ℕ → Set ℕ) (B N : ℕ)
    (h : ∀ x ∈ S, x < N → ∃ d < B, x ∈ T d) : cnt S N ≤ ∑ d ∈ range B, cnt (T d) N := by
  classical
  unfold cnt
  calc #{x ∈ range N | x ∈ S} ≤ #((range B).biUnion fun d => {x ∈ range N | x ∈ T d}) := by
        refine card_le_card fun x hx => ?_
        simp only [mem_filter, mem_range] at hx
        obtain ⟨d, hd, hxd⟩ := h x hx.2 hx.1
        simp only [mem_biUnion, mem_filter, mem_range]
        exact ⟨d, hd, hx.1, hxd⟩
    _ ≤ _ := card_biUnion_le

/-- Count `S` by a finite set of parameters `d`. -/
lemma cnt_le_sum_finset {S : Set ℕ} (T : ℕ → Set ℕ) (D : Finset ℕ) (N : ℕ)
    (h : ∀ x ∈ S, x < N → ∃ d ∈ D, x ∈ T d) : cnt S N ≤ ∑ d ∈ D, cnt (T d) N := by
  classical
  unfold cnt
  calc #{x ∈ range N | x ∈ S} ≤ #(D.biUnion fun d => {x ∈ range N | x ∈ T d}) := by
        refine card_le_card fun x hx => ?_
        simp only [mem_filter, mem_range] at hx
        obtain ⟨d, hd, hxd⟩ := h x hx.2 hx.1
        simp only [mem_biUnion, mem_filter, mem_range]
        exact ⟨d, hd, hx.1, hxd⟩
    _ ≤ _ := card_biUnion_le

/-- Count `S` by a set of parameters that covers it. -/
lemma cnt_le_card_of_cover {S : Set ℕ} (N : ℕ) (E : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ S, x < N → ∃ e ∈ E, f e = x) : cnt S N ≤ #E := by
  classical
  unfold cnt
  calc _ ≤ #(E.image f) := by
        refine card_le_card fun x hx => ?_
        simp only [mem_filter, mem_range] at hx
        obtain ⟨e, he, rfl⟩ := h x hx.2 hx.1
        exact mem_image_of_mem f he
    _ ≤ #E := card_image_le

/-! ## Asymptotics -/

/-- `(log log X)² / log X → 0`. -/
lemma tendsto_loglog_sq_div_log :
    Tendsto (fun X : ℝ => Real.log (Real.log X) ^ 2 / Real.log X) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_atTop
  refine h.congr fun X => ?_
  simp

/-- The error function used for all pieces: `K X (log log X)² / log X + √X + 1`. -/
noncomputable def errF (K X : ℝ) : ℝ := K * X * Real.log (Real.log X) ^ 2 / Real.log X + √X + 1

lemma tendsto_errF_div (K : ℝ) : Tendsto (fun X : ℝ => errF K X / X) atTop (𝓝 0) := by
  have h1 : Tendsto (fun X : ℝ => K * (Real.log (Real.log X) ^ 2 / Real.log X)) atTop (𝓝 0) := by
    simpa using tendsto_loglog_sq_div_log.const_mul K
  have h2 : Tendsto (fun X : ℝ => √X / X) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [Function.comp]
    have h0 : 0 < √X := Real.sqrt_pos.2 hX
    have hx : √X * √X = X := Real.mul_self_sqrt hX.le
    calc (√X)⁻¹ = √X / (√X * √X) := by field_simp
      _ = √X / X := by rw [hx]
  have h3 : Tendsto (fun X : ℝ => 1 / X) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have := (h1.add h2).add h3
  rw [add_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  unfold errF
  field_simp

/-- **Density from a bound.** If `cnt S N ≤ errF K (N + j)` for all large `N`, then `S` has density
zero. -/
lemma densityZero_of_errF {S : Set ℕ} (K : ℝ) (j : ℕ)
    (h : ∀ᶠ N : ℕ in atTop, (cnt S N : ℝ) ≤ errF K (N + j)) : DensityZero S := by
  intro ε hε
  have hX : Tendsto (fun N : ℕ => (N : ℝ) + j) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := hX.eventually ((tendsto_errF_div K).eventually (Iio_mem_nhds (half_pos hε)))
  filter_upwards [h, h1, eventually_ge_atTop (max j 1)] with N hN h1N hNj
  have hj : (j : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hNj
  have hpos : (0 : ℝ) < N + j := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hNj
    positivity
  have := (div_lt_iff₀ hpos).1 h1N
  nlinarith

/-! ## The easy pieces -/

/-- The successes of the shape `s` through a fixed first factor `d`. -/
def FixedD (s : Shape) (d : ℕ) : Set ℕ :=
  {x | ∃ e v : ℕ, d * e = x + s.j ∧ (s.m : ℤ) * v = s.a * e + s.b * d + s.c ∧ v.Prime ∧
    (2 * x - v).Prime}

/-- With `a ≥ 1` and `d` fixed, the value determines `e` and so `x`: density zero by Lemma M. -/
theorem densityZero_fixedD (s : Shape) (ha : 1 ≤ s.a) (d : ℕ) : DensityZero (FixedD s d) := by
  refine densityZero_of_rel
    (fun x v => ∃ e, d * e = x + s.j ∧ (s.m : ℤ) * v = s.a * e + s.b * d + s.c)
    (s.a + s.a * s.j + s.b * d + s.c.natAbs + 1) 1 ?_ densityZero_empty ?_
  · rintro x ⟨e, v, hde, hv, hvp, hw⟩
    refine ⟨v, hvp, ?_, e, hde, hv⟩
    have hx1 : 1 ≤ x := by
      have := hw.pos
      have := hvp.two_le
      omega
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp at hde
        omega
      · exact h
    have he : e ≤ x + s.j := by
      calc e = 1 * e := (one_mul e).symm
        _ ≤ d * e := Nat.mul_le_mul_right e hd1
        _ = x + s.j := hde
    have hm : (1 : ℤ) ≤ s.m := by exact_mod_cast s.hm
    have hv' : (v : ℤ) ≤ s.a * ((x : ℤ) + s.j) + s.b * d + s.c.natAbs := by
      have h1 : (v : ℤ) ≤ s.m * v := by nlinarith [show (0 : ℤ) ≤ v by positivity]
      have h2 : (s.a : ℤ) * e ≤ s.a * ((x : ℤ) + s.j) := by
        have : (e : ℤ) ≤ (x : ℤ) + s.j := by exact_mod_cast he
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h3 : s.c ≤ (s.c.natAbs : ℤ) := Int.le_natAbs
      linarith
    have hx1' : (1 : ℤ) ≤ x := by exact_mod_cast hx1
    have key : (v : ℤ) < ((s.a + s.a * s.j + s.b * d + s.c.natAbs + 1 : ℕ) : ℤ) * x := by
      have h0 : (0 : ℤ) ≤ s.a * s.j + s.b * d + s.c.natAbs := by positivity
      push_cast at hv' h0 ⊢
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hx1')]
    exact_mod_cast key
  · intro v _ t ht
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨-, -, e₁, h1, h1'⟩ := ht x hx
    obtain ⟨-, -, e₂, h2, h2'⟩ := ht y hy
    have h12 : (s.a : ℤ) * e₁ = s.a * e₂ := by linarith
    have he : e₁ = e₂ := by
      have := mul_left_cancel₀ (show (s.a : ℤ) ≠ 0 by exact_mod_cast (by omega : s.a ≠ 0)) h12
      exact_mod_cast this
    subst he
    omega

/-- The shapes `(a, 0, 0, m, 0)` with `a ≥ 1`: a success is at most `m⁴` or prime. -/
theorem pairSucc_subset_of_bc_zero (s : Shape) (ha : 1 ≤ s.a) (hb : s.b = 0) (hc : s.c = 0)
    (hj : s.j = 0) : PairSucc s ⊆ Set.Iic (s.m ^ 4) ∪ {p | p.Prime} := by
  rintro x ⟨d, e, v, hde, hle, hv, hvp, hw⟩
  rw [hj, add_zero] at hde
  rw [hb, hc] at hv
  have hv' : s.m * v = s.a * e := by
    have : (s.m : ℤ) * v = s.a * e := by simpa using hv
    exact_mod_cast this
  have hm1 : 1 ≤ s.m := s.hm
  have hvx : v < 2 * x := by
    have := hw.pos
    omega
  have hee : x ≤ e * e := by rw [← hde]; exact Nat.mul_le_mul_right e hle
  by_cases hve : v ∣ e
  · obtain ⟨k, rfl⟩ := hve
    have hk : s.m = s.a * k := by
      have : v * s.m = v * (s.a * k) := by rw [mul_comm v s.m, hv']; ring
      exact Nat.eq_of_mul_eq_mul_left hvp.pos this
    have hkm : k ≤ s.m := by rw [hk]; exact Nat.le_mul_of_pos_left k ha
    have hdvd : v ∣ s.m * (2 * x - v) := by
      have hz : ((s.m * (2 * x - v) : ℕ) : ℤ) = v * (2 * s.m * d * k - s.a * k) := by
        rw [Nat.cast_mul, Nat.cast_sub hvx.le]
        push_cast
        have hde' : (x : ℤ) = d * (v * k) := by exact_mod_cast hde.symm
        have hv'' : (s.m : ℤ) * v = s.a * (v * k) := by exact_mod_cast hv'
        rw [hde']
        linear_combination (-1 : ℤ) * hv''
      have : (v : ℤ) ∣ ((s.m * (2 * x - v) : ℕ) : ℤ) := hz ▸ dvd_mul_right _ _
      exact_mod_cast this
    rcases (Nat.Prime.dvd_mul hvp).1 hdvd with h | h
    · left
      have hvm : v ≤ s.m := Nat.le_of_dvd (by omega) h
      have : v * k ≤ s.m * s.m := Nat.mul_le_mul hvm hkm
      simp only [Set.mem_Iic]
      calc x ≤ v * k * (v * k) := hee
        _ ≤ s.m * s.m * (s.m * s.m) := Nat.mul_le_mul this this
        _ = s.m ^ 4 := by ring
    · right
      have := (Nat.prime_dvd_prime_iff_eq hvp hw).1 h
      have hxv : x = v := by omega
      simp only [Set.mem_ofPred_eq]
      rw [hxv]
      exact hvp
  · left
    have hcop : Nat.Coprime e v := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hvp).2 hve))
    have he : e ∣ s.m * v := ⟨s.a, by rw [hv']; ring⟩
    have hem : e ∣ s.m := hcop.dvd_of_dvd_mul_right he
    have he' : e ≤ s.m := Nat.le_of_dvd (by omega) hem
    simp only [Set.mem_Iic]
    calc x ≤ e * e := hee
      _ ≤ s.m * s.m := Nat.mul_le_mul he' he'
      _ ≤ s.m ^ 4 := by nlinarith [Nat.one_le_pow 2 s.m hm1]

/-- The shapes `(0, 0, c, m, j)`: the value is the constant `c / m`, and `x ↦ 2x - v` is injective. -/
theorem densityZero_pairSucc_ab_zero (s : Shape) (ha : s.a = 0) (hb : s.b = 0) :
    DensityZero (PairSucc s) := by
  refine densityZero_of_rel (fun x w => ∃ v : ℕ, (s.m : ℤ) * v = s.c ∧ v.Prime ∧ w = 2 * x - v)
    2 1 ?_ densityZero_empty ?_
  · rintro x ⟨d, e, v, hde, hle, hv, hvp, hw⟩
    refine ⟨2 * x - v, hw, ?_, v, ?_, hvp, rfl⟩
    · have := hvp.two_le
      have := hw.pos
      omega
    · simpa [ha, hb] using hv
  · intro w hwp t ht
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨-, -, v₁, h1, hp1, rfl⟩ := ht x hx
    obtain ⟨-, -, v₂, h2, hp2, h2'⟩ := ht y hy
    have : v₁ = v₂ := by
      have h := h1.trans h2.symm
      have := mul_left_cancel₀ (show (s.m : ℤ) ≠ 0 by exact_mod_cast s.hm.ne') h
      exact_mod_cast this
    subst this
    have := hwp.pos
    omega

/-! ## The regular piece: the two-form sieve -/

/-- `d` is regular for `s`: then `v` and the mirror are independent linear forms in `e`. -/
def Regular (s : Shape) (d : ℕ) : Prop :=
  1 ≤ d ∧ s.a < 2 * s.m * d ∧ (d : ℤ) * (s.b * d + s.c) + s.a * s.j ≠ 0

/-- Successes of the shape `s` through a regular first factor `d`. -/
def RegD (s : Shape) (d : ℕ) : Set ℕ :=
  {x | Regular s d ∧ ∃ e v : ℕ, d * e = x + s.j ∧ d ≤ e ∧
    (s.m : ℤ) * v = s.a * e + s.b * d + s.c ∧ v.Prime ∧ (2 * x - v).Prime}

/-- The sieve modulus `E = a (2md - a) |2 (d (b d + c) + a j)|`. -/
def regE (s : Shape) (d : ℕ) : ℕ :=
  s.a * (2 * s.m * d - s.a) * (2 * ((d : ℤ) * (s.b * d + s.c) + s.a * s.j)).natAbs

/-- The sieve length `Y = ⌊(N + j) / (d m)⌋ + 1`. -/
def regY (s : Shape) (d N : ℕ) : ℕ := (N + s.j) / (d * s.m) + 1

/-- **One regular `d`.** Split `e` by its residue `r` mod `m`; on each class `e = m k + r` the value and
the mirror are linear forms in `k` with determinant `-2 (d (b d + c) + a j) ≠ 0`, and the two-form
sieve applies. -/
lemma cnt_regD_le {C : ℝ} (hC0 : 0 ≤ C) (hC : TwoFormBound C) (s : Shape) (ha : 1 ≤ s.a)
    (d N : ℕ) (hreg : Regular s d) (hY : d * s.m ≤ N + s.j) :
    (cnt (RegD s d) N : ℝ) ≤ s.m * (C * ((regE s d : ℝ) / (regE s d).totient) ^ 2 *
      regY s d N / Real.log (regY s d N) ^ 2) := by
  classical
  obtain ⟨hd1, had, hdet0⟩ := hreg
  set Y := regY s d N with hYdef
  have hY2 : 2 ≤ Y := by
    have : 1 ≤ (N + s.j) / (d * s.m) := (Nat.one_le_div_iff (by have := s.hm; positivity)).2 hY
    simp only [hYdef, regY]
    omega
  set Eset := (range (N + s.j)).filter (fun e => d ≤ e ∧ d * e < N + s.j ∧
    ∃ v : ℕ, (s.m : ℤ) * v = s.a * e + s.b * d + s.c ∧ v.Prime ∧ (2 * (d * e - s.j) - v).Prime)
    with hEset
  have h1 : cnt (RegD s d) N ≤ #Eset := by
    refine cnt_le_card_of_cover N Eset (fun e => d * e - s.j) ?_
    rintro x ⟨-, e, v, hde, hle, hv, hvp, hw⟩ hxN
    refine ⟨e, ?_, show d * e - s.j = x by omega⟩
    simp only [hEset, mem_filter, mem_range]
    have hede : e ≤ d * e := Nat.le_mul_of_pos_left e hd1
    refine ⟨by omega, hle, by omega, v, hv, hvp, ?_⟩
    rwa [show d * e - s.j = x by omega]
  have h2 : #Eset = ∑ r ∈ range s.m, #(Eset.filter fun e => e % s.m = r) :=
    card_eq_sum_card_fiberwise fun e _ => mem_range.2 (Nat.mod_lt e s.hm)
  set RHS := C * ((regE s d : ℝ) / (regE s d).totient) ^ 2 * Y / Real.log Y ^ 2 with hRHS
  have hRHS0 : 0 ≤ RHS := by positivity
  have hfib : ∀ r ∈ range s.m, (#(Eset.filter fun e => e % s.m = r) : ℝ) ≤ RHS := by
    intro r hr
    set F := Eset.filter fun e => e % s.m = r with hF
    rcases F.eq_empty_or_nonempty with hFe | ⟨e₀, he₀⟩
    · rw [hFe, card_empty, Nat.cast_zero]
      exact hRHS0
    -- the class `r` is admissible: `m ∣ a r + B`
    have hmem : ∀ e ∈ F, e % s.m = r ∧ d ≤ e ∧ d * e < N + s.j ∧ ∃ v : ℕ,
        (s.m : ℤ) * v = s.a * e + s.b * d + s.c ∧ v.Prime ∧ (2 * (d * e - s.j) - v).Prime := by
      intro e he
      simp only [hF, hEset, mem_filter, mem_range] at he
      exact ⟨he.2, he.1.2⟩
    obtain ⟨-, -, -, v₀, hv₀, -, -⟩ := hmem e₀ he₀
    have hr₀ := (hmem e₀ he₀).1
    set β : ℤ := v₀ - s.a * (e₀ / s.m : ℕ) with hβdef
    have hβ : (s.a : ℤ) * r + (s.b * d + s.c) = s.m * β := by
      have hdm : (s.m : ℤ) * ((e₀ / s.m : ℕ) : ℤ) + r = e₀ := by
        have := Nat.div_add_mod e₀ s.m
        rw [hr₀] at this
        exact_mod_cast this
      rw [hβdef]
      linear_combination (-1 : ℤ) * hv₀ + (s.a : ℤ) * hdm
    have hle2 : s.a ≤ 2 * s.m * d := had.le
    have ha₂ : 1 ≤ 2 * s.m * d - s.a := by omega
    have ha₂' : ((2 * s.m * d - s.a : ℕ) : ℤ) = 2 * s.m * d - s.a := by
      rw [Nat.cast_sub hle2]
      push_cast
      ring
    have hdetv : (s.a : ℤ) * (2 * d * r - 2 * s.j - β) - ((2 * s.m * d - s.a : ℕ) : ℤ) * β =
        -(2 * ((d : ℤ) * (s.b * d + s.c) + s.a * s.j)) := by
      rw [ha₂']
      linear_combination (2 * (d : ℤ)) * hβ
    have hdet : (s.a : ℤ) * (2 * d * r - 2 * s.j - β) ≠ ((2 * s.m * d - s.a : ℕ) : ℤ) * β := by
      intro h
      apply hdet0
      have : -(2 * ((d : ℤ) * (s.b * d + s.c) + s.a * s.j)) = 0 := by rw [← hdetv, h, sub_self]
      linarith
    have hbound := hC s.a (2 * s.m * d - s.a) β (2 * d * r - 2 * s.j - β) ha ha₂ hdet Y hY2
    have hE : s.a * (2 * s.m * d - s.a) *
        ((s.a : ℤ) * (2 * d * r - 2 * s.j - β) - ((2 * s.m * d - s.a : ℕ) : ℤ) * β).natAbs =
        regE s d := by
      rw [hdetv, Int.natAbs_neg]
      rfl
    rw [hE] at hbound
    refine le_trans ?_ hbound
    -- inject the class into the sieve set by `e ↦ e / m`
    have hcard : #F ≤ #{n ∈ range Y | ((s.a : ℤ) * (n : ℕ) + β).natAbs.Prime ∧
        (((2 * s.m * d - s.a : ℕ) : ℤ) * (n : ℕ) + (2 * d * r - 2 * s.j - β)).natAbs.Prime} := by
      refine card_le_card_of_injOn (fun e => e / s.m) ?_ ?_
      · intro e he
        obtain ⟨hre, hle, hlt, v, hv, hvp, hw⟩ := hmem e he
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
        obtain ⟨q, hq⟩ : ∃ q, e / s.m = q := ⟨_, rfl⟩
        rw [hq]
        have hek : (s.m : ℤ) * q + r = e := by
          have := Nat.div_add_mod e s.m
          rw [hre, hq] at this
          exact_mod_cast this
        have hval : (s.a : ℤ) * q + β = v := by
          have hm0 : (s.m : ℤ) ≠ 0 := by exact_mod_cast s.hm.ne'
          apply mul_left_cancel₀ hm0
          rw [hv]
          linear_combination (s.a : ℤ) * hek - hβ
        have hwpos := hw.pos
        have hmir : ((2 * (d * e - s.j) - v : ℕ) : ℤ) =
            ((2 * s.m * d - s.a : ℕ) : ℤ) * q + (2 * d * r - 2 * s.j - β) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega), ha₂']
          push_cast
          linear_combination (-2 * (d : ℤ)) * hek + hval
        refine ⟨?_, ?_, ?_⟩
        · -- `e / m < Y`
          have he' : e ≤ (N + s.j) / d := (Nat.le_div_iff_mul_le hd1).2 (by nlinarith)
          have : q ≤ (N + s.j) / (d * s.m) := by
            rw [← hq, ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right he'
          simp only [hYdef, regY]
          omega
        · rw [hval, Int.natAbs_natCast]
          exact hvp
        · rw [← hmir, Int.natAbs_natCast]
          exact hw
      · intro e₁ he₁ e₂ he₂ h
        have h1 := (hmem e₁ he₁).1
        have h2 := (hmem e₂ he₂).1
        simp only at h
        rw [← Nat.div_add_mod e₁ s.m, ← Nat.div_add_mod e₂ s.m, h, h1, h2]
    exact_mod_cast hcard
  calc (cnt (RegD s d) N : ℝ) ≤ #Eset := by exact_mod_cast h1
    _ = ∑ r ∈ range s.m, (#(Eset.filter fun e => e % s.m = r) : ℝ) := by rw [h2]; push_cast; rfl
    _ ≤ ∑ _r ∈ range s.m, RHS := sum_le_sum hfib
    _ = s.m * RHS := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Successes of the shape `s` through some regular `d`. -/
def Reg (s : Shape) : Set ℕ := {x | ∃ d, x ∈ RegD s d}

/-- `∑_{d ≤ n} 1/d ≤ 1 + log n` (the term `d = 0` is `0`). -/
lemma sum_inv_range_le (n : ℕ) : ∑ d ∈ range (n + 1), (1 / (d : ℝ)) ≤ 1 + Real.log n := by
  rw [sum_range_succ']
  have h := harmonic_le_one_add_log n
  have e : (harmonic n : ℝ) = ∑ i ∈ range n, 1 / ((i + 1 : ℕ) : ℝ) := by
    simp [harmonic, one_div]
  simp only [Nat.cast_zero, div_zero, add_zero]
  linarith

/-- The modulus `E` of a regular `d ≤ D` is at most `4 a m (b + |c| + a j) D³`. -/
lemma regE_le (s : Shape) (d D : ℕ) (hdD : d ≤ D) (hD : 1 ≤ D) :
    regE s d ≤ 4 * s.a * s.m * (s.b + s.c.natAbs + s.a * s.j) * D ^ 3 := by
  have h1 : (2 * ((d : ℤ) * (s.b * d + s.c) + s.a * s.j)).natAbs ≤
      2 * (d * (s.b * d + s.c.natAbs) + s.a * s.j) := by
    have : |(2 * ((d : ℤ) * (s.b * d + s.c) + s.a * s.j))| ≤
        ((2 * (d * (s.b * d + s.c.natAbs) + s.a * s.j) : ℕ) : ℤ) := by
      push_cast
      have hc1 := neg_abs_le s.c
      have hc2 := le_abs_self s.c
      have hd0 : (0 : ℤ) ≤ d := by positivity
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hd0 (abs_nonneg s.c), mul_nonneg hd0 hd0]
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have h2 : 2 * s.m * d - s.a ≤ 2 * s.m * D := le_trans (Nat.sub_le _ _) (by nlinarith)
  have h3 : 2 * (d * (s.b * d + s.c.natAbs) + s.a * s.j) ≤
      2 * (s.b + s.c.natAbs + s.a * s.j) * D ^ 2 := by
    have hdd : d * d ≤ D * D := Nat.mul_le_mul hdD hdD
    have hD2 : 1 ≤ D * D := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : d * (s.b * d + s.c.natAbs) + s.a * s.j ≤ (s.b + s.c.natAbs + s.a * s.j) * (D * D) := by
      nlinarith [Nat.mul_le_mul_left s.b hdd, Nat.mul_le_mul_left s.c.natAbs (show d ≤ D * D by nlinarith),
        Nat.mul_le_mul_left (s.a * s.j) hD2]
    rw [pow_two]
    linarith
  unfold regE
  calc s.a * (2 * s.m * d - s.a) * (2 * ((d : ℤ) * (s.b * d + s.c) + s.a * s.j)).natAbs
      ≤ s.a * (2 * s.m * D) * (2 * (s.b + s.c.natAbs + s.a * s.j) * D ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (h1.trans h3)
    _ = 4 * s.a * s.m * (s.b + s.c.natAbs + s.a * s.j) * D ^ 3 := by ring

/-- Bounds on the sieve length: `Y ≤ 2X / d` and `log Y ≥ (log X) / 4` for `d ≤ √X`, `m⁴ ≤ X`. -/
lemma regY_bounds (s : Shape) (N d : ℕ) {X : ℝ} (hXc : ((N + s.j : ℕ) : ℝ) = X) (hX1 : 1 ≤ X)
    (hmX : (s.m : ℝ) ^ 4 ≤ X) (hd1 : 1 ≤ d) (hdd : d * d ≤ N + s.j) :
    (regY s d N : ℝ) ≤ 2 * X / d ∧ Real.log X / 4 ≤ Real.log (regY s d N) := by
  have hX0 : 0 < X := by linarith
  have hm1 : 1 ≤ s.m := s.hm
  have hmR : (1 : ℝ) ≤ s.m := by exact_mod_cast hm1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdX : (d : ℝ) * d ≤ X := by rw [← hXc]; exact_mod_cast hdd
  have hdm0 : 0 < d * s.m := Nat.mul_pos (by omega) s.hm
  constructor
  · have h1' : (((N + s.j) / (d * s.m) : ℕ) : ℝ) ≤ X / d := by
      calc (((N + s.j) / (d * s.m) : ℕ) : ℝ) ≤ ((N + s.j : ℕ) : ℝ) / ((d * s.m : ℕ) : ℝ) :=
            Nat.cast_div_le
        _ = X / (d * s.m) := by rw [hXc, Nat.cast_mul]
        _ ≤ X / d := by
            apply div_le_div_of_nonneg_left hX0.le (by positivity)
            nlinarith
    have h2' : 1 ≤ X / d := by rw [le_div_iff₀ (by positivity)]; nlinarith
    unfold regY
    push_cast
    calc (((N + s.j) / (d * s.m) : ℕ) : ℝ) + 1 ≤ X / d + X / d := by linarith
      _ = 2 * X / d := by ring
  · have hYpos : (0 : ℝ) < regY s d N := by unfold regY; positivity
    have hlt : X < d * s.m * (regY s d N : ℝ) := by
      have h := Nat.lt_mul_div_succ (N + s.j) hdm0
      have h' : ((N + s.j : ℕ) : ℝ) < ((d * s.m * ((N + s.j) / (d * s.m) + 1) : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [hXc] at h'
      unfold regY
      rw [Nat.cast_mul, Nat.cast_mul] at h'
      exact h'
    have hdsqrt : (d : ℝ) ≤ √X := Real.le_sqrt_of_sq_le (by nlinarith)
    have hsqrt0 : 0 < √X := Real.sqrt_pos.2 hX0
    have hY' : √X / s.m ≤ regY s d N := by
      rw [div_le_iff₀ (by positivity)]
      have hXs : √X * √X = X := Real.mul_self_sqrt hX0.le
      have h3 : √X * √X < √X * (regY s d N * s.m) := by
        calc √X * √X = X := hXs
          _ < d * s.m * regY s d N := hlt
          _ ≤ √X * s.m * regY s d N := by gcongr
          _ = √X * (regY s d N * s.m) := by ring
      have := lt_of_mul_lt_mul_left h3 hsqrt0.le
      linarith
    have hlog1' : Real.log (√X / s.m) = Real.log X / 2 - Real.log s.m := by
      rw [Real.log_div hsqrt0.ne' (by positivity), Real.log_sqrt hX0.le]
    have hlogm : Real.log s.m ≤ Real.log X / 4 := by
      have h4 : Real.log ((s.m : ℝ) ^ 4) ≤ Real.log X := Real.log_le_log (by positivity) hmX
      rw [Real.log_pow] at h4
      push_cast at h4
      linarith
    have := Real.log_le_log (by positivity) hY'
    linarith

/-- The two-form sieve bound for one regular `d ≤ √X`, with the singular series bounded by
`n / φ(n) ≤ 2 CT λ` on `[1, X⁴]`. -/
lemma reg_per_d {C CT X lam : ℝ} (hC0 : 0 ≤ C) (hC : TwoFormBound C) (s : Shape) (ha : 1 ≤ s.a)
    (N d : ℕ) (hXc : ((N + s.j : ℕ) : ℝ) = X) (hX1 : 1 ≤ X)
    (hT : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ 4 → (n : ℝ) / n.totient ≤ 2 * CT * lam)
    (hAX : (4 * s.a * s.m * (s.b + s.c.natAbs + s.a * s.j) : ℝ) ≤ X) (hmX : (s.m : ℝ) ^ 4 ≤ X)
    (hlog1 : 1 ≤ Real.log X) (hreg : Regular s d) (hdsq : d ≤ Nat.sqrt (N + s.j)) (hmsq : s.m ≤ Nat.sqrt (N + s.j)) :
    (cnt (RegD s d) N : ℝ) ≤ s.m * (C * (2 * CT * lam) ^ 2 * (2 * X / d) / (Real.log X / 4) ^ 2) := by
  obtain ⟨hd1, had, hdet0⟩ := hreg
  have hdd : d * d ≤ N + s.j := Nat.le_sqrt.1 hdsq
  have hYc : d * s.m ≤ N + s.j := le_trans (Nat.mul_le_mul hdsq hmsq) (Nat.sqrt_le _)
  have h1 := cnt_regD_le hC0 hC s ha d N ⟨hd1, had, hdet0⟩ hYc
  have hX0 : 0 < X := by linarith
  have hE1 : 1 ≤ regE s d := by
    unfold regE
    have hb : 1 ≤ 2 * s.m * d - s.a := Nat.sub_pos_of_lt had
    have hc : (2 * ((d : ℤ) * (s.b * d + s.c) + s.a * s.j)).natAbs ≠ 0 := by
      rw [Ne, Int.natAbs_eq_zero]
      intro h
      apply hdet0
      linarith
    have : s.a * (2 * s.m * d - s.a) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero this hc)
  have hEX : (regE s d : ℝ) ≤ X ^ 4 := by
    have h := regE_le s d (N + s.j) (le_trans (Nat.le_mul_self d) hdd)
      (le_trans hd1 (le_trans (Nat.le_mul_self d) hdd))
    have h' : (regE s d : ℝ) ≤ (4 * s.a * s.m * (s.b + s.c.natAbs + s.a * s.j) : ℝ) * X ^ 3 := by
      rw [← hXc]
      exact_mod_cast h
    calc (regE s d : ℝ) ≤ _ := h'
      _ ≤ X * X ^ 3 := mul_le_mul_of_nonneg_right hAX (by positivity)
      _ = X ^ 4 := by ring
  have hEφ := hT _ hE1 hEX
  have hEφ0 : 0 ≤ (regE s d : ℝ) / (regE s d).totient := by positivity
  obtain ⟨hYle, hlogY⟩ := regY_bounds s N d hXc hX1 hmX hd1 hdd
  have hlogX0 : 0 < Real.log X / 4 := by linarith
  have hA1 : ((regE s d : ℝ) / (regE s d).totient) ^ 2 ≤ (2 * CT * lam) ^ 2 :=
    pow_le_pow_left₀ hEφ0 hEφ 2
  have hA2 : (regY s d N : ℝ) / Real.log (regY s d N) ^ 2 ≤ (2 * X / d) / (Real.log X / 4) ^ 2 :=
    div_le_div₀ (by positivity) hYle (by positivity) (pow_le_pow_left₀ hlogX0.le hlogY 2)
  have hmR : (0 : ℝ) ≤ s.m := by positivity
  calc (cnt (RegD s d) N : ℝ)
      ≤ s.m * (C * ((regE s d : ℝ) / (regE s d).totient) ^ 2 * regY s d N /
          Real.log (regY s d N) ^ 2) := h1
    _ = s.m * (C * ((regE s d : ℝ) / (regE s d).totient) ^ 2 *
          ((regY s d N : ℝ) / Real.log (regY s d N) ^ 2)) := by ring
    _ ≤ s.m * (C * (2 * CT * lam) ^ 2 * ((2 * X / d) / (Real.log X / 4) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hmR
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA1 hC0) hA2 (by positivity) (by positivity)
    _ = s.m * (C * (2 * CT * lam) ^ 2 * (2 * X / d) / (Real.log X / 4) ^ 2) := by ring

/-- The sum over `d ≤ √(N + j)` for one large `N`. -/
lemma reg_sum {C CT : ℝ} (hC0 : 0 ≤ C) (hC : TwoFormBound C) (s : Shape) (ha : 1 ≤ s.a) (N : ℕ)
    (hCT0 : 0 ≤ CT)
    (hT : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ((N : ℝ) + s.j) ^ 4 →
      (n : ℝ) / n.totient ≤ CT * Real.log (Real.log (((N : ℝ) + s.j) ^ 4)))
    (hll4 : Real.log 4 ≤ Real.log (Real.log ((N : ℝ) + s.j)))
    (hAX : (4 * s.a * s.m * (s.b + s.c.natAbs + s.a * s.j) : ℝ) ≤ (N : ℝ) + s.j)
    (hmX : (s.m : ℝ) ^ 4 ≤ (N : ℝ) + s.j) (hlog1 : 1 ≤ Real.log ((N : ℝ) + s.j))
    (hX1 : 1 ≤ (N : ℝ) + s.j) :
    (cnt (Reg s) N : ℝ) ≤ errF (256 * s.m * C * CT ^ 2) ((N : ℝ) + s.j) := by
  set X : ℝ := (N : ℝ) + s.j with hXdef
  set lam : ℝ := Real.log (Real.log X) with hlam
  have hXc : ((N + s.j : ℕ) : ℝ) = X := by push_cast; rfl
  have hX0 : 0 < X := by linarith
  have hlogX0 : 0 < Real.log X := by linarith
  have hlam0 : 0 ≤ lam := le_trans (Real.log_nonneg (by norm_num)) hll4
  have hlam4 : Real.log (Real.log (X ^ 4)) ≤ 2 * lam := by
    rw [Real.log_pow, Real.log_mul (by norm_num) hlogX0.ne']
    push_cast
    linarith
  have hT' : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ 4 → (n : ℝ) / n.totient ≤ 2 * CT * lam := by
    intro n hn hnX
    have := hT n hn hnX
    nlinarith
  set sq := Nat.sqrt (N + s.j) with hsq
  have hm1 : 1 ≤ s.m := s.hm
  have hmsq : s.m ≤ sq := by
    rw [hsq, Nat.le_sqrt]
    have h' : ((s.m * s.m : ℕ) : ℝ) ≤ ((N + s.j : ℕ) : ℝ) := by
      rw [hXc]
      push_cast
      have : (1 : ℝ) ≤ s.m := by exact_mod_cast hm1
      nlinarith
    exact_mod_cast h'
  set K' : ℝ := 128 * s.m * C * CT ^ 2 * lam ^ 2 * X / Real.log X ^ 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hper : ∀ d ∈ range (sq + 1), (cnt (RegD s d) N : ℝ) ≤ K' * (1 / (d : ℝ)) := by
    intro d hd
    by_cases hreg : Regular s d
    · have hdsq : d ≤ sq := Nat.lt_succ_iff.1 (mem_range.1 hd)
      have h := reg_per_d hC0 hC s ha N d hXc hX1 hT' hAX hmX hlog1 hreg hdsq hmsq
      refine h.trans (le_of_eq ?_)
      rw [hK']
      ring
    · have : RegD s d = ∅ := by
        ext x
        simp only [RegD, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h
        exact absurd h hreg
      have h0 : cnt ∅ N = 0 := by simp [cnt]
      rw [this, h0, Nat.cast_zero]
      positivity
  have hcover : cnt (Reg s) N ≤ ∑ d ∈ range (sq + 1), cnt (RegD s d) N := by
    refine cnt_le_sum _ _ _ fun x hx hxN => ?_
    obtain ⟨d, hdx⟩ := hx
    obtain ⟨-, e, v, hde, hle, -⟩ := id hdx
    refine ⟨d, Nat.lt_succ_of_le ?_, hdx⟩
    rw [hsq, Nat.le_sqrt]
    nlinarith
  have hsum : ∑ d ∈ range (sq + 1), (1 / (d : ℝ)) ≤ 2 * Real.log X := by
    have h := sum_inv_range_le sq
    have : Real.log sq ≤ Real.log X := by
      rcases Nat.eq_zero_or_pos sq with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact hlogX0.le
      · apply Real.log_le_log (by exact_mod_cast h0)
        rw [← hXc]
        exact_mod_cast Nat.sqrt_le_self _
    linarith
  calc (cnt (Reg s) N : ℝ) ≤ ∑ d ∈ range (sq + 1), (cnt (RegD s d) N : ℝ) := by
        exact_mod_cast hcover
    _ ≤ ∑ d ∈ range (sq + 1), K' * (1 / (d : ℝ)) := sum_le_sum hper
    _ = K' * ∑ d ∈ range (sq + 1), (1 / (d : ℝ)) := by rw [mul_sum]
    _ ≤ K' * (2 * Real.log X) := mul_le_mul_of_nonneg_left hsum hK'0
    _ = 256 * s.m * C * CT ^ 2 * X * lam ^ 2 / Real.log X := by
        rw [hK']
        field_simp
        ring
    _ ≤ errF (256 * s.m * C * CT ^ 2) X := by
        unfold errF
        have := Real.sqrt_nonneg X
        rw [hlam]
        linarith

/-- **The regular piece.** Summing the two-form sieve bound over regular `d ≤ √(N + j)`:
`|Reg ∩ [0, N)| ≪ X (log log X)² / log X` with `X = N + j`. -/
theorem reg_errF {C : ℝ} (hC0 : 0 ≤ C) (hC : TwoFormBound C) (s : Shape) (ha : 1 ≤ s.a) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, (cnt (Reg s) N : ℝ) ≤ errF K (N + s.j) := by
  obtain ⟨CT, hCT0, hCT⟩ := exists_div_totient_le_uniform
  set A : ℝ := 4 * s.a * s.m * (s.b + s.c.natAbs + s.a * s.j) with hA
  refine ⟨256 * s.m * C * CT ^ 2, ?_⟩
  have hX : Tendsto (fun N : ℕ => (N : ℝ) + s.j) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hX4 : Tendsto (fun X : ℝ => X ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hll : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ev : ∀ᶠ X : ℝ in atTop, (1 ≤ Real.log (Real.log (X ^ 4)) ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ 4 →
      (n : ℝ) / n.totient ≤ CT * Real.log (Real.log (X ^ 4))) ∧
      Real.log 4 ≤ Real.log (Real.log X) ∧ A ≤ X ∧ (s.m : ℝ) ^ 4 ≤ X ∧ 1 ≤ Real.log X ∧ 1 ≤ X :=
    (hX4.eventually hCT).and ((hll.eventually_ge_atTop _).and ((eventually_ge_atTop A).and
      ((eventually_ge_atTop _).and ((tendsto_log_atTop.eventually_ge_atTop 1).and
        (eventually_ge_atTop 1)))))
  filter_upwards [hX.eventually ev] with N hN
  obtain ⟨⟨-, hT⟩, hll4, hAX, hmX, hlog1, hX1⟩ := hN
  exact reg_sum hC0 hC s ha N hCT0 hT hll4 hAX hmX hlog1 hX1

/-! ## The piece `a = 0`, `b ≥ 1`: Brun–Titchmarsh -/

/-- Successes through `d` when the value `v = (b d + c) / m` depends on `d` alone. -/
def BTD (s : Shape) (d : ℕ) : Set ℕ :=
  {x | ∃ e v : ℕ, d * e = x + s.j ∧ d ≤ e ∧ (s.m : ℤ) * v = s.b * d + s.c ∧ v.Prime ∧
    (2 * x - v).Prime}

/-- **One `d` with a prime value `v₀`.** The mirrors `2x - v₀` are primes `p ≤ 2X` with
`2d ∣ p + 2j + v₀`; Brun–Titchmarsh counts them (or there is at most one, if `2j + v₀` and `2d` share a
factor). -/
lemma cnt_btD_le {C : ℝ} (hBT : BrunTitchmarshBound C) (hC0 : 0 ≤ C) (s : Shape) (d N v₀ : ℕ) {X : ℝ}
    (hXc : ((N + s.j : ℕ) : ℝ) = X) (hd1 : 1 ≤ d) (hdX : (d : ℝ) < X) (hv₀ : v₀.Prime)
    (hv : (s.m : ℤ) * v₀ = s.b * d + s.c) :
    (cnt (BTD s d) N : ℝ) ≤ 2 * C * X / ((2 * d).totient * Real.log (X / d)) + 1 := by
  classical
  set u := 2 * s.j + v₀ with hu
  set P := (range (⌊2 * X⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 * d ∣ p + u) with hP
  have hfloor : ⌊2 * X⌋₊ = 2 * (N + s.j) := by
    rw [← hXc, show (2 : ℝ) * ((N + s.j : ℕ) : ℝ) = ((2 * (N + s.j) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have h1 : cnt (BTD s d) N ≤ #P := by
    unfold cnt
    refine card_le_card_of_injOn (fun x => 2 * x - v₀) ?_ ?_
    · intro x hx
      simp only [hP, coe_filter, mem_range, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hxN, e, v, hde, -, hvv, hvp, hw⟩ := hx
      have hvv₀ : v = v₀ := by
        have h := hvv.trans hv.symm
        have := mul_left_cancel₀ (show (s.m : ℤ) ≠ 0 by exact_mod_cast s.hm.ne') h
        exact_mod_cast this
      subst hvv₀
      have hwpos := hw.pos
      refine ⟨by rw [hfloor]; omega, hw, ?_⟩
      refine ⟨e, ?_⟩
      rw [hu]
      have : 2 * x - v + (2 * s.j + v) = 2 * (x + s.j) := by omega
      rw [this, ← hde]
      ring
    · intro x hx y hy hxy
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
      obtain ⟨-, e, v, -, -, hvv, -, hw⟩ := hx
      obtain ⟨-, e', v', -, -, hvv', -, hw'⟩ := hy
      have h1 : v = v₀ := by
        have := mul_left_cancel₀ (show (s.m : ℤ) ≠ 0 by exact_mod_cast s.hm.ne') (hvv.trans hv.symm)
        exact_mod_cast this
      have h2 : v' = v₀ := by
        have := mul_left_cancel₀ (show (s.m : ℤ) ≠ 0 by exact_mod_cast s.hm.ne') (hvv'.trans hv.symm)
        exact_mod_cast this
      subst h1
      subst h2
      have := hw.pos
      have := hw'.pos
      simp only at hxy
      omega
  have hX0 : 0 < X := lt_of_le_of_lt (by positivity) hdX
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hlog0 : 0 ≤ Real.log (X / d) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hfrac0 : 0 ≤ 2 * C * X / ((2 * d).totient * Real.log (X / d)) := by positivity
  have h2 : (#P : ℝ) ≤ 2 * C * X / ((2 * d).totient * Real.log (X / d)) + 1 := by
    by_cases hcop : Nat.Coprime u (2 * d)
    · have hq : ((2 * d : ℕ) : ℝ) < 2 * X := by push_cast; linarith
      have h := hBT (2 * d) u (2 * X) (by omega) hcop hq
      have e1 : 2 * X / ((2 * d : ℕ) : ℝ) = X / d := by push_cast; field_simp
      rw [e1] at h
      have e2 : C * (2 * X) = 2 * C * X := by ring
      rw [e2] at h
      linarith
    · have hle : #P ≤ 1 := by
        refine card_le_one.2 fun p hp q hq => ?_
        simp only [hP, mem_filter] at hp hq
        set g := Nat.gcd u (2 * d)
        have hg1 : g ≠ 1 := hcop
        have hgp : ∀ r, r.Prime → 2 * d ∣ r + u → g = r := by
          intro r hr hdr
          have hgr : g ∣ r := by
            have h1 : g ∣ r + u := (Nat.gcd_dvd_right u (2 * d)).trans hdr
            exact (Nat.dvd_add_right (Nat.gcd_dvd_left u (2 * d))).1 (by rwa [add_comm] at h1)
          rcases (Nat.dvd_prime hr).1 hgr with h | h
          · exact absurd h hg1
          · exact h
        rw [← hgp p hp.2.1 hp.2.2, ← hgp q hq.2.1 hq.2.2]
      have : (#P : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
  calc (cnt (BTD s d) N : ℝ) ≤ #P := by exact_mod_cast h1
    _ ≤ _ := h2

/-- `∑_{d} 1/d` over the `d ≤ √X` with a prime value `(b d + c) / m` is at most
`(b + |c|) ∑_{p ≤ (b + |c|) X} 1/p`: the value determines `d` and is at most `(b + |c|) d`. -/
lemma sum_inv_btD_le (s : Shape) (hb : 1 ≤ s.b) (D : Finset ℕ) (X : ℝ)
    (hD : ∀ d ∈ D, 1 ≤ d ∧ (d : ℝ) ≤ X ∧ ∃ v : ℕ, v.Prime ∧ (s.m : ℤ) * v = s.b * d + s.c) :
    ∑ d ∈ D, (1 / (d : ℝ)) ≤ (s.b + s.c.natAbs : ℕ) *
      ∑ p ∈ Ioc 0 ⌊((s.b + s.c.natAbs : ℕ) : ℝ) * X⌋₊ with p.Prime, (1 : ℝ) / p := by
  classical
  set B : ℕ := s.b + s.c.natAbs with hB
  let g : ℕ → ℕ := fun d => ((s.b * d + s.c) / s.m).toNat
  have hg : ∀ d ∈ D, (g d).Prime ∧ (s.m : ℤ) * g d = s.b * d + s.c ∧ (g d : ℝ) ≤ B * d := by
    intro d hd
    obtain ⟨hd1, -, v, hvp, hv⟩ := hD d hd
    have hgv : g d = v := by
      simp only [g]
      rw [← hv, Int.mul_ediv_cancel_left _ (by exact_mod_cast s.hm.ne')]
      exact Int.toNat_natCast v
    rw [hgv]
    refine ⟨hvp, hv, ?_⟩
    have hm1 : (1 : ℤ) ≤ s.m := by exact_mod_cast s.hm
    have h1 : (v : ℤ) ≤ s.b * d + s.c := by rw [← hv]; nlinarith [show (0 : ℤ) ≤ v by positivity]
    have hdB : (v : ℤ) ≤ (B : ℤ) * d := by
      rw [hB]; push_cast
      have hd1' : (1 : ℤ) ≤ d := by exact_mod_cast hd1
      nlinarith [le_abs_self s.c, abs_nonneg s.c]
    exact_mod_cast hdB
  have hinj : Set.InjOn g D := by
    intro d₁ h₁ d₂ h₂ h12
    have e1 := (hg d₁ h₁).2.1
    have e2 := (hg d₂ h₂).2.1
    rw [h12] at e1
    have : (s.b : ℤ) * d₁ = s.b * d₂ := by linarith
    have := mul_left_cancel₀ (show (s.b : ℤ) ≠ 0 by exact_mod_cast (by omega : s.b ≠ 0)) this
    exact_mod_cast this
  calc ∑ d ∈ D, (1 / (d : ℝ)) ≤ ∑ d ∈ D, (B : ℝ) * (1 / (g d : ℝ)) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hp, -, hle⟩ := hg d hd
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (hD d hd).1
        have hgpos : (0 : ℝ) < g d := by exact_mod_cast hp.pos
        rw [mul_one_div, div_le_div_iff₀ (by linarith) hgpos]
        linarith
    _ = B * ∑ v ∈ D.image g, (1 / (v : ℝ)) := by rw [← mul_sum, sum_image hinj]
    _ ≤ B * ∑ p ∈ Ioc 0 ⌊(B : ℝ) * X⌋₊ with p.Prime, (1 : ℝ) / p := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by
          positivity) (by positivity)
        intro v hv
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hv
        obtain ⟨hp, -, hle⟩ := hg d hd
        have hdX := (hD d hd).2.1
        simp only [mem_filter, mem_Ioc]
        refine ⟨⟨hp.pos, Nat.le_floor ?_⟩, hp⟩
        calc (g d : ℝ) ≤ B * d := hle
          _ ≤ B * X := by gcongr

/-- The piece `a = 0`, `b ≥ 1` for one large `N`. -/
lemma bt_sum {C : ℝ} (hBT : BrunTitchmarshBound C) (hC0 : 0 ≤ C) (s : Shape) (ha : s.a = 0) (hb : 1 ≤ s.b) (N : ℕ) {CT CM : ℝ}
    (hCT0 : 0 ≤ CT)
    (hCM : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p ≤ Real.log (Real.log x) + CM)
    (hT : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (N : ℝ) + s.j →
      (n : ℝ) / n.totient ≤ CT * Real.log (Real.log ((N : ℝ) + s.j)))
    (hX2 : 2 ≤ (N : ℝ) + s.j) (hlog1 : 1 ≤ Real.log ((N : ℝ) + s.j))
    (hll : Real.log (Real.log (((s.b + s.c.natAbs : ℕ) : ℝ) * ((N : ℝ) + s.j))) + CM ≤
      3 * Real.log (Real.log ((N : ℝ) + s.j)))
    (hlam0 : 0 ≤ Real.log (Real.log ((N : ℝ) + s.j))) :
    (cnt (PairSucc s) N : ℝ) ≤ errF (12 * C * CT * (s.b + s.c.natAbs : ℕ)) ((N : ℝ) + s.j) := by
  classical
  set X : ℝ := (N : ℝ) + s.j with hXdef
  set lam : ℝ := Real.log (Real.log X) with hlam
  set B : ℕ := s.b + s.c.natAbs with hB
  have hXc : ((N + s.j : ℕ) : ℝ) = X := by push_cast; rfl
  have hX0 : 0 < X := by linarith
  have hlogX0 : 0 < Real.log X := by linarith
  have hB1 : (1 : ℝ) ≤ B := by
    rw [hB]; push_cast
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast hb
    linarith [show (0 : ℝ) ≤ s.c.natAbs by positivity]
  set sq := Nat.sqrt (N + s.j) with hsq
  set D := (range (sq + 1)).filter (fun d : ℕ => 1 ≤ d ∧ ∃ v : ℕ, v.Prime ∧ (s.m : ℤ) * v = s.b * d + s.c)
    with hD
  have hcover : cnt (PairSucc s) N ≤ ∑ d ∈ D, cnt (BTD s d) N := by
    refine cnt_le_sum_finset _ _ _ fun x hx hxN => ?_
    obtain ⟨d, e, v, hde, hle, hv, hvp, hw⟩ := hx
    rw [ha, Nat.cast_zero, zero_mul, zero_add] at hv
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp at hde
        have : x = 0 := by omega
        subst this
        simp at hw
        exact absurd hw Nat.not_prime_zero
      · exact h
    refine ⟨d, ?_, e, v, hde, hle, hv, hvp, hw⟩
    simp only [hD, mem_filter, mem_range]
    refine ⟨Nat.lt_succ_of_le ?_, hd1, v, hvp, hv⟩
    rw [hsq, Nat.le_sqrt]
    nlinarith
  set K₁ : ℝ := 4 * C * CT * lam * X / Real.log X with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hDmem : ∀ d ∈ D, 1 ≤ d ∧ (d : ℝ) ≤ √X ∧ ∃ v : ℕ, v.Prime ∧ (s.m : ℤ) * v = s.b * d + s.c := by
    intro d hd
    simp only [hD, mem_filter, mem_range] at hd
    refine ⟨hd.2.1, ?_, hd.2.2⟩
    have h1 : (d : ℝ) ≤ sq := by exact_mod_cast Nat.lt_succ_iff.1 hd.1
    have h2 : (sq : ℝ) ≤ √X := by rw [← hXc]; exact Real.nat_sqrt_le_real_sqrt
    linarith
  have hsqrtX : √X ≤ X := by
    have := Real.sqrt_le_sqrt (show X ≤ X * X by nlinarith)
    rwa [Real.sqrt_mul_self hX0.le] at this
  have hper : ∀ d ∈ D, (cnt (BTD s d) N : ℝ) ≤ K₁ * (1 / (d : ℝ)) + 1 := by
    intro d hd
    obtain ⟨hd1, hdsq, v₀, hv₀, hv⟩ := hDmem d hd
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdX : (d : ℝ) < X := by
      have hs : √X < X := by
        rw [Real.sqrt_lt' hX0]
        nlinarith
      linarith
    have h := cnt_btD_le hBT hC0 s d N v₀ hXc hd1 hdX hv₀ hv
    refine h.trans ?_
    have hφ1 : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hφ2 : (d.totient : ℝ) ≤ (2 * d).totient := by
      have := Nat.totient_super_multiplicative 2 d
      rw [Nat.totient_two, one_mul] at this
      exact_mod_cast this
    have hL : Real.log X / 2 ≤ Real.log (X / d) := by
      have h1 : √X ≤ X / d := by
        rw [le_div_iff₀ (by positivity)]
        have hXs : √X * √X = X := Real.mul_self_sqrt hX0.le
        nlinarith [Real.sqrt_nonneg X]
      have := Real.log_le_log (Real.sqrt_pos.2 hX0) h1
      rw [Real.log_sqrt hX0.le] at this
      linarith
    have hratio : 1 / (d.totient : ℝ) ≤ CT * lam / d := by
      have := hT d hd1 (by linarith)
      rw [div_le_iff₀ (by positivity)] at this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hstep : 2 * C * X / ((2 * d).totient * Real.log (X / d)) ≤ K₁ * (1 / (d : ℝ)) := by
      calc 2 * C * X / ((2 * d).totient * Real.log (X / d))
          ≤ 2 * C * X / (d.totient * (Real.log X / 2)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact mul_le_mul hφ2 hL (by positivity) (by positivity)
        _ = 4 * C * X / Real.log X * (1 / (d.totient : ℝ)) := by field_simp; ring
        _ ≤ 4 * C * X / Real.log X * (CT * lam / d) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = K₁ * (1 / (d : ℝ)) := by rw [hK₁]; field_simp
    linarith
  have hcardD : (#D : ℝ) ≤ √X + 1 := by
    have h1 : #D ≤ sq + 1 := (card_filter_le _ _).trans (card_range _).le
    have h2 : (sq : ℝ) ≤ √X := by rw [← hXc]; exact Real.nat_sqrt_le_real_sqrt
    have : (#D : ℝ) ≤ sq + 1 := by exact_mod_cast h1
    linarith
  have hsumD : ∑ d ∈ D, (1 / (d : ℝ)) ≤ B * (lam * 3) := by
    have h := sum_inv_btD_le s hb D X fun d hd =>
      ⟨(hDmem d hd).1, ((hDmem d hd).2.1).trans hsqrtX, (hDmem d hd).2.2⟩
    have hBX : 2 ≤ (B : ℝ) * X := by nlinarith
    have hm := hCM _ hBX
    have : Real.log (Real.log ((B : ℝ) * X)) + CM ≤ 3 * lam := hll
    calc _ ≤ (B : ℝ) * ∑ p ∈ Ioc 0 ⌊(B : ℝ) * X⌋₊ with p.Prime, (1 : ℝ) / p := h
      _ ≤ B * (lam * 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  calc (cnt (PairSucc s) N : ℝ) ≤ ∑ d ∈ D, (cnt (BTD s d) N : ℝ) := by exact_mod_cast hcover
    _ ≤ ∑ d ∈ D, (K₁ * (1 / (d : ℝ)) + 1) := sum_le_sum hper
    _ = K₁ * ∑ d ∈ D, (1 / (d : ℝ)) + #D := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ K₁ * (B * (lam * 3)) + (√X + 1) := add_le_add (mul_le_mul_of_nonneg_left hsumD hK₁0) hcardD
    _ = errF (12 * C * CT * B) X := by
        rw [hK₁]
        unfold errF
        rw [← hlam]
        field_simp
        ring

/-- **The Brun–Titchmarsh piece.** For `a = 0`, `b ≥ 1`:
`|PairSucc ∩ [0, N)| ≪ X log log X / log X + √X` with `X = N + j`. -/
theorem bt_errF (hBT : BrunTitchmarsh) (s : Shape) (ha : s.a = 0) (hb : 1 ≤ s.b) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, (cnt (PairSucc s) N : ℝ) ≤ errF K (N + s.j) := by
  obtain ⟨C, hC0, hBTC⟩ := hBT
  obtain ⟨CT, hCT0, hCT⟩ := exists_div_totient_le_uniform
  obtain ⟨CM, hCM0⟩ := Mertens.sum_prime_div_eq_log_log
  have hCM : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p ≤ Real.log (Real.log x) + CM := by
    intro x hx
    have := (abs_le.1 (hCM0 x hx)).2
    linarith
  set B : ℕ := s.b + s.c.natAbs with hB
  have hB1 : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := by rw [hB]; omega
    exact_mod_cast this
  refine ⟨12 * C * CT * B, ?_⟩
  have hX : Tendsto (fun N : ℕ => (N : ℝ) + s.j) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ev : ∀ᶠ X : ℝ in atTop, (1 ≤ Real.log (Real.log X) ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (n : ℝ) / n.totient ≤ CT * Real.log (Real.log X)) ∧ (B : ℝ) ≤ X ∧ 2 ≤ X ∧
      1 ≤ Real.log X ∧ Real.log 2 + CM ≤ 2 * Real.log (Real.log X) :=
    hCT.and ((eventually_ge_atTop _).and ((eventually_ge_atTop 2).and
      ((tendsto_log_atTop.eventually_ge_atTop 1).and
        ((hll.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop _))))
  filter_upwards [hX.eventually ev] with N hN
  obtain ⟨⟨hll1, hT⟩, hXB, hX2, hlog1, hLL⟩ := hN
  have hlam : Real.log (Real.log (((s.b + s.c.natAbs : ℕ) : ℝ) * ((N : ℝ) + s.j))) + CM ≤
      3 * Real.log (Real.log ((N : ℝ) + s.j)) := by
    rw [← hB]
    have hXpos : (0 : ℝ) < (N : ℝ) + s.j := by linarith
    have hBpos : (0 : ℝ) < B := by linarith
    have hlogX : 0 < Real.log ((N : ℝ) + s.j) := by linarith
    have h1 : Real.log (B * ((N : ℝ) + s.j)) ≤ 2 * Real.log ((N : ℝ) + s.j) := by
      rw [Real.log_mul hBpos.ne' hXpos.ne']
      have := Real.log_le_log hBpos hXB
      linarith
    have h2 : 0 < Real.log (B * ((N : ℝ) + s.j)) := Real.log_pos (by nlinarith)
    have h3 := Real.log_le_log h2 h1
    rw [Real.log_mul (by norm_num) hlogX.ne'] at h3
    linarith
  exact bt_sum hBTC hC0 s ha hb N hCT0 hCM hT hX2 hlog1 hlam (by linarith)

/-! ## Theorem D′ -/

/-- Beyond `D₀ = a + |c| + a j`, every first factor is regular (unless `b = c = j = 0`). -/
lemma regular_of_large (s : Shape) (ha : 1 ≤ s.a) (hbcj : ¬ (s.b = 0 ∧ s.c = 0 ∧ s.j = 0)) (d : ℕ)
    (hd : s.a + s.c.natAbs + s.a * s.j < d) : Regular s d := by
  have hm := s.hm
  refine ⟨by omega, ?_, ?_⟩
  · have : 1 * d ≤ 2 * s.m * d := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hdZ : ((s.a + s.c.natAbs + s.a * s.j : ℕ) : ℤ) < d := by exact_mod_cast hd
    push_cast at hdZ
    have hj0 : (0 : ℤ) ≤ s.a * s.j := by positivity
    have ha1 : (1 : ℤ) ≤ s.a := by exact_mod_cast ha
    rcases Nat.eq_zero_or_pos s.b with hb0 | hb1
    · rw [hb0]
      rcases lt_trichotomy s.c 0 with hc | hc | hc
      · have : |s.c| = -s.c := abs_of_neg hc
        rw [this] at hdZ
        intro h
        have : (d : ℤ) * s.c ≤ -d := by nlinarith
        push_cast at h
        nlinarith
      · have hj : s.j ≠ 0 := fun hj => hbcj ⟨hb0, hc, hj⟩
        have hj1 : (1 : ℤ) ≤ s.j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
        rw [hc]
        intro h
        push_cast at h
        nlinarith
      · have : |s.c| = s.c := abs_of_pos hc
        intro h
        push_cast at h
        have hd0 : (0 : ℤ) < d := by linarith [abs_nonneg s.c]
        nlinarith
    · have hb1' : (1 : ℤ) ≤ s.b := by exact_mod_cast hb1
      have hcge : -|s.c| ≤ s.c := neg_abs_le s.c
      have hd0 : (0 : ℤ) < d := by linarith [abs_nonneg s.c]
      have hpos : (0 : ℤ) < s.b * d + s.c := by nlinarith
      intro h
      nlinarith

/-- **Theorem D′ for one shape**, on the two named sieve inputs. -/
theorem densityZero_pairSucc (hHR : TwoFormSieve) (hBT : BrunTitchmarsh) (s : Shape) :
    DensityZero (PairSucc s) := by
  obtain ⟨C, hC0, hC⟩ := hHR
  rcases Nat.eq_zero_or_pos s.a with ha | ha
  · rcases Nat.eq_zero_or_pos s.b with hb | hb
    · exact densityZero_pairSucc_ab_zero s ha hb
    · obtain ⟨K, hK⟩ := bt_errF hBT s ha hb
      exact densityZero_of_errF K s.j hK
  · by_cases hbcj : s.b = 0 ∧ s.c = 0 ∧ s.j = 0
    · exact ((densityZero_of_finite (Set.finite_Iic _)).union densityZero_primes).mono
        (pairSucc_subset_of_bc_zero s ha hbcj.1 hbcj.2.1 hbcj.2.2)
    · set D₀ := s.a + s.c.natAbs + s.a * s.j
      have hFix : DensityZero (⋃ d ∈ List.range (D₀ + 1), FixedD s d) :=
        DensityZero.biUnion_list _ fun d _ => densityZero_fixedD s ha d
      have hReg : DensityZero (Reg s) := by
        obtain ⟨K, hK⟩ := reg_errF hC0 hC s ha
        exact densityZero_of_errF K s.j hK
      refine (hFix.union hReg).mono ?_
      rintro x ⟨d, e, v, hde, hle, hv, hvp, hw⟩
      by_cases hd : d ≤ D₀
      · left
        simp only [Set.mem_iUnion, List.mem_range]
        exact ⟨d, by omega, e, v, hde, hv, hvp, hw⟩
      · right
        exact ⟨d, regular_of_large s ha hbcj d (by omega), e, v, hde, hle, hv, hvp, hw⟩

/-- **Theorem D′.** On the two-form sieve and Brun–Titchmarsh, every divisor-pair recipe has a
density-zero success set. -/
theorem densityZero_succ_of_divisorPair (hHR : TwoFormSieve) (hBT : BrunTitchmarsh) {t : ℕ → ℕ}
    {shapes : List Shape} (ht : IsDivisorPairRecipe t shapes) : DensityZero (Succ t) :=
  (DensityZero.biUnion_list shapes fun s _ => densityZero_pairSucc hHR hBT s).mono
    (succ_subset_pairSucc ht)

/-- **Corollary.** Finitely many divisor-pair recipes fail together at infinitely many `x`. -/
theorem failTogether_of_divisorPair (hHR : TwoFormSieve) (hBT : BrunTitchmarsh)
    (ts : List (ℕ → ℕ)) (h : ∀ t ∈ ts, ∃ shapes : List Shape, IsDivisorPairRecipe t shapes) :
    FailTogether ts :=
  failTogether_of_densityZero ts fun t ht => by
    obtain ⟨shapes, hs⟩ := h t ht
    exact densityZero_succ_of_divisorPair hHR hBT hs

end Failing.Recipes
