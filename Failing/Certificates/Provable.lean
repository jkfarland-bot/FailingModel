module

public import Failing.ModelsT

@[expose] public section

/-!
# Positive certificates: sentences that `theoryT` (or `theoryT` plus one axiom) does prove

These are the "trick" items of the unprovability benchmark (applications note, 31 Dec 2026): they
look like number theory that a weak theory should not reach, but they follow from the axioms.

* `sqrtTwoIrrational_provable`: `theoryT` proves that `x * x = 2 * (y * y)` forces `y = 0`.
  Bezout reduces to a coprime pair, and division by `2` (one instance of open induction) gives
  the parity argument. (Shepherdson's 1964 model of open induction alone fails this sentence.)
* `cubeRootTwoIrrational_provable`: the same for cubes.
* `natCast_prime_of_T`: every standard prime stays prime in every model of `theoryT`.
* `goldbach_entails_ternaryGoldbach`: `theoryT + Goldbach` proves ternary Goldbach.
* `goldbach_entails_bertrandWeak`: `theoryT + Goldbach` proves a prime in `[n, 2n - 2]` for `n ≥ 2`.
* `goldbach_entails_eventualGoldbach`: `theoryT + Goldbach` proves eventual Goldbach.
-/

open FirstOrder FirstOrder.Language Failing.Shep
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance certOrderedStructure (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

local instance certTermZero {α : Type} : Zero (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.zeroFunc)⟩
local instance certTermOne {α : Type} : One (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.oneFunc)⟩
local instance certTermAdd {α : Type} : Add (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.addFunc)⟩
local instance certTermMul {α : Type} : Mul (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.mulFunc)⟩

@[local simp] private theorem cert_realize_zero {α : Type} {R : Type*} [Ring R] [LE R] (v : α → R) :
    (0 : Lor.Term α).realize v = 0 := rfl
@[local simp] private theorem cert_realize_one {α : Type} {R : Type*} [Ring R] [LE R] (v : α → R) :
    (1 : Lor.Term α).realize v = 1 := rfl
@[local simp] private theorem cert_realize_add {α : Type} {R : Type*} [Ring R] [LE R] (v : α → R) (a b : Lor.Term α) :
    (a + b).realize v = a.realize v + b.realize v := rfl
@[local simp] private theorem cert_realize_mul {α : Type} {R : Type*} [Ring R] [LE R] (v : α → R) (a b : Lor.Term α) :
    (a * b).realize v = a.realize v * b.realize v := rfl

lemma bezout_mem_theoryT : bezoutAxiom ∈ theoryT :=
  Set.mem_union_right _ (by simp)

theorem bezout_of_T {R : Type*} [CommRing R] [LinearOrder R] (h : R ⊨ theoryT) :
    ∀ a b : R, ∃ d u v, d ∣ a ∧ d ∣ b ∧ d = u * a + v * b :=
  (realize_bezoutAxiom R).1 (Theory.realize_sentence_of_mem theoryT bezout_mem_theoryT)

/-- Transfer for `theoryT` plus one extra sentence. -/
theorem models_of_rings_insert {χ φ : Lor.Sentence}
    (hφ : ∀ (R : Type) [CommRing R] [LinearOrder R], R ⊨ theoryT → R ⊨ χ → R ⊨ φ) :
    insert χ theoryT ⊨ᵇ φ := by
  intro N v xs
  obtain rfl : v = default := Subsingleton.elim _ _
  obtain rfl : xs = default := Subsingleton.elim _ _
  have hNT : N ⊨ theoryT := Theory.Model.mono N.is_model (Set.subset_insert _ _)
  have hNχ : N ⊨ χ := Theory.realize_sentence_of_mem (insert χ theoryT) (Set.mem_insert _ _)
  let _ := commRingOfT N
  let _ := linearOrderOfT N
  have he := structure_eq_of_T N
  have hT : @Theory.Model Lor N (orderedRingStructure N) theoryT := he ▸ hNT
  have hχ : @Sentence.Realize Lor N (orderedRingStructure N) χ := he ▸ hNχ
  have := hφ N hT hχ
  change @BoundedFormula.Realize Lor N N.struc _ _ φ default default
  rw [he]
  exact this

section Arithmetic

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- In a model of `theoryT`, `2` is not a unit. -/
lemma two_mul_ne_one_T (hd : ∀ x : R, ¬ (0 < x ∧ x < 1)) (w : R) : 2 * w ≠ 1 := by
  intro hw
  have hpos : 0 < w := by
    by_contra hle
    push Not at hle
    nlinarith
  exact hd w ⟨hpos, by nlinarith⟩

/-- Every element is `2 q` or `2 q + 1`. -/
lemma even_or_odd_T (h : R ⊨ theoryT) (a : R) : ∃ q : R, a = 2 * q ∨ a = 2 * q + 1 := by
  rcases le_total 0 a with ha | ha
  · obtain ⟨q, r, hr, rfl⟩ := div_of_T h (n := 2) (by norm_num) ha
    interval_cases r
    · exact ⟨q, Or.inl (by push_cast; ring)⟩
    · exact ⟨q, Or.inr (by push_cast; ring)⟩
  · obtain ⟨q, r, hr, hq⟩ := div_of_T h (n := 2) (by norm_num) (neg_nonneg.2 ha)
    interval_cases r
    · exact ⟨-q, Or.inl (by push_cast at hq; linarith)⟩
    · exact ⟨-q - 1, Or.inr (by push_cast at hq; linarith)⟩

/-- An element is not both even and odd. -/
lemma not_even_and_odd_T (hd : ∀ x : R, ¬ (0 < x ∧ x < 1)) (q s : R) : 2 * q ≠ 2 * s + 1 := by
  intro hqs
  exact two_mul_ne_one_T hd (q - s) (by linarith)

/-- An element whose square is even is even. -/
lemma even_of_sq_even_T (h : R ⊨ theoryT) {a c : R} (hac : a * a = 2 * c) : ∃ q, a = 2 * q := by
  obtain ⟨q, hq | hq⟩ := even_or_odd_T h a
  · exact ⟨q, hq⟩
  · exfalso
    exact not_even_and_odd_T (discrete_of_T h) c (2 * q * q + 2 * q) (by rw [← hac, hq]; ring)

/-- An element whose cube is even is even. -/
lemma even_of_cube_even_T (h : R ⊨ theoryT) {a c : R} (hac : a * a * a = 2 * c) :
    ∃ q, a = 2 * q := by
  obtain ⟨q, hq | hq⟩ := even_or_odd_T h a
  · exact ⟨q, hq⟩
  · exfalso
    exact not_even_and_odd_T (discrete_of_T h) c (4 * q ^ 3 + 6 * q ^ 2 + 3 * q)
      (by rw [← hac, hq]; ring)

/-- Bezout reduction: a common divisor `d = u x + v y` of `x` and `y ≠ 0` gives a coprime pair. -/
lemma coprime_reduction_T (h : R ⊨ theoryT) {x y : R} (hy : y ≠ 0) :
    ∃ d a b u v : R, d ≠ 0 ∧ x = d * a ∧ y = d * b ∧ u * a + v * b = 1 := by
  obtain ⟨d, u, v, ⟨a, ha⟩, ⟨b, hb⟩, hd⟩ := bezout_of_T h x y
  have hd0 : d ≠ 0 := by rintro rfl; exact hy (by simpa using hb)
  refine ⟨d, a, b, u, v, hd0, ha, hb, ?_⟩
  have : d * (u * a + v * b) = d * 1 := by rw [mul_one]; nth_rewrite 2 [hd]; rw [ha, hb]; ring
  exact mul_left_cancel₀ hd0 this

theorem sqrtTwo_of_T (h : R ⊨ theoryT) (x y : R) (hy : y ≠ 0) : x * x ≠ 2 * (y * y) := by
  intro hxy
  obtain ⟨d, a, b, u, v, hd0, rfl, rfl, huv⟩ := coprime_reduction_T h (x := x) hy
  have hab : a * a = 2 * (b * b) := by
    have : (d * d) * (a * a) = (d * d) * (2 * (b * b)) := by linear_combination hxy
    exact mul_left_cancel₀ (mul_ne_zero hd0 hd0) this
  obtain ⟨c, rfl⟩ := even_of_sq_even_T h hab
  have hb : b * b = 2 * (c * c) := by
    have : (2 : R) * (b * b) = 2 * (2 * (c * c)) := by linear_combination -hab
    exact mul_left_cancel₀ two_ne_zero this
  obtain ⟨e, rfl⟩ := even_of_sq_even_T h hb
  exact two_mul_ne_one_T (discrete_of_T h) (u * c + v * e) (by rw [← huv]; ring)

theorem cubeRootTwo_of_T (h : R ⊨ theoryT) (x y : R) (hy : y ≠ 0) :
    x * x * x ≠ 2 * (y * y * y) := by
  intro hxy
  obtain ⟨d, a, b, u, v, hd0, rfl, rfl, huv⟩ := coprime_reduction_T h (x := x) hy
  have hab : a * a * a = 2 * (b * b * b) := by
    have : (d * d * d) * (a * a * a) = (d * d * d) * (2 * (b * b * b)) := by
      linear_combination hxy
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hd0 hd0) hd0) this
  obtain ⟨c, rfl⟩ := even_of_cube_even_T h hab
  have hb : b * b * b = 2 * (2 * (c * c * c)) := by
    have : (2 : R) * (b * b * b) = 2 * (2 * (2 * (c * c * c))) := by linear_combination -hab
    exact mul_left_cancel₀ two_ne_zero this
  obtain ⟨e, rfl⟩ := even_of_cube_even_T h hb
  exact two_mul_ne_one_T (discrete_of_T h) (u * c + v * e) (by rw [← huv]; ring)

/-- Division with remainder by a positive standard `n`, for every element. -/
lemma divmod_T (h : R ⊨ theoryT) {n : ℕ} (hn : 0 < n) (a : R) :
    ∃ q : R, ∃ r : ℕ, r < n ∧ a = n * q + r := by
  rcases le_total 0 a with ha | ha
  · exact div_of_T h hn ha
  · obtain ⟨q, r, hr, hq⟩ := div_of_T h hn (neg_nonneg.2 ha)
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact ⟨-q, 0, hn, by push_cast at hq ⊢; linarith⟩
    · refine ⟨-q - 1, n - r, by omega, ?_⟩
      rw [Nat.cast_sub hr.le]
      linarith

/-- If a standard `ℓ` divides a standard `m` in `R`, it divides it in `ℕ`. -/
lemma natCast_dvd_natCast_T (hd : ∀ x : R, ¬ (0 < x ∧ x < 1)) {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (h : (ℓ : R) ∣ (m : R)) : ℓ ∣ m := by
  obtain ⟨c, hc⟩ := h
  have hℓR : (0 : R) < ℓ := by exact_mod_cast hℓ
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have : (ℓ : R) * c < 0 := mul_neg_of_pos_of_neg hℓR hneg
    have : (0 : R) ≤ m := Nat.cast_nonneg m
    linarith
  have hcm : c < (m + 1 : ℕ) := by
    have h1 : (1 : R) ≤ ℓ := by exact_mod_cast hℓ
    push_cast
    nlinarith
  obtain ⟨k, -, rfl⟩ := exists_nat_of_lt_T hd (m + 1) c hc0 hcm
  exact ⟨k, by exact_mod_cast hc⟩

/-- **Standard primes stay prime** in every model of `theoryT`. -/
theorem natCast_prime_of_T (h : R ⊨ theoryT) {ℓ : ℕ} (hℓ : ℓ.Prime) : Prime (ℓ : R) := by
  have hd := discrete_of_T h
  have hℓ0 : 0 < ℓ := hℓ.pos
  have hℓR : (0 : R) < ℓ := by exact_mod_cast hℓ0
  refine ⟨hℓR.ne', ?_, ?_⟩
  · intro hu
    obtain ⟨w, hw'⟩ := isUnit_iff_exists_inv.1 hu
    have h2 : (2 : R) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have hpos : 0 < w := by
      by_contra hle
      push Not at hle
      nlinarith
    exact hd w ⟨hpos, by nlinarith⟩
  · intro a b hab
    obtain ⟨q, r, hr, rfl⟩ := divmod_T h hℓ0 a
    obtain ⟨s, t, ht, rfl⟩ := divmod_T h hℓ0 b
    have hrt : (ℓ : R) ∣ ((r * t : ℕ) : R) := by
      have : ((r * t : ℕ) : R) = (ℓ * q + r) * (ℓ * s + t) - ℓ * (q * (ℓ * s + t) + r * s) := by
        push_cast; ring
      rw [this]
      exact dvd_sub hab (dvd_mul_right _ _)
    rcases (Nat.Prime.dvd_mul hℓ).1 (natCast_dvd_natCast_T hd hℓ0 hrt) with h1 | h1
    · obtain rfl : r = 0 := Nat.eq_zero_of_dvd_of_lt h1 hr
      exact Or.inl ⟨q, by push_cast; ring⟩
    · obtain rfl : t = 0 := Nat.eq_zero_of_dvd_of_lt h1 ht
      exact Or.inr ⟨s, by push_cast; ring⟩

/-- A positive prime is at least `2`. -/
lemma two_le_of_prime_T (hd : ∀ x : R, ¬ (0 < x ∧ x < 1)) {p : R} (hp0 : 0 < p) (hp : Prime p) :
    2 ≤ p := by
  have h1 : 1 ≤ p := one_le_of_pos_T hd hp0
  rcases h1.lt_or_eq with h1 | h1
  · have := one_le_of_pos_T hd (sub_pos.2 h1)
    linarith
  · exact absurd (h1 ▸ isUnit_one) hp.not_isUnit

end Arithmetic

/-! ### The sentences and their certificates -/

/-- `y ≠ 0 → x * x ≠ 2 * (y * y)`. -/
def sqrtTwoIrrational : Lor.Sentence :=
  ∀' ∀' (∼(&1 =' 0) ⟹ ∼((&0 * &0) =' (two * (&1 * &1))))

/-- `y ≠ 0 → x * x * x ≠ 2 * (y * y * y)`. -/
def cubeRootTwoIrrational : Lor.Sentence :=
  ∀' ∀' (∼(&1 =' 0) ⟹ ∼((&0 * &0 * &0) =' (two * (&1 * &1 * &1))))

/-- For `n ≥ 2` there is a positive prime `p` with `n ≤ p` and `p + 2 ≤ 2 n`. -/
def bertrandWeak : Lor.Sentence :=
  ∀' (∼((&0).lt two) ⟹
    ∃' (positivePrimeFormula &1 ⊓ ∼((&1).lt &0) ⊓ ∼(Term.lt (two * &0) (&1 + two))))

section Realization

variable (R : Type*) [CommRing R] [LinearOrder R]

theorem realize_sqrtTwoIrrational :
    R ⊨ sqrtTwoIrrational ↔ ∀ x y : R, y ≠ 0 → x * x ≠ 2 * (y * y) := by
  simp [sqrtTwoIrrational, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two]

theorem realize_cubeRootTwoIrrational :
    R ⊨ cubeRootTwoIrrational ↔ ∀ x y : R, y ≠ 0 → x * x * x ≠ 2 * (y * y * y) := by
  simp [cubeRootTwoIrrational, Sentence.Realize, Formula.Realize, Fin.snoc, two,
    one_add_one_eq_two]

theorem realize_bertrandWeak :
    R ⊨ bertrandWeak ↔ ∀ n : R, 2 ≤ n → ∃ p, (0 < p ∧ Prime p) ∧ n ≤ p ∧ p + 2 ≤ 2 * n := by
  simp [bertrandWeak, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    realize_positivePrimeFormula, and_assoc]

end Realization

/-- **`theoryT` proves that `√2` is irrational.** -/
theorem sqrtTwoIrrational_provable : theoryT ⊨ᵇ sqrtTwoIrrational := by
  apply models_of_rings
  intro R _ _ hR
  have := isStrictOrderedRing_of_T hR
  exact (realize_sqrtTwoIrrational R).2 (sqrtTwo_of_T hR)

/-- **`theoryT` proves that the cube root of `2` is irrational.** -/
theorem cubeRootTwoIrrational_provable : theoryT ⊨ᵇ cubeRootTwoIrrational := by
  apply models_of_rings
  intro R _ _ hR
  have := isStrictOrderedRing_of_T hR
  exact (realize_cubeRootTwoIrrational R).2 (cubeRootTwo_of_T hR)

/-- **`theoryT` plus Goldbach proves ternary Goldbach.** -/
theorem goldbach_entails_ternaryGoldbach : insert goldbach theoryT ⊨ᵇ ternaryGoldbach := by
  apply models_of_rings_insert
  intro R _ _ hR hG
  have := isStrictOrderedRing_of_T hR
  have hd := discrete_of_T hR
  rw [realize_goldbach] at hG
  rw [realize_ternaryGoldbach]
  rintro x hx ⟨k, rfl⟩
  have h3 : Prime (3 : R) := by exact_mod_cast natCast_prime_of_T hR Nat.prime_three
  have hk : 3 ≤ k := by
    have h2 : (2 : R) < k := by linarith
    have := one_le_of_pos_T hd (sub_pos.2 h2)
    linarith
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq⟩ := hG (2 * k + 1 - 3) (by linarith) ⟨k - 1, by ring⟩
  exact ⟨p, q, 3, hp0, hp, hq0, hq, by norm_num, h3, by linarith⟩

/-- **`theoryT` plus Goldbach proves a prime in `[n, 2n - 2]` for every `n ≥ 2`.** -/
theorem goldbach_entails_bertrandWeak : insert goldbach theoryT ⊨ᵇ bertrandWeak := by
  apply models_of_rings_insert
  intro R _ _ hR hG
  have := isStrictOrderedRing_of_T hR
  have hd := discrete_of_T hR
  rw [realize_goldbach] at hG
  rw [realize_bertrandWeak]
  intro n hn
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq⟩ := hG (2 * n) (by linarith) ⟨n, rfl⟩
  have hp2 := two_le_of_prime_T hd hp0 hp
  have hq2 := two_le_of_prime_T hd hq0 hq
  rcases le_total p q with hle | hle
  · exact ⟨q, ⟨hq0, hq⟩, by linarith, by linarith⟩
  · exact ⟨p, ⟨hp0, hp⟩, by linarith, by linarith⟩

/-- **`theoryT` plus Goldbach proves eventual Goldbach** (take the bound `2`). -/
theorem goldbach_entails_eventualGoldbach : insert goldbach theoryT ⊨ᵇ eventualGoldbach := by
  apply models_of_rings_insert
  intro R _ _ _ hG
  rw [realize_goldbach] at hG
  rw [realize_eventualGoldbach]
  exact ⟨2, hG⟩

end

end Failing.FirstOrder
