module

public import Failing.PortImports

@[expose] public section
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false

/-!
# One Bézout step (B5 §2.1 step (ii), Lemma Z)

All rings live inside a field `L`. Given `a, b` in a domain `A ⊆ L` and transcendental `u, v`
with `a u + b v = 1`, put `B = A[u, v]`. We prove:

* `B = A[u][1/b] ∩ A[v][1/a]` (`mem_ring_of`);
* a prime `p` of `A` dividing at most one of `a, b` stays prime in `B` (`prime_ring`).

No quotient rings and no localisation types are used: "`x ∈ A[u][1/b]`" is "`b^m x ∈ A[u]` for
some `m`".
-/

namespace Failing.Pid

open Polynomial Algebra

variable {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [FaithfulSMul A L]

local notation "ι" => algebraMap A L

/-- `c`-absorption: if each generator is pulled into `T` by a power of `c`, so is the adjoined
algebra. -/
lemma absorb {T : Subalgebra A L} {c : L} (hc : c ∈ T) {s : Set L}
    (hs : ∀ g ∈ s, ∃ k : ℕ, c ^ k * g ∈ T) :
    ∀ x ∈ adjoin A s, ∃ k : ℕ, c ^ k * x ∈ T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact ⟨0, by simpa using T.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx; obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have : c ^ (i + j) * (x + y) = c ^ j * (c ^ i * x) + c ^ i * (c ^ j * y) := by ring
    rw [this]; exact T.add_mem (T.mul_mem (T.pow_mem hc _) hi) (T.mul_mem (T.pow_mem hc _) hj)
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx; obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have : c ^ (i + j) * (x * y) = (c ^ i * x) * (c ^ j * y) := by ring
    rw [this]; exact T.mul_mem hi hj

lemma absorb_mono {T : Subalgebra A L} {c x : L} (hc : c ∈ T) {k m : ℕ} (h : c ^ k * x ∈ T)
    (hm : k ≤ m) : c ^ m * x ∈ T := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : c ^ (k + j) * x = c ^ j * (c ^ k * x) := by ring
  rw [this]; exact T.mul_mem (T.pow_mem hc _) h

/-! ### Prime constants in `A[u]` -/

section Adj

variable {u : L} (hu : Transcendental A u)
include hu

lemma prime_adj {p : A} (hp : Prime p) : Prime (algebraMap A (adjoin A {u}) p) := by
  have e := algEquivOfTranscendental A u hu
  have h1 : Prime (C p) := Polynomial.prime_C_iff.mpr hp
  have h2 := (MulEquiv.prime_iff (algEquivOfTranscendental A u hu)).mpr h1
  simpa [AlgEquiv.commutes] using h2

lemma dvd_of_adj {p c : A} (h : algebraMap A (adjoin A {u}) p ∣ algebraMap A (adjoin A {u}) c) :
    p ∣ c := by
  have h' := map_dvd (algEquivOfTranscendental A u hu).symm h
  simp only [AlgEquiv.commutes, Polynomial.algebraMap_eq] at h'
  have := (Polynomial.C_dvd_iff_dvd_coeff p (C c)).mp h' 0
  simpa using this

end Adj

/-- In a subalgebra `S` where `p` is prime: if `x y = p w` then `p` divides `x` or `y`
(all divisibility inside `S`, stated in `L`). -/
lemma dvdIn_of_prime {S : Subalgebra A L} {p : A} (hp : Prime (algebraMap A S p)) {x y w : L}
    (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ S) (h : x * y = ι p * w) :
    (∃ z ∈ S, x = ι p * z) ∨ (∃ z ∈ S, y = ι p * z) := by
  have hd : algebraMap A S p ∣ ⟨x, hx⟩ * ⟨y, hy⟩ := ⟨⟨w, hw⟩, Subtype.ext (by simpa using h)⟩
  rcases hp.dvd_or_dvd hd with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact Or.inl ⟨z, z.2, by simpa using congrArg Subtype.val hz⟩
  · exact Or.inr ⟨z, z.2, by simpa using congrArg Subtype.val hz⟩

/-- Cancellation: `p` prime in `S`, `p ∤ s`; if `s y, p y ∈ S` then `y ∈ S`. -/
lemma mem_of_cancel {S : Subalgebra A L} {p : A} (hp : Prime (algebraMap A S p)) {s y : L}
    (hs : s ∈ S) (hns : ¬ ∃ z ∈ S, s = ι p * z) (h1 : s * y ∈ S) (h2 : ι p * y ∈ S) : y ∈ S := by
  have hp0 : ι p ≠ 0 := by
    intro h0; apply hp.ne_zero; apply Subtype.ext; simpa using h0
  rcases dvdIn_of_prime hp hs h2 h1 (by ring) with h | ⟨z, hz, hz'⟩
  · exact absurd h hns
  · have : y = z := mul_left_cancel₀ hp0 hz'
    exact this ▸ hz

/-! ### Bézout data -/

/-- `a u + b v = 1` with `u, v` transcendental and `a, b ≠ 0`. -/
structure BezData (A L : Type*) [CommRing A] [Field L] [Algebra A L] where
  a : A
  b : A
  u : L
  v : L
  ha : a ≠ 0
  hb : b ≠ 0
  rel : algebraMap A L a * u + algebraMap A L b * v = 1
  hu : Transcendental A u
  hv : Transcendental A v

namespace BezData

variable (d : BezData A L)

def swap : BezData A L :=
  ⟨d.b, d.a, d.v, d.u, d.hb, d.ha, by rw [add_comm]; exact d.rel, d.hv, d.hu⟩

/-- The ring `A[u, v]`. -/
def ring : Subalgebra A L := adjoin A {d.u, d.v}

@[simp] lemma swap_ring : d.swap.ring = d.ring := by
  simp [ring, swap, Set.pair_comm]

@[simp] lemma swap_a : d.swap.a = d.b := rfl
@[simp] lemma swap_b : d.swap.b = d.a := rfl
@[simp] lemma swap_u : d.swap.u = d.v := rfl
@[simp] lemma swap_v : d.swap.v = d.u := rfl

lemma u_mem : d.u ∈ d.ring := subset_adjoin (by simp)
lemma v_mem : d.v ∈ d.ring := subset_adjoin (by simp)

lemma adj_u_le : adjoin A {d.u} ≤ d.ring := adjoin_mono (by simp)
lemma adj_v_le : adjoin A {d.v} ≤ d.ring := by
  rw [← d.swap_ring]; exact d.swap.adj_u_le

lemma mem_adj (r : A) (w : L) : ι r ∈ adjoin A {w} := Subalgebra.algebraMap_mem _ r

/-- Every element of `A[u]` is pulled into `A[v]` by a power of `a`. -/
lemma absorb_u : ∀ x ∈ adjoin A {d.u}, ∃ k : ℕ, ι d.a ^ k * x ∈ adjoin A {d.v} := by
  apply absorb (mem_adj _ _)
  intro g hg
  rw [Set.mem_singleton_iff] at hg; subst hg
  refine ⟨1, ?_⟩
  have : ι d.a ^ 1 * d.u = 1 - ι d.b * d.v := by rw [pow_one, ← d.rel]; ring
  rw [this]
  exact Subalgebra.sub_mem _ (Subalgebra.one_mem _)
    (Subalgebra.mul_mem _ (mem_adj _ _) (subset_adjoin rfl))

/-- Every element of `B` is pulled into `A[v]` by a power of `a`. -/
lemma absorb_ring : ∀ x ∈ d.ring, ∃ k : ℕ, ι d.a ^ k * x ∈ adjoin A {d.v} := by
  apply absorb (mem_adj _ _)
  intro g hg
  rcases hg with rfl | hg
  · exact d.absorb_u _ (subset_adjoin rfl)
  · rw [Set.mem_singleton_iff] at hg; subst hg
    exact ⟨0, by simpa using subset_adjoin rfl⟩

lemma absorb_ring' : ∀ x ∈ d.ring, ∃ k : ℕ, ι d.b ^ k * x ∈ adjoin A {d.u} := by
  have := d.swap.absorb_ring; simpa using this

/-- `B = A[u][1/b] ∩ A[v][1/a]`. -/
lemma mem_ring_of {x : L} {m n : ℕ} (hm : ι d.b ^ m * x ∈ adjoin A {d.u})
    (hn : ι d.a ^ n * x ∈ adjoin A {d.v}) : x ∈ d.ring := by
  have hcop : IsCoprime (algebraMap A d.ring d.a) (algebraMap A d.ring d.b) :=
    ⟨⟨d.u, d.u_mem⟩, ⟨d.v, d.v_mem⟩, Subtype.ext (by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        Subalgebra.coe_one]
      rw [mul_comm d.u, mul_comm d.v]; exact d.rel)⟩
  obtain ⟨s, t, hst⟩ := hcop.pow (m := n) (n := m)
  have hst' := congrArg Subtype.val hst
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
    Subalgebra.coe_algebraMap, Subalgebra.coe_one] at hst'
  have : x = (s : L) * (ι d.a ^ n * x) + (t : L) * (ι d.b ^ m * x) := by
    linear_combination (-x) * hst'
  rw [this]
  exact d.ring.add_mem (d.ring.mul_mem s.2 (d.adj_v_le hn)) (d.ring.mul_mem t.2 (d.adj_u_le hm))

/-! ### Primes stay prime -/

variable {p : A}

/-- Transport of divisibility `p ∣ c` in `A[v]` (with `c ∈ A`) back to `A`. -/
lemma not_dvdIn_v (hp : Prime p) {c : A} (hc : ¬ p ∣ c) :
    ¬ ∃ z ∈ adjoin A {d.v}, ι c = ι p * z := by
  rintro ⟨z, hz, hz'⟩
  apply hc
  apply dvd_of_adj d.hv
  exact ⟨⟨z, hz⟩, Subtype.ext (by simpa using hz')⟩

/-- Key consistency: if `p ∤ b` and `b^m z = p w` with `w ∈ A[u]`, then `a^n z = p w'` with
`w' ∈ A[v]`. -/
lemma pv_of_pu (hp : Prime p) (hpb : ¬ p ∣ d.b) {z : L} (hz : z ∈ d.ring)
    (h : ∃ m : ℕ, ∃ w ∈ adjoin A {d.u}, ι d.b ^ m * z = ι p * w) :
    ∃ n : ℕ, ∃ w ∈ adjoin A {d.v}, ι d.a ^ n * z = ι p * w := by
  obtain ⟨m, w, hw, hzw⟩ := h
  obtain ⟨k, hk⟩ := d.absorb_u w hw
  obtain ⟨n, hn⟩ := d.absorb_ring z hz
  have hp0 : ι p ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A L)]; exact hp.ne_zero
  set y := ι d.a ^ (k + n) * z / ι p with hy
  have hpy : ι p * y = ι d.a ^ (k + n) * z := by rw [hy]; field_simp
  have h1 : ι (d.b ^ m) * y ∈ adjoin A {d.v} := by
    have : ι (d.b ^ m) * y = ι d.a ^ n * (ι d.a ^ k * w) := by
      apply mul_left_cancel₀ hp0
      rw [map_pow]
      calc ι p * (ι d.b ^ m * y) = ι d.b ^ m * (ι p * y) := by ring
        _ = ι d.a ^ (k + n) * (ι d.b ^ m * z) := by rw [hpy]; ring
        _ = _ := by rw [hzw]; ring
    rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mem_adj _ _) _) hk
  have h2 : ι p * y ∈ adjoin A {d.v} := by
    rw [hpy, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mem_adj _ _) _) hn
  have hy' := mem_of_cancel (prime_adj d.hv hp) (mem_adj _ _)
    (d.not_dvdIn_v hp (fun h => hpb (hp.dvd_of_dvd_pow h))) h1 h2
  exact ⟨k + n, y, hy', hpy.symm⟩

lemma pu_of_pv (hp : Prime p) (hpa : ¬ p ∣ d.a) {z : L} (hz : z ∈ d.ring)
    (h : ∃ n : ℕ, ∃ w ∈ adjoin A {d.v}, ι d.a ^ n * z = ι p * w) :
    ∃ m : ℕ, ∃ w ∈ adjoin A {d.u}, ι d.b ^ m * z = ι p * w := by
  have := d.swap.pv_of_pu hp hpa (by simpa using hz) h
  simpa using this

/-- From `p | b^m z` in `A[u]` and `p | a^n z` in `A[v]`: `p | z` in `B`. -/
lemma dvd_ring_of (hp : Prime p) {z : L}
    (hu : ∃ m : ℕ, ∃ w ∈ adjoin A {d.u}, ι d.b ^ m * z = ι p * w)
    (hv : ∃ n : ℕ, ∃ w ∈ adjoin A {d.v}, ι d.a ^ n * z = ι p * w) :
    ∃ w ∈ d.ring, z = ι p * w := by
  obtain ⟨m, w1, hw1, h1⟩ := hu
  obtain ⟨n, w2, hw2, h2⟩ := hv
  have hp0 : ι p ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A L)]; exact hp.ne_zero
  refine ⟨z / ι p, ?_, by field_simp⟩
  apply d.mem_ring_of (m := m) (n := n)
  · have : ι d.b ^ m * (z / ι p) = w1 := by
      rw [← mul_div_assoc, h1, mul_div_cancel_left₀ _ hp0]
    rw [this]; exact hw1
  · have : ι d.a ^ n * (z / ι p) = w2 := by
      rw [← mul_div_assoc, h2, mul_div_cancel_left₀ _ hp0]
    rw [this]; exact hw2

/-- If `x, y ∈ B` and `x y = p w` with `w ∈ B`, then `p` divides `b^m x` or `b^m y` in `A[u]`. -/
lemma pu_or (hp : Prime p) {x y w : L} (hx : x ∈ d.ring) (hy : y ∈ d.ring) (hw : w ∈ d.ring)
    (h : x * y = ι p * w) :
    (∃ m : ℕ, ∃ w ∈ adjoin A {d.u}, ι d.b ^ m * x = ι p * w) ∨
    (∃ m : ℕ, ∃ w ∈ adjoin A {d.u}, ι d.b ^ m * y = ι p * w) := by
  obtain ⟨i, hi⟩ := d.absorb_ring' x hx
  obtain ⟨j, hj⟩ := d.absorb_ring' y hy
  obtain ⟨k, hk⟩ := d.absorb_ring' w hw
  set m := i + j + k
  have hb : ι d.b ∈ adjoin A {d.u} := mem_adj _ _
  have hx' := absorb_mono hb hi (show i ≤ m by omega)
  have hy' := absorb_mono hb hj (show j ≤ m by omega)
  have hw' := absorb_mono hb hk (show k ≤ m by omega)
  have hw'' : ι d.b ^ m * (ι d.b ^ m * w) ∈ adjoin A {d.u} :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb _) hw'
  rcases dvdIn_of_prime (prime_adj d.hu hp) hx' hy' hw''
      (by rw [show ι d.b ^ m * x * (ι d.b ^ m * y) = ι d.b ^ m * ι d.b ^ m * (x * y) by ring, h];
          ring) with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
  · exact Or.inl ⟨m, z, hz, hz'⟩
  · exact Or.inr ⟨m, z, hz, hz'⟩

lemma pv_or (hp : Prime p) {x y w : L} (hx : x ∈ d.ring) (hy : y ∈ d.ring) (hw : w ∈ d.ring)
    (h : x * y = ι p * w) :
    (∃ n : ℕ, ∃ w ∈ adjoin A {d.v}, ι d.a ^ n * x = ι p * w) ∨
    (∃ n : ℕ, ∃ w ∈ adjoin A {d.v}, ι d.a ^ n * y = ι p * w) := by
  have := d.swap.pu_or hp (by simpa using hx) (by simpa using hy) (by simpa using hw) h
  simpa using this

/-- Divisibility half of primality, in the case `p ∤ b`. -/
lemma dvd_or_of_not_dvd_b (hp : Prime p) (hpb : ¬ p ∣ d.b) {x y w : L} (hx : x ∈ d.ring)
    (hy : y ∈ d.ring) (hw : w ∈ d.ring) (h : x * y = ι p * w) :
    (∃ z ∈ d.ring, x = ι p * z) ∨ (∃ z ∈ d.ring, y = ι p * z) := by
  rcases d.pu_or hp hx hy hw h with h1 | h1
  · exact Or.inl (d.dvd_ring_of hp h1 (d.pv_of_pu hp hpb hx h1))
  · exact Or.inr (d.dvd_ring_of hp h1 (d.pv_of_pu hp hpb hy h1))

/-- **Primes stay prime.** A prime `p` of `A` that does not divide both `a` and `b` is prime
in `B = A[u, v]`. -/
theorem prime_ring (hp : Prime p) (hab : ¬ (p ∣ d.a ∧ p ∣ d.b)) :
    Prime (algebraMap A d.ring p) := by
  have hp0 : ι p ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A L)]; exact hp.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro h0; apply hp0; simpa using congrArg Subtype.val h0
  · rintro ⟨⟨w, w', hww', _⟩, hw⟩
    have hw1 : ι p * (w' : L) = 1 := by
      have := congrArg Subtype.val hww'
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
      have hw0 : (w : L) = ι p := by simpa using congrArg Subtype.val hw
      rw [← hw0]; exact this
    -- `p` would divide a power of `b` in `A[u]` and a power of `a` in `A[v]`.
    have hdiv : ∀ e : BezData A L, e.ring = d.ring → p ∣ e.b := by
      intro e he
      obtain ⟨m, hm⟩ := e.absorb_ring' w' (by rw [he]; exact w'.2)
      apply hp.dvd_of_dvd_pow (n := m)
      apply dvd_of_adj e.hu
      refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
      simp only [map_pow, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_pow]
      calc ι e.b ^ m = ι e.b ^ m * (ι p * w') := by rw [hw1, mul_one]
        _ = _ := by ring
    exact hab ⟨hdiv d.swap (by simp), hdiv d rfl⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨w, hw'⟩
    have h : x * y = ι p * w := by
      have := congrArg Subtype.val hw'
      simpa using this
    have key : (∃ z ∈ d.ring, x = ι p * z) ∨ (∃ z ∈ d.ring, y = ι p * z) := by
      by_cases hpb : p ∣ d.b
      · have hpa : ¬ p ∣ d.a := fun h' => hab ⟨h', hpb⟩
        have := d.swap.dvd_or_of_not_dvd_b hp (by simpa using hpa) (by simpa using hx)
          (by simpa using hy) (by simpa using w.2) h
        simpa using this
      · exact d.dvd_or_of_not_dvd_b hp hpb hx hy w.2 h
    rcases key with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
    · exact Or.inl ⟨⟨z, hz⟩, Subtype.ext (by simpa using hz')⟩
    · exact Or.inr ⟨⟨z, hz⟩, Subtype.ext (by simpa using hz')⟩

end BezData

/-- `v` is transcendental once `u` is (`a ≠ 0`). -/
lemma transcendental_of_rel {a b : A} {u v : L} (ha : a ≠ 0) (rel : ι a * u + ι b * v = 1)
    (hu : Transcendental A u) : Transcendental A v := by
  intro hv
  apply hu
  have h1 : IsAlgebraic A (a • u) := by
    have : a • u = 1 + -(b • v) := by
      rw [Algebra.smul_def, Algebra.smul_def]; linear_combination rel
    rw [this]; exact isAlgebraic_one.add (hv.smul b).neg
  exact h1.of_smul (mem_nonZeroDivisors_of_ne_zero ha)

/-- Build Bézout data from `u` alone. -/
def BezData.mk' {a b : A} {u v : L} (ha : a ≠ 0) (hb : b ≠ 0) (rel : ι a * u + ι b * v = 1)
    (hu : Transcendental A u) : BezData A L :=
  ⟨a, b, u, v, ha, hb, rel, hu, transcendental_of_rel ha rel hu⟩

/-- `B` is Noetherian when `A` is. -/
instance BezData.ring_noetherian [IsNoetherianRing A] (d : BezData A L) :
    IsNoetherianRing d.ring := by
  have : Algebra.FiniteType A d.ring := by
    rw [← Subalgebra.fg_iff_finiteType]
    classical
    exact ⟨{d.u, d.v}, by simp [BezData.ring]⟩
  exact Algebra.FiniteType.isNoetherianRing A d.ring

end Failing.Pid
