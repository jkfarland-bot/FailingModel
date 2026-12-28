module

public import Failing.Pid.Step

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# Nagata's criterion, in the form B5 needs

Abstract part (`irreducible_prime_of`): in a domain `R`, let `c` be associated to a product of
primes, and suppose that whenever `q ∣ x y` there are `K` and `g₁ g₂` with `c^K q = g₁ g₂`,
`g₁ ∣ c^K x`, `g₂ ∣ c^K y` ("`q` is prime-like after inverting `c`"). Then every irreducible is
prime.

Concrete part (`BezData.ufd`): `B = A[u, v]` is a UFD when `A` is a UFD, no prime of `A` divides
both `a` and `b`, and `B` has well-founded divisibility (e.g. `B` Noetherian). The input is that
`A[v] ≅ A[X]` is a UFD and every element of `B` is pulled into `A[v]` by a power of `a`.
-/

namespace Failing.Pid

section Abstract

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Split off a product of primes. -/
lemma split_primes {q : R} : ∀ (P : Multiset R), (∀ p ∈ P, Prime p) →
    ∀ g₁ g₂ : R, P.prod * q = g₁ * g₂ → ∃ h₁ h₂ : R, q = h₁ * h₂ ∧ h₁ ∣ g₁ ∧ h₂ ∣ g₂ := by
  intro P
  induction P using Multiset.induction_on with
  | empty => intro _ g₁ g₂ h; exact ⟨g₁, g₂, by simpa using h, dvd_rfl, dvd_rfl⟩
  | cons p P ih =>
    intro hP g₁ g₂ h
    have hp : Prime p := hP p (Multiset.mem_cons_self _ _)
    have hP' : ∀ p ∈ P, Prime p := fun p' h' => hP p' (Multiset.mem_cons_of_mem h')
    rw [Multiset.prod_cons, mul_assoc] at h
    rcases hp.dvd_or_dvd (show p ∣ g₁ * g₂ from ⟨_, h.symm⟩) with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · have h' : P.prod * q = g * g₂ := by
        apply mul_left_cancel₀ hp.ne_zero; rw [h]; ring
      obtain ⟨h₁, h₂, hq, d1, d2⟩ := ih hP' g g₂ h'
      exact ⟨h₁, h₂, hq, d1.mul_left p, d2⟩
    · have h' : P.prod * q = g₁ * g := by
        apply mul_left_cancel₀ hp.ne_zero; rw [h]; ring
      obtain ⟨h₁, h₂, hq, d1, d2⟩ := ih hP' g₁ g h'
      exact ⟨h₁, h₂, hq, d1, d2.mul_left p⟩

/-- Cancel primes not dividing `q`. -/
lemma cancel_primes {q x : R} : ∀ (P : Multiset R), (∀ p ∈ P, Prime p ∧ ¬ p ∣ q) →
    q ∣ P.prod * x → q ∣ x := by
  intro P
  induction P using Multiset.induction_on with
  | empty => intro _ h; simpa using h
  | cons p P ih =>
    intro hP h
    obtain ⟨hp, hpq⟩ := hP p (Multiset.mem_cons_self _ _)
    apply ih (fun p' h' => hP p' (Multiset.mem_cons_of_mem h'))
    obtain ⟨s, hs⟩ := h
    rw [Multiset.prod_cons, mul_assoc] at hs
    rcases hp.dvd_or_dvd (show p ∣ q * s from ⟨_, hs.symm⟩) with h1 | ⟨s', rfl⟩
    · exact absurd h1 hpq
    · refine ⟨s', ?_⟩
      apply mul_left_cancel₀ hp.ne_zero; rw [hs]; ring

/-- The abstract criterion. -/
theorem irreducible_prime_of {c : R} {P : Multiset R} (hP : ∀ p ∈ P, Prime p)
    (hc : Associated P.prod c)
    (H : ∀ q x y : R, q ∣ x * y → ∃ (K : ℕ) (g₁ g₂ : R),
      c ^ K * q = g₁ * g₂ ∧ g₁ ∣ c ^ K * x ∧ g₂ ∣ c ^ K * y)
    {q : R} (hq : Irreducible q) : Prime q := by
  by_cases hdiv : ∃ p ∈ P, p ∣ q
  · obtain ⟨p, hpP, hpq⟩ := hdiv
    have := (hP p hpP).irreducible.associated_of_dvd hq hpq
    exact this.prime (hP p hpP)
  push Not at hdiv
  refine ⟨hq.ne_zero, hq.not_isUnit, ?_⟩
  -- both sides are symmetric; prove one direction as a lemma
  have key : ∀ x y : R, q ∣ x * y → (∀ (K : ℕ) (g₁ g₂ : R), c ^ K * q = g₁ * g₂ →
      g₁ ∣ c ^ K * x → g₂ ∣ c ^ K * y → q ∣ x ∨ q ∣ y) := by
    intro x y _ K g₁ g₂ hK d1 d2
    -- write `c^K = unit * (K • P).prod`
    obtain ⟨w, hw⟩ := (hc.pow_pow (n := K))
    have hQ : ∀ p ∈ K • P, Prime p := fun p hp => hP p (Multiset.mem_of_mem_nsmul hp)
    have hQd : ∀ p ∈ K • P, Prime p ∧ ¬ p ∣ q :=
      fun p hp => ⟨hQ p hp, hdiv p (Multiset.mem_of_mem_nsmul hp)⟩
    have hprod : (K • P).prod = P.prod ^ K := Multiset.prod_nsmul P K
    have e1 : (K • P).prod * q = (g₁ * ↑w⁻¹) * g₂ := by
      rw [hprod]
      have : c ^ K = P.prod ^ K * w := hw.symm
      calc P.prod ^ K * q = (P.prod ^ K * w) * q * ↑w⁻¹ := by
            rw [mul_assoc (P.prod ^ K), mul_comm (w : R), mul_assoc, mul_assoc, Units.mul_inv,
              mul_one]
        _ = _ := by rw [← this, hK]; ring
    obtain ⟨h₁, h₂, hq12, d1', d2'⟩ := split_primes (K • P) hQ _ _ e1
    have hcx : ∀ z : R, q ∣ c ^ K * z → q ∣ z := by
      intro z hz
      apply cancel_primes (K • P) hQd
      rw [hprod]
      have : c ^ K * z = (P.prod ^ K * z) * w := by rw [← hw]; ring
      rw [this] at hz
      exact Units.dvd_mul_right.mp hz
    rcases hq.isUnit_or_isUnit hq12 with ⟨u, hu⟩ | ⟨u, hu⟩
    · right
      apply hcx
      have : Associated h₂ q := ⟨u, by rw [hq12, ← hu]; ring⟩
      exact this.symm.dvd.trans (d2'.trans d2)
    · left
      apply hcx
      have : Associated h₁ q := ⟨u, by rw [hq12, ← hu]⟩
      have hd : g₁ * ↑w⁻¹ ∣ g₁ := ⟨↑w, by rw [mul_assoc, Units.inv_mul, mul_one]⟩
      exact this.symm.dvd.trans (d1'.trans (hd.trans d1))
  intro x y hxy
  obtain ⟨K, g₁, g₂, hK, d1, d2⟩ := H q x y hxy
  exact key x y hxy K g₁ g₂ hK d1 d2

end Abstract

namespace BezData

variable {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [FaithfulSMul A L]
variable (d : BezData A L)

local notation "ι" => algebraMap A L

set_option maxHeartbeats 1500000 in
/-- The hypothesis `H` of the abstract criterion, for `B` and `c = a`. -/
lemma nagata_H [UniqueFactorizationMonoid A] (q x y : d.ring) (h : q ∣ x * y) :
    ∃ (K : ℕ) (g₁ g₂ : d.ring), algebraMap A d.ring d.a ^ K * q = g₁ * g₂ ∧
      g₁ ∣ algebraMap A d.ring d.a ^ K * x ∧ g₂ ∣ algebraMap A d.ring d.a ^ K * y := by
  obtain ⟨w, hw⟩ := h
  have : UniqueFactorizationMonoid (Algebra.adjoin A {d.v}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin d.hv
  obtain ⟨i1, h1⟩ := d.absorb_ring q q.2
  obtain ⟨i2, h2⟩ := d.absorb_ring x x.2
  obtain ⟨i3, h3⟩ := d.absorb_ring y y.2
  obtain ⟨i4, h4⟩ := d.absorb_ring w w.2
  set K := i1 + i2 + i3 + i4
  have ha : ι d.a ∈ Algebra.adjoin A {d.v} := mem_adj _ _
  have m1 := absorb_mono ha h1 (show i1 ≤ K by omega)
  have m2 := absorb_mono ha h2 (show i2 ≤ K by omega)
  have m3 := absorb_mono ha h3 (show i3 ≤ K by omega)
  have m4 := absorb_mono ha h4 (show i4 ≤ K by omega)
  set Q : Algebra.adjoin A {d.v} := ⟨_, m1⟩
  set X : Algebra.adjoin A {d.v} := ⟨_, m2⟩
  set Y : Algebra.adjoin A {d.v} := ⟨_, m3⟩
  set W : Algebra.adjoin A {d.v} := ⟨_, m4⟩
  have hQXY : Q ∣ X * Y := ⟨W, Subtype.ext (by
    simp only [Q, X, Y, W, Subalgebra.coe_mul]
    have := congrArg Subtype.val hw
    simp only [Subalgebra.coe_mul] at this
    rw [show ι d.a ^ K * (x : L) * (ι d.a ^ K * y) = ι d.a ^ K * ι d.a ^ K * (x * y) by ring,
      this]; ring)⟩
  obtain ⟨g₁, g₂, hg1, hg2, hg⟩ := exists_dvd_and_dvd_of_dvd_mul hQXY
  let incl := Subalgebra.inclusion d.adj_v_le
  refine ⟨K, incl g₁, incl g₂, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have := congrArg Subtype.val hg
    simp only [Q, Subalgebra.coe_mul] at this
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, incl,
      Subalgebra.coe_inclusion]
    exact this
  · have := map_dvd incl hg1
    convert this using 1
    apply Subtype.ext
    simp [incl, X]
  · have := map_dvd incl hg2
    convert this using 1
    apply Subtype.ext
    simp [incl, Y]

/-- **Lemma S, UFD step (Nagata).** -/
theorem ufd [UniqueFactorizationMonoid A] (hcop : ∀ p : A, Prime p → ¬ (p ∣ d.a ∧ p ∣ d.b))
    [hwf : WfDvdMonoid d.ring] : UniqueFactorizationMonoid d.ring := by
  obtain ⟨P, hP, hPa⟩ := UniqueFactorizationMonoid.exists_prime_factors d.a d.ha
  let f := algebraMap A d.ring
  have hP' : ∀ p ∈ P.map f, Prime p := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.mp hp
    exact d.prime_ring (hP p' hp') (hcop p' (hP p' hp'))
  have hc : Associated (P.map f).prod (f d.a) := by
    rw [Multiset.prod_hom]; exact hPa.map f
  exact
    { toWellFounded := hwf
      irreducible_iff_prime := fun {q} =>
        ⟨fun hq => irreducible_prime_of hP' hc (d.nagata_H) hq, Prime.irreducible⟩ }

end BezData

end Failing.Pid
