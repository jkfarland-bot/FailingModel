module

public import Failing.Positive

@[expose] public section

/-!
# Ternary Goldbach in the standard model

The usual statement over natural numbers is equivalent to realization of the ordered-ring
sentence in `ℤ`. The positive side of independence follows by supplying the natural-number
theorem to the bridge. The two nonstandard PID constructions already suffice to show
independence for the eventual ternary sentence.
-/

open FirstOrder FirstOrder.Language Failing.Shep
open scoped FirstOrder

namespace Failing.FirstOrder

attribute [local instance] orderedRingStructure

/-- Ternary Goldbach in the form used by the formal proof over natural numbers. -/
def NatTernaryGoldbach : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

private theorem odd_natCast {n : ℕ} (h : Odd n) : Odd (n : ℤ) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨(k : ℤ), by exact_mod_cast hk⟩

private theorem odd_toNat {x : ℤ} (hx : 0 ≤ x) (h : Odd x) : Odd x.toNat := by
  obtain ⟨k, hk⟩ := h
  have hkn : 0 ≤ k := by omega
  refine ⟨k.toNat, ?_⟩
  have heq : (x.toNat : ℤ) = 2 * (k.toNat : ℤ) + 1 := by
    simpa only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hkn] using hk
  exact_mod_cast heq

/-- The standard integer structure satisfies the ternary sentence exactly when the usual
natural-number theorem holds. -/
theorem int_realize_ternaryGoldbach_iff : ℤ ⊨ ternaryGoldbach ↔ NatTernaryGoldbach := by
  rw [realize_ternaryGoldbach]
  constructor
  · intro h n hn hn5
    obtain ⟨p, q, r, hp0, hp, hq0, hq, hr0, hr, heq⟩ :=
      h (n : ℤ) (by exact_mod_cast hn5) (odd_natCast hn)
    have natPrime {a : ℤ} (ha : 0 < a) (hpa : Prime a) : a.toNat.Prime := by
      rw [show a.toNat = a.natAbs by omega]
      exact Int.prime_iff_natAbs_prime.mp hpa
    exact ⟨p.toNat, q.toNat, r.toNat, natPrime hp0 hp, natPrime hq0 hq, natPrime hr0 hr, by omega⟩
  · intro h x hx hodd
    have hx0 : 0 ≤ x := by omega
    obtain ⟨p, q, r, hp, hq, hr, heq⟩ := h x.toNat (odd_toNat hx0 hodd) (by omega)
    refine ⟨(p : ℤ), (q : ℤ), (r : ℤ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast hp.pos
    · exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    · exact_mod_cast hq.pos
    · exact Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    · exact_mod_cast hr.pos
    · exact Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
    · omega

/-- The standard model rules out semantic entailment of the negated ternary sentence once
the natural-number theorem is supplied. -/
theorem not_entails_not_ternaryGoldbach_of_nat (h : NatTernaryGoldbach) :
    ¬ (theoryT ⊨ᵇ ∼ternaryGoldbach) := by
  intro hneg
  let _ : ℤ ⊨ theoryT := int_model_T
  exact (Sentence.realize_not ℤ).mp (hneg.realize_sentence ℤ)
    (int_realize_ternaryGoldbach_iff.mpr h)

/-- The natural-number theorem supplies the positive side of ternary Goldbach's independence
in every sound proof calculus for the language. -/
theorem ternaryGoldbach_independent_of_nat (h : NatTernaryGoldbach)
    (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) :
    ¬ proves theoryT ternaryGoldbach ∧ ¬ proves theoryT (∼ternaryGoldbach) :=
  ⟨ternaryGoldbach_unprovable proves sound,
    not_provable_of_not_entails proves sound (not_entails_not_ternaryGoldbach_of_nat h)⟩

/-- The positive PID satisfies eventual ternary Goldbach by subtracting the prime `3`. -/
theorem positive_eventualTernaryGoldbach : positiveModel ⊨ eventualTernaryGoldbach := by
  obtain ⟨b, hb⟩ := (realize_eventualGoldbach positiveModel).1 positive_eventualGoldbach
  apply (realize_eventualTernaryGoldbach positiveModel).2
  refine ⟨b + 3, ?_⟩
  intro x hx hodd
  have heven : (2 : positiveModel) ∣ x - 3 := by
    obtain ⟨y, hy⟩ := hodd
    exact ⟨y - 1, by rw [hy]; ring⟩
  obtain ⟨p, q, hp, hpp, hq, hqp, hsum⟩ := hb (x - 3) (by linarith) heven
  have h3 : Prime (3 : positiveModel) := by
    simpa using positive_natCast_prime ⟨3, by decide⟩
  exact ⟨p, q, 3, hp, hpp, hq, hqp, by norm_num, h3, by linarith⟩

/-- Two nonstandard PIDs give independence of eventual ternary Goldbach in any sound calculus. -/
theorem eventualTernaryGoldbach_independent
    (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) :
    ¬ proves theoryT eventualTernaryGoldbach ∧ ¬ proves theoryT (∼eventualTernaryGoldbach) := by
  constructor
  · intro h
    let _ := pid_model_T
    exact pid_not_eventualTernaryGoldbach ((sound h).realize_sentence Mω)
  · intro h
    let _ := positive_model_T
    exact (Sentence.realize_not positiveModel).mp ((sound h).realize_sentence positiveModel)
      positive_eventualTernaryGoldbach

end Failing.FirstOrder
