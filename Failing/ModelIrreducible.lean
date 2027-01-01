module

public import Failing.Model

@[expose] public section

/-!
# Irreducible elements of `R_τ` are prime (v22A BP-10 s.3(E))

Under hypothesis `(*)` (`Star τ`) every irreducible element of the model `M τ = R_τ` is a ring prime
of `M τ` (`irreducible_prime`), so `Irreducible ↔ Prime` in `M τ` (`irreducible_iff_prime`).

Proof (BP-10 s.3(E), shortened). A non-zero non-unit `A` of `M` has a prime divisor in `M`
(`exists_prime_dvd`): if `A` is a constant it is an integer `z ≠ ±1` (`rat_mem_iff_int`) and a
standard prime `p ∣ z` is prime in `M` (`std_prime`) with cofactor `z / p ∈ ℤ ⊆ M`; otherwise `A`
has an irreducible factor `f` in the UFD `P = ℚ[x⃗]`, a rational multiple `u = q f` is unit-valued
(`exists_unitVal`, needs `Star`) and prime in `M` (`unitVal_prime`), and the cofactor `A / u` has
the same `ℓ`-adic norms as `A`, so it lies in `M`. An irreducible `A = π k` with `π` prime forces
`k` to be a unit, so `A` is associated to `π` and prime.
-/

open MvPolynomial

namespace Failing

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

variable {τ : ∀ ℓ : Nat.Primes, ℕ → ℤ_[ℓ]}

/-- Under `(*)`, every non-zero non-unit of `M τ` is divisible in `M τ` by a ring prime of `M τ`. -/
theorem exists_prime_dvd (hS : Star τ) {A : M τ} (hA0 : A ≠ 0) (hAu : ¬ IsUnit A) :
    ∃ π : M τ, Prime π ∧ π ∣ A := by
  have hA0' : A.1 ≠ 0 := fun h => hA0 (Subtype.ext h)
  by_cases hU : IsUnit A.1
  · obtain ⟨q, -, hq⟩ := (isUnit_P).mp hU
    have hqM : C q ∈ M τ := by rw [← hq]; exact A.2
    obtain ⟨z, rfl⟩ := (rat_mem_iff_int τ q).mp hqM
    have hz1 : z.natAbs ≠ 1 := by
      intro h1
      apply hAu
      rcases Int.natAbs_eq_iff.mp h1 with h | h
      · have : A = 1 := Subtype.ext (by rw [hq, h]; simp)
        rw [this]; exact isUnit_one
      · have : A = -1 := Subtype.ext (by rw [hq, h]; simp)
        rw [this]; exact isUnit_one.neg
    obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd hz1
    obtain ⟨w, hw⟩ : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hpz
    refine ⟨⟨(p : ℕ), natPrime_mem τ ⟨p, hp⟩⟩, std_prime τ ⟨p, hp⟩,
      ⟨⟨C (w : ℚ), intC_mem τ w⟩, Subtype.ext ?_⟩⟩
    simp only [Subring.coe_mul]
    rw [hq, hw, natCast_P]
    push_cast
    rw [map_mul]
  · obtain ⟨f, hf, g, hg⟩ := WfDvdMonoid.exists_irreducible_factor hU hA0'
    obtain ⟨q, hq0, hu⟩ := exists_unitVal τ hS hf.ne_zero
    have hirr : Irreducible (C q * f) :=
      (irreducible_isUnit_mul (isUnit_iff_ne_zero.mpr hq0 |>.map C)).mpr hf
    have hAk : A.1 = C q * f * (C q⁻¹ * g) := by
      rw [hg, show C q * f * (C q⁻¹ * g) = C (q * q⁻¹) * (f * g) by rw [map_mul]; ring,
        mul_inv_cancel₀ hq0, map_one, one_mul]
    have hkM : C q⁻¹ * g ∈ M τ := by
      intro ℓ
      have h := A.2 ℓ
      rwa [hAk, map_mul, norm_mul, hu ℓ, one_mul] at h
    exact ⟨⟨C q * f, fun ℓ => (hu ℓ).le⟩, unitVal_prime τ hu hirr,
      ⟨⟨C q⁻¹ * g, hkM⟩, Subtype.ext hAk⟩⟩

/-- **Irreducible elements of `R_τ` are prime** (`Star τ`; BP-10 s.3(E), the UFD step of SK-D4's
Theorem S3-1). -/
theorem irreducible_prime (hS : Star τ) {A : M τ} (h : Irreducible A) : Prime A := by
  obtain ⟨π, hπ, k, hk⟩ := exists_prime_dvd hS h.ne_zero h.not_isUnit
  rcases h.isUnit_or_isUnit hk with h1 | h1
  · exact absurd h1 hπ.not_isUnit
  · exact Associated.prime ⟨h1.unit, hk.symm⟩ hπ

/-- In `R_τ` (with `Star τ`) irreducible and prime elements coincide. -/
theorem irreducible_iff_prime (hS : Star τ) {A : M τ} : Irreducible A ↔ Prime A :=
  ⟨irreducible_prime hS, Prime.irreducible⟩

end Failing
