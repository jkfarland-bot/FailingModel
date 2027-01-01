module

public import Failing.PellStep
public import Failing.Order
public import Failing.Hybrid
public import Failing.Linear

@[expose] public section

/-!
# The Pell instance of existential induction fails in the library's models

Parts (2) and (3) of request LR-M1-a of seat M-1 of the v22A run (`lanes/M/M-1/MODELS.md`, §1),
in the form proved here.

* `mvPolynomial_pell_const`: in a polynomial ring `ℚ[X_i : i ∈ σ]` (any `σ`), every solution of
  `f² = 2g² + 1` is constant. Over `ℝ`, `f + √2 g` and `f - √2 g` multiply to `1`, so both are
  units of `ℝ[X_i]`, hence constants.
* **UFD rung.** For every skeleton `ι : ℚ[x⃗] → K` and every residue family `τ`, the ordered ring
  `ι(R_τ) ⊆ K` (isomorphic to `R_τ` by `ι`) satisfies both hypotheses of the `E₁`-induction
  instance `I_Pell` for the formula `PellPhi` of `Failing/PellStep.lean`, but not its conclusion
  (`ufdRung_IPell_fails`): `PellPhi x₀` fails, since every Pell solution of `R_τ` is a rational
  constant and `x₀` is infinite.
* **Residue and hybrid models, conditionally.** `PellDRational` is part (2) of the request
  (Pell solutions in the Bézout tower `D` are rational); it is NOT proved here. Under it,
  `I_Pell` fails in every subring of `ℝ*` inside `D` with an infinite element
  (`subring_D_IPell_fails_of`), in particular in `hybridModel S` for every `S`
  (`hybridModel_IPell_fails_of`).
-/

open MvPolynomial

namespace Failing.Pell

noncomputable section

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-! ### Pell solutions in a polynomial ring over `ℚ` are constant -/

section Poly

variable {σ : Type*}

lemma eq_C_of_map_eq_C {f : MvPolynomial σ ℚ} {a : ℝ}
    (h : MvPolynomial.map (algebraMap ℚ ℝ) f = C a) : f = C (f.coeff 0) := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [h, map_C]
  congr 1
  classical
  have := congrArg (fun p => p.coeff 0) h
  rw [coeff_map, coeff_zero_C] at this
  exact this.symm

/-- **Pell solutions in `ℚ[X_i]` are constant.** -/
theorem mvPolynomial_pell_const {f g : MvPolynomial σ ℚ} (h : f * f = 2 * g * g + 1) :
    ∃ q r : ℚ, f = C q ∧ g = C r := by
  set φ : MvPolynomial σ ℚ →+* MvPolynomial σ ℝ := MvPolynomial.map (algebraMap ℚ ℝ) with hφd
  set s : MvPolynomial σ ℝ := C (Real.sqrt 2) with hsd
  have hs : s * s = 2 := by
    rw [hsd, ← C_mul, Real.mul_self_sqrt (by norm_num)]; rfl
  have hφ : φ f * φ f = 2 * φ g * φ g + 1 := by
    have := congrArg φ h
    simpa only [map_mul, map_add, map_one, map_ofNat] using this
  have hu : (φ f + s * φ g) * (φ f - s * φ g) = 1 := by
    linear_combination hφ - (φ g * φ g) * hs
  have hu1 : IsUnit (φ f + s * φ g) := IsUnit.of_mul_eq_one _ hu
  have hu2 : IsUnit (φ f - s * φ g) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hu)
  obtain ⟨r1, -, hr1⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu1
  obtain ⟨r2, -, hr2⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu2
  have hf : φ f = C ((r1 + r2) / 2) := by
    have : φ f = C (1 / 2 : ℝ) * ((φ f + s * φ g) + (φ f - s * φ g)) := by
      rw [show (φ f + s * φ g) + (φ f - s * φ g) = C (2 : ℝ) * φ f by
        rw [show (C (2 : ℝ) : MvPolynomial σ ℝ) = 2 from map_ofNat C 2]; ring, ← mul_assoc,
        ← C_mul]
      norm_num
    rw [this, hr1, hr2, ← C_add, ← C_mul]; congr 1; ring
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  have hg : φ g = C ((r1 - r2) / (2 * Real.sqrt 2)) := by
    have : φ g = C (1 / (2 * Real.sqrt 2)) * ((φ f + s * φ g) - (φ f - s * φ g)) := by
      rw [show (φ f + s * φ g) - (φ f - s * φ g) = C (2 * Real.sqrt 2) * φ g by
        rw [hsd, C_mul, show (C (2 : ℝ) : MvPolynomial σ ℝ) = 2 from map_ofNat C 2]; ring,
        ← mul_assoc, ← C_mul]
      rw [one_div, inv_mul_cancel₀ (by positivity), C_1, one_mul]
    rw [this, hr1, hr2, ← C_sub, ← C_mul]; congr 1; ring
  exact ⟨_, _, eq_C_of_map_eq_C hf, eq_C_of_map_eq_C hg⟩

end Poly

/-! ### The UFD rung `R_τ` -/

section UFD

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : P →+* K}
  (τ : ∀ ℓ : Nat.Primes, ℕ → ℤ_[ℓ])

/-- The UFD rung as an ordered ring: the image of `R_τ` in the ordered field `K` (isomorphic to
`R_τ` when `ι` is injective, as it is for a skeleton). -/
def ufdRung (ι : P →+* K) : Subring K := (M τ).map ι

lemma ufdRung_discrete (S : Skeleton K ι) : ∀ z : ufdRung τ ι, ¬ (0 < z ∧ z < 1) := by
  intro z h
  obtain ⟨m, hm, hmz⟩ := Subring.mem_map.1 z.2
  apply discrete τ S hm
  rw [hmz]
  exact h

/-- The two hypotheses of `I_Pell` hold in the UFD rung (the Pell step). -/
theorem ufdRung_pell_hyps (S : Skeleton K ι) :
    PellPhi (0 : ufdRung τ ι) ∧ ∀ c : ufdRung τ ι, 0 ≤ c → PellPhi c → PellPhi (c + 1) :=
  pell_step (R := ufdRung τ ι) (ufdRung_discrete τ S)

/-- Every Pell solution of `R_τ`, read in `K`, is a rational number. -/
lemma ufdRung_pell_rat (S : Skeleton K ι) {x y : ufdRung τ ι} (h : x * x = 2 * y * y + 1) :
    ∃ q : ℚ, (x : K) = q := by
  obtain ⟨f, -, hf⟩ := Subring.mem_map.1 x.2
  obtain ⟨g, -, hg⟩ := Subring.mem_map.1 y.2
  have h' : ι (f * f) = ι (2 * g * g + 1) := by
    have := congrArg Subtype.val h
    simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_one] at this
    rw [map_mul, map_add, map_mul, map_mul, map_one, map_ofNat, hf, hg]
    rw [this]; rfl
  obtain ⟨q, r, rfl, -⟩ := mvPolynomial_pell_const (S.inj h')
  exact ⟨q, by rw [← hf, ι_ratCast q]⟩

/-- **`I_Pell` fails in the UFD rung**: `PellPhi x₀` is false. -/
theorem ufdRung_not_forall_pellPhi (S : Skeleton K ι) :
    ¬ ∀ c : ufdRung τ ι, 0 ≤ c → PellPhi c := by
  intro hall
  set c : ufdRung τ ι := ⟨ι (X 0), X 0, X_mem τ 0, rfl⟩
  have hc0 : (0 : ufdRung τ ι) ≤ c := by
    show (0 : K) ≤ ι (X 0)
    exact_mod_cast (S.x0_inf 0).le
  obtain ⟨x, y, -, -, -, hcx, hxy⟩ := hall c hc0
  obtain ⟨q, hq⟩ := ufdRung_pell_rat τ S hxy
  have hlt : ι (X 0) < (q : K) := by rw [← hq]; exact hcx
  have h1 := S.x0_inf ⌈q⌉₊
  have h2 : (q : K) ≤ (⌈q⌉₊ : K) := by exact_mod_cast Nat.le_ceil q
  linarith

/-- **The UFD rung is not a model of `IE₁`, through one explicit instance.** Both hypotheses of
`I_Pell` hold in `ι(R_τ)` and its conclusion fails. -/
theorem ufdRung_IPell_fails (S : Skeleton K ι) :
    (PellPhi (0 : ufdRung τ ι) ∧ ∀ c : ufdRung τ ι, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : ufdRung τ ι, 0 ≤ c → PellPhi c :=
  ⟨ufdRung_pell_hyps τ S, ufdRung_not_forall_pellPhi τ S⟩

end UFD

/-! ### Residue and hybrid models over the tower `D`, given part (2) -/

section Tower

open Failing.Pid Failing.Shep Failing.Skel Failing.FirstOrder Hyperreal

/-- **Part (2) of LR-M1-a, NOT proved here**: every Pell solution in the Bézout tower `D` is
rational. (Desk proof: `lanes/M/M-1/MODELS.md` §1 (c2), induction along `G n`; or Lemma F.) -/
def PellDRational : Prop :=
  ∀ x y : ℝ*, x ∈ D → y ∈ D → x * x = 2 * y * y + 1 → ∃ q : ℚ, x = q

/-- Given part (2): in any subring of `ℝ*` inside `D` with an infinite element, `PellPhi` fails
at that element. -/
theorem subring_D_not_forall_pellPhi_of (hD : PellDRational) (A : Subring ℝ*)
    (hA : ∀ x ∈ A, x ∈ D) (c : A) (hc : ∀ n : ℕ, (n : ℝ*) < c) :
    ¬ ∀ c : A, 0 ≤ c → PellPhi c := by
  intro hall
  have hc0 : (0 : A) ≤ c := by
    show (0 : ℝ*) ≤ c
    exact_mod_cast (hc 0).le
  obtain ⟨x, y, -, -, -, hcx, hxy⟩ := hall c hc0
  have hxy' : (x : ℝ*) * x = 2 * y * y + 1 := by
    have := congrArg Subtype.val hxy
    simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_one] at this
    rw [this]; rfl
  obtain ⟨q, hq⟩ := hD x y (hA _ x.2) (hA _ y.2) hxy'
  have hlt : (c : ℝ*) < q := by rw [← hq]; exact hcx
  have h1 := hc ⌈q⌉₊
  have h2 : (q : ℝ*) ≤ (⌈q⌉₊ : ℝ*) := by exact_mod_cast Nat.le_ceil q
  linarith

/-- The two hypotheses of `I_Pell` hold in every discrete subring of `ℝ*` (unconditional). -/
theorem subring_pell_hyps (A : Subring ℝ*) (hA : Discrete A) :
    PellPhi (0 : A) ∧ ∀ c : A, 0 ≤ c → PellPhi c → PellPhi (c + 1) :=
  pell_step (R := A) fun z hz => hA z z.2 hz

lemma residueModel_le_D (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) :
    ∀ x ∈ residueModel e, x ∈ D := by
  intro x hx
  obtain ⟨m, rfl⟩ := (mem_residueModel e).1 hx
  exact (m : D).2

/-- **`I_Pell` in every residue model with an infinite element, given part (2)**: hypotheses
true, conclusion false. -/
theorem residueModel_IPell_fails_of (hD : PellDRational) (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ])
    (c : residueModel e) (hc : ∀ n : ℕ, (n : ℝ*) < c) :
    (PellPhi (0 : residueModel e) ∧
      ∀ c : residueModel e, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : residueModel e, 0 ≤ c → PellPhi c :=
  ⟨subring_pell_hyps _ (discrete_residueModel e),
    subring_D_not_forall_pellPhi_of hD _ (residueModel_le_D e) c hc⟩

lemma omega_mem_DZ0 : (ω : ℝ*) ∈ DZ (G 0) :=
  Algebra.subset_adjoin (by rw [G_zero]; rfl)

/-- **`I_Pell` fails in `hybridModel S`, for every `S`, given part (2)**; the failure is at
`c = ω`. -/
theorem hybridModel_IPell_fails_of (hD : PellDRational) (S : Set ℝ*) :
    (PellPhi (0 : hybridModel S) ∧
      ∀ c : hybridModel S, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : hybridModel S, 0 ≤ c → PellPhi c :=
  residueModel_IPell_fails_of hD (hev S) (hybridOfDZ0 S omega_mem_DZ0)
    (fun n => by rw [coe_hybridOfDZ0]; exact natCast_lt_omega n)

/-- **`I_Pell` fails in the PID failing model `Mω`, given part (2).** -/
theorem Mω_IPell_fails_of (hD : PellDRational) :
    (PellPhi (0 : Mω) ∧ ∀ c : Mω, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : Mω, 0 ≤ c → PellPhi c := by
  obtain ⟨b, hb, -⟩ := early_bound 0
  exact residueModel_IPell_fails_of hD Failing.Pid.ev b
    (fun n => (natCast_lt_omega n).trans_le hb)

end Tower

end

end Failing.Pell
