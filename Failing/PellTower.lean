module

public import Failing.PellFails
public import Failing.Positive
public import Failing.Pattern

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Pell solutions in the Bézout tower are rational

Part (2) of request LR-M1-a of seat M-1 of the v22A run (`lanes/M/M-1/MODELS.md`, §1 (c2)):
every solution of `x² = 2y² + 1` with `x, y ∈ D = ℚ[⋃ G n]` is a pair of rational numbers
(`pell_D_rational`). This discharges the hypothesis `PellDRational` of `Failing/PellFails.lean`
(`pellDRational`), so the `E₁`-induction instance `I_Pell` (formula `PellPhi`) fails
unconditionally in every residue model with an infinite element, in particular in
`hybridModel S` for every `S`, in `Mω`, `positiveModel`, `patternModel` and `linearModel`.

Proof: induction along the levels `G n`.
* `poly_pell_natDegree`: over a field containing a square root of `2`, a polynomial solution of
  `P² = 2Q² + c` (`c ≠ 0` constant) is constant, since `(P + √2 Q)(P - √2 Q) = c` is a unit.
* `pell_adjoin_const`: if `t` is transcendental over `R ⊆ ℝ*` then every solution of
  `f² = 2g² + c` in `R[t]` lies in `R` (map `R[X]` into `ℝ*[X]`, where `√2` lives).
* step (i) (`pellRat_insert`): `ℚ[G ∪ {t}] = ℚ[G][t]` with `t` transcendental.
* step (ii) (`pellRat_bez`): `ℚ[G ∪ {u, v}] = A[u, v]` with `a u + b v = 1`; for a solution
  `(f, g)`, `bᵏ f, bᵏ g ∈ A[u]` solve `F² = 2G² + b²ᵏ`, so they lie in `A`; likewise
  `aᵐ f, aᵐ g ∈ A`; since `a, b` are relatively prime in the UFD `A`, `f, g ∈ A`.
-/

open Polynomial

namespace Failing.Pell

noncomputable section

/-! ### Polynomial Pell equations -/

/-- Over a field with `s² = 2`, a polynomial solution of `P² = 2Q² + c` with `c ≠ 0` is
constant. -/
theorem poly_pell_natDegree {K : Type*} [Field K] {s : K} (hs : s * s = 2) (h2 : (2 : K) ≠ 0)
    {P Q : K[X]} {c : K} (hc : c ≠ 0) (h : P * P = 2 * Q * Q + C c) :
    P.natDegree = 0 ∧ Q.natDegree = 0 := by
  have hC2 : (C s * C s : K[X]) = 2 := by rw [← C_mul, hs]; exact map_ofNat C 2
  have hu : (P + C s * Q) * (P - C s * Q) = C c := by
    linear_combination h - (Q * Q) * hC2
  have hcU : IsUnit (C c : K[X]) := isUnit_C.2 (isUnit_iff_ne_zero.2 hc)
  rw [← hu] at hcU
  have d1 := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_left hcU)
  have d2 := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right hcU)
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h2
    rw [← hs, mul_zero]
  have hP : P = C (2⁻¹ : K) * ((P + C s * Q) + (P - C s * Q)) := by
    have h3 : C (2⁻¹ : K) * 2 = (1 : K[X]) := by
      rw [← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ h2, C_1]
    linear_combination (-P) * h3
  have hQ : Q = C ((2 * s)⁻¹ : K) * ((P + C s * Q) - (P - C s * Q)) := by
    have h3 : C ((2 * s)⁻¹ : K) * (2 * C s) = (1 : K[X]) := by
      rw [← map_ofNat C 2, ← C_mul, ← C_mul, inv_mul_cancel₀ (mul_ne_zero h2 hs0), C_1]
    linear_combination (-Q) * h3
  constructor
  · have := (natDegree_C_mul_le (2⁻¹ : K) _).trans
      (natDegree_add_le (P + C s * Q) (P - C s * Q))
    rw [← hP, d1, d2] at this
    omega
  · have := (natDegree_C_mul_le ((2 * s)⁻¹ : K) _).trans
      (natDegree_sub_le (P + C s * Q) (P - C s * Q))
    rw [← hQ, d1, d2] at this
    omega

/-- The same over a ring that embeds into such a field. -/
theorem poly_pell_natDegree_of_map {A K : Type*} [CommRing A] [Field K] (φ : A →+* K)
    (hφ : Function.Injective φ) {s : K} (hs : s * s = 2) (h2 : (2 : K) ≠ 0)
    {P Q : A[X]} {c : A} (hc : c ≠ 0) (h : P * P = 2 * Q * Q + C c) :
    P.natDegree = 0 ∧ Q.natDegree = 0 := by
  have h' : P.map φ * P.map φ = 2 * Q.map φ * Q.map φ + C (φ c) := by
    have := congrArg (Polynomial.map φ) h
    simpa [Polynomial.map_mul, Polynomial.map_add] using this
  have hc' : φ c ≠ 0 := fun h0 => hc (hφ (by rw [h0, map_zero]))
  have := poly_pell_natDegree hs h2 hc' h'
  rwa [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ] at this

/-- **Pell in a simple transcendental extension inside `ℝ*`.** If `t` is transcendental over
`R` (embedded in `ℝ*`), every solution of `f² = 2g² + c` (`0 ≠ c ∈ R`) in `R[t]` lies in `R`. -/
theorem pell_adjoin_const {R : Type*} [CommRing R] [Algebra R ℝ*]
    (hR : Function.Injective (algebraMap R ℝ*)) {t : ℝ*} (ht : Transcendental R t)
    {f g : ℝ*} {c : R} (hf : f ∈ Algebra.adjoin R {t}) (hg : g ∈ Algebra.adjoin R {t})
    (hc : c ≠ 0) (h : f * f = 2 * g * g + algebraMap R ℝ* c) :
    ∃ f' g' : R, f = algebraMap R ℝ* f' ∧ g = algebraMap R ℝ* g' := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf hg
  obtain ⟨P, rfl⟩ := hf
  obtain ⟨Q, rfl⟩ := hg
  change aeval t P * aeval t P = 2 * aeval t Q * aeval t Q + algebraMap R ℝ* c at h
  have hPQ : P * P = 2 * Q * Q + C c := by
    apply transcendental_iff_injective.mp ht
    simp only [map_mul, map_add, map_ofNat, aeval_C]
    exact h
  have hs : ((Real.sqrt 2 : ℝ) : ℝ*) * ((Real.sqrt 2 : ℝ) : ℝ*) = 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast this
  obtain ⟨d1, d2⟩ := poly_pell_natDegree_of_map (algebraMap R ℝ*) hR hs two_ne_zero hc hPQ
  refine ⟨P.coeff 0, Q.coeff 0, ?_, ?_⟩
  · change aeval t P = _
    conv_lhs => rw [eq_C_of_natDegree_eq_zero d1]
    rw [aeval_C]
  · change aeval t Q = _
    conv_lhs => rw [eq_C_of_natDegree_eq_zero d2]
    rw [aeval_C]

/-! ### The levels of the tower -/

open Failing.Pid Failing.Skel Hyperreal

/-- Pell solutions with both coordinates in `ℚ[H]` are pairs of rationals. -/
def PellRat (H : Set ℝ*) : Prop :=
  ∀ f g : ℝ*, f ∈ DQ H → g ∈ DQ H → f * f = 2 * g * g + 1 → ∃ q r : ℚ, f = q ∧ g = r

lemma pell_adjoin_mem {A : Subalgebra ℚ ℝ*} {t : ℝ*} (ht : Transcendental A t) {f g c : ℝ*}
    (hf : f ∈ Algebra.adjoin A {t}) (hg : g ∈ Algebra.adjoin A {t}) (hc : c ∈ A) (hc0 : c ≠ 0)
    (h : f * f = 2 * g * g + c) : f ∈ A ∧ g ∈ A := by
  obtain ⟨f', g', rfl, rfl⟩ := pell_adjoin_const (R := A) (c := ⟨c, hc⟩)
    (fun x y hxy => Subtype.ext hxy) ht hf hg (fun h0 => hc0 (congrArg Subtype.val h0)) h
  exact ⟨f'.2, g'.2⟩

/-- In a UFD `A ⊆ ℝ*`: if `bᵏ x ∈ A` and `aᵐ x ∈ A` with `a, b` relatively prime, `b ≠ 0`, then
`x ∈ A` (`A[1/a] ∩ A[1/b] = A`). -/
lemma mem_of_pow_mul_mem {A : Subalgebra ℚ ℝ*} [UniqueFactorizationMonoid A] {a b : A}
    (hrel : IsRelPrime a b) (hb : (b : ℝ*) ≠ 0) {x : ℝ*} {k m : ℕ}
    (h1 : (b : ℝ*) ^ k * x ∈ A) (h2 : (a : ℝ*) ^ m * x ∈ A) : x ∈ A := by
  have e : a ^ m * (⟨_, h1⟩ : A) = b ^ k * (⟨_, h2⟩ : A) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    ring
  have hd : b ^ k ∣ a ^ m * (⟨_, h1⟩ : A) := ⟨_, e⟩
  have hr : IsRelPrime (b ^ k) (a ^ m) := hrel.symm.pow
  obtain ⟨w, hw⟩ := hr.dvd_of_dvd_mul_left hd
  have hw' : (b : ℝ*) ^ k * x = (b : ℝ*) ^ k * w := by
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow] using congrArg Subtype.val hw
  rw [mul_left_cancel₀ (pow_ne_zero k hb) hw']
  exact w.2

/-- Base level `G 0 = {ω}`: `ℚ[ω]` is a polynomial ring. -/
theorem pellRat_zero : PellRat (G 0) := by
  rw [G_zero]
  obtain ⟨-, -, hind⟩ := inv_all 0
  have hω : Transcendental ℚ ω := by
    have := hind.transcendental ⟨0, by simp⟩
    simpa [xx_zero] using this
  intro f g hf hg h
  obtain ⟨f', g', rfl, rfl⟩ := pell_adjoin_const (R := ℚ) (c := 1)
    (algebraMap ℚ ℝ*).injective hω hf hg one_ne_zero (by rw [map_one]; exact h)
  exact ⟨f', g', by simp, by simp⟩

/-- Step (i): adjoining one `GoodExt` element keeps Pell solutions rational. -/
theorem pellRat_insert {H : Set ℝ*} {t : ℝ*} (hg : GoodExt (DQ H) (RQ H) t) (ih : PellRat H) :
    PellRat (insert t H) := by
  have htQ : Transcendental (DQ H) t := transcendental_of_good (s := H) (dq_le_rq H) hg
  have cQ : ∀ x, x ∈ DQ (insert t H) ↔ x ∈ Algebra.adjoin (DQ H) {t} := by
    intro x; rw [DQ, Set.insert_eq, Set.union_comm]; exact mem_adjoin_union_iff _ _ x
  intro f g hf hg' h
  obtain ⟨hfA, hgA⟩ := pell_adjoin_mem htQ ((cQ f).1 hf) ((cQ g).1 hg') (one_mem _)
    one_ne_zero h
  exact ih f g hfA hgA h

/-- Step (ii): adjoining a Bézout pair keeps Pell solutions rational. -/
theorem pellRat_bez {H : Set ℝ*} (hG : LInv H) (a b : DZ H)
    (ha0 : (a : ℝ*) ≠ 0) (hb0 : (b : ℝ*) ≠ 0)
    (hrel : IsRelPrime (⟨a, dz_le_dq H _ a.2⟩ : DQ H) ⟨b, dz_le_dq H _ b.2⟩)
    (hnc : ¬ IsCoprime (⟨a, dz_le_dq H _ a.2⟩ : DQ H) ⟨b, dz_le_dq H _ b.2⟩)
    (ih : PellRat H) :
    PellRat (insert (bezU (dlt (RQ H)) b) (insert (bezV (dlt (RQ H)) a b) H)) := by
  set θ := dlt (RQ H)
  set aQ : DQ H := ⟨a, dz_le_dq H _ a.2⟩
  set bQ : DQ H := ⟨b, dz_le_dq H _ b.2⟩
  set u := bezU θ b
  set v := bezV θ a b
  have := hG.ufd
  obtain ⟨hθ0, hθ1, hθ⟩ := dlt_spec (RQ H) (rq_countable hG.fin)
  have hAR := dq_le_rq H
  have hbQ0 : bQ ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
  have haQ0 : aQ ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hbinf : ¬ Bdd (b : ℝ*) := not_bdd_of_not_coprime hG.finRat hbQ0 hnc
  have hb1 : 1 ≤ |(b : ℝ*)| := by
    by_contra h; push Not at h
    exact hbinf (bdd_of_abs_le (bdd_rat 1) (by simpa using h.le))
  have hg : GoodExt (DQ H) (RQ H) (0 + (θ : ℝ*) * b) :=
    step (DQ H) (RQ H) hAR hG.finRat hG.tame hθ0 hθ1 hθ (RQ H).zero_mem
      (hAR _ (dz_le_dq H _ b.2)) hb1 (Or.inl hbinf)
  rw [zero_add] at hg
  have huQ : Transcendental (DQ H) u := transcendental_of_good (s := H) hAR hg
  have hrel' : (a : ℝ*) * u + (b : ℝ*) * v = 1 := by
    simp only [u, v, bezU, bezV]; field_simp; ring
  let dQ : BezData (DQ H) ℝ* := BezData.mk' haQ0 hbQ0 (u := u) (v := v) hrel' huQ
  have cQ : ∀ x, x ∈ DQ (insert u (insert v H)) ↔ x ∈ dQ.ring := by
    intro x
    rw [DQ, show insert u (insert v H) = H ∪ {u, v} by ext; simp]
    exact mem_adjoin_union_iff _ _ x
  intro f g hf hg' h
  have hfB := (cQ f).1 hf
  have hgB := (cQ g).1 hg'
  -- the `b` side: `bᴷ f, bᴷ g ∈ A[u]`
  obtain ⟨k1, hk1⟩ := dQ.absorb_ring' f hfB
  obtain ⟨k2, hk2⟩ := dQ.absorb_ring' g hgB
  have hbm : (b : ℝ*) ∈ Algebra.adjoin (DQ H) {u} := Subalgebra.algebraMap_mem _ bQ
  have hf1 : (b : ℝ*) ^ (k1 + k2) * f ∈ Algebra.adjoin (DQ H) {u} :=
    absorb_mono hbm hk1 (Nat.le_add_right k1 k2)
  have hg1 : (b : ℝ*) ^ (k1 + k2) * g ∈ Algebra.adjoin (DQ H) {u} :=
    absorb_mono hbm hk2 (Nat.le_add_left k2 k1)
  have hbA : (b : ℝ*) ∈ DQ H := dz_le_dq H _ b.2
  obtain ⟨hfb, hgb⟩ := pell_adjoin_mem (c := (b : ℝ*) ^ ((k1 + k2) + (k1 + k2))) dQ.hu hf1 hg1
    (pow_mem hbA _) (pow_ne_zero _ hb0)
    (by linear_combination ((b : ℝ*) ^ ((k1 + k2) + (k1 + k2))) * h)
  -- the `a` side: `aᴹ f, aᴹ g ∈ A[v]`
  obtain ⟨m1, hm1⟩ := dQ.absorb_ring f hfB
  obtain ⟨m2, hm2⟩ := dQ.absorb_ring g hgB
  have ham : (a : ℝ*) ∈ Algebra.adjoin (DQ H) {v} := Subalgebra.algebraMap_mem _ aQ
  have hf2 : (a : ℝ*) ^ (m1 + m2) * f ∈ Algebra.adjoin (DQ H) {v} :=
    absorb_mono ham hm1 (Nat.le_add_right m1 m2)
  have hg2 : (a : ℝ*) ^ (m1 + m2) * g ∈ Algebra.adjoin (DQ H) {v} :=
    absorb_mono ham hm2 (Nat.le_add_left m2 m1)
  have haA : (a : ℝ*) ∈ DQ H := dz_le_dq H _ a.2
  obtain ⟨hfa, hga⟩ := pell_adjoin_mem (c := (a : ℝ*) ^ ((m1 + m2) + (m1 + m2))) dQ.hv hf2 hg2
    (pow_mem haA _) (pow_ne_zero _ ha0)
    (by linear_combination ((a : ℝ*) ^ ((m1 + m2) + (m1 + m2))) * h)
  -- `A[1/a] ∩ A[1/b] = A`
  have hfA : f ∈ DQ H := mem_of_pow_mul_mem (a := aQ) (b := bQ) hrel hb0 hfb hfa
  have hgA : g ∈ DQ H := mem_of_pow_mul_mem (a := aQ) (b := bQ) hrel hb0 hgb hga
  exact ih f g hfA hgA h

/-- One level up the tower. -/
theorem pellRat_succ (n : ℕ) (ih : PellRat (G n)) : PellRat (G (n + 1)) := by
  have h := linv_all n
  have hm : G (n / 2).unpair.1 ⊆ G n := G_mono (lvl_le n)
  obtain ⟨hδ0, hδ1, hδ⟩ := dlt_spec (RQ (G n)) (rq_countable h.fin)
  rw [G_succ]
  simp only [nextG]
  split_ifs with hpar hfar hsplit hbez
  · have hta : tgt n (G (n / 2).unpair.1) ∈ RQ (G n) := by
      have hc : (RQ (G (n / 2).unpair.1) : Set ℝ*).Countable :=
        rq_countable ((h.fin).subset hm)
      exact rq_mono hm _ (enum_mem _ hc _)
    have hg := step (DQ (G n)) (RQ (G n)) (dq_le_rq _) h.finRat h.tame hδ0 hδ1 hδ hta
      (RQ (G n)).one_mem (by simp) (Or.inr ⟨rfl, hfar⟩)
    exact pellRat_insert hg ih
  · exact pellRat_insert (splitGen_good ⟨hpar, hsplit⟩) ih
  · exact ih
  · obtain ⟨ha, hb, -, -, -, ha0, hb0, -, hrel, hnc⟩ :=
      hbez.choose_spec.choose_spec.choose_spec
    exact pellRat_bez h ⟨_, ha⟩ ⟨_, hb⟩ ha0 hb0 hrel hnc ih
  · exact ih

/-- Every level of the tower. -/
theorem pellRat_all : ∀ n, PellRat (G n)
  | 0 => pellRat_zero
  | n + 1 => pellRat_succ n (pellRat_all n)

/-- **Part (2) of LR-M1-a.** Every solution of `x² = 2y² + 1` in the Bézout tower `D` is a pair of
rational numbers. -/
theorem pell_D_rational {x y : ℝ*} (hx : x ∈ D) (hy : y ∈ D) (h : x * x = 2 * y * y + 1) :
    ∃ q r : ℚ, x = q ∧ y = r := by
  obtain ⟨n, hxn, hyn⟩ := two_levels hx hy
  exact pellRat_all n x y hxn hyn h

/-- The hypothesis `PellDRational` of `Failing/PellFails.lean` holds. -/
theorem pellDRational : PellDRational := fun x y hx hy h => by
  obtain ⟨q, -, hq, -⟩ := pell_D_rational hx hy h
  exact ⟨q, hq⟩

/-! ### `I_Pell` fails in the residue, hybrid and PID models (unconditional) -/

open Failing.Shep Failing.FirstOrder

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- Every residue model over the tower whose residue maps satisfy `StarR` (all models of the
library) contains an infinite element: the integer part of `ω`. -/
lemma residueModel_exists_infinite (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) (he : FailingR.StarR e) :
    ∃ c : residueModel e, ∀ n : ℕ, (n : ℝ*) < c := by
  have hωD : (ω : ℝ*) ∈ D := mem_D_of_G (n := 0) (by rw [G_zero]; rfl)
  obtain ⟨m, h1, h2⟩ := integer_part_residue e he (D_le_KD hωD)
  refine ⟨⟨_, (mem_residueModel e).2 ⟨m, rfl⟩⟩, fun n => ?_⟩
  show (n : ℝ*) < ((m : D) : ℝ*)
  have := natCast_lt_omega (n + 1)
  push_cast at this
  linarith

/-- **`I_Pell` fails in every residue model with `StarR` residues** (unconditional): both
hypotheses of the `E₁`-induction instance hold, its conclusion fails. -/
theorem residueModel_IPell_fails (e : ∀ ℓ : Nat.Primes, D →+* ℚ_[ℓ]) (he : FailingR.StarR e) :
    (PellPhi (0 : residueModel e) ∧
      ∀ c : residueModel e, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : residueModel e, 0 ≤ c → PellPhi c := by
  obtain ⟨c, hc⟩ := residueModel_exists_infinite e he
  exact residueModel_IPell_fails_of pellDRational e c hc

/-- **`I_Pell` fails in `hybridModel S` for every `S`** (unconditional; at `c = ω`). So no hybrid
model (Bertrand, Dirichlet, Dickson, ternary-Goldbach stages) is a model of `IE₁`. -/
theorem hybridModel_IPell_fails (S : Set ℝ*) :
    (PellPhi (0 : hybridModel S) ∧
      ∀ c : hybridModel S, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : hybridModel S, 0 ≤ c → PellPhi c :=
  hybridModel_IPell_fails_of pellDRational S

/-- **`I_Pell` fails in the PID failing model `Mω`** (unconditional). -/
theorem Mω_IPell_fails :
    (PellPhi (0 : Mω) ∧ ∀ c : Mω, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : Mω, 0 ≤ c → PellPhi c :=
  Mω_IPell_fails_of pellDRational

/-- **`I_Pell` fails in the positive model** (unconditional). -/
theorem positiveModel_IPell_fails :
    (PellPhi (0 : positiveModel) ∧
      ∀ c : positiveModel, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : positiveModel, 0 ≤ c → PellPhi c :=
  residueModel_IPell_fails positiveEv positiveStar

/-- **`I_Pell` fails in every linear-pattern model** (unconditional). -/
theorem linearModel_IPell_fails (Ψ : List (ℕ × ℤ)) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) :
    (PellPhi (0 : linearModel Ψ β) ∧
      ∀ c : linearModel Ψ β, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : linearModel Ψ β, 0 ≤ c → PellPhi c :=
  residueModel_IPell_fails (linearEv Ψ β) (linearStar Ψ β)

/-- **`I_Pell` fails in every prime-pattern model** (unconditional). -/
theorem patternModel_IPell_fails (H : List ℕ) (β : ∀ ℓ : Nat.Primes, ZMod (ℓ : ℕ)) :
    (PellPhi (0 : patternModel H β) ∧
      ∀ c : patternModel H β, 0 ≤ c → PellPhi c → PellPhi (c + 1)) ∧
      ¬ ∀ c : patternModel H β, 0 ≤ c → PellPhi c :=
  residueModel_IPell_fails (patternEv H β) (patternStar H β)

end

end Failing.Pell
