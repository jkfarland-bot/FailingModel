module

public import Failing.Pid.Nagata
public import Failing.Pid.Order
public import Failing.Skel.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# One level of the Bézout tower (B5 Lemmas S and Z, per step)

A level is a finite set `G ⊆ ℝ*` of generators. `DQ G = ℚ[G]`, `DZ G = ℤ[G]`,
`RQ G` = the relative algebraic closure of `ℚ(G)` in `ℝ*`. The invariant `LInv G` says:
`G` finite, `ω ∈ G`, finite elements of `DQ G` are rational, `RQ G` is tame, `DQ G` is a UFD,
and every rational prime `ℓ` is prime in `DZ G`.

Two steps preserve it:
* `linv_insert`: adjoin `t` with `GoodExt (DQ G) (RQ G) t` (step (i));
* `linv_bez`: adjoin `u = θ b`, `v = (1 - u a)/b` for `a, b ∈ DZ G` jointly primitive, relatively prime
  and not comaximal in `DQ G` (step (ii)).
Each step also keeps the primes of `DQ G` prime and satisfies `DZ G ∩ ℓ·DZ G' = ℓ·DZ G`.
-/

namespace Failing.Pid

open Polynomial Failing.Skel Hyperreal

noncomputable section

def DQ (G : Set ℝ*) : Subalgebra ℚ ℝ* := Algebra.adjoin ℚ G
def DZ (G : Set ℝ*) : Subalgebra ℤ ℝ* := Algebra.adjoin ℤ G
def FQ (G : Set ℝ*) : Subfield ℝ* := Subfield.closure G
def RQ (G : Set ℝ*) : Subfield ℝ* := (algebraicClosure (FQ G) ℝ*).toSubfield

/-! ### Transport between subalgebras with the same carrier -/

section Carrier

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ ℝ*] [Algebra R₂ ℝ*]

def carrierEquiv (S : Subalgebra R₁ ℝ*) (T : Subalgebra R₂ ℝ*) (h : ∀ x, x ∈ S ↔ x ∈ T) :
    S ≃* T where
  toFun x := ⟨x, (h x).1 x.2⟩
  invFun x := ⟨x, (h x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma ufd_congr {S : Subalgebra R₁ ℝ*} {T : Subalgebra R₂ ℝ*} (h : ∀ x, x ∈ S ↔ x ∈ T)
    (hT : UniqueFactorizationMonoid T) : UniqueFactorizationMonoid S :=
  (carrierEquiv S T h).symm.uniqueFactorizationMonoid hT

lemma prime_congr {S : Subalgebra R₁ ℝ*} {T : Subalgebra R₂ ℝ*} (h : ∀ x, x ∈ S ↔ x ∈ T)
    {s : ℝ*} (hs : s ∈ S) (hs' : s ∈ T) (hp : Prime (⟨s, hs'⟩ : T)) : Prime (⟨s, hs⟩ : S) := by
  have := (MulEquiv.prime_iff (carrierEquiv S T h).symm (p := ⟨s, hs'⟩)).mpr hp
  exact this

/-- Transcendence descends to a smaller subalgebra. -/
lemma transc_of_le {S : Subalgebra R₁ ℝ*} {T : Subalgebra R₂ ℝ*} (hST : ∀ x ∈ S, x ∈ T)
    {t : ℝ*} (h : Transcendental T t) : Transcendental S t := by
  rintro ⟨p, hp0, hpt⟩
  apply h
  let f : S →+* T :=
    { toFun := fun x => ⟨x, hST x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y hxy; apply Subtype.ext; exact congrArg (fun z : T => (z : ℝ*)) hxy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hpt

end Carrier

lemma mem_adjoin_union_iff {R : Type*} [CommRing R] [Algebra R ℝ*] (s t : Set ℝ*) (x : ℝ*) :
    x ∈ Algebra.adjoin R (s ∪ t) ↔ x ∈ Algebra.adjoin (Algebra.adjoin R s) t := by
  rw [Algebra.adjoin_union_eq_adjoin_adjoin]; rfl

/-! ### Basic facts about a level -/

lemma dz_le_dq (G : Set ℝ*) : ∀ x ∈ DZ G, x ∈ DQ G := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r => rw [eq_intCast]; exact intCast_mem _ r
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

lemma dq_le_fq (G : Set ℝ*) : ∀ y ∈ DQ G, y ∈ FQ G := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact Subfield.subset_closure hz
  | algebraMap q => rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

lemma fq_le_rq (G : Set ℝ*) : ∀ y ∈ FQ G, y ∈ RQ G := fun y hy =>
  (algebraicClosure (FQ G) ℝ*).algebraMap_mem ⟨y, hy⟩

lemma dq_le_rq (G : Set ℝ*) : ∀ y ∈ DQ G, y ∈ RQ G := fun y hy => fq_le_rq G y (dq_le_fq G y hy)

lemma mem_rq {G : Set ℝ*} {y : ℝ*} : y ∈ RQ G ↔ IsAlgebraic (FQ G) y := mem_algebraicClosure_iff

lemma mem_rq_of_algOver {G : Set ℝ*} {y : ℝ*} (h : AlgOver (RQ G) y) : y ∈ RQ G := by
  have h1 : IsAlgebraic (algebraicClosure (FQ G) ℝ*) y :=
    isAlgebraic_of_algOver_if (algebraicClosure (FQ G) ℝ*) h
  have h2 : IsAlgebraic (FQ G) y := by
    haveI : Algebra.IsAlgebraic (FQ G) (algebraicClosure (FQ G) ℝ*) :=
      algebraicClosure.isAlgebraic _ _
    exact h1.restrictScalars _
  exact mem_rq.2 h2

lemma rq_mono {G H : Set ℝ*} (h : G ⊆ H) : ∀ y ∈ RQ G, y ∈ RQ H := by
  intro y hy
  apply mem_rq_of_algOver
  obtain ⟨P, hP0, hPc, hPy⟩ := algOver_of_isAlgebraic (mem_rq.1 hy)
  exact ⟨P, hP0, fun i => fq_le_rq H _ (Subfield.closure_mono h (hPc i)), hPy⟩

lemma dq_mono {G H : Set ℝ*} (h : G ⊆ H) : DQ G ≤ DQ H := Algebra.adjoin_mono h
lemma dz_mono {G H : Set ℝ*} (h : G ⊆ H) : DZ G ≤ DZ H := Algebra.adjoin_mono h

lemma fq_countable {G : Set ℝ*} (hG : G.Finite) : (FQ G : Set ℝ*).Countable := by
  have h := Subfield.cardinalMk_closure_le_max G
  have : Cardinal.mk G ≤ Cardinal.aleph0 := hG.countable.le_aleph0
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  exact h.trans (max_le this le_rfl)

set_option synthInstance.maxHeartbeats 200000 in
lemma rq_countable {G : Set ℝ*} (hG : G.Finite) : (RQ G : Set ℝ*).Countable := by
  haveI : Countable (FQ G) := (fq_countable hG).to_subtype
  haveI : Algebra.IsAlgebraic (FQ G) (algebraicClosure (FQ G) ℝ*) :=
    algebraicClosure.isAlgebraic _ _
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (FQ G) (algebraicClosure (FQ G) ℝ*)
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  exact h.trans (max_le Cardinal.mk_le_aleph0 le_rfl)

lemma dq_noetherian {G : Set ℝ*} (hG : G.Finite) : IsNoetherianRing (DQ G) := by
  have : Algebra.FiniteType ℚ (DQ G) := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨hG.toFinset, by simp [DQ]⟩
  exact Algebra.FiniteType.isNoetherianRing ℚ (DQ G)

lemma dz_noetherian {G : Set ℝ*} (hG : G.Finite) : IsNoetherianRing (DZ G) := by
  have : Algebra.FiniteType ℤ (DZ G) := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨hG.toFinset, by simp [DZ]⟩
  exact Algebra.FiniteType.isNoetherianRing ℤ (DZ G)

lemma tame_rq_of {G : Set ℝ*} {R : Subfield ℝ*} {A : Subalgebra ℚ ℝ*} {t : ℝ*} (hR : TameField R)
    (hg : GoodExt A R t) (hsub : ∀ y ∈ FQ G, y ∈ Subfield.closure ((R : Set ℝ*) ∪ {t})) :
    TameField (RQ G) := by
  have hF : TameField (FQ G) := fun y hy => tame_adjoin hR hg y (hsub y hy)
  intro y hy
  exact alg_tame (FQ G) hF (mem_rq.1 hy)

/-! ### The level invariant -/

structure LInv (G : Set ℝ*) : Prop where
  fin : G.Finite
  omega_mem : ω ∈ G
  finRat : FinRat (DQ G)
  tame : TameField (RQ G)
  ufd : UniqueFactorizationMonoid (DQ G)
  ell : ∀ ℓ : ℕ, ℓ.Prime → Prime (algebraMap ℤ (DZ G) ℓ)

/-- What a step preserves besides the invariant. -/
structure StepOK (G H : Set ℝ*) : Prop where
  sub : G ⊆ H
  /-- primes of `DQ G` stay prime in `DQ H` -/
  prime : ∀ p : DQ G, Prime p → Prime (Subalgebra.inclusion (dq_mono sub) p)
  /-- `DZ G ∩ ℓ DZ H = ℓ DZ G` -/
  ell_div : ∀ ℓ : ℕ, ℓ.Prime → ∀ z : DZ G, ∀ w ∈ DZ H, (ℓ : ℝ*) * w = z → w ∈ DZ G

/-! ### Step (i): adjoin one transcendental element -/

/-- Constant-coefficient divisibility in a polynomial extension. -/
lemma mem_base_of_adj {A : Type*} [CommRing A] [IsDomain A] [Algebra A ℝ*] [FaithfulSMul A ℝ*]
    {t : ℝ*} (ht : Transcendental A t) {p z : A} (hp : p ≠ 0) {w : ℝ*}
    (hw : w ∈ Algebra.adjoin A {t}) (h : algebraMap A ℝ* p * w = algebraMap A ℝ* z) :
    ∃ w' : A, w = algebraMap A ℝ* w' := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨P, rfl⟩ := hw
  change algebraMap A ℝ* p * aeval t P = _ at h
  have e : C p * P = C z := by
    apply transcendental_iff_injective.mp ht
    simp only [map_mul, aeval_C]; exact h
  have hdeg : P.natDegree = 0 := by
    have := congrArg natDegree e
    rwa [natDegree_C_mul hp, natDegree_C] at this
  refine ⟨P.coeff 0, ?_⟩
  change aeval t P = _
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg]
  rw [aeval_C]

theorem linv_insert {G : Set ℝ*} (hG : LInv G) {t : ℝ*} (hg : GoodExt (DQ G) (RQ G) t) :
    LInv (insert t G) ∧ StepOK G (insert t G) := by
  have hAR := dq_le_rq G
  have htQ : Transcendental (DQ G) t := transcendental_of_good (s := G) hAR hg
  have htZ : Transcendental (DZ G) t := transc_of_le (dz_le_dq G) htQ
  have cQ : ∀ x, x ∈ DQ (insert t G) ↔ x ∈ Algebra.adjoin (DQ G) {t} := by
    intro x; rw [DQ, Set.insert_eq, Set.union_comm]; exact mem_adjoin_union_iff _ _ x
  have cZ : ∀ x, x ∈ DZ (insert t G) ↔ x ∈ Algebra.adjoin (DZ G) {t} := by
    intro x; rw [DZ, Set.insert_eq, Set.union_comm]; exact mem_adjoin_union_iff _ _ x
  haveI := hG.ufd
  refine ⟨⟨hG.fin.insert t, Set.mem_insert_of_mem _ hG.omega_mem, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact finRat_insert (s := G) hG.finRat hg
  · refine tame_rq_of hG.tame hg fun y hy => ?_
    refine Subfield.closure_mono ?_ hy
    intro z hz
    rcases hz with rfl | hz
    · exact Or.inr rfl
    · exact Or.inl (fq_le_rq G z (Subfield.subset_closure hz))
  · exact ufd_congr cQ (Transcendental.uniqueFactorizationMonoid_adjoin htQ)
  · intro ℓ hℓ
    have h1 := prime_adj htZ (hG.ell ℓ hℓ)
    exact prime_congr cZ _ _ h1
  · refine ⟨Set.subset_insert _ _, fun p hp => ?_, fun ℓ hℓ z w hw h => ?_⟩
    · exact prime_congr cQ _ _ (prime_adj htQ hp)
    · have hp0 : (algebraMap ℤ (DZ G) ℓ) ≠ 0 := (hG.ell ℓ hℓ).ne_zero
      obtain ⟨w', rfl⟩ := mem_base_of_adj htZ hp0 ((cZ w).1 hw) (by simpa using h)
      exact w'.2

/-! ### Step (ii): adjoin a Bézout pair -/

lemma not_bdd_of_not_coprime {A : Subalgebra ℚ ℝ*} (hfin : FinRat A) {a b : A}
    (hb : b ≠ 0) (hnc : ¬ IsCoprime a b) : ¬ Bdd (b : ℝ*) := by
  intro hbd
  obtain ⟨q, hq⟩ := hfin _ b.2 hbd
  have hq0 : q ≠ 0 := by
    rintro rfl; apply hb; exact Subtype.ext (by simpa using hq)
  apply hnc
  refine ⟨0, algebraMap ℚ A q⁻¹, Subtype.ext ?_⟩
  simp only [zero_mul, zero_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hq,
    Subalgebra.coe_one]
  rw [map_inv₀, eq_ratCast, inv_mul_cancel₀ (by exact_mod_cast hq0)]

/-- Divisibility by a constant prime descends through a Bézout step. -/
lemma BezData.mem_base_of_mul {A : Type*} [CommRing A] [IsDomain A] [Algebra A ℝ*]
    [FaithfulSMul A ℝ*] (d : BezData A ℝ*) {p z : A} (hp : Prime p)
    (hab : ¬ (p ∣ d.a ∧ p ∣ d.b)) {w : ℝ*} (hw : w ∈ d.ring)
    (h : algebraMap A ℝ* p * w = algebraMap A ℝ* z) : ∃ w' : A, w = algebraMap A ℝ* w' := by
  -- reduce to `p ∤ b` by symmetry
  have key : ∀ e : BezData A ℝ*, e.ring = d.ring → ¬ p ∣ e.b → ∃ w' : A,
      w = algebraMap A ℝ* w' := by
    intro e he hpb
    obtain ⟨m, hm⟩ := e.absorb_ring' w (he ▸ hw)
    obtain ⟨c, hc⟩ := mem_base_of_adj e.hu hp.ne_zero (z := e.b ^ m * z) hm (by
      rw [map_mul, map_pow, ← h]; ring)
    -- `p c = b^m z`, so `p ∣ z`
    have hpc : p * c = e.b ^ m * z := by
      apply FaithfulSMul.algebraMap_injective A ℝ*
      rw [map_mul, map_mul, map_pow, ← hc, ← h]; ring
    have hpz : p ∣ z := by
      rcases hp.dvd_or_dvd (show p ∣ e.b ^ m * z from ⟨c, hpc.symm⟩) with h1 | h1
      · exact absurd (hp.dvd_of_dvd_pow h1) hpb
      · exact h1
    obtain ⟨z', rfl⟩ := hpz
    refine ⟨z', ?_⟩
    have hp0 : algebraMap A ℝ* p ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A ℝ*)]; exact hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [h, map_mul]
  by_cases hpb : p ∣ d.b
  · have hpa : ¬ p ∣ d.a := fun h' => hab ⟨h', hpb⟩
    exact key d.swap (by simp) (by simpa using hpa)
  · exact key d rfl hpb

open Classical in
/-- The Bézout data of step (ii). -/
def bezU (θ : ℝ) (b : ℝ*) : ℝ* := (θ : ℝ*) * b
def bezV (θ : ℝ) (a b : ℝ*) : ℝ* := (1 - bezU θ b * a) / b

theorem linv_bez {G : Set ℝ*} (hG : LInv G) (a b : DZ G)
    (ha0 : (a : ℝ*) ≠ 0) (hb0 : (b : ℝ*) ≠ 0)
    (hpa : ∀ ℓ : ℕ, ℓ.Prime → ¬ (algebraMap ℤ (DZ G) ℓ ∣ a ∧ algebraMap ℤ (DZ G) ℓ ∣ b))
    (hrel : IsRelPrime (⟨a, dz_le_dq G _ a.2⟩ : DQ G) ⟨b, dz_le_dq G _ b.2⟩)
    (hnc : ¬ IsCoprime (⟨a, dz_le_dq G _ a.2⟩ : DQ G) ⟨b, dz_le_dq G _ b.2⟩) :
    let θ := dlt (RQ G)
    LInv (insert (bezU θ b) (insert (bezV θ a b) G)) ∧
      StepOK G (insert (bezU θ b) (insert (bezV θ a b) G)) := by
  intro θ
  set aQ : DQ G := ⟨a, dz_le_dq G _ a.2⟩
  set bQ : DQ G := ⟨b, dz_le_dq G _ b.2⟩
  set u := bezU θ b
  set v := bezV θ a b
  have := hG.ufd
  have := dq_noetherian hG.fin
  haveI := dz_noetherian hG.fin
  obtain ⟨hθ0, hθ1, hθ⟩ := dlt_spec (RQ G) (rq_countable hG.fin)
  have hAR := dq_le_rq G
  have hbQ0 : bQ ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
  have haQ0 : aQ ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hbinf : ¬ Bdd (b : ℝ*) := not_bdd_of_not_coprime hG.finRat hbQ0 hnc
  have hb1 : 1 ≤ |(b : ℝ*)| := by
    by_contra h; push Not at h
    exact hbinf (bdd_of_abs_le (bdd_rat 1) (by simpa using h.le))
  have hg : GoodExt (DQ G) (RQ G) (0 + (θ : ℝ*) * b) :=
    step (DQ G) (RQ G) hAR hG.finRat hG.tame hθ0 hθ1 hθ (RQ G).zero_mem
      (hAR _ (dz_le_dq G _ b.2)) hb1 (Or.inl hbinf)
  rw [zero_add] at hg
  have huQ : Transcendental (DQ G) u := transcendental_of_good (s := G) hAR hg
  have huZ : Transcendental (DZ G) u := transc_of_le (dz_le_dq G) huQ
  have hrel' : (a : ℝ*) * u + (b : ℝ*) * v = 1 := by
    simp only [u, v, bezU, bezV]; field_simp; ring
  let dQ : BezData (DQ G) ℝ* := BezData.mk' haQ0 hbQ0 (u := u) (v := v) hrel' huQ
  let dZ : BezData (DZ G) ℝ* := BezData.mk' (a := a) (b := b)
    (fun h => ha0 (congrArg Subtype.val h)) (fun h => hb0 (congrArg Subtype.val h))
    (u := u) (v := v) hrel' huZ
  have cQ : ∀ x, x ∈ DQ (insert u (insert v G)) ↔ x ∈ dQ.ring := by
    intro x
    rw [DQ, show insert u (insert v G) = G ∪ {u, v} by ext; simp]
    exact mem_adjoin_union_iff _ _ x
  have cZ : ∀ x, x ∈ DZ (insert u (insert v G)) ↔ x ∈ dZ.ring := by
    intro x
    rw [DZ, show insert u (insert v G) = G ∪ {u, v} by ext; simp]
    exact mem_adjoin_union_iff _ _ x
  have hcop : ∀ p : DQ G, Prime p → ¬ (p ∣ dQ.a ∧ p ∣ dQ.b) :=
    fun p hp h => hp.not_isUnit (hrel h.1 h.2)
  have hcopZ : ∀ ℓ : ℕ, ℓ.Prime → ¬ (algebraMap ℤ (DZ G) ℓ ∣ dZ.a ∧ algebraMap ℤ (DZ G) ℓ ∣ dZ.b) :=
    fun ℓ hℓ h => hpa ℓ hℓ h
  haveI : WfDvdMonoid dQ.ring := inferInstance
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, fun p hp => ?_, fun ℓ hℓ z w hw h => ?_⟩⟩
  · exact (hG.fin.insert _).insert _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hG.omega_mem)
  · intro x hx hxb
    exact finRat_bez (RQ G) hAR hG.finRat hθ0 hθ1 hθ dQ rfl hrel hnc x ((cQ x).1 hx) hxb
  · refine tame_rq_of hG.tame hg fun y hy => ?_
    refine (Subfield.closure_le.2 ?_) hy
    intro z hz
    rcases hz with rfl | rfl | hz
    · exact Subfield.subset_closure (Or.inr rfl)
    · have hu' : u ∈ Subfield.closure ((RQ G : Set ℝ*) ∪ {u}) := Subfield.subset_closure (Or.inr rfl)
      have ha' : (a : ℝ*) ∈ Subfield.closure ((RQ G : Set ℝ*) ∪ {u}) :=
        Subfield.subset_closure (Or.inl (hAR _ (dz_le_dq G _ a.2)))
      have hb' : (b : ℝ*) ∈ Subfield.closure ((RQ G : Set ℝ*) ∪ {u}) :=
        Subfield.subset_closure (Or.inl (hAR _ (dz_le_dq G _ b.2)))
      exact div_mem (sub_mem (one_mem _) (mul_mem hu' ha')) hb'
    · exact Subfield.subset_closure (Or.inl (fq_le_rq G z (Subfield.subset_closure hz)))
  · exact ufd_congr cQ (dQ.ufd hcop)
  · intro ℓ hℓ
    exact prime_congr cZ _ _ (dZ.prime_ring (hG.ell ℓ hℓ) (hcopZ ℓ hℓ))
  · intro x hx; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)
  · exact prime_congr cQ _ _ (dQ.prime_ring hp (hcop p hp))
  · obtain ⟨w', rfl⟩ := dZ.mem_base_of_mul (hG.ell ℓ hℓ) (hcopZ ℓ hℓ) ((cZ w).1 hw)
      (z := z) (by simpa using h)
    exact w'.2

end

end Failing.Pid
