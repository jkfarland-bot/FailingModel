module

public import Failing.Eventual
public import Failing.Pid.PositiveResidues

@[expose] public section

/-!
# A PID model of eventual Goldbach

The positive and negative models use the same ordered tower with different residue maps.
The positive maps make the two summands from every eligible splitting stage unit-valued.
-/

open FirstOrder FirstOrder.Language Failing.Shep Failing.Pid Failing.Skel Hyperreal
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

private abbrev MP := FailingR.MR positiveEv

/-- The positive model in the language of ordered rings. -/
def positiveModel : Subring ℝ* := residueModel positiveEv

private def positiveEquiv : MP ≃+* positiveModel :=
  MP.equivMapOfInjective (D.val : D →ₐ[ℚ] ℝ*).toRingHom Subtype.val_injective

@[local simp] private lemma coe_positiveEquiv (x : MP) :
    (positiveEquiv x : ℝ*) = ((x : D) : ℝ*) := rfl

@[local simp] private lemma coe_positiveEquiv_symm (x : positiveModel) :
    ((positiveEquiv.symm x : D) : ℝ*) = (x : ℝ*) := by
  rw [← coe_positiveEquiv, RingEquiv.apply_symm_apply]

/-- Each standard positive prime remains prime in the positive PID. -/
theorem positive_natCast_prime (p : Nat.Primes) : Prime ((p : ℕ) : positiveModel) := by
  have hstd : Prime ((p : ℕ) : MP) := FailingR.std_prime positiveEv p
  have h := (MulEquiv.prime_iff positiveEquiv.toMulEquiv).2 hstd
  change Prime (positiveEquiv ((p : ℕ) : MP)) at h
  rwa [map_natCast] at h

private def omegaPlus : positiveModel :=
  positiveEquiv ⟨⟨ω, omega_mem_D⟩, positiveEv_omega_integral⟩

private lemma omegaPlus_pos : 0 < omegaPlus := omega_pos'

private theorem positive_split_stage {x : positiveModel} {n : ℕ} (hs : IsSplitStage n)
    (ht : splitTarget n = (x : ℝ*)) (heven : (2 : positiveModel) ∣ x) :
    ∃ p q : positiveModel, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q ∧
      (p : ℝ*) = splitGen n ∧ (q : ℝ*) = splitTarget n - splitGen n := by
  let xD := positiveEquiv.symm x
  have htD : splitTargetD hs = (xD : D) := by
    apply Subtype.ext
    change splitTarget n = ((xD : D) : ℝ*)
    simpa [xD] using ht
  obtain ⟨y, hy⟩ := heven
  let yD := positiveEquiv.symm y
  have hyD : (xD : D) = 2 * (yD : D) := by
    have htwo : positiveEquiv.symm (2 : positiveModel) = (2 : MP) := by
      rw [show (2 : positiveModel) = 1 + 1 by norm_num,
        positiveEquiv.symm.map_add, positiveEquiv.symm.map_one, one_add_one_eq_two]
    have he := congrArg positiveEquiv.symm hy
    rw [positiveEquiv.symm.map_mul, htwo] at he
    exact congrArg (fun z : MP => (z : D)) he
  have hlocal (ℓ : Nat.Primes) : ‖positiveEv ℓ (splitTargetD hs) / 2‖ ≤ 1 := by
    rw [htD, hyD, map_mul, map_ofNat, mul_comm (2 : ℚ_[ℓ]), mul_div_cancel_right₀ _ (by norm_num)]
    exact yD.2 ℓ
  have h1 : FailingR.UnitValR positiveEv (splitGenD hs) :=
    fun ℓ => (positiveEv_split ℓ hs (hlocal ℓ)).1
  have h2 : FailingR.UnitValR positiveEv (splitTargetD hs - splitGenD hs) :=
    fun ℓ => (positiveEv_split ℓ hs (hlocal ℓ)).2
  let p : MP := ⟨_, FailingR.unitVal_mem positiveEv h1⟩
  let q : MP := ⟨_, FailingR.unitVal_mem positiveEv h2⟩
  refine ⟨positiveEquiv p, positiveEquiv q, (splitGen_pos_lt hs).1, ?_,
    sub_pos.mpr (splitGen_pos_lt hs).2, ?_, ?_, rfl, rfl⟩
  · exact (MulEquiv.prime_iff positiveEquiv.toMulEquiv).2
      (FailingR.unitVal_prime positiveEv h1 (splitGen_prime hs))
  · have hprime : Prime (splitTargetD hs - splitGenD hs) := splitOther_prime hs
    exact (MulEquiv.prime_iff positiveEquiv.toMulEquiv).2 (FailingR.unitVal_prime positiveEv h2 hprime)
  · have he : xD = p + q := by
      apply Subtype.ext
      change (xD : D) = splitGenD hs + (splitTargetD hs - splitGenD hs)
      rw [← htD]
      abel
    calc
      x = positiveEquiv xD := (positiveEquiv.apply_symm_apply x).symm
      _ = positiveEquiv (p + q) := congrArg positiveEquiv he
      _ = positiveEquiv p + positiveEquiv q := positiveEquiv.map_add p q

/-- A positive infinite even element admits a positive prime pair of distinct summands
avoiding any given finite set. -/
theorem positive_infinite_even_pair_avoiding {x : positiveModel} (hx : 0 < x)
    (hinfinite : ¬ Bdd (x : ℝ*)) (heven : (2 : positiveModel) ∣ x)
    (forbidden : Finset positiveModel) :
    ∃ p q : positiveModel, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q ∧
      p ≠ q ∧ p ∉ forbidden ∧ q ∉ forbidden := by
  classical
  have hlev (p : ↥forbidden) : ∃ m, ((p : positiveModel) : ℝ*) ∈ DQ (G m) := by
    obtain ⟨m, hm⟩ := mem_D.mp (positiveEquiv.symm p.1 : D).2
    exact ⟨m, by simpa using hm⟩
  let N := forbidden.attach.sup (fun p => (hlev p).choose)
  let xD := positiveEquiv.symm x
  have hxpos : 0 < ((xD : D) : ℝ*) := by
    change (0 : ℝ*) < (x : ℝ*) at hx
    simpa [xD] using hx
  have hxbdd : ¬ Bdd ((xD : D) : ℝ*) := by simpa [xD] using hinfinite
  obtain ⟨n, hNn, hs, ht⟩ := split_stage_exists_ge N (mem_D.mp (xD : D).2) hxpos hxbdd
  have hold {p : positiveModel} (hp : p ∈ forbidden) : (p : ℝ*) ∈ DQ (G n) := by
    let a : ↥forbidden := ⟨p, hp⟩
    have ha : (hlev a).choose ≤ N := Finset.le_sup (f := fun y => (hlev y).choose)
      (Finset.mem_attach _ a)
    exact dqG_mono (ha.trans hNn) (hlev a).choose_spec
  obtain ⟨p, q, hp, hpp, hq, hqp, hsum, hvp, hvq⟩ :=
    positive_split_stage hs (by simpa [xD] using ht) heven
  refine ⟨p, q, hp, hpp, hq, hqp, hsum, ?_, ?_, ?_⟩
  · intro he
    apply splitGen_ne_splitOther hs
    calc
      splitGen n = (p : ℝ*) := hvp.symm
      _ = (q : ℝ*) := congrArg (fun a : positiveModel => (a : ℝ*)) he
      _ = splitTarget n - splitGen n := hvq
  · intro hpF
    exact splitGen_not_mem_level hs (hvp ▸ hold hpF)
  · intro hqF
    exact splitOther_not_mem_level hs (hvq ▸ hold hqF)

/-- Every positive infinite even element of the positive PID is a sum of two positive primes. -/
theorem positive_infinite_even_sum {x : positiveModel} (hx : 0 < x)
    (hinfinite : ¬ Bdd (x : ℝ*)) (heven : (2 : positiveModel) ∣ x) :
    ∃ p q : positiveModel, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q := by
  obtain ⟨p, q, hp, hpp, hq, hqp, hsum, -, -, -⟩ :=
    positive_infinite_even_pair_avoiding hx hinfinite heven ∅
  exact ⟨p, q, hp, hpp, hq, hqp, hsum⟩

/-- All `2 * k` summands in the `k` positive prime-pair representations are distinct. -/
theorem positive_infinite_even_disjoint_pairs (k : ℕ) {x : positiveModel} (hx : 0 < x)
    (hinfinite : ¬ Bdd (x : ℝ*)) (heven : (2 : positiveModel) ∣ x) :
    ∃ f : Fin k × Bool → positiveModel, Function.Injective f ∧
      (∀ i, 0 < f i ∧ Prime (f i)) ∧ (∀ i : Fin k, x = f (i, false) + f (i, true)) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun i => i.1.elim0, ?_, fun i => i.1.elim0, fun i => i.elim0⟩
    intro i
    exact i.1.elim0
  | succ k ih =>
    obtain ⟨f, hf, hprime, hsum⟩ := ih
    let forbidden : Finset positiveModel := Finset.univ.image f
    have hforbidden (i : Fin k × Bool) : f i ∈ forbidden :=
      Finset.mem_image_of_mem f (Finset.mem_univ i)
    obtain ⟨p, q, hp, hpp, hq, hqp, hpair, hpq, hpF, hqF⟩ :=
      positive_infinite_even_pair_avoiding hx hinfinite heven forbidden
    let g : Fin (k + 1) × Bool → positiveModel := fun i =>
      Fin.cases (if i.2 then q else p) (fun j => f (j, i.2)) i.1
    refine ⟨g, ?_, ?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => cases a <;> cases b <;> simp [g, hpq, Ne.symm hpq]
        | succ j =>
          intro h
          have hmem : g (j.succ, b) ∈ forbidden := by simpa [g] using hforbidden (j, b)
          rw [← h] at hmem
          cases a
          · exact (hpF (by simpa [g] using hmem)).elim
          · exact (hqF (by simpa [g] using hmem)).elim
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          intro h
          have hmem : g (i.succ, a) ∈ forbidden := by simpa [g] using hforbidden (i, a)
          rw [h] at hmem
          cases b
          · exact (hpF (by simpa [g] using hmem)).elim
          · exact (hqF (by simpa [g] using hmem)).elim
        | succ j =>
          intro h
          have he : f (i, a) = f (j, b) := by simpa [g] using h
          exact congrArg (fun z : Fin k × Bool => (z.1.succ, z.2)) (hf he)
    · rintro ⟨i, a⟩
      cases i using Fin.cases with
      | zero =>
        cases a
        · simpa [g] using (And.intro hp hpp)
        · simpa [g] using (And.intro hq hqp)
      | succ i => simpa [g] using hprime (i, a)
    · intro i
      cases i using Fin.cases with
      | zero => simpa [g] using hpair
      | succ i => simpa [g] using hsum i

private theorem infinite_of_omegaPlus_lt {x : positiveModel} (hx : omegaPlus < x) :
    ¬ Bdd (x : ℝ*) := by
  change (ω : ℝ*) < (x : ℝ*) at hx
  intro hb
  obtain ⟨k, hk⟩ := bdd_iff.mp hb
  exact (not_lt_of_ge ((le_abs_self _).trans hk)) ((natCast_lt_omega k).trans hx)

private theorem positive_representation {x : positiveModel} (hx : omegaPlus < x)
    (heven : (2 : positiveModel) ∣ x) :
    ∃ p q : positiveModel, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q :=
  positive_infinite_even_sum (omegaPlus_pos.trans hx) (infinite_of_omegaPlus_lt hx) heven

/-- One threshold works for every standard number of disjoint positive prime-pair representations. -/
theorem positive_eventual_disjoint_pairs :
    ∃ b : positiveModel, ∀ (k : ℕ) (x : positiveModel), b < x → (2 : positiveModel) ∣ x →
      ∃ f : Fin k × Bool → positiveModel, Function.Injective f ∧
        (∀ i, 0 < f i ∧ Prime (f i)) ∧ (∀ i : Fin k, x = f (i, false) + f (i, true)) := by
  exact ⟨omegaPlus, fun k _ hx heven =>
    positive_infinite_even_disjoint_pairs k (omegaPlus_pos.trans hx) (infinite_of_omegaPlus_lt hx) heven⟩

private theorem positive_isPID : IsPrincipalIdealRing MP := by
  let _ := D_ufd
  exact FailingR.M_pid positiveEv D_ratUnits positiveStar
    (FailingR.exists_nat_mul_mem positiveEv positiveStar) D_bezout

private theorem positive_cofinal (b : positiveModel) :
    ∃ p : positiveModel, b < p ∧ 0 < p ∧ Prime p := by
  let y := max b 0 + omegaPlus
  have hby : b < y := by
    have hb := le_max_left b (0 : positiveModel)
    linarith [omegaPlus_pos]
  have h2y : omegaPlus < 2 * y := by
    have hmax := le_max_right b (0 : positiveModel)
    linarith [omegaPlus_pos]
  obtain ⟨p, q, hp, hpp, hq, hqq, he⟩ := positive_representation h2y ⟨y, rfl⟩
  by_cases h : b < p
  · exact ⟨p, h, hp, hpp⟩
  · exact ⟨q, by linarith [le_of_not_gt h], hq, hqq⟩

/-- The positive PID satisfies the same first-order theory as the failing PID. -/
theorem positive_model_T : positiveModel ⊨ theoryT := by
  let _ := positive_isPID
  let _ : IsPrincipalIdealRing positiveModel :=
    IsPrincipalIdealRing.of_surjective positiveEquiv.toRingHom positiveEquiv.surjective
  exact models_theoryT_of positiveModel (discrete_residueModel positiveEv)
    (rootFloors_residueModel positiveEv positiveStar) positive_cofinal

/-- In the positive PID, `ω` witnesses eventual Goldbach. -/
theorem positive_eventualGoldbach : positiveModel ⊨ eventualGoldbach :=
  (realize_eventualGoldbach positiveModel).2 ⟨omegaPlus, fun _ => positive_representation⟩

/-- `theoryT` does not entail the negation of eventual Goldbach. -/
theorem not_entails_not_eventualGoldbach : ¬ (theoryT ⊨ᵇ ∼eventualGoldbach) := by
  intro h
  let _ := positive_model_T
  have hnot := h.realize_sentence positiveModel
  exact ((Sentence.realize_not positiveModel).mp hnot) positive_eventualGoldbach

/-- The first-order sentence of eventual Goldbach is independent of `theoryT`. -/
theorem eventualGoldbach_independent :
    ¬ (theoryT ⊨ᵇ eventualGoldbach) ∧ ¬ (theoryT ⊨ᵇ ∼eventualGoldbach) :=
  ⟨not_entails_eventualGoldbach, not_entails_not_eventualGoldbach⟩

/-- Neither eventual Goldbach nor its negation has a derivation in any sound calculus. -/
theorem eventualGoldbach_unprovable (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) :
    ¬ proves theoryT eventualGoldbach ∧ ¬ proves theoryT (∼eventualGoldbach) :=
  ⟨not_provable_of_not_entails proves sound not_entails_eventualGoldbach,
    not_provable_of_not_entails proves sound not_entails_not_eventualGoldbach⟩

end

end Failing.FirstOrder
