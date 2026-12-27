module

public import Failing.Pid.Lift

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# Points mod `q` on the levels (the filler input)

`filler_point`: for `g ≠ 0` in `ℤ[G N]`, every large prime `q` has a ring map
`ℤ[G N] → 𝔽_q` not killing `g`.

Proof by induction up the tower, through `ℓ`-adic maps `σ : ℚ(G n) → ℚ_q` that are integral on
the generators. At a step adjoining `t` (and possibly `v = (1 - t a)/b`), `b^k g` is a polynomial
`p(t)` over `ℤ[G n]`; the induction gives `σ` with `b · lc(p)` a unit, then `t` goes to a generic
`q`-adic integer whose residue is not a root of `p mod q` (possible since `q > deg p`).
-/

namespace Failing.Pid

open Polynomial IntermediateField Failing.Skel Hyperreal

noncomputable section

section Res

variable {q : ℕ} [Fact q.Prime]

lemma HasRes.pow {y : ℚ_[q]} {r : ZMod q} (h : HasRes q y r) (n : ℕ) :
    HasRes q (y ^ n) (r ^ n) := by
  induction n with
  | zero => simpa using HasRes.int q 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma HasRes.unique {y : ℚ_[q]} {r s : ZMod q} (h1 : HasRes q y r) (h2 : HasRes q y s) :
    r = s := by
  obtain ⟨_, e1⟩ := h1; obtain ⟨_, e2⟩ := h2; rw [← e1, ← e2]

lemma hasRes_eval₂ {R : Type*} [CommRing R] (f : R →+* ℚ_[q]) (r : R →+* ZMod q)
    (hf : ∀ x, HasRes q (f x) (r x)) (p : R[X]) {w : ℚ_[q]} {c : ZMod q} (hw : HasRes q w c) :
    HasRes q (p.eval₂ f w) ((p.map r).eval c) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [eval₂_add, Polynomial.map_add, eval_add]; exact h1.add h2
  | monomial n a => rw [eval₂_monomial, map_monomial, eval_monomial]; exact (hf a).mul (hw.pow n)

/-- `σ` is integral on the generators. -/
def IntOn (H : Set ℝ*) (σ : FQ H →+* ℚ_[q]) : Prop :=
  ∀ z (hz : z ∈ H), ‖σ ⟨z, Subfield.subset_closure hz⟩‖ ≤ 1

lemma intOn_dz {H : Set ℝ*} {σ : FQ H →+* ℚ_[q]} (h : IntOn H σ) :
    ∀ x (hx : x ∈ DZ H), ‖σ ⟨x, dz_le_fq H x hx⟩‖ ≤ 1 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap k =>
    rw [show (⟨algebraMap ℤ ℝ* k, dz_le_fq H _ (Subalgebra.algebraMap_mem _ k)⟩ : FQ H) =
      (k : FQ H) from Subtype.ext (by simp), map_intCast]
    exact_mod_cast Padic.norm_int_le_one k
  | add x y hx hy h1 h2 =>
    have e : σ ⟨x + y, dz_le_fq H _ (add_mem hx hy)⟩ =
        σ ⟨x, dz_le_fq H x hx⟩ + σ ⟨y, dz_le_fq H y hy⟩ := by rw [← map_add]; rfl
    rw [e]; exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)
  | mul x y hx hy h1 h2 =>
    have e : σ ⟨x * y, dz_le_fq H _ (mul_mem hx hy)⟩ =
        σ ⟨x, dz_le_fq H x hx⟩ * σ ⟨y, dz_le_fq H y hy⟩ := by rw [← map_mul]; rfl
    rw [e, norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h2

/-- The inclusion `ℤ[H] → ℚ(H)`. -/
def dzToFq (H : Set ℝ*) : DZ H →+* FQ H where
  toFun x := ⟨x, dz_le_fq H x x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `σ` restricted to `ℤ[H]`, as a map to `ℤ_q`. -/
def toZq {H : Set ℝ*} (σ : FQ H →+* ℚ_[q]) (h : IntOn H σ) : DZ H →+* ℤ_[q] where
  toFun x := ⟨σ ⟨x, dz_le_fq H x x.2⟩, intOn_dz h x x.2⟩
  map_one' := Subtype.ext σ.map_one
  map_mul' x y := Subtype.ext (σ.map_mul ⟨x, dz_le_fq H x x.2⟩ ⟨y, dz_le_fq H y y.2⟩)
  map_zero' := Subtype.ext σ.map_zero
  map_add' x y := Subtype.ext (σ.map_add ⟨x, dz_le_fq H x x.2⟩ ⟨y, dz_le_fq H y y.2⟩)

/-- The residue map `ℤ[H] → 𝔽_q`. -/
def resHom {H : Set ℝ*} (σ : FQ H →+* ℚ_[q]) (h : IntOn H σ) : DZ H →+* ZMod q :=
  PadicInt.toZMod.comp (toZq σ h)

lemma hasRes_resHom {H : Set ℝ*} (σ : FQ H →+* ℚ_[q]) (h : IntOn H σ) (x : DZ H) :
    HasRes q (σ.comp (dzToFq H) x) (resHom σ h x) := ⟨intOn_dz h x x.2, rfl⟩

end Res

/-! ### Absorbing the new generators -/

lemma absorbZ {H H' : Set ℝ*} (t b : ℝ*) (hb : b ∈ DZ H)
    (hgen : ∀ z ∈ H', ∃ p : (DZ H)[X], b * z = aeval t p) :
    ∀ x ∈ DZ H', ∃ k : ℕ, ∃ p : (DZ H)[X], b ^ k * x = aeval t p := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz => obtain ⟨p, hp⟩ := hgen z hz; exact ⟨1, p, by rw [pow_one]; exact hp⟩
  | algebraMap k => exact ⟨0, C (k : DZ H), by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨k1, p1, e1⟩ := h1; obtain ⟨k2, p2, e2⟩ := h2
    refine ⟨k1 + k2, C ((⟨b, hb⟩ : DZ H) ^ k2) * p1 + C ((⟨b, hb⟩ : DZ H) ^ k1) * p2, ?_⟩
    have hb' : algebraMap (DZ H) ℝ* ⟨b, hb⟩ = b := rfl
    rw [map_add, map_mul, map_mul, aeval_C, aeval_C, map_pow, map_pow, hb', ← e1, ← e2]; ring
  | mul x y _ _ h1 h2 =>
    obtain ⟨k1, p1, e1⟩ := h1; obtain ⟨k2, p2, e2⟩ := h2
    refine ⟨k1 + k2, p1 * p2, ?_⟩
    rw [map_mul, ← e1, ← e2]; ring

/-- Extend `σ : ℚ(H) → E` to `ℚ(H')` with `t ↦ w`, when `ℚ(H') ⊆ ℚ(H)(t)`. -/
lemma extend_set {H H' : Set ℝ*} {E : Type*} [Field E] (σ : FQ H →+* E) {t : ℝ*}
    (ht : Transcendental (FQ H) t) (hsub : H ⊆ H')
    (hle : ∀ x ∈ FQ H', x ∈ (FQ H)⟮t⟯) (w : E)
    (hw : ∀ g : (FQ H)[X], g ≠ 0 → g.eval₂ σ w ≠ 0) :
    ∃ σ' : FQ H' →+* E,
      (∀ x (hx : x ∈ FQ H), σ' ⟨x, fq_mono hsub hx⟩ = σ ⟨x, hx⟩) ∧
      (∀ ht' : t ∈ FQ H', σ' ⟨t, ht'⟩ = w) := by
  obtain ⟨σ0, h1, h2⟩ := extend σ ht w hw
  let ι : FQ H' →+* (FQ H)⟮t⟯ :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨σ0.comp ι, fun x hx => ?_, fun ht' => ?_⟩
  · rw [RingHom.comp_apply, ← h1]; rfl
  · rw [RingHom.comp_apply, ← h2]; rfl

/-! ### The induction -/

/-- Every nonzero element of `ℤ[H]` survives at some integral `q`-adic point, for large `q`. -/
def Good (H : Set ℝ*) : Prop :=
  ∀ g ∈ DZ H, g ≠ 0 → ∃ B : ℕ, ∀ q : ℕ, ∀ hq : q.Prime, B < q →
    haveI : Fact q.Prime := ⟨hq⟩
    ∃ σ : FQ H →+* ℚ_[q], ∃ h : IntOn H σ, ∀ hg : g ∈ DZ H, resHom σ h ⟨g, hg⟩ ≠ 0

/-- Residues of a polynomial with a nonzero leading residue: some residue disc avoids its roots. -/
lemma exists_nonroot {q : ℕ} [Fact q.Prime] {R : Type*} [CommRing R] (ρ : R →+* ZMod q)
    (p : R[X]) (hlc : ρ p.leadingCoeff ≠ 0) (hdeg : p.natDegree < q) :
    ∃ c : ZMod q, (p.map ρ).eval c ≠ 0 := by
  have h0 : p.map ρ ≠ 0 := fun h => hlc (by rw [← coeff_natDegree, ← coeff_map, h, coeff_zero])
  apply exists_eval_ne_zero_of_natDegree_lt_card _ h0
  rw [Cardinal.mk_fintype, ZMod.card]
  exact_mod_cast natDegree_map_le.trans_lt hdeg

lemma good_step {H H' : Set ℝ*} (hG : Good H) (hc : (FQ H : Set ℝ*).Countable) (hsub : H ⊆ H')
    {t : ℝ*} (ht : Transcendental (FQ H) t) (htH : t ∈ H') (hle : ∀ x ∈ FQ H', x ∈ (FQ H)⟮t⟯)
    {b : ℝ*} (hb : b ∈ DZ H) (hb0 : b ≠ 0)
    (hgen : ∀ z ∈ H', ∃ p : (DZ H)[X], b * z = aeval t p) : Good H' := by
  intro g hg hg0
  obtain ⟨k, p, hp⟩ := absorbZ t b hb hgen g hg
  have hp0 : p ≠ 0 := by
    rintro rfl
    rcases mul_eq_zero.1 (hp.trans (by simp)) with h | h
    · exact hb0 (pow_eq_zero_iff'.1 h).1
    · exact hg0 h
  set lc := p.leadingCoeff
  have hlc : lc ≠ 0 := leadingCoeff_ne_zero.2 hp0
  have hblc : b * (lc : ℝ*) ∈ DZ H := mul_mem hb lc.2
  have hblc0 : b * (lc : ℝ*) ≠ 0 :=
    mul_ne_zero hb0 (fun h => hlc (Subtype.ext (by simpa using h)))
  obtain ⟨B0, hB0⟩ := hG _ hblc hblc0
  refine ⟨max B0 p.natDegree, fun q hq hqB => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨σ, hσ, hres⟩ := hB0 q hq (lt_of_le_of_lt (le_max_left _ _) hqB)
  set ρ := resHom σ hσ
  have hres' := hres hblc
  rw [show (⟨b * (lc : ℝ*), hblc⟩ : DZ H) = ⟨b, hb⟩ * lc from rfl, map_mul] at hres'
  have hρb : ρ ⟨b, hb⟩ ≠ 0 := left_ne_zero_of_mul hres'
  have hρlc : ρ lc ≠ 0 := right_ne_zero_of_mul hres'
  obtain ⟨c, hcr⟩ := exists_nonroot ρ p hρlc (lt_of_le_of_lt (le_max_right _ _) hqB)
  obtain ⟨c0, hc0⟩ := lift_res q c
  haveI : Countable (FQ H) := hc.to_subtype
  obtain ⟨w, hw1, hw2⟩ := exists_generic q σ c0
  obtain ⟨σ', hext, hval⟩ := extend_set σ ht hsub hle (w : ℚ_[q]) hw2
  have hwr : HasRes q (w : ℚ_[q]) c := by rw [← hc0, ← hw1]; exact HasRes.padicInt w
  have htF : t ∈ FQ H' := Subfield.subset_closure htH
  -- polynomial values
  let incl : DZ H →+* FQ H' :=
    { toFun := fun x => ⟨x, fq_mono hsub (dz_le_fq H x x.2)⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ : (DZ H)[X] →+* FQ H' := eval₂RingHom incl ⟨t, htF⟩
  have hφ : ∀ p' : (DZ H)[X], (φ p' : ℝ*) = aeval t p' := by
    intro p'
    have : (FQ H').subtype.comp φ = (aeval t : (DZ H)[X] →ₐ[DZ H] ℝ*).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a; simp [φ, incl]
      · simp [φ]
    exact congrArg (fun F => F p') this
  have key : ∀ p' : (DZ H)[X], σ' (φ p') = p'.eval₂ (σ.comp (dzToFq H)) (w : ℚ_[q]) := by
    intro p'
    have : σ'.comp φ = eval₂RingHom (σ.comp (dzToFq H)) (w : ℚ_[q]) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, φ, coe_eval₂RingHom, eval₂_C]
        exact hext a (dz_le_fq H a a.2)
      · simp only [RingHom.comp_apply, φ, coe_eval₂RingHom, eval₂_X]
        exact hval htF
    exact congrArg (fun F => F p') this
  have hpol : ∀ p' : (DZ H)[X], HasRes q (σ' (φ p')) ((p'.map ρ).eval c) := fun p' => by
    rw [key]; exact hasRes_eval₂ _ ρ (hasRes_resHom σ hσ) p' hwr
  have hbF : b ∈ FQ H' := fq_mono hsub (dz_le_fq H b hb)
  have hB : HasRes q (σ' ⟨b, hbF⟩) (ρ ⟨b, hb⟩) := by
    rw [hext b (dz_le_fq H b hb)]; exact hasRes_resHom σ hσ ⟨b, hb⟩
  -- integrality on the new generators
  have hint : IntOn H' σ' := by
    intro z hz
    obtain ⟨pz, hpz⟩ := hgen z hz
    have e : σ' ⟨z, Subfield.subset_closure hz⟩ * σ' ⟨b, hbF⟩ = σ' (φ pz) := by
      rw [← map_mul]; congr 1; apply Subtype.ext; rw [hφ]; simp only [Subfield.coe_mul]
      rw [← hpz]; ring
    exact (HasRes.of_mul hB hρb (hpol pz) e).1
  refine ⟨σ', hint, fun hg' => ?_⟩
  set ρ' := resHom σ' hint
  have hbH' : b ∈ DZ H' := dz_mono hsub hb
  have hB' : ρ' ⟨b, hbH'⟩ = ρ ⟨b, hb⟩ := (hasRes_resHom σ' hint ⟨b, hbH'⟩).unique hB
  have hpm : aeval t p ∈ DZ H' := by rw [← hp]; exact mul_mem (pow_mem hbH' _) hg'
  have e : (⟨b, hbH'⟩ : DZ H') ^ k * ⟨g, hg'⟩ = ⟨aeval t p, hpm⟩ :=
    Subtype.ext (by simpa using hp)
  have h1 := hasRes_resHom σ' hint (⟨b, hbH'⟩ ^ k * ⟨g, hg'⟩)
  have h2 : HasRes q (σ'.comp (dzToFq H') (⟨b, hbH'⟩ ^ k * ⟨g, hg'⟩)) ((p.map ρ).eval c) := by
    rw [e]
    have : (dzToFq H') ⟨aeval t p, hpm⟩ = φ p := Subtype.ext (by rw [hφ]; rfl)
    rw [RingHom.comp_apply, this]; exact hpol p
  have h3 := h1.unique h2
  rw [map_mul, map_pow, hB'] at h3
  intro h0
  apply hcr
  rw [← h3, h0, mul_zero]

/-! ### The base level and all levels -/

lemma good_zero : Good (G 0) := by
  have hωG : ω ∈ G 0 := by rw [G_zero]; rfl
  intro g hg hg0
  have hg' : g ∈ Algebra.adjoin ℤ {ω} := by rw [← G_zero]; exact hg
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg'
  obtain ⟨p, hpg⟩ := hg'
  have hpg' : aeval ω p = g := hpg
  have hp0 : p ≠ 0 := by rintro rfl; exact hg0 (by rw [← hpg']; simp)
  set lc := p.leadingCoeff
  have hlc : lc ≠ 0 := leadingCoeff_ne_zero.2 hp0
  refine ⟨max p.natDegree lc.natAbs, fun q hq hqB => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hρlc : (Int.castRingHom (ZMod q)) lc ≠ 0 := by
    rw [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) (Int.natCast_dvd.1 hd)
    have := lt_of_le_of_lt (le_max_right _ _) hqB
    omega
  obtain ⟨c, hcr⟩ := exists_nonroot (Int.castRingHom (ZMod q)) p hρlc
    (lt_of_le_of_lt (le_max_left _ _) hqB)
  obtain ⟨c0, hc0⟩ := lift_res q c
  obtain ⟨w, hw1, hw2⟩ := exists_generic q (Rat.castHom ℚ_[q]) c0
  obtain ⟨σ0, -, hval⟩ := extend (Rat.castHom ℚ_[q]) omega_transc (w : ℚ_[q]) hw2
  have hle : ∀ x ∈ FQ (G 0), x ∈ ℚ⟮ω⟯ := by
    intro x hx
    refine (Subfield.closure_le (t := (ℚ⟮ω⟯).toSubfield)).2 ?_ hx
    intro z hz
    rw [G_zero] at hz
    rw [Set.mem_singleton_iff.1 hz]
    exact mem_adjoin_simple_self _ _
  let ι : FQ (G 0) →+* ℚ⟮ω⟯ :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  set σ := σ0.comp ι
  have hσω : σ ⟨ω, Subfield.subset_closure hωG⟩ = w := hval
  have hwr : HasRes q (w : ℚ_[q]) c := by rw [← hc0, ← hw1]; exact HasRes.padicInt w
  have hint : IntOn (G 0) σ := by
    intro z hz
    have hz' : z = ω := by rw [G_zero] at hz; exact hz
    subst hz'
    rw [hσω]; exact w.2
  refine ⟨σ, hint, fun hg' => ?_⟩
  have hωF : ω ∈ FQ (G 0) := Subfield.subset_closure hωG
  let φ : ℤ[X] →+* FQ (G 0) := eval₂RingHom (Int.castRingHom _) ⟨ω, hωF⟩
  have hφ : (φ p : ℝ*) = aeval ω p := by
    have : (FQ (G 0)).subtype.comp φ = (aeval ω : ℤ[X] →ₐ[ℤ] ℝ*).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a; simp [φ]
      · simp [φ]
    exact congrArg (fun F => F p) this
  have key : σ (φ p) = p.eval₂ (Int.castRingHom ℚ_[q]) (w : ℚ_[q]) := by
    have : σ.comp φ = eval₂RingHom (Int.castRingHom ℚ_[q]) (w : ℚ_[q]) := by
      apply Polynomial.ringHom_ext
      · intro a; simp [φ, map_intCast]
      · simp only [RingHom.comp_apply, φ, coe_eval₂RingHom, eval₂_X]; exact hσω
    exact congrArg (fun F => F p) this
  have h2 : HasRes q (σ (φ p)) ((p.map (Int.castRingHom (ZMod q))).eval c) := by
    rw [key]
    exact hasRes_eval₂ _ _ (fun x => by simpa using HasRes.int q x) p hwr
  have h1 := hasRes_resHom σ hint ⟨g, hg'⟩
  have e : (dzToFq (G 0)) ⟨g, hg'⟩ = φ p := Subtype.ext (by rw [hφ, hpg']; rfl)
  rw [RingHom.comp_apply, e] at h1
  rw [h1.unique h2]; exact hcr

theorem good_all : ∀ n, Good (G n) := by
  intro n
  induction n with
  | zero => exact good_zero
  | succ n ih =>
    have hc := fq_countable (linv_all n).fin
    rcases level_shape n with heq | ⟨t, hg, heq⟩ | ⟨a, b, t, ha, hb, ha0, hb0, hg, heq⟩
    · rw [heq]; exact ih
    · have ht := transc_fq hg
      have hle : ∀ x ∈ FQ (G (n + 1)), x ∈ (FQ (G n))⟮t⟯ := by
        rw [heq, show insert t (G n) = {t} ∪ G n by rfl]
        exact fq_le_adj (by rintro z rfl; exact mem_adjoin_simple_self _ _)
      rw [heq] at hle ⊢
      refine good_step ih hc (Set.subset_insert _ _) ht (Set.mem_insert _ _) hle
        (one_mem _) one_ne_zero fun z hz => ?_
      rcases hz with rfl | hz
      · exact ⟨X, by simp⟩
      · exact ⟨C ⟨z, Algebra.subset_adjoin hz⟩, by simp⟩
    · set v := (1 - t * a) / b with hvdef
      have ht := transc_fq hg
      have haF : a ∈ FQ (G n) := dz_le_fq _ a ha
      have hbF : b ∈ FQ (G n) := dz_le_fq _ b hb
      have hG2 : G (n + 1) = {t, v} ∪ G n := by rw [heq]; ext; simp [or_assoc]
      have hleT : ∀ x ∈ FQ (G (n + 1)), x ∈ (FQ (G n))⟮t⟯ := by
        rw [hG2]
        refine fq_le_adj ?_
        rintro z (rfl | rfl)
        · exact mem_adjoin_simple_self _ _
        · exact div_mem (sub_mem (one_mem _) (mul_mem (mem_adjoin_simple_self _ _)
            (mem_adj_of haF))) (mem_adj_of hbF)
      rw [heq] at hleT ⊢
      refine good_step ih hc ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) ht
        (Set.mem_insert _ _) hleT hb hb0 fun z hz => ?_
      rcases hz with rfl | rfl | hz
      · exact ⟨C ⟨b, hb⟩ * X, by simp⟩
      · refine ⟨1 - C ⟨a, ha⟩ * X, ?_⟩
        simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]
        show b * ((1 - t * a) / b) = 1 - a * t
        field_simp
      · exact ⟨C ⟨b * z, mul_mem hb (Algebra.subset_adjoin hz)⟩, by simp⟩

/-- **The filler input.** -/
theorem filler_point (N : ℕ) (g : DZ (G N)) (hg : g ≠ 0) :
    ∃ B, ∀ q, q.Prime → B < q → ∃ ρ : DZ (G N) →+* ZMod q, ρ g ≠ 0 := by
  obtain ⟨B, hB⟩ := good_all N g g.2 (fun h => hg (Subtype.ext h))
  refine ⟨B, fun q hq hqB => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨σ, h, hres⟩ := hB q hq hqB
  exact ⟨resHom σ h, hres g.2⟩

end

end Failing.Pid
