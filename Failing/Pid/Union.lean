module

public import Failing.Pid.Tower

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# The union of the tower (B5 Lemma S(a,b), Lemma Z)

`D = ℚ[⋃ G n]` and `D_Z = ℤ[⋃ G n]`. We prove: `D` is a UFD, every relatively prime pair of `D`
is comaximal (Bézout), finite elements of `D` are rational, every rational prime `ℓ` is prime in
`D_Z`, `D_Z ∩ ℓ D_Z` is computed at any level, and every nonzero element of `D` has a primitive
rational multiple in `D_Z`.
-/

namespace Failing.Pid

open Polynomial Failing.Skel Hyperreal

noncomputable section

def Gω : Set ℝ* := ⋃ n, G n
def D : Subalgebra ℚ ℝ* := DQ Gω
def DZω : Subalgebra ℤ ℝ* := DZ Gω

lemma mem_adjoin_iUnion_iff {R : Type*} [CommRing R] [Algebra R ℝ*] {x : ℝ*} :
    x ∈ Algebra.adjoin R Gω ↔ ∃ n, x ∈ Algebra.adjoin R (G n) := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz; exact ⟨n, Algebra.subset_adjoin hn⟩
    | algebraMap r => exact ⟨0, Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨n1, h1⟩ := h1; obtain ⟨n2, h2⟩ := h2
      exact ⟨max n1 n2, add_mem (Algebra.adjoin_mono (G_mono (le_max_left _ _)) h1)
        (Algebra.adjoin_mono (G_mono (le_max_right _ _)) h2)⟩
    | mul x y _ _ h1 h2 =>
      obtain ⟨n1, h1⟩ := h1; obtain ⟨n2, h2⟩ := h2
      exact ⟨max n1 n2, mul_mem (Algebra.adjoin_mono (G_mono (le_max_left _ _)) h1)
        (Algebra.adjoin_mono (G_mono (le_max_right _ _)) h2)⟩
  · rintro ⟨n, hn⟩; exact Algebra.adjoin_mono (Set.subset_iUnion G n) hn

lemma mem_D {x : ℝ*} : x ∈ D ↔ ∃ n, x ∈ DQ (G n) := mem_adjoin_iUnion_iff
lemma mem_DZ {x : ℝ*} : x ∈ DZω ↔ ∃ n, x ∈ DZ (G n) := mem_adjoin_iUnion_iff
lemma dq_le_D (n : ℕ) : DQ (G n) ≤ D := Algebra.adjoin_mono (Set.subset_iUnion G n)
lemma dz_le_DZ (n : ℕ) : DZ (G n) ≤ DZω := Algebra.adjoin_mono (Set.subset_iUnion G n)
lemma DZ_le_D : ∀ x ∈ DZω, x ∈ D := dz_le_dq Gω
lemma dqG_mono {m n : ℕ} (h : m ≤ n) : DQ (G m) ≤ DQ (G n) := dq_mono (G_mono h)
lemma dzG_mono {m n : ℕ} (h : m ≤ n) : DZ (G m) ≤ DZ (G n) := dz_mono (G_mono h)

lemma two_levels {x y : ℝ*} (hx : x ∈ D) (hy : y ∈ D) : ∃ n, x ∈ DQ (G n) ∧ y ∈ DQ (G n) := by
  obtain ⟨n1, h1⟩ := mem_D.1 hx; obtain ⟨n2, h2⟩ := mem_D.1 hy
  exact ⟨max n1 n2, dqG_mono (le_max_left _ _) h1, dqG_mono (le_max_right _ _) h2⟩

/-! ### Primes go up the tower and into `D` -/

lemma prime_up {n : ℕ} {p : ℝ*} (hp : p ∈ DQ (G n)) (hpr : Prime (⟨p, hp⟩ : DQ (G n))) :
    ∀ m (h : n ≤ m), Prime (⟨p, dqG_mono h hp⟩ : DQ (G m)) := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => exact hpr
  | succ m hm ih => exact (stepOK_all m).prime _ ih

set_option maxHeartbeats 1500000 in
lemma prime_D {n : ℕ} {p : ℝ*} (hp : p ∈ DQ (G n)) (hpr : Prime (⟨p, hp⟩ : DQ (G n))) :
    Prime (⟨p, dq_le_D n hp⟩ : D) := by
  refine ⟨fun h => hpr.ne_zero (Subtype.ext (by simpa using congrArg Subtype.val h)), ?_, ?_⟩
  · rintro ⟨⟨w, w', hww', _⟩, hw⟩
    have hw0 : (w : ℝ*) = p := congrArg Subtype.val hw
    obtain ⟨m, hm⟩ := mem_D.1 w'.2
    set M := max n m
    apply (prime_up hp hpr M (le_max_left _ _)).not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨⟨w', dqG_mono (le_max_right _ _) hm⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hww'
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [← hw0]; exact this
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨⟨w, hw⟩, hxy⟩
    have hxy' : x * y = p * w := by simpa using congrArg Subtype.val hxy
    obtain ⟨m1, h1⟩ := mem_D.1 hx; obtain ⟨m2, h2⟩ := mem_D.1 hy; obtain ⟨m3, h3⟩ := mem_D.1 hw
    set M := max n (max m1 (max m2 m3))
    have hP := prime_up hp hpr M (le_max_left _ _)
    have hd : (⟨p, dqG_mono (le_max_left _ _) hp⟩ : DQ (G M)) ∣
        ⟨x, dqG_mono (by omega) h1⟩ * ⟨y, dqG_mono (by omega) h2⟩ :=
      ⟨⟨w, dqG_mono (by omega) h3⟩, Subtype.ext (by simpa using hxy')⟩
    rcases hP.dvd_or_dvd hd with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨⟨z, dq_le_D M z.2⟩, Subtype.ext (by simpa using congrArg Subtype.val hz)⟩
    · exact Or.inr ⟨⟨z, dq_le_D M z.2⟩, Subtype.ext (by simpa using congrArg Subtype.val hz)⟩

/-- **Lemma S(b), first half: `D` is a UFD.** -/
theorem D_ufd : UniqueFactorizationMonoid D := by
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha => ?_
  obtain ⟨n, hn⟩ := mem_D.1 a.2
  have := (linv_all n).ufd
  have ha' : (⟨a, hn⟩ : DQ (G n)) ≠ 0 := fun h => ha (Subtype.ext (by simpa using congrArg Subtype.val h))
  obtain ⟨f, hf, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors _ ha'
  let φ := Subalgebra.inclusion (dq_le_D n)
  refine ⟨f.map φ, fun b hb => ?_, ?_⟩
  · obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hb
    exact prime_D b'.2 (hf b' hb')
  · rw [Multiset.prod_hom]
    have := hfa.map φ
    convert this using 1
    exact Subtype.ext rfl

/-! ### Finite elements and units -/

theorem D_finRat : FinRat D := by
  intro y hy hb
  obtain ⟨n, hn⟩ := mem_D.1 hy
  exact (linv_all n).finRat y hn hb

/-! ### Bézout (Lemma S(b), second half) -/

lemma den_clear {G : Set ℝ*} {x : ℝ*} (hx : x ∈ DQ G) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ*) * x ∈ DZ G := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact ⟨1, one_pos, by rw [Nat.cast_one, one_mul]; exact Algebra.subset_adjoin hz⟩
  | algebraMap r =>
    refine ⟨r.den, r.pos, ?_⟩
    have h : ((r.den : ℚ) * r) = r.num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num r
    have h' := congrArg (Rat.cast : ℚ → ℝ*) h
    push_cast at h'
    have : (r.den : ℝ*) * algebraMap ℚ ℝ* r = algebraMap ℤ ℝ* r.num := by
      simpa using h'
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h1 h2 =>
    obtain ⟨N1, p1, h1⟩ := h1; obtain ⟨N2, p2, h2⟩ := h2
    refine ⟨N1 * N2, Nat.mul_pos p1 p2, ?_⟩
    have : ((N1 * N2 : ℕ) : ℝ*) * (x + y) =
        (N2 : ℝ*) * ((N1 : ℝ*) * x) + (N1 : ℝ*) * ((N2 : ℝ*) * y) := by push_cast; ring
    rw [this]
    exact add_mem (mul_mem (natCast_mem _ _) h1) (mul_mem (natCast_mem _ _) h2)
  | mul x y _ _ h1 h2 =>
    obtain ⟨N1, p1, h1⟩ := h1; obtain ⟨N2, p2, h2⟩ := h2
    refine ⟨N1 * N2, Nat.mul_pos p1 p2, ?_⟩
    have : ((N1 * N2 : ℕ) : ℝ*) * (x * y) = ((N1 : ℝ*) * x) * ((N2 : ℝ*) * y) := by
      push_cast; ring
    rw [this]; exact mul_mem h1 h2

/-- Scale a pair of `ℚ[G]` by a rational so it lands in `ℤ[G]` jointly primitive. -/
lemma primitive_scale {G : Set ℝ*} (hG : LInv G) {x y : ℝ*} (hx0 : x ≠ 0) (hx : x ∈ DQ G)
    (hy : y ∈ DQ G) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ (hcx : (c : ℝ*) * x ∈ DZ G) (hcy : (c : ℝ*) * y ∈ DZ G),
      ∀ ℓ : ℕ, ℓ.Prime →
        ¬ (algebraMap ℤ (DZ G) ℓ ∣ ⟨_, hcx⟩ ∧ algebraMap ℤ (DZ G) ℓ ∣ ⟨_, hcy⟩) := by
  have : IsNoetherianRing (DZ G) := dz_noetherian hG.fin
  have key : ∀ z : DZ G, z ≠ 0 → ∀ c : ℚ, c ≠ 0 → (c : ℝ*) * x = z →
      (c : ℝ*) * y ∈ DZ G → ∃ c : ℚ, c ≠ 0 ∧ ∃ (hcx : (c : ℝ*) * x ∈ DZ G)
        (hcy : (c : ℝ*) * y ∈ DZ G), ∀ ℓ : ℕ, ℓ.Prime →
          ¬ (algebraMap ℤ (DZ G) ℓ ∣ ⟨_, hcx⟩ ∧ algebraMap ℤ (DZ G) ℓ ∣ ⟨_, hcy⟩) := by
    intro z
    induction z using (wellFounded_dvdNotUnit (α := DZ G)).induction with
    | _ z ih =>
    intro hz0 c hc hxz hyc
    have hcx : (c : ℝ*) * x ∈ DZ G := hxz ▸ z.2
    by_cases hp : ∀ ℓ : ℕ, ℓ.Prime →
        ¬ (algebraMap ℤ (DZ G) ℓ ∣ ⟨_, hcx⟩ ∧ algebraMap ℤ (DZ G) ℓ ∣ ⟨_, hyc⟩)
    · exact ⟨c, hc, hcx, hyc, hp⟩
    push Not at hp
    obtain ⟨ℓ, hℓ, ⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := hp
    have hℓ0 : (ℓ : ℝ*) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have e1 : (c : ℝ*) * x = ℓ * w1 := by simpa using congrArg Subtype.val hw1
    have e2 : (c : ℝ*) * y = ℓ * w2 := by simpa using congrArg Subtype.val hw2
    have hzw : z = algebraMap ℤ (DZ G) ℓ * w1 := by
      apply Subtype.ext; rw [← hxz, e1]; simp
    have hw10 : w1 ≠ 0 := by rintro rfl; exact hz0 (by rw [hzw, mul_zero])
    refine ih w1 ⟨hw10, _, (hG.ell ℓ hℓ).not_isUnit, by rw [hzw, mul_comm]⟩ hw10 (c / ℓ)
      (div_ne_zero hc (by exact_mod_cast hℓ.ne_zero)) ?_ ?_
    · push_cast; field_simp; (try rw [e1]); (try ring)
    · have : ((c / ℓ : ℚ) : ℝ*) * y = w2 := by push_cast; field_simp; (try rw [e2]); (try ring)
      rw [this]; exact w2.2
  obtain ⟨N1, p1, h1⟩ := den_clear hx
  obtain ⟨N2, p2, h2⟩ := den_clear hy
  have hN : ((N1 * N2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos p1 p2).ne'
  have ex : (((N1 * N2 : ℕ) : ℚ) : ℝ*) * x = (N2 : ℝ*) * ((N1 : ℝ*) * x) := by push_cast; ring
  have ey : (((N1 * N2 : ℕ) : ℚ) : ℝ*) * y = (N1 : ℝ*) * ((N2 : ℝ*) * y) := by push_cast; ring
  have hmx : (((N1 * N2 : ℕ) : ℚ) : ℝ*) * x ∈ DZ G := by
    rw [ex]; exact mul_mem (natCast_mem _ _) h1
  have hmy : (((N1 * N2 : ℕ) : ℚ) : ℝ*) * y ∈ DZ G := by
    rw [ey]; exact mul_mem (natCast_mem _ _) h2
  refine key ⟨_, hmx⟩ ?_ _ hN rfl hmy
  intro h
  have := congrArg Subtype.val h
  simp only [ZeroMemClass.coe_zero, mul_eq_zero] at this
  rcases this with h0 | h0
  · exact hN (by exact_mod_cast h0)
  · exact hx0 h0

lemma coprime_of {R : Type*} [CommRing R] {a b d x y u v : R} (ha : a = d * x) (hb : b = d * y)
    (h1 : x * u + y * v = 1) (hr : IsRelPrime a b) : IsCoprime a b := by
  have hd : IsUnit d := hr (ha ▸ dvd_mul_right d x) (hb ▸ dvd_mul_right d y)
  obtain ⟨e, he⟩ := hd.exists_right_inv
  exact ⟨u * e, v * e, by rw [ha, hb]; linear_combination (d * e) * h1 + he⟩

lemma dq_countable (n : ℕ) : (DQ (G n) : Set ℝ*).Countable :=
  (rq_countable (linv_all n).fin).mono fun y hy => dq_le_rq _ y hy

lemma mem_D_of_G {n : ℕ} {x : ℝ*} (hx : x ∈ G n) : x ∈ D :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨n, hx⟩)

/-- **Lemma S(b), second half: `D` is Bézout.** -/
theorem D_bezout (a b : D) (hab : IsRelPrime a b) : IsCoprime a b := by
  classical
  by_cases ha0 : a = 0
  · subst ha0; exact isCoprime_zero_left.2 (isRelPrime_zero_left.1 hab)
  by_cases hb0 : b = 0
  · subst hb0; exact isCoprime_zero_right.2 (isRelPrime_zero_right.1 hab)
  suffices H : ∃ d x y u v : ℝ*, d ∈ D ∧ x ∈ D ∧ y ∈ D ∧ u ∈ D ∧ v ∈ D ∧
      (a : ℝ*) = d * x ∧ (b : ℝ*) = d * y ∧ x * u + y * v = 1 by
    obtain ⟨d, x, y, u, v, hd, hx, hy, hu, hv, e1, e2, e3⟩ := H
    exact coprime_of (d := ⟨d, hd⟩) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (u := ⟨u, hu⟩)
      (v := ⟨v, hv⟩) (Subtype.ext e1) (Subtype.ext e2) (Subtype.ext e3) hab
  have ha0' : (a : ℝ*) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hb0' : (b : ℝ*) ≠ 0 := fun h => hb0 (Subtype.ext h)
  obtain ⟨m, ham, hbm⟩ := two_levels a.2 b.2
  obtain ⟨k, hk⟩ := enumP_surj (DQ (G m)) (dq_countable m) (p := ((a : ℝ*), (b : ℝ*))) ⟨ham, hbm⟩
  set n := 2 * Nat.pair m k + 1 with hn
  have hn2 : n / 2 = Nat.pair m k := by omega
  have hmn : m ≤ n := by have := Nat.left_le_pair m k; omega
  have hlev : (n / 2).unpair.1 = m := by rw [hn2, Nat.unpair_pair]
  have htgt : tgtP n (G (n / 2).unpair.1) = ((a : ℝ*), (b : ℝ*)) := by
    rw [hlev]; simp only [tgtP, hn2, Nat.unpair_pair]; exact hk
  have hL := linv_all n
  have := hL.ufd
  letI : GCDMonoid (DQ (G n)) := UniqueFactorizationMonoid.toGCDMonoid _
  have han : (a : ℝ*) ∈ DQ (G n) := dqG_mono hmn ham
  have hbn : (b : ℝ*) ∈ DQ (G n) := dqG_mono hmn hbm
  obtain ⟨A', B', hA, hB, hg⟩ := extract_gcd (⟨a, han⟩ : DQ (G n)) ⟨b, hbn⟩
  set g := gcd (⟨(a : ℝ*), han⟩ : DQ (G n)) ⟨b, hbn⟩
  have eA : (a : ℝ*) = g * A' := by simpa using congrArg Subtype.val hA
  have eB : (b : ℝ*) = g * B' := by simpa using congrArg Subtype.val hB
  have hA0 : (A' : ℝ*) ≠ 0 := fun h => ha0' (by rw [eA, h, mul_zero])
  have hB0 : (B' : ℝ*) ≠ 0 := fun h => hb0' (by rw [eB, h, mul_zero])
  obtain ⟨c, hc, hcx, hcy, hprim⟩ := primitive_scale hL hA0 A'.2 B'.2
  have hcR : (c : ℝ*) ≠ 0 := by exact_mod_cast hc
  have hgD : (g : ℝ*) ∈ D := dq_le_D n g.2
  have hcD : ((c⁻¹ : ℚ) : ℝ*) ∈ D := by
    simpa using Subalgebra.algebraMap_mem D (c⁻¹ : ℚ)
  have hdD : (g : ℝ*) * ((c⁻¹ : ℚ) : ℝ*) ∈ D := mul_mem hgD hcD
  have hxD : (c : ℝ*) * A' ∈ D := dq_le_D n (dz_le_dq _ _ hcx)
  have hyD : (c : ℝ*) * B' ∈ D := dq_le_D n (dz_le_dq _ _ hcy)
  have ea : (a : ℝ*) = g * ((c⁻¹ : ℚ) : ℝ*) * ((c : ℝ*) * A') := by
    rw [eA]; push_cast; field_simp
  have eb : (b : ℝ*) = g * ((c⁻¹ : ℚ) : ℝ*) * ((c : ℝ*) * B') := by
    rw [eB]; push_cast; field_simp
  have hcu : IsUnit (algebraMap ℚ (DQ (G n)) c) :=
    (isUnit_iff_ne_zero.2 hc).map (algebraMap ℚ (DQ (G n)))
  have sA : (⟨_, dz_le_dq _ _ hcx⟩ : DQ (G n)) = algebraMap ℚ (DQ (G n)) c * A' :=
    Subtype.ext (by simp)
  have sB : (⟨_, dz_le_dq _ _ hcy⟩ : DQ (G n)) = algebraMap ℚ (DQ (G n)) c * B' :=
    Subtype.ext (by simp)
  have hrel : IsRelPrime (⟨_, dz_le_dq _ _ hcx⟩ : DQ (G n)) ⟨_, dz_le_dq _ _ hcy⟩ := by
    rw [sA, sB, isRelPrime_mul_unit_left hcu]; exact (gcd_isUnit_iff_isRelPrime).1 hg
  by_cases hco : IsCoprime (⟨_, dz_le_dq _ _ hcx⟩ : DQ (G n)) ⟨_, dz_le_dq _ _ hcy⟩
  · obtain ⟨s, t, hst⟩ := hco
    refine ⟨_, _, _, s, t, hdD, hxD, hyD, dq_le_D n s.2, dq_le_D n t.2, ea, eb, ?_⟩
    have := congrArg Subtype.val hst
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one] at this
    linear_combination this
  · have hbc : BezCond (G n) (tgtP n (G (n / 2).unpair.1)) ((c : ℝ*) * A') ((c : ℝ*) * B')
        (g * ((c⁻¹ : ℚ) : ℝ*)) := by
      rw [htgt]
      refine ⟨hcx, hcy, mul_mem g.2 ?_, ea, eb, mul_ne_zero hcR hA0, mul_ne_zero hcR hB0,
        hprim, hrel, hco⟩
      simpa using Subalgebra.algebraMap_mem (DQ (G n)) (c⁻¹ : ℚ)
    have hex : ∃ a b d : ℝ*, BezCond (G n) (tgtP n (G (n / 2).unpair.1)) a b d := ⟨_, _, _, hbc⟩
    set θ := dlt (RQ (G n))
    set a₀ := hex.choose
    set b₀ := hex.choose_spec.choose
    set d₀ := hex.choose_spec.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec.choose_spec
    obtain ⟨ha₀, hb₀, hd₀, e1, e2, -, hb₀0, -, -, -⟩ := hspec
    have hGs : G (n + 1) = insert (bezU θ b₀) (insert (bezV θ a₀ b₀) (G n)) := by
      rw [G_succ]; simp only [nextG]
      rw [ite_eq_right (by omega), dite_eq_left hex]
    have huG : bezU θ b₀ ∈ G (n + 1) := by rw [hGs]; exact Set.mem_insert _ _
    have hvG : bezV θ a₀ b₀ ∈ G (n + 1) := by
      rw [hGs]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have e1' : (a : ℝ*) = d₀ * a₀ := by rw [← e1, htgt]
    have e2' : (b : ℝ*) = d₀ * b₀ := by rw [← e2, htgt]
    refine ⟨_, a₀, b₀, _, _, dq_le_D n hd₀, dq_le_D n (dz_le_dq _ _ ha₀),
      dq_le_D n (dz_le_dq _ _ hb₀), mem_D_of_G huG, mem_D_of_G hvG, e1', e2', ?_⟩
    have hb : b₀ ≠ 0 := hb₀0
    simp only [bezU, bezV]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hb]
    ring

end

end Failing.Pid
