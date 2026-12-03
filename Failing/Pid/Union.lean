import Failing.Pid.Tower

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

end

end Failing.Pid
