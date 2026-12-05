module

public import Failing.Model
public import Failing.Fresh
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

/-!
# Existence of the residues `τ` (B4 §2.4, freezing; cold read C5 §4)

We construct `τ` satisfying `(*)` (`Star`) together with a freezing `Schedule`.

`padic_indep` (`ℚ_ℓ` contains a countable family algebraically independent over `ℚ`) is proved
below from the uncountability of `ℚ_ℓ`.  The fresh-point lemma is proved in `Failing/Fresh.lean`:
* `fresh_point`: for `T ∈ ℤ[x⃗]` irreducible in `ℚ[x⃗]` and `g` not divisible by `T`, there are
  arbitrarily large primes `ℓ` and integer points `a` with `ℓ ∣ T(a)` and `ℓ ∤ g(a)`
  (B4 "a fresh prime exists", via a generic line and Schur's theorem; cold-read C5 §4.3).
-/

open MvPolynomial

namespace Failing

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- Integer polynomials into `P`. -/
noncomputable abbrev toP : MvPolynomial ℕ ℤ →+* P := MvPolynomial.map (Int.castRingHom ℚ)

section PadicIndep
open Cardinal
lemma padic_uncountable (ℓ : Nat.Primes) : ℵ₀ < #ℚ_[ℓ] :=
  aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ])

lemma padic_transcendental (ℓ : Nat.Primes) :
    Algebra.Transcendental ℚ ℚ_[ℓ] := by
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℚ_[ℓ]
  rw [Cardinal.mk_eq_aleph0 ℚ, max_self] at h1
  exact (padic_uncountable ℓ).not_ge h1

/-- Scaling the variables by nonzero constants preserves algebraic independence. -/
lemma algIndep_smul_const {ι K E : Type*} [Field K] [CommRing E] [Algebra K E]
    {x : ι → E} (hx : AlgebraicIndependent K x) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent K (fun i => algebraMap K E (c i) * x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let σ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun i => C (c i) * X i
  let τ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun i => C (c i)⁻¹ * X i
  have hτσ : τ.comp σ = AlgHom.id K _ := by
    ext i
    simp only [σ, τ, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
      algebraMap_eq]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc i), C_1, one_mul]
  have hσ : Function.Injective σ := by
    intro a b h
    have := congrArg τ h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hτσ] at this
  have : (aeval fun i => algebraMap K E (c i) * x i) = (aeval x).comp σ := by
    ext i; simp [σ, Algebra.smul_def]
  rw [this]
  exact hx.comp hσ

/-- **Formerly Axiom 1, now proved.** `ℚ_ℓ` has infinite transcendence degree over `ℚ`:
it is uncountable, so a transcendence basis cannot be countable. -/
theorem padic_indep (ℓ : Nat.Primes) :
    ∃ y : ℕ → ℤ_[ℓ], AlgebraicIndependent ℚ (fun i => ((y i : ℤ_[ℓ]) : ℚ_[ℓ])) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℚ_[ℓ]
  haveI : Algebra.Transcendental ℚ ℚ_[ℓ] := padic_transcendental ℓ
  haveI : Nonempty s := hs.nonempty_iff_transcendental.2 inferInstance
  -- `s` is infinite, else `ℚ_ℓ` would be countable
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h := hs.lift_cardinalMk_eq_max_lift
    simp only [lift_id, lift_uzero, Cardinal.mk_eq_aleph0 ℚ] at h
    have hs0 : #s ≤ ℵ₀ := (lt_aleph0_of_finite s).le
    have : #ℚ_[ℓ] ≤ ℵ₀ := by rw [h]; simp [hs0]
    exact (padic_uncountable ℓ).not_ge this
  obtain ⟨e⟩ := Infinite.natEmbedding s |> fun e => (⟨e⟩ : Nonempty (ℕ ↪ s))
  let x : ℕ → ℚ_[ℓ] := fun i => (e i : ℚ_[ℓ])
  have hx : AlgebraicIndependent ℚ x := hs.1.comp _ e.injective
  -- scale each `x i` into `ℤ_ℓ`
  have hn : ∀ i, ∃ n : ℕ, ‖x i‖ ≤ (ℓ : ℝ) ^ n := fun i =>
    pow_unbounded_of_one_lt _ (by exact_mod_cast ℓ.2.one_lt) |>.imp fun _ h => h.le
  choose n hn using hn
  let c : ℕ → ℚ := fun i => (ℓ : ℚ) ^ n i
  have hc : ∀ i, c i ≠ 0 := fun i => pow_ne_zero _ (by exact_mod_cast ℓ.2.ne_zero)
  have hy := algIndep_smul_const hx c hc
  have hle : ∀ i, ‖algebraMap ℚ ℚ_[ℓ] (c i) * x i‖ ≤ 1 := by
    intro i
    rw [norm_mul]
    have : ‖algebraMap ℚ ℚ_[ℓ] (c i)‖ = ((ℓ : ℝ) ^ n i)⁻¹ := by
      simp [c, Padic.norm_p, inv_pow]
    rw [this, inv_mul_le_iff₀ (pow_pos (by exact_mod_cast ℓ.2.pos) _), mul_one]
    exact hn i
  exact ⟨fun i => ⟨_, hle i⟩, hy⟩

end PadicIndep

/-- **Fresh point (formerly Axiom 2; B4 §2.4, cold-read C5 §4.3).** Proved in `Failing/Fresh.lean`
via Gauss's lemma, elimination, and Schur's theorem. -/
theorem fresh_point (T g : MvPolynomial ℕ ℤ) (hT : Irreducible (toP T)) (hg : ¬ toP T ∣ toP g)
    (B : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ a : ℕ → ℤ, (ℓ : ℤ) ∣ eval a T ∧ ¬ (ℓ : ℤ) ∣ eval a g :=
  Fresh.fresh_point T g hT hg B

/-! ### Enumerating the irreducibles of `P` up to associates -/

/-- Every element of `P` has a nonzero integer multiple with integer coefficients. -/
lemma exists_int_multiple (f : P) : ∃ d : ℕ, d ≠ 0 ∧ C (d : ℚ) * f ∈ Set.range toP := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, ?_⟩
    rw [map_C, ← map_mul]
    congr 1
    simp [Rat.mul_den_eq_num]
  | add f g hf hg =>
    obtain ⟨d, hd, F, hF⟩ := hf
    obtain ⟨e, he, G, hG⟩ := hg
    refine ⟨d * e, mul_ne_zero hd he, C (e : ℤ) * F + C (d : ℤ) * G, ?_⟩
    rw [map_add, map_mul, map_mul, hF, hG, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast]
    push_cast
    rw [map_mul]; ring
  | mul_X f n hf =>
    obtain ⟨d, hd, F, hF⟩ := hf
    refine ⟨d, hd, F * X n, ?_⟩
    rw [map_mul, hF, map_X]; ring

/-- The irreducible associate classes of `P`. -/
def IrrClasses : Set (Associates P) := {a | Irreducible a}

lemma irrClasses_countable : IrrClasses.Countable :=
  (Set.countable_range (Associates.mk : P → Associates P)).mono (fun a _ => by
    obtain ⟨u, rfl⟩ := Associates.mk_surjective a; exact ⟨u, rfl⟩)

lemma X_irreducible (i : ℕ) : Irreducible (X i : P) := (X_prime : Prime (X i : P)).irreducible

lemma irrClasses_infinite : IrrClasses.Infinite := by
  have hinj : Function.Injective (fun i : ℕ => Associates.mk (X i : P)) := by
    intro i j h
    simp only [Associates.mk_eq_mk_iff_associated] at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨r, -, hr⟩ := isUnit_P.mp u.isUnit
    by_contra hij
    have := congrArg (fun f : P => f.coeff (Finsupp.single j 1)) hu
    simp only [hr, mul_comm (X i), coeff_C_mul, coeff_X'] at this
    simp [Finsupp.single_left_inj, hij] at this
  refine Set.infinite_of_injective_forall_mem hinj fun i => ?_
  show Irreducible (Associates.mk (X i : P))
  exact Associates.irreducible_mk.mpr (X_irreducible i)

noncomputable instance : Encodable IrrClasses := irrClasses_countable.toEncodable
instance : Infinite IrrClasses := irrClasses_infinite.to_subtype
noncomputable instance : Denumerable IrrClasses := Denumerable.ofEncodableOfInfinite _

/-- The `n`-th irreducible class, and a representative. -/
noncomputable def cls (n : ℕ) : IrrClasses := (Denumerable.eqv IrrClasses).symm n
noncomputable def rep (n : ℕ) : P := Classical.choose (Associates.mk_surjective (cls n).1)

lemma mk_rep (n : ℕ) : Associates.mk (rep n) = (cls n).1 :=
  Classical.choose_spec (Associates.mk_surjective (cls n).1)

lemma cls_injective : Function.Injective cls := (Denumerable.eqv IrrClasses).symm.injective

lemma rep_irreducible (n : ℕ) : Irreducible (rep n) := by
  have h := (cls n).2
  rw [← mk_rep n] at h
  exact Associates.irreducible_mk.mp h

lemma rep_not_associated {m n : ℕ} (h : m ≠ n) : ¬ Associated (rep m) (rep n) := by
  intro ha
  apply h
  have : (cls m).1 = (cls n).1 := by
    rw [← mk_rep m, ← mk_rep n]
    exact Associates.mk_eq_mk_iff_associated.mpr ha
  exact cls_injective (Subtype.ext this)

lemma rep_covers {u : P} (hu : Irreducible u) : ∃ n, Associated u (rep n) := by
  let a : IrrClasses := ⟨Associates.mk u, Associates.irreducible_mk.mpr hu⟩
  refine ⟨Denumerable.eqv IrrClasses a, ?_⟩
  have : cls (Denumerable.eqv IrrClasses a) = a := (Denumerable.eqv IrrClasses).symm_apply_apply a
  rw [← Associates.mk_eq_mk_iff_associated, mk_rep, this]

/-- Integer representatives `T n` of the irreducible classes. -/
noncomputable def scale (n : ℕ) : ℕ := Classical.choose (exists_int_multiple (rep n))

lemma scale_ne (n : ℕ) : scale n ≠ 0 := (Classical.choose_spec (exists_int_multiple (rep n))).1

noncomputable def T (n : ℕ) : MvPolynomial ℕ ℤ :=
  Classical.choose (Classical.choose_spec (exists_int_multiple (rep n))).2

lemma toP_T (n : ℕ) : toP (T n) = C (scale n : ℚ) * rep n :=
  Classical.choose_spec (Classical.choose_spec (exists_int_multiple (rep n))).2

lemma T_assoc (n : ℕ) : Associated (rep n) (toP (T n)) := by
  rw [toP_T]
  have hu : IsUnit (C (scale n : ℚ) : P) :=
    isUnit_P.mpr ⟨_, by exact_mod_cast scale_ne n, rfl⟩
  exact ⟨hu.unit, by rw [mul_comm]; rfl⟩

lemma T_irreducible (n : ℕ) : Irreducible (toP (T n)) :=
  (T_assoc n).irreducible (rep_irreducible n)

lemma T_not_associated {m n : ℕ} (h : m ≠ n) : ¬ Associated (toP (T m)) (toP (T n)) := fun ha =>
  rep_not_associated h (((T_assoc m).trans ha).trans (T_assoc n).symm)

lemma T_covers {u : P} (hu : Irreducible u) : ∃ n, Associated u (toP (T n)) := by
  obtain ⟨n, hn⟩ := rep_covers hu
  exact ⟨n, hn.trans (T_assoc n)⟩

lemma T_ne_zero (n : ℕ) : T n ≠ 0 := by
  intro h; have := T_irreducible n; rw [h, map_zero] at this; exact this.ne_zero rfl

/-! ### A nonzero polynomial over `𝔽_q` of total degree `< q` has a non-root -/

lemma exists_nonroot_fin {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) (hd : p.totalDegree < Fintype.card K) :
    ∃ x : Fin n → K, eval x p ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h := schwartz_zippel_totalDegree hp (Finset.univ : Finset K)
  have hall : ({f ∈ Fintype.piFinset fun _ => (Finset.univ : Finset K) | eval f p = 0} : Finset _) =
      Fintype.piFinset fun _ => (Finset.univ : Finset K) := by
    ext f; simp [hcon f]
  rw [hall, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_univ] at h
  have hK : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_fin, Nat.cast_pow, div_self (by positivity)] at h
  have : (p.totalDegree : ℚ≥0) / Fintype.card K < 1 := by
    rw [div_lt_one hK]; exact_mod_cast hd
  exact absurd h (not_le.mpr this)

lemma exists_nonroot {K : Type*} [Field K] [Fintype K] [DecidableEq K] {σ : Type*}
    (p : MvPolynomial σ K) (hp : p ≠ 0) (hd : p.totalDegree < Fintype.card K) :
    ∃ x : σ → K, eval x p ≠ 0 := by
  obtain ⟨n, f, hf, p', rfl⟩ := exists_fin_rename p
  have hp' : p' ≠ 0 := by rintro rfl; simp at hp
  have hdeg : p'.totalDegree ≤ (rename f p').totalDegree := by
    rcases isEmpty_or_nonempty (Fin n) with hE | hE
    · have : ∀ s : Fin n →₀ ℕ, s = 0 := fun s => Subsingleton.elim _ _
      simp [totalDegree, this]
    · have := totalDegree_rename_le (Function.invFun f) (rename f p')
      rwa [rename_rename, Function.invFun_comp hf, rename_id_apply] at this
  obtain ⟨x, hx⟩ := exists_nonroot_fin p' hp' (hdeg.trans_lt hd)
  refine ⟨Function.extend f x 0, ?_⟩
  rw [eval_rename]
  convert hx
  funext j
  exact hf.extend_apply x 0 j

lemma totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial ℕ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

/-! ### Fresh primes -/

lemma T_exists_coeff (n : ℕ) : ∃ m, (T n).coeff m ≠ 0 := by
  by_contra h
  push Not at h
  exact T_ne_zero n (MvPolynomial.ext _ _ (by simpa using h))

/-- A monomial where `T n` has a nonzero coefficient, and that coefficient. -/
noncomputable def mon (n : ℕ) : ℕ →₀ ℕ := Classical.choose (T_exists_coeff n)
noncomputable def c0 (n : ℕ) : ℤ := (T n).coeff (mon n)
lemma c0_ne (n : ℕ) : c0 n ≠ 0 := Classical.choose_spec (T_exists_coeff n)

/-- The product of the earlier `T`'s. -/
noncomputable def g (n : ℕ) : MvPolynomial ℕ ℤ := ∏ m ∈ Finset.range n, T m

lemma T_not_dvd_g (n : ℕ) : ¬ toP (T n) ∣ toP (g n) := by
  intro h
  rw [g, map_prod] at h
  obtain ⟨m, hm, hdvd⟩ := (Prime.dvd_finsetProd_iff (T_irreducible n).prime _).mp h
  have hmn : m ≠ n := (Finset.mem_range.mp hm).ne
  exact T_not_associated hmn.symm ((T_irreducible n).associated_of_dvd (T_irreducible m) hdvd)

lemma dvd_eval_g {ℓ : ℤ} {a : ℕ → ℤ} {m n : ℕ} (hmn : m < n) (h : ℓ ∣ eval a (T m)) :
    ℓ ∣ eval a (g n) := by
  rw [g, map_prod]
  exact (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hmn)))

lemma fresh (n B : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ max B (max 2 (c0 n).natAbs) < ℓ ∧
    ∃ a : ℕ → ℤ, (ℓ : ℤ) ∣ eval a (T n) ∧ ¬ (ℓ : ℤ) ∣ eval a (g n) :=
  fresh_point _ _ (T_irreducible n) (T_not_dvd_g n) _

noncomputable def nextℓ (n B : ℕ) : ℕ := Classical.choose (fresh n B)

/-- The fresh primes `ℓ_n`, strictly increasing. -/
noncomputable def ℓs : ℕ → ℕ
  | 0 => nextℓ 0 0
  | k + 1 => nextℓ (k + 1) (ℓs k)

noncomputable def prevB : ℕ → ℕ
  | 0 => 0
  | k + 1 => ℓs k

lemma ℓs_eq (n : ℕ) : ℓs n = nextℓ n (prevB n) := by cases n <;> rfl

lemma ℓs_spec (n : ℕ) : (ℓs n).Prime ∧ max (prevB n) (max 2 (c0 n).natAbs) < ℓs n ∧
    ∃ a : ℕ → ℤ, ((ℓs n : ℕ) : ℤ) ∣ eval a (T n) ∧ ¬ ((ℓs n : ℕ) : ℤ) ∣ eval a (g n) := by
  rw [ℓs_eq]; exact Classical.choose_spec (fresh n (prevB n))

lemma ℓs_prime (n : ℕ) : (ℓs n).Prime := (ℓs_spec n).1
lemma ℓs_gt_two (n : ℕ) : 2 < ℓs n := by have := (ℓs_spec n).2.1; omega
lemma ℓs_gt_c0 (n : ℕ) : (c0 n).natAbs < ℓs n := by have := (ℓs_spec n).2.1; omega

lemma ℓs_strictMono : StrictMono ℓs := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := (ℓs_spec (k + 1)).2.1
  simp only [prevB] at this
  omega

/-- The integer point chosen at the fresh prime `ℓ_n`. -/
noncomputable def pts (n : ℕ) : ℕ → ℤ := Classical.choose (ℓs_spec n).2.2

lemma pts_spec (n : ℕ) : ((ℓs n : ℕ) : ℤ) ∣ eval (pts n) (T n) ∧
    ¬ ((ℓs n : ℕ) : ℤ) ∣ eval (pts n) (g n) := Classical.choose_spec (ℓs_spec n).2.2

/-! ### Fillers -/

/-- `Good q N`: the first `N` of the `T`'s are nonzero mod `q` and have total degree sum `< q`. -/
def Good (q N : ℕ) : Prop :=
  (∑ m ∈ Finset.range N, (T m).totalDegree) < q ∧ ∀ m < N, (c0 m).natAbs < q

noncomputable def Nq (q : ℕ) : ℕ := by
  classical exact Nat.findGreatest (Good q) q

lemma good_Nq {q : ℕ} (hq : 0 < q) : Good q (Nq q) := by
  classical
  unfold Nq
  exact Nat.findGreatest_spec (P := Good q) (Nat.zero_le q) ⟨by simpa using hq, by simp⟩

/-- Threshold beyond which every filler avoids `T 0, …, T n`. -/
noncomputable def thr (n : ℕ) : ℕ :=
  n + 1 + ∑ m ∈ Finset.range (n + 1), ((T m).totalDegree + (c0 m).natAbs)

lemma lt_Nq {n q : ℕ} (hq : thr n < q) : n < Nq q := by
  classical
  have hgood : Good q (n + 1) := by
    refine ⟨?_, fun m hm => ?_⟩
    · have : ∑ m ∈ Finset.range (n + 1), (T m).totalDegree ≤ thr n := by
        unfold thr
        have := Finset.sum_le_sum (s := Finset.range (n + 1))
          (fun m _ => Nat.le_add_right ((T m).totalDegree) (c0 m).natAbs)
        omega
      omega
    · have : (c0 m).natAbs ≤ thr n := by
        unfold thr
        have h1 := Finset.single_le_sum (f := fun m => (T m).totalDegree + (c0 m).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm)
        have h2 : (c0 m).natAbs ≤ (T m).totalDegree + (c0 m).natAbs := Nat.le_add_left _ _
        omega
      omega
  have : n + 1 ≤ Nq q := by
    unfold Nq
    exact Nat.le_findGreatest (by unfold thr at hq; omega) hgood
  omega

lemma T_map_ne_zero (q : ℕ) [Fact q.Prime] {m : ℕ} (hm : (c0 m).natAbs < q) :
    map (Int.castRingHom (ZMod q)) (T m) ≠ 0 := by
  intro h
  have := congrArg (fun f => f.coeff (mon m)) h
  have h0 : ((T m).coeff (mon m) : ZMod q) = 0 := by
    have h' := this; simp only [coeff_map, eq_intCast] at h'; simpa using h'
  have this := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have h2 : q ∣ (c0 m).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr this
    simpa [c0] using this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (c0_ne m)) h2
  omega

lemma eval_cast_zmod (q : ℕ) (b : ℕ → ℤ) (F : MvPolynomial ℕ ℤ) :
    ((eval b F : ℤ) : ZMod q) = eval (fun i => (b i : ZMod q)) (map (Int.castRingHom (ZMod q)) F) := by
  have : (Int.castRingHom (ZMod q)).comp (eval b) =
      (eval (fun i => (b i : ZMod q))).comp (map (Int.castRingHom (ZMod q))) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro i; simp
  exact congrArg (fun φ : MvPolynomial ℕ ℤ →+* ZMod q => φ F) this

/-- At every prime `q`, a point avoiding `T 0, …, T (Nq q - 1)` mod `q`. -/
lemma filler (q : Nat.Primes) : ∃ b : ℕ → ℤ, ∀ m < Nq q, ¬ ((q : ℕ) : ℤ) ∣ eval b (T m) := by
  classical
  have hq0 : 0 < (q : ℕ) := q.property.pos
  obtain ⟨hdeg, hc⟩ := good_Nq hq0
  set G := ∏ m ∈ Finset.range (Nq q), map (Int.castRingHom (ZMod q)) (T m)
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm =>
    T_map_ne_zero q (hc m (Finset.mem_range.mp hm))
  have hGd : G.totalDegree < Fintype.card (ZMod q) := by
    rw [ZMod.card]
    refine lt_of_le_of_lt ((totalDegree_finsetProd _ _).trans ?_) hdeg
    exact Finset.sum_le_sum fun m _ => totalDegree_map_le' _ _
  obtain ⟨x, hx⟩ := exists_nonroot G hG hGd
  refine ⟨fun i => ((x i).val : ℤ), fun m hm h => ?_⟩
  have h0 : ((eval (fun i => ((x i).val : ℤ)) (T m) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [eval_cast_zmod] at h0
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
  apply hx
  simp only [G, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hm) h0

noncomputable def fillB (q : Nat.Primes) : ℕ → ℤ := Classical.choose (filler q)

lemma fillB_spec (q : Nat.Primes) {m : ℕ} (hm : m < Nq q) : ¬ ((q : ℕ) : ℤ) ∣ eval (fillB q) (T m) :=
  Classical.choose_spec (filler q) m hm

/-! ### The residues and the points `τ` -/

open Classical in
/-- The residue vector at `ℓ`: the fresh point if `ℓ = ℓ_n`, else the filler point. -/
noncomputable def res (ℓ : Nat.Primes) : ℕ → ℤ :=
  if h : ∃ n, ℓs n = ℓ then pts (Nat.find h) else fillB ℓ

lemma res_fresh (n : ℕ) : res ⟨ℓs n, ℓs_prime n⟩ = pts n := by
  classical
  have h : ∃ k, ℓs k = (⟨ℓs n, ℓs_prime n⟩ : Nat.Primes) := ⟨n, rfl⟩
  unfold res
  rw [dif_pos h]
  congr 1
  exact ℓs_strictMono.injective (Nat.find_spec h)

lemma res_filler {ℓ : Nat.Primes} (h : ¬ ∃ n, ℓs n = ℓ) : res ℓ = fillB ℓ := by
  classical
  unfold res
  rw [dif_neg h]

noncomputable def yy (ℓ : Nat.Primes) : ℕ → ℤ_[ℓ] := Classical.choose (padic_indep ℓ)

lemma yy_indep (ℓ : Nat.Primes) : AlgebraicIndependent ℚ (fun i => ((yy ℓ i : ℤ_[ℓ]) : ℚ_[ℓ])) :=
  Classical.choose_spec (padic_indep ℓ)

/-- **The residues `τ`**: `τ ℓ i = res ℓ i + ℓ · y_{ℓ,i}`. -/
noncomputable def τ₀ (ℓ : Nat.Primes) (i : ℕ) : ℤ_[ℓ] := (res ℓ i : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) * yy ℓ i

/-- The value of an integer polynomial, computed in `ℤ_ℓ`. -/
lemma ev_toP (ℓ : Nat.Primes) (F : MvPolynomial ℕ ℤ) :
    ev τ₀ ℓ (toP F) = ((eval₂ (Int.castRingHom ℤ_[ℓ]) (τ₀ ℓ) F : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  have : (ev τ₀ ℓ).comp toP =
      (PadicInt.Coe.ringHom).comp (eval₂Hom (Int.castRingHom ℤ_[ℓ]) (τ₀ ℓ)) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [ev]
    · intro i; simp [ev]
  exact congrArg (fun φ : MvPolynomial ℕ ℤ →+* ℚ_[ℓ] => φ F) this

lemma toZMod_eval (ℓ : Nat.Primes) (F : MvPolynomial ℕ ℤ) :
    PadicInt.toZMod (eval₂ (Int.castRingHom ℤ_[ℓ]) (τ₀ ℓ) F) = ((eval (res ℓ) F : ℤ) : ZMod ℓ) := by
  rw [eval_cast_zmod, eval_map, eval₂_comp_left]
  congr 1
  · ext z; simp
  · funext i
    simp [τ₀, Function.comp]

lemma normT_le (ℓ : Nat.Primes) (F : MvPolynomial ℕ ℤ) : ‖ev τ₀ ℓ (toP F)‖ ≤ 1 := by
  rw [ev_toP, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _

lemma normT_lt_iff (ℓ : Nat.Primes) (F : MvPolynomial ℕ ℤ) :
    ‖ev τ₀ ℓ (toP F)‖ < 1 ↔ ((ℓ : ℕ) : ℤ) ∣ eval (res ℓ) F := by
  rw [ev_toP, ← PadicInt.norm_def, PadicInt.norm_lt_one_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← toZMod_eval, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

/-! ### Hypothesis `(*)` for `τ₀` -/

lemma ev_eq_aeval (ℓ : Nat.Primes) (f : P) :
    ev τ₀ ℓ f = aeval (fun i => ((τ₀ ℓ i : ℤ_[ℓ]) : ℚ_[ℓ])) f := by
  have : ev τ₀ ℓ = (aeval (fun i => ((τ₀ ℓ i : ℤ_[ℓ]) : ℚ_[ℓ]))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [ev]
    · intro i; simp [ev]
  rw [this]; rfl

lemma ev_ne_zero (ℓ : Nat.Primes) {f : P} (hf : f ≠ 0) : ev τ₀ ℓ f ≠ 0 := by
  set r : ℕ → ℚ := fun i => (res ℓ i : ℚ)
  set L : ℚ := ((ℓ : ℕ) : ℚ)
  have hL : L ≠ 0 := by simp [L, ℓ.property.ne_zero]
  set φ : ℕ → P := fun i => C (r i) + C L * X i
  set ψ : ℕ → P := fun i => C L⁻¹ * (X i - C (r i))
  have hinv : ∀ f : P, bind₁ ψ (bind₁ φ f) = f := by
    intro f
    rw [bind₁_bind₁]
    have : (fun i => bind₁ ψ (φ i)) = X := by
      funext i
      simp only [φ, ψ, map_add, map_mul, bind₁_C_right, bind₁_X_right]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hL, map_one, one_mul]; ring
    rw [this, bind₁_X_left]; rfl
  have hφ : bind₁ φ f ≠ 0 := fun h => hf (by rw [← hinv f, h, map_zero])
  rw [ev_eq_aeval]
  have hτ : (fun i => ((τ₀ ℓ i : ℤ_[ℓ]) : ℚ_[ℓ])) =
      fun i => aeval (fun i => ((yy ℓ i : ℤ_[ℓ]) : ℚ_[ℓ])) (φ i) := by
    funext i
    simp [τ₀, φ, r, L]
  rw [hτ, ← aeval_bind₁]
  intro h0
  exact hφ ((yy_indep ℓ).eq_zero_of_aeval_eq_zero _ h0)

def Bad (f : P) : Set Nat.Primes := {ℓ | ‖ev τ₀ ℓ f‖ ≠ 1}

lemma primes_le_finite (N : ℕ) : {ℓ : Nat.Primes | (ℓ : ℕ) ≤ N}.Finite := by
  have : {ℓ : Nat.Primes | (ℓ : ℕ) ≤ N} = Subtype.val ⁻¹' (Set.Iic N) := rfl
  rw [this]
  exact (Set.finite_Iic N).preimage Subtype.val_injective.injOn

lemma bad_mul (f h : P) : Bad (f * h) ⊆ Bad f ∪ Bad h := by
  intro ℓ hℓ
  by_contra hc
  simp only [Set.mem_union, Bad, Set.mem_setOf_eq, not_or, not_not] at hc
  apply hℓ
  show ‖ev τ₀ ℓ (f * h)‖ = 1
  rw [map_mul, norm_mul, hc.1, hc.2, one_mul]

lemma bad_C {q : ℚ} (hq : q ≠ 0) : (Bad (C q)).Finite := by
  refine (primes_le_finite (q.num.natAbs * q.den)).subset fun ℓ hℓ => ?_
  simp only [Bad, Set.mem_setOf_eq, ev_C, Padic.eq_padicNorm] at hℓ
  simp only [Set.mem_setOf_eq]
  by_contra hlt
  push Not at hlt
  apply hℓ
  have hnum : padicNorm ℓ (q.num : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]
    intro hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq))
      (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
    have h2 : q.num.natAbs ≤ q.num.natAbs * q.den := Nat.le_mul_of_pos_right _ q.den_pos
    omega
  have hden : padicNorm ℓ ((q.den : ℤ) : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]
    intro hd
    have := Nat.le_of_dvd q.den_pos (by exact_mod_cast hd)
    have h2 : q.den ≤ q.num.natAbs * q.den :=
      Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq))
    omega
  have : q = (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by push_cast; exact (Rat.num_div_den q).symm
  rw [this, padicNorm.div, hnum, hden]; norm_num

lemma bad_T (n : ℕ) : (Bad (toP (T n))).Finite := by
  refine (primes_le_finite (max (ℓs n) (thr n))).subset fun ℓ hℓ => ?_
  simp only [Bad, Set.mem_setOf_eq] at hℓ
  have hlt : ‖ev τ₀ ℓ (toP (T n))‖ < 1 := lt_of_le_of_ne (normT_le ℓ _) hℓ
  rw [normT_lt_iff] at hlt
  simp only [Set.mem_setOf_eq]
  by_cases hf : ∃ k, ℓs k = ℓ
  · obtain ⟨k, hk⟩ := hf
    have hℓ' : ℓ = ⟨ℓs k, ℓs_prime k⟩ := Subtype.ext hk.symm
    subst hℓ'
    rw [res_fresh] at hlt
    by_contra hgt
    have hkn : n < k := by
      by_contra hkn; push Not at hkn
      exact hgt (le_max_of_le_left (ℓs_strictMono.monotone hkn))
    exact (pts_spec k).2 (dvd_eval_g hkn hlt)
  · rw [res_filler hf] at hlt
    by_contra hgt
    have : thr n < ℓ := by
      push Not at hgt; exact lt_of_le_of_lt (le_max_right _ _) hgt
    exact fillB_spec ℓ (lt_Nq this) hlt

theorem star : Star τ₀ := by
  refine ⟨fun f hf ℓ => ev_ne_zero ℓ hf, fun f hf => ?_⟩
  show (Bad f).Finite
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ x hx =>
    obtain ⟨q, hq, rfl⟩ := isUnit_P.mp hx
    exact bad_C hq
  | h₃ a p ha hp ih =>
    refine Set.Finite.subset (Set.Finite.union ?_ (ih ha)) (bad_mul p a)
    obtain ⟨n, u, hu⟩ := T_covers hp.irreducible
    obtain ⟨r, hr, hur⟩ := isUnit_P.mp u.isUnit
    have hp' : p = toP (T n) * C r⁻¹ := by
      rw [← hu, hur, mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, mul_one]
    rw [hp']
    exact Set.Finite.subset (Set.Finite.union (bad_T n) (bad_C (inv_ne_zero hr))) (bad_mul _ _)

/-! ### The freezing schedule for `τ₀` -/

lemma toP_T_ne (n : ℕ) : toP (T n) ≠ 0 := (T_irreducible n).ne_zero

noncomputable def qn (n : ℕ) : ℚ := Classical.choose (exists_unitVal τ₀ star (toP_T_ne n))
lemma qn_ne (n : ℕ) : qn n ≠ 0 := (Classical.choose_spec (exists_unitVal τ₀ star (toP_T_ne n))).1
lemma qn_unitVal (n : ℕ) : UnitVal τ₀ (C (qn n) * toP (T n)) :=
  (Classical.choose_spec (exists_unitVal τ₀ star (toP_T_ne n))).2

/-- The normalised primes `π_n = q_n · T_n`. -/
noncomputable def πn (n : ℕ) : P := C (qn n) * toP (T n)

lemma norm_q_mul (n : ℕ) (ℓ : Nat.Primes) :
    ‖((qn n : ℚ) : ℚ_[ℓ])‖ * ‖ev τ₀ ℓ (toP (T n))‖ = 1 := by
  have := qn_unitVal n ℓ; rwa [ev_C_mul] at this

lemma coeff_πn (n : ℕ) (m : ℕ →₀ ℕ) : (πn n).coeff m = qn n * ((T n).coeff m : ℚ) := by
  simp [πn, coeff_C_mul, coeff_map]

/-- The fresh prime as an element of `Nat.Primes`. -/
noncomputable def Lp (n : ℕ) : Nat.Primes := ⟨ℓs n, ℓs_prime n⟩

lemma padicNorm_qn (n : ℕ) (ℓ : Nat.Primes) :
    (padicNorm (ℓ : ℕ) (qn n) : ℝ) = ‖((qn n : ℚ) : ℚ_[ℓ])‖ := (Padic.eq_padicNorm _).symm

noncomputable def schedule : Schedule τ₀ where
  D :=
    { π := πn
      ℓ := ℓs
      prime := ℓs_prime
      odd := fun n => (ℓs_gt_two n).ne'
      bad := by
        intro n
        haveI := Fact.mk (ℓs_prime n)
        intro h
        have h1 := h (mon n)
        rw [coeff_πn, padicNorm.mul] at h1
        have hc : padicNorm (ℓs n) ((T n).coeff (mon n) : ℚ) = 1 := by
          rw [padicNorm.int_eq_one_iff]
          intro hd
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr (c0_ne n))
            (by simpa [c0] using Int.natAbs_dvd_natAbs.mpr hd)
          have := ℓs_gt_c0 n
          omega
        rw [hc, mul_one] at h1
        have hlt : ‖ev τ₀ (Lp n) (toP (T n))‖ < 1 := by
          rw [normT_lt_iff, Lp, res_fresh]; exact (pts_spec n).1
        have hq := norm_q_mul n (Lp n)
        have hq1 : ‖((qn n : ℚ) : ℚ_[Lp n])‖ ≤ 1 := by
          rw [← padicNorm_qn]; exact_mod_cast h1
        have : ‖((qn n : ℚ) : ℚ_[Lp n])‖ * ‖ev τ₀ (Lp n) (toP (T n))‖ < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hq1) hlt
        linarith
      good := by
        intro m n hmn
        haveI := Fact.mk (ℓs_prime n)
        intro c
        rw [coeff_πn, padicNorm.mul]
        have hT1 : ‖ev τ₀ (Lp n) (toP (T m))‖ = 1 := by
          refine le_antisymm (normT_le _ _) (not_lt.mp fun hlt => ?_)
          rw [normT_lt_iff, Lp, res_fresh] at hlt
          exact (pts_spec n).2 (dvd_eval_g hmn hlt)
        have hq := norm_q_mul m (Lp n)
        rw [hT1, mul_one, ← padicNorm_qn] at hq
        have hq' : padicNorm (ℓs n) (qn m) = 1 := by exact_mod_cast hq
        rw [hq', one_mul]
        exact padicNorm.of_int _ }
  covers := by
    intro u hU hirr
    obtain ⟨n, w, hw⟩ := T_covers hirr
    obtain ⟨r, hr, hwr⟩ := isUnit_P.mp w.isUnit
    -- u * C r = T n, so u = C s * π n with s = (r * q n)⁻¹
    set s : ℚ := (r * qn n)⁻¹
    have hs0 : s ≠ 0 := inv_ne_zero (mul_ne_zero hr (qn_ne n))
    have hus : u = C s * πn n := by
      have : C s * πn n = u := by
        simp only [πn]
        rw [← hw, hwr]
        rw [show C s * (C (qn n) * (u * C r)) = C (s * qn n * r) * u by simp only [map_mul]; ring]
        rw [show s * qn n * r = 1 by simp only [s]; field_simp; exact div_self (qn_ne n)]
        simp
      exact this.symm
    have hnorm : ∀ ℓ : Nat.Primes, ‖((s : ℚ) : ℚ_[ℓ])‖ = 1 := by
      intro ℓ
      have h1 := hU ℓ
      rw [hus, ev_C_mul] at h1
      have h2 : ‖ev τ₀ ℓ (πn n)‖ = 1 := qn_unitVal n ℓ
      rw [h2, mul_one] at h1
      exact h1
    have hsM : C s ∈ M τ₀ := fun ℓ => by rw [ev_C]; exact (hnorm ℓ).le
    have hsM' : C s⁻¹ ∈ M τ₀ := fun ℓ => by
      rw [ev_C, Rat.cast_inv, norm_inv, hnorm ℓ, inv_one]
    obtain ⟨v, hv⟩ := (rat_mem_iff_int τ₀ s).mp hsM
    obtain ⟨w', hw'⟩ := (rat_mem_iff_int τ₀ s⁻¹).mp hsM'
    have hvw : (v : ℚ) * w' = 1 := by rw [← hv, ← hw', mul_inv_cancel₀ hs0]
    refine ⟨n, ?_⟩
    rcases int_unit hvw with h1 | h1
    · left; rw [hus, hv, h1]; simp
    · right; rw [hus, hv, h1]; simp

/-! ### The main theorem -/

/-- **Theorem 1 (ring-theoretic part, no axioms beyond Lean's own).** There are residues `τ` such that
`M = R_τ` satisfies `(*)`, and no two primes of `M` sum to `2x₀ + 2k` for any `k ∈ ℤ`.
More precisely, two primes of `M` summing to an integer polynomial are both standard or opposite. -/
theorem failing_model : ∃ τ : ∀ ℓ : Nat.Primes, ℕ → ℤ_[ℓ], Star τ ∧
    (∀ A B : M τ, Prime A → Prime B → A.1 + B.1 ∈ IntPoly →
      (StdPrime A.1 ∧ StdPrime B.1) ∨ B = -A) ∧
    (∀ (k : ℤ) (A B : M τ), Prime A → Prime B → A + B ≠ ⟨target k, target_mem τ k⟩) :=
  ⟨τ₀, star, fun _ _ hA hB hAB => M_no_sum τ₀ star schedule hA hB hAB,
    fun k _ _ hA hB => M_goldbach_fails τ₀ star schedule k hA hB⟩

end Failing
