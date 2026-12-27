module

public import Failing.Pid.ZForm
public import Failing.Pid.FreshPt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# Freezing (B5 Theorem 2): the enumeration of primitive primes and the schedule of decisions

The two point-existence statements are about the finitely generated `ℤ`-algebras `ℤ[G N]` (B5 §2.4,
"Such ℓ_n exist" and the bound `B_n`). They are proved in `FreshPt.lean` and `Points.lean`.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal Polynomial

noncomputable section

/-- **Fresh points (B5 Thm 2 stage 1; Zariski's lemma + Schur).** If `t` is prime in `ℚ[G N]`
and does not divide `g`, then for infinitely many primes `ℓ` there is a point of `ℤ[G N]` mod `ℓ`
killing `t` but not `g`. -/
theorem fresh_point_D (N : ℕ) (t g : DZ (G N))
    (ht : Prime (⟨t, dz_le_dq _ _ t.2⟩ : DQ (G N)))
    (htg : ¬ (⟨t, dz_le_dq _ _ t.2⟩ : DQ (G N)) ∣ ⟨g, dz_le_dq _ _ g.2⟩) (B : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ ρ : DZ (G N) →+* ZMod ℓ, ρ t = 0 ∧ ρ g ≠ 0 :=
  fresh_point N t g ht htg B

/-- **Filler points (B5 Thm 2, the bound `B_n`; free generators + nonvanishing mod `q`).** A nonzero
element of `ℤ[G N]` is nonzero at some point mod `q`, for every large prime `q`. -/
theorem filler_point_D (N : ℕ) (g : DZ (G N)) (hg : g ≠ 0) :
    ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → ∃ ρ : DZ (G N) →+* ZMod q, ρ g ≠ 0 :=
  filler_point N g hg

/-! ### A point of the base level at every prime -/

lemma omega_transcZ : Transcendental ℤ ω := by
  rintro ⟨p, hp0, hpt⟩
  apply omega_transc
  refine ⟨p.map (Int.castRingHom ℚ), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hp0
  · rw [aeval_def, eval₂_map]
    have : (algebraMap ℚ ℝ*).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ* := by ext x; simp
    rw [this]; exact hpt

lemma base_point (q : ℕ) : Nonempty (DZ (G 0) →+* ZMod q) := by
  have hG : DZ (G 0) = Algebra.adjoin ℤ {ω} := by rw [G_zero]; rfl
  let e := (Polynomial.algEquivOfTranscendental ℤ ω omega_transcZ).symm
  let φ : ℤ[X] →+* ZMod q := (Polynomial.evalRingHom 0).comp (mapRingHom (Int.castRingHom _))
  exact ⟨(φ.comp e.toAlgHom.toRingHom).comp (Subalgebra.equivOfEq _ _ hG).toAlgHom.toRingHom⟩

/-! ### Countability of `D` and the enumeration of prime classes -/

lemma D_countable : (D : Set ℝ*).Countable := by
  refine (Set.countable_iUnion fun n => dq_countable n).mono fun x hx => ?_
  obtain ⟨n, hn⟩ := mem_D.1 hx
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- Prime classes of `D`. -/
def PCls : Set (Associates D) := {a | ∃ p : D, Prime p ∧ Associates.mk p = a}

instance : Countable PCls := by
  haveI : Countable D := D_countable.to_subtype
  have h : PCls ⊆ Set.range (Associates.mk : D → Associates D) := by
    rintro a ⟨p, -, h⟩; exact ⟨p, h⟩
  exact ((Set.countable_range _).mono h).to_subtype

lemma exists_code : ∃ f : PCls → ℕ, Function.Injective f := exists_injective_nat _

def code : PCls → ℕ := exists_code.choose
lemma code_inj : Function.Injective code := exists_code.choose_spec

open Classical in
/-- The class with code `n`, if any. -/
def cls (n : ℕ) : Option PCls := if h : ∃ s, code s = n then some h.choose else none

lemma cls_code (s : PCls) : cls (code s) = some s := by
  classical
  have h : ∃ s', code s' = code s := ⟨s, rfl⟩
  simp only [cls, dite_eq_left h]
  exact congrArg some (code_inj h.choose_spec)

lemma cls_some {n : ℕ} {s : PCls} (h : cls n = some s) : code s = n := by
  classical
  unfold cls at h
  split_ifs at h with hc
  · rw [← Option.some_inj.1 h]; exact hc.choose_spec

/-- A prime representative of a class. -/
def rep (s : PCls) : D := s.2.choose
lemma rep_prime (s : PCls) : Prime (rep s) := s.2.choose_spec.1
lemma rep_mk (s : PCls) : Associates.mk (rep s) = s.1 := s.2.choose_spec.2

/-- The primitive normalisation of a class representative. -/
def repc (s : PCls) : ℚ :=
  (exists_primitive (rep s).2 (fun h => (rep_prime s).ne_zero (Subtype.ext h))).choose
lemma repc_ne (s : PCls) : repc s ≠ 0 :=
  (exists_primitive (rep s).2 (fun h => (rep_prime s).ne_zero (Subtype.ext h))).choose_spec.1
lemma repc_prim (s : PCls) : Primitive ((repc s : ℝ*) * rep s) :=
  (exists_primitive (rep s).2 (fun h => (rep_prime s).ne_zero (Subtype.ext h))).choose_spec.2

/-- `T n`: the primitive prime with code `n`, or `1` if there is none. -/
def T (n : ℕ) : ℝ* := match cls n with
  | some s => (repc s : ℝ*) * rep s
  | none => 1

def HasT (n : ℕ) : Prop := (cls n).isSome

lemma T_mem_D (n : ℕ) : T n ∈ D := by
  unfold T
  cases cls n with
  | some s => exact mul_mem (by simpa using Subalgebra.algebraMap_mem D (repc s)) (rep s).2
  | none => exact one_mem _

lemma T_mem_DZ (n : ℕ) : T n ∈ DZω := by
  unfold T
  cases cls n with
  | some s => exact (repc_prim s).1
  | none => exact one_mem _

lemma T_assoc_rep {n : ℕ} {s : PCls} (h : cls n = some s) :
    Associated (rep s) (⟨T n, T_mem_D n⟩ : D) := by
  have hu : IsUnit (algebraMap ℚ D (repc s)) := (isUnit_iff_ne_zero.2 (repc_ne s)).map _
  refine ⟨hu.unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  simp only [T, h]
  rw [mul_comm]; simp

lemma T_prime {n : ℕ} (h : HasT n) : Prime (⟨T n, T_mem_D n⟩ : D) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  exact (T_assoc_rep hs).prime (rep_prime s)

lemma T_primitive {n : ℕ} (h : HasT n) : Primitive (T n) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  have : T n = (repc s : ℝ*) * rep s := by simp only [T, hs]
  rw [this]; exact repc_prim s

lemma T_one {n : ℕ} (h : ¬ HasT n) : T n = 1 := by
  have : cls n = none := by simpa [HasT] using h
  simp only [T, this]

lemma T_ne_zero (n : ℕ) : T n ≠ 0 := by
  by_cases h : HasT n
  · exact fun h0 => (T_prime h).ne_zero (Subtype.ext h0)
  · rw [T_one h]; exact one_ne_zero

lemma T_not_assoc {m n : ℕ} (hm : HasT m) (hn : HasT n) (hmn : m ≠ n) :
    ¬ Associated (⟨T m, T_mem_D m⟩ : D) ⟨T n, T_mem_D n⟩ := by
  intro ha
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hn
  have h1 : Associates.mk (rep s) = Associates.mk (rep s') :=
    Associates.mk_eq_mk_iff_associated.2 ((T_assoc_rep hs).trans (ha.trans (T_assoc_rep hs').symm))
  rw [rep_mk, rep_mk] at h1
  have hss : s = s' := Subtype.ext h1
  subst hss
  exact hmn ((cls_some hs).symm.trans (cls_some hs'))

lemma T_covers (p : D) (hp : Prime p) : ∃ n, HasT n ∧ Associated p ⟨T n, T_mem_D n⟩ := by
  set s : PCls := ⟨Associates.mk p, p, hp, rfl⟩
  have hs : cls (code s) = some s := cls_code s
  refine ⟨code s, by simp [HasT, hs], ?_⟩
  have h1 : Associated p (rep s) := Associates.mk_eq_mk_iff_associated.1 (by rw [rep_mk])
  exact h1.trans (T_assoc_rep hs)

/-! ### Levels and the products `g n = ∏_{m<n} T m` -/

open Classical in
def lvT (n : ℕ) : ℕ := Nat.find (mem_DZ.1 (T_mem_DZ n))

def Nlev (n : ℕ) : ℕ := (Finset.range (n + 1)).sup lvT

lemma Nlev_mono : Monotone Nlev := fun _ _ h =>
  Finset.sup_mono (Finset.range_subset_range.2 (by omega))

lemma T_mem_lev {m n : ℕ} (h : m ≤ n) : T m ∈ DZ (G (Nlev n)) := by
  classical
  have h1 : lvT m ≤ Nlev n := Finset.le_sup (f := lvT) (Finset.mem_range.2 (by omega))
  exact dzG_mono h1 (Nat.find_spec (mem_DZ.1 (T_mem_DZ m)))

/-- `T m` as an element of level `N n`. -/
def TL (n m : ℕ) (h : m ≤ n) : DZ (G (Nlev n)) := ⟨T m, T_mem_lev h⟩

def gL (n : ℕ) : DZ (G (Nlev n)) := ∏ m ∈ (Finset.range n).attach,
  TL n m (Nat.le_of_lt (Finset.mem_range.1 m.2))

def gL' (n : ℕ) : DZ (G (Nlev n)) := ∏ m ∈ (Finset.range (n + 1)).attach,
  TL n m (Nat.lt_succ_iff.1 (Finset.mem_range.1 m.2))

lemma gL_val (n : ℕ) : (gL n : ℝ*) = ∏ m ∈ Finset.range n, T m := by
  rw [gL]; push_cast
  exact Finset.prod_attach (Finset.range n) T

lemma gL'_val (n : ℕ) : (gL' n : ℝ*) = ∏ m ∈ Finset.range (n + 1), T m := by
  rw [gL']; push_cast
  exact Finset.prod_attach (Finset.range (n + 1)) T

lemma gL_ne (n : ℕ) : gL n ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  rw [gL_val] at this
  exact Finset.prod_ne_zero_iff.2 (fun m _ => T_ne_zero m) (by simpa using this)

lemma gL'_ne (n : ℕ) : gL' n ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  rw [gL'_val] at this
  exact Finset.prod_ne_zero_iff.2 (fun m _ => T_ne_zero m) (by simpa using this)

/-- A prime of `D` lying in `ℚ[G N]` is prime there. -/
lemma prime_lvl {N : ℕ} {x : ℝ*} (hx : x ∈ DQ (G N)) (hp : Prime (⟨x, dq_le_D N hx⟩ : D)) :
    Prime (⟨x, hx⟩ : DQ (G N)) := by
  have := (linv_all N).ufd
  refine Irreducible.prime ⟨fun hu => hp.not_isUnit ?_, fun a b hab => ?_⟩
  · exact hu.map (Subalgebra.inclusion (dq_le_D N))
  · have hab' : (⟨x, dq_le_D N hx⟩ : D) = ⟨a, dq_le_D N a.2⟩ * ⟨b, dq_le_D N b.2⟩ :=
      Subtype.ext (by simpa using congrArg Subtype.val hab)
    have unit_back : ∀ c : DQ (G N), IsUnit (⟨c, dq_le_D N c.2⟩ : D) → IsUnit c := by
      intro c hc
      obtain ⟨q, hq0, hq⟩ := D_ratUnits _ hc
      have hcq : c = algebraMap ℚ (DQ (G N)) q := Subtype.ext (by simpa using congrArg Subtype.val hq)
      rw [hcq]; exact (isUnit_iff_ne_zero.2 hq0).map _
    rcases hp.irreducible.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (unit_back a h)
    · exact Or.inr (unit_back b h)

lemma T_not_dvd_g {n : ℕ} (hn : HasT n) :
    ¬ (⟨T n, T_mem_D n⟩ : D) ∣ ∏ m ∈ Finset.range n, (⟨T m, T_mem_D m⟩ : D) := by
  intro h
  obtain ⟨m, hm, hd⟩ := ((T_prime hn).dvd_finsetProd_iff _).1 h
  have hmn : m ≠ n := (Finset.mem_range.1 hm).ne
  by_cases hT : HasT m
  · exact T_not_assoc hT hn hmn
      ((T_prime hn).irreducible.associated_of_dvd (T_prime hT).irreducible hd).symm
  · apply (T_prime hn).not_isUnit
    have : (⟨T m, T_mem_D m⟩ : D) = 1 := Subtype.ext (T_one hT)
    rw [this] at hd
    exact isUnit_of_dvd_one hd

/-! ### Stage points -/

lemma stage_point (n B : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ ρ : DZ (G (Nlev n)) →+* ZMod ℓ,
    (HasT n → ρ (TL n n le_rfl) = 0) ∧ ρ (gL n) ≠ 0 := by
  by_cases hn : HasT n
  · have ht : Prime (⟨T n, dz_le_dq _ _ (T_mem_lev le_rfl)⟩ : DQ (G (Nlev n))) :=
      prime_lvl _ (T_prime hn)
    have htg : ¬ (⟨T n, dz_le_dq _ _ (T_mem_lev le_rfl)⟩ : DQ (G (Nlev n))) ∣
        ⟨gL n, dz_le_dq _ _ (gL n).2⟩ := by
      intro ⟨c, hc⟩
      apply T_not_dvd_g hn
      refine ⟨⟨c, dq_le_D _ c.2⟩, Subtype.ext ?_⟩
      have := congrArg Subtype.val hc
      simp only [Subalgebra.coe_mul] at this
      rw [gL_val] at this
      push_cast; rw [← this]
    obtain ⟨ℓ, hℓ, hB, ρ, h1, h2⟩ := fresh_point_D (Nlev n) (TL n n le_rfl) (gL n) ht htg B
    exact ⟨ℓ, hℓ, hB, ρ, fun _ => h1, h2⟩
  · obtain ⟨B0, hB0⟩ := filler_point_D (Nlev n) (gL n) (gL_ne n)
    obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (max B B0 + 1)
    obtain ⟨ρ, hρ⟩ := hB0 ℓ hℓ (by omega)
    exact ⟨ℓ, hℓ, by omega, ρ, fun h => absurd h hn, hρ⟩

def nextℓ (n B : ℕ) : ℕ := (stage_point n B).choose

/-- The fresh primes. -/
def ℓs : ℕ → ℕ
  | 0 => nextℓ 0 2
  | k + 1 => nextℓ (k + 1) (ℓs k)

def prevB : ℕ → ℕ
  | 0 => 2
  | k + 1 => ℓs k

lemma ℓs_eq (n : ℕ) : ℓs n = nextℓ n (prevB n) := by cases n <;> rfl

lemma ℓs_spec (n : ℕ) : (ℓs n).Prime ∧ prevB n < ℓs n ∧
    ∃ ρ : DZ (G (Nlev n)) →+* ZMod (ℓs n),
      (HasT n → ρ (TL n n le_rfl) = 0) ∧ ρ (gL n) ≠ 0 := by
  rw [ℓs_eq]; exact (stage_point n (prevB n)).choose_spec

lemma ℓs_prime (n : ℕ) : (ℓs n).Prime := (ℓs_spec n).1

lemma ℓs_gt_two (n : ℕ) : 2 < ℓs n := by
  induction n with
  | zero => exact (ℓs_spec 0).2.1
  | succ k ih => have := (ℓs_spec (k + 1)).2.1; simp only [prevB] at this; omega

lemma ℓs_strictMono : StrictMono ℓs := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := (ℓs_spec (k + 1)).2.1
  simpa [prevB] using this

def ρs (n : ℕ) : DZ (G (Nlev n)) →+* ZMod (ℓs n) := (ℓs_spec n).2.2.choose
lemma ρs_spec (n : ℕ) : (HasT n → ρs n (TL n n le_rfl) = 0) ∧ ρs n (gL n) ≠ 0 :=
  (ℓs_spec n).2.2.choose_spec

/-! ### Fillers -/

def Bf (n : ℕ) : ℕ := (filler_point_D (Nlev n) (gL' n) (gL'_ne n)).choose

lemma Bf_spec (n q : ℕ) (hq : q.Prime) (h : Bf n < q) :
    ∃ ρ : DZ (G (Nlev n)) →+* ZMod q, ρ (gL' n) ≠ 0 :=
  (filler_point_D (Nlev n) (gL' n) (gL'_ne n)).choose_spec q hq h

open Classical in
def Nq (q : ℕ) : ℕ := Nat.findGreatest (fun k => ∀ j < k, Bf j < q) q

lemma Nq_spec (q : ℕ) : ∀ j < Nq q, Bf j < q := by
  classical
  have := Nat.findGreatest_spec (P := fun k => ∀ j < k, Bf j < q) (Nat.zero_le q)
    (by intro j hj; omega)
  exact this

def thr (n : ℕ) : ℕ := n + 1 + ∑ j ∈ Finset.range (n + 1), Bf j

lemma lt_Nq {n q : ℕ} (hq : thr n < q) : n < Nq q := by
  classical
  have hgood : ∀ j < n + 1, Bf j < q := by
    intro j hj
    have := Finset.single_le_sum (f := Bf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    unfold thr at hq; omega
  have : n + 1 ≤ Nq q := Nat.le_findGreatest (by unfold thr at hq; omega) hgood
  omega

/-! ### Residues give norms -/

lemma HasRes.norm_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {y : ℚ_[ℓ]} {r : ZMod ℓ} (h : HasRes ℓ y r)
    (hr : r ≠ 0) : ‖y‖ = 1 := by
  obtain ⟨h1, e⟩ := h
  set z : ℤ_[ℓ] := ⟨y, h1⟩
  have hu : IsUnit z := by
    by_contra hnu
    have : z ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
      rw [PadicInt.ker_toZMod]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu
    exact hr (e ▸ this)
  exact PadicInt.isUnit_iff.1 hu

lemma HasRes.norm_lt_one {ℓ : ℕ} [Fact ℓ.Prime] {y : ℚ_[ℓ]} (h : HasRes ℓ y 0) : ‖y‖ < 1 := by
  obtain ⟨h1, e⟩ := h
  set z : ℤ_[ℓ] := ⟨y, h1⟩
  have hm : z ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := e
  rw [PadicInt.ker_toZMod] at hm
  have hnu : ¬ IsUnit z := (IsLocalRing.mem_maximalIdeal _).1 hm
  rw [PadicInt.isUnit_iff] at hnu
  exact lt_of_le_of_ne h1 hnu

lemma rho_T_ne_of_g {ℓ : ℕ} [Fact ℓ.Prime] {N n : ℕ} (hN : N = Nlev n)
    (ρ : DZ (G (Nlev n)) →+* ZMod ℓ) (hg : ρ (gL n) ≠ 0) {m : ℕ} (hm : m < n) :
    ρ (TL n m hm.le) ≠ 0 := by
  rw [gL, map_prod] at hg
  exact Finset.prod_ne_zero_iff.1 hg ⟨m, Finset.mem_range.2 hm⟩ (Finset.mem_attach _ _)

lemma rho_T_ne_of_g' {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
    (ρ : DZ (G (Nlev n)) →+* ZMod ℓ) (hg : ρ (gL' n) ≠ 0) {m : ℕ} (hm : m ≤ n) :
    ρ (TL n m hm) ≠ 0 := by
  rw [gL', map_prod] at hg
  exact Finset.prod_ne_zero_iff.1 hg ⟨m, Finset.mem_range.2 (by omega)⟩ (Finset.mem_attach _ _)

/-! ### The decision at each prime -/

lemma exists_dec (ℓ : ℕ) [Fact ℓ.Prime] : ∃ d : Dec ℓ,
    (∀ n, ℓs n = ℓ → (HasT n → ‖tau d ⟨T n, T_mem_D n⟩‖ < 1) ∧
      ∀ m < n, ‖tau d ⟨T m, T_mem_D m⟩‖ = 1) ∧
    ((∀ n, ℓs n ≠ ℓ) → ∀ m < Nq ℓ, ‖tau d ⟨T m, T_mem_D m⟩‖ = 1) := by
  by_cases h : ∃ n, ℓs n = ℓ
  · obtain ⟨n, rfl⟩ := h
    refine ⟨⟨Nlev n, ρs n⟩, fun n' hn' => ?_, fun hne => absurd rfl (hne n)⟩
    rw [ℓs_strictMono.injective hn']
    refine ⟨fun hT => ?_, fun m hm => ?_⟩
    · have := tau_res ⟨Nlev n, ρs n⟩ (T n) (T_mem_lev le_rfl)
      have e : (ρs n) ⟨T n, T_mem_lev le_rfl⟩ = 0 := (ρs_spec n).1 hT
      exact (e ▸ this).norm_lt_one
    · exact (tau_res ⟨Nlev n, ρs n⟩ (T m) (T_mem_lev hm.le)).norm_eq_one
        (rho_T_ne_of_g rfl (ρs n) (ρs_spec n).2 hm)
  · push Not at h
    rcases hK : Nq ℓ with _ | k
    · exact ⟨⟨0, (base_point ℓ).some⟩, fun n hn => absurd hn (h n), fun _ m hm => by omega⟩
    · have hB : Bf k < ℓ := Nq_spec ℓ k (by omega)
      obtain ⟨ρ, hρ⟩ := Bf_spec k ℓ Fact.out hB
      refine ⟨⟨Nlev k, ρ⟩, fun n hn => absurd hn (h n), fun _ m hm => ?_⟩
      exact (tau_res ⟨Nlev k, ρ⟩ (T m) (T_mem_lev (Nat.lt_succ_iff.1 hm))).norm_eq_one
        (rho_T_ne_of_g' ρ hρ (Nat.lt_succ_iff.1 hm))

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The residue maps `τ_ℓ : D → ℚ_ℓ`. -/
def ev (ℓ : Nat.Primes) : D →+* ℚ_[ℓ] := tau (exists_dec ℓ).choose

lemma ev_injective (ℓ : Nat.Primes) : Function.Injective (ev ℓ) := tau_injective _

lemma ev_fresh (n : ℕ) :
    (HasT n → ‖ev ⟨ℓs n, ℓs_prime n⟩ ⟨T n, T_mem_D n⟩‖ < 1) ∧
      ∀ m < n, ‖ev ⟨ℓs n, ℓs_prime n⟩ ⟨T m, T_mem_D m⟩‖ = 1 :=
  haveI : Fact (ℓs n).Prime := ⟨ℓs_prime n⟩
  (exists_dec (ℓs n)).choose_spec.1 n rfl

lemma ev_filler (ℓ : Nat.Primes) (h : ∀ n, ℓs n ≠ ℓ) :
    ∀ m < Nq ℓ, ‖ev ℓ ⟨T m, T_mem_D m⟩‖ = 1 :=
  (exists_dec ℓ).choose_spec.2 h

/-! ### Hypothesis `(*)` -/

def Bad (f : D) : Set Nat.Primes := {ℓ | ‖ev ℓ f‖ ≠ 1}

lemma bad_mul (f h : D) : Bad (f * h) ⊆ Bad f ∪ Bad h := by
  intro ℓ hℓ
  by_contra hc
  simp only [Set.mem_union, Bad, Set.mem_ofPred_eq, not_or, not_not] at hc
  apply hℓ
  show ‖ev ℓ (f * h)‖ = 1
  rw [map_mul, norm_mul, hc.1, hc.2, one_mul]

lemma ev_rat (ℓ : Nat.Primes) (q : ℚ) : ev ℓ (algebraMap ℚ D q) = (q : ℚ_[ℓ]) :=
  eq_ratCast ((ev ℓ).comp (algebraMap ℚ D)) q

lemma bad_C {q : ℚ} (hq : q ≠ 0) : (Bad (algebraMap ℚ D q)).Finite := by
  have h := Failing.bad_C hq
  refine h.subset fun ℓ hℓ => ?_
  simp only [Bad, Set.mem_ofPred_eq, ev_rat] at hℓ
  simp only [Failing.Bad, Set.mem_ofPred_eq, Failing.ev_C]
  exact hℓ

lemma bad_T (n : ℕ) : (Bad ⟨T n, T_mem_D n⟩).Finite := by
  refine (Failing.primes_le_finite (max (ℓs n) (thr n))).subset fun ℓ hℓ => ?_
  simp only [Bad, Set.mem_ofPred_eq] at hℓ
  simp only [Set.mem_ofPred_eq]
  by_contra hgt
  push Not at hgt
  by_cases hf : ∃ k, ℓs k = ℓ
  · obtain ⟨k, hk⟩ := hf
    have hℓ' : ℓ = ⟨ℓs k, ℓs_prime k⟩ := Subtype.ext hk.symm
    subst hℓ'
    have hkn : n < k := by
      by_contra hkn; push Not at hkn
      have := ℓs_strictMono.monotone hkn
      have : ℓs k ≤ max (ℓs n) (thr n) := le_max_of_le_left this
      exact absurd hgt (not_lt.2 this)
    exact hℓ ((ev_fresh k).2 n hkn)
  · push Not at hf
    have : thr n < ℓ := lt_of_le_of_lt (le_max_right _ _) hgt
    exact hℓ (ev_filler ℓ hf n (lt_Nq this))

/-- **`(*)` holds for the decisions.** -/
theorem star : FailingR.StarR ev := by
  refine ⟨fun f hf ℓ h0 => hf (ev_injective ℓ (h0.trans (map_zero _).symm)), fun f hf => ?_⟩
  show (Bad f).Finite
  have := D_ufd
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ x hx =>
    obtain ⟨q, hq, rfl⟩ := D_ratUnits x hx
    exact bad_C hq
  | h₃ a p ha hp ih =>
    refine Set.Finite.subset (Set.Finite.union ?_ (ih ha)) (bad_mul p a)
    obtain ⟨n, -, u, hu⟩ := T_covers p hp
    obtain ⟨r, hr, hur⟩ := D_ratUnits _ u.isUnit
    have hp' : p = ⟨T n, T_mem_D n⟩ * algebraMap ℚ D r⁻¹ := by
      rw [← hu, hur, mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, mul_one]
    rw [hp']
    exact Set.Finite.subset (Set.Finite.union (bad_T n) (bad_C (inv_ne_zero hr))) (bad_mul _ _)

end

end Failing.Pid
