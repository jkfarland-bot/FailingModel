module

public import Failing.Pid.HybridLift
public import Failing.Pid.Split
public import Failing.Pid.PatternResidues

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

/-!
# Decisions for the hybrid model

The failing model (`Freeze.lean`) freezes every prime class of the tower at a fresh prime. The
hybrid model freezes only the classes that are not *special*. Fix a set `S`. The special classes
are the generator `u` of every splitting stage, its forms `a u + c` (`(a, c)` in the system) at
linear stages, and the partner `target - generator` of every plain stage whose target is not in `S`.

* Fresh points kill a frozen class, stay nonzero on the earlier classes, and make every special
  element of their level a unit. Filler points do the same without killing.
* Beyond a decision, the lift is the hybrid lift (`HybridLift.lean`): each splitting generator is
  a unit, and so is its partner at plain stages when the target is even and integral; at a
  Dirichlet stage of type `(m, b)` the generator is `b` mod `m` (`hev_dir`); at a linear stage
  every form is a unit (`hev_form_unit`).
* `hstar`: the resulting maps have finite valuation support.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal Polynomial

noncomputable section

variable (S : Set ℝ*)

/-! ### Special classes and protected elements -/

/-- The partner of stage `n` is special: the stage is plain and its target is not in `S`. -/
def PartnerSp (n : ℕ) : Prop := splitTarget n ∉ S ∧ IsPlain n

/-- A prime class is special if it is the class of a form `a u + c` (`(a, c) ∈ forms n`, so the
form is `u` outside linear stages) of a splitting generator `u`, or of the partner of a plain
splitting stage whose target is not in `S`. -/
def SpecialCls (s : PCls) : Prop :=
  ∃ n, ∃ hs : IsSplitStage n,
    (∃ f ∈ forms n, Associated (rep s) ((f.1 : D) * splitGenD hs + (f.2 : D))) ∨
    (PartnerSp S n ∧ Associated (rep s) (splitTargetD hs - splitGenD hs))

/-- The code `n` names a frozen (non-special) class. -/
def Frozen (n : ℕ) : Prop := ∃ s, cls n = some s ∧ ¬ SpecialCls S s

lemma Frozen.hasT {n : ℕ} (h : Frozen S n) : HasT n := by
  obtain ⟨s, hs, -⟩ := h
  simp [HasT, hs]

open Classical in
/-- The special elements of the splitting stages below `N`. -/
def protSet (N : ℕ) : Finset ℝ* :=
  ((Finset.range N).filter IsSplitStage).biUnion
      (fun i => (forms i).toFinset.image (fun f : ℕ × ℤ => (f.1 : ℝ*) * splitGen i + f.2)) ∪
    (((Finset.range N).filter IsSplitStage).filter (fun i => PartnerSp S i)).image
      (fun i => splitTarget i - splitGen i)

lemma mem_protSet {N : ℕ} {x : ℝ*} : x ∈ protSet S N ↔ ∃ i, i < N ∧ IsSplitStage i ∧
    ((∃ f ∈ forms i, x = (f.1 : ℝ*) * splitGen i + f.2) ∨
      (PartnerSp S i ∧ x = splitTarget i - splitGen i)) := by
  classical
  simp only [protSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro (⟨i, ⟨hi, hs⟩, h, hh, rfl⟩ | ⟨i, ⟨⟨hi, hs⟩, hS⟩, rfl⟩)
    · exact ⟨i, hi, hs, Or.inl ⟨h, hh, rfl⟩⟩
    · exact ⟨i, hi, hs, Or.inr ⟨hS, rfl⟩⟩
  · rintro ⟨i, hi, hs, ⟨h, hh, rfl⟩ | ⟨hS, rfl⟩⟩
    · exact Or.inl ⟨i, ⟨hi, hs⟩, h, hh, rfl⟩
    · exact Or.inr ⟨i, ⟨⟨hi, hs⟩, hS⟩, rfl⟩

lemma splitGenForm_mem_protSet {N n : ℕ} (hs : IsSplitStage n) (hn : n < N) {f : ℕ × ℤ}
    (hf : f ∈ forms n) : (f.1 : ℝ*) * splitGen n + f.2 ∈ protSet S N :=
  (mem_protSet S).2 ⟨n, hn, hs, Or.inl ⟨f, hf, rfl⟩⟩

lemma splitGen_mem_protSet {N n : ℕ} (hs : IsSplitStage n) (hn : n < N) :
    splitGen n ∈ protSet S N := by
  simpa using splitGenForm_mem_protSet S hs hn (one_mem_forms n)

/-- A form `a u + c` with `a ≠ 0` of a splitting generator is not in the level of its stage. -/
lemma splitGen_form_not_mem_level {n : ℕ} (hs : IsSplitStage n) {a : ℕ} (ha : a ≠ 0) (c : ℤ) :
    (a : ℝ*) * splitGen n + c ∉ DQ (G n) := by
  intro h
  apply splitGen_not_mem_level hs
  have ha' : (a : ℝ*) ≠ 0 := by exact_mod_cast ha
  have e : splitGen n = ((1 / (a : ℚ) : ℚ) : ℝ*) * (((a : ℝ*) * splitGen n + c) - (c : ℝ*)) := by
    push_cast
    field_simp
    ring
  rw [e]
  refine mul_mem ?_ (sub_mem h (intCast_mem _ c))
  rw [← eq_ratCast (algebraMap ℚ ℝ*)]; exact Subalgebra.algebraMap_mem _ _

lemma splitOther_mem_protSet {N n : ℕ} (hs : IsSplitStage n) (hn : n < N)
    (hS : PartnerSp S n) : splitTarget n - splitGen n ∈ protSet S N :=
  (mem_protSet S).2 ⟨n, hn, hs, Or.inr ⟨hS, rfl⟩⟩

lemma protSet_level {N : ℕ} {x : ℝ*} (hx : x ∈ protSet S N) : x ∈ DQ (G N) ∧ x ≠ 0 := by
  obtain ⟨i, hi, hs, h⟩ := (mem_protSet S).1 hx
  have hGen : splitGen i ∈ DQ (G N) := dqG_mono (Nat.succ_le_of_lt hi) (splitGen_mem_level hs)
  rcases h with ⟨f, hf, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨add_mem (mul_mem (natCast_mem _ _) hGen) (intCast_mem _ _), fun h0 => ?_⟩
    apply splitGen_form_not_mem_level hs (forms_pos hf).ne' f.2
    rw [h0]; exact zero_mem _
  · exact ⟨sub_mem (dqG_mono hi.le (splitTarget_mem hs)) hGen,
      (sub_pos.mpr (splitGen_pos_lt hs).2).ne'⟩

lemma protSet_prime {N : ℕ} {x : ℝ*} (hx : x ∈ protSet S N) :
    ∃ hxD : x ∈ D, Prime (⟨x, hxD⟩ : D) ∧
      ∀ s : PCls, Associated (rep s) ⟨x, hxD⟩ → SpecialCls S s := by
  obtain ⟨i, -, hs, h⟩ := (mem_protSet S).1 hx
  rcases h with ⟨f, hf, rfl⟩ | ⟨hS, rfl⟩
  · have e : (⟨(f.1 : ℝ*) * splitGen i + f.2, ((f.1 : D) * splitGenD hs + (f.2 : D)).2⟩ : D) =
        (f.1 : D) * splitGenD hs + (f.2 : D) := Subtype.ext rfl
    refine ⟨((f.1 : D) * splitGenD hs + (f.2 : D)).2,
      by rw [e]; exact splitGen_form_prime hs (forms_pos hf).ne' f.2,
      fun s ha => ⟨i, hs, Or.inl ⟨f, hf, ?_⟩⟩⟩
    rwa [e] at ha
  · refine ⟨splitOther_mem hs, splitOther_prime hs, fun s ha => ⟨i, hs, Or.inr ⟨hS, ?_⟩⟩⟩
    have e : (⟨splitTarget i - splitGen i, splitOther_mem hs⟩ : D) =
        splitTargetD hs - splitGenD hs := Subtype.ext rfl
    rwa [e] at ha

/-! ### Clearing denominators of the protected elements -/

open Classical in
/-- A positive integer clearing the denominator of `x` at level `N`. -/
def protDen (N : ℕ) (x : ℝ*) : ℕ := if h : x ∈ DQ (G N) then (den_clear h).choose else 1

lemma protDen_spec {N : ℕ} {x : ℝ*} (h : x ∈ DQ (G N)) :
    0 < protDen N x ∧ (protDen N x : ℝ*) * x ∈ DZ (G N) := by
  classical
  simp only [protDen, h, ↓reduceDIte]
  exact (den_clear h).choose_spec

/-- The integral numerator `protDen N x * x`. -/
def protNum (N : ℕ) (x : ℝ*) (h : x ∈ DQ (G N)) : DZ (G N) :=
  ⟨(protDen N x : ℝ*) * x, (protDen_spec h).2⟩

/-- The product of the numerators of the protected elements of level `N`. -/
def protG (N : ℕ) : DZ (G N) :=
  ∏ x ∈ (protSet S N).attach, protNum N x.1 (protSet_level S x.2).1

/-- A bound for the denominators of the protected elements of level `N`. -/
def protB (N : ℕ) : ℕ := (protSet S N).sup (protDen N)

lemma protG_val (N : ℕ) :
    (protG S N : ℝ*) = ∏ x ∈ (protSet S N).attach, (protDen N x.1 : ℝ*) * x.1 := by
  rw [protG]; push_cast; rfl

lemma protG_ne (N : ℕ) : protG S N ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  rw [protG_val] at this
  refine Finset.prod_ne_zero_iff.2 (fun x _ => ?_) (by simpa using this)
  exact mul_ne_zero (by exact_mod_cast (protDen_spec (protSet_level S x.2).1).1.ne')
    (protSet_level S x.2).2

lemma protDen_le {N : ℕ} {x : ℝ*} (hx : x ∈ protSet S N) : protDen N x ≤ protB S N :=
  Finset.le_sup hx

lemma rho_protNum_ne {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} (ρ : DZ (G N) →+* ZMod ℓ) (h : ρ (protG S N) ≠ 0)
    {x : ℝ*} (hx : x ∈ protSet S N) : ρ (protNum N x (protSet_level S hx).1) ≠ 0 := by
  rw [protG, map_prod] at h
  exact Finset.prod_ne_zero_iff.1 h ⟨x, hx⟩ (Finset.mem_attach _ _)

/-- A numerator that is nonzero at the point, with denominator below `ℓ`, makes a unit. -/
lemma hybrid_unit_of_num {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} (ρ : DZ (G N) →+* ZMod ℓ)
    {x : ℝ*} (hx : x ∈ DQ (G N)) (hd : protDen N x < ℓ) (hρ : ρ (protNum N x hx) ≠ 0) :
    ‖hybridTau (⟨N, ρ⟩ : Dec ℓ) ⟨x, dq_le_D N hx⟩‖ = 1 := by
  have hz := (hybridTau_res (⟨N, ρ⟩ : Dec ℓ) (protNum N x hx).1 (protNum N x hx).2).norm_eq_one hρ
  have he : (⟨(protNum N x hx : ℝ*), dq_le_D N (dz_le_dq _ _ (protNum N x hx).2)⟩ : D) =
      (protDen N x : D) * ⟨x, dq_le_D N hx⟩ := Subtype.ext (by simp [protNum])
  rw [he, map_mul, norm_mul, map_natCast] at hz
  have h0 := (protDen_spec hx).1
  have hunit : ‖(protDen N x : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr
      (fun h => (Nat.not_le_of_lt hd) (Nat.le_of_dvd h0 h)))
  rwa [hunit, one_mul] at hz

/-! ### Stage points -/

lemma T_not_dvd_prot {n : ℕ} (hn : Frozen S n) {x : ℝ*} (hx : x ∈ protSet S (Nlev n)) :
    ¬ (⟨T n, T_mem_D n⟩ : D) ∣ (protDen (Nlev n) x : D) * ⟨x, dq_le_D _ (protSet_level S hx).1⟩ := by
  intro h
  have hT := hn.hasT
  obtain ⟨hxD, hxp, hsp⟩ := protSet_prime S hx
  rcases (T_prime hT).dvd_or_dvd h with h1 | h1
  · apply (T_prime hT).not_isUnit
    have hu : IsUnit (protDen (Nlev n) x : D) := by
      have : ((protDen (Nlev n) x : ℕ) : D) = algebraMap ℚ D (protDen (Nlev n) x : ℚ) := by simp
      rw [this]
      exact (isUnit_iff_ne_zero.2 (by exact_mod_cast (protDen_spec (protSet_level S hx).1).1.ne')).map _
    exact isUnit_of_dvd_unit h1 hu
  · have ha : Associated (⟨T n, T_mem_D n⟩ : D) ⟨x, hxD⟩ :=
      (T_prime hT).irreducible.associated_of_dvd hxp.irreducible h1
    obtain ⟨s, hs, hns⟩ := hn
    exact hns (hsp s ((T_assoc_rep hs).trans ha))

lemma hstage_point (n B : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ∃ ρ : DZ (G (Nlev n)) →+* ZMod ℓ,
    (Frozen S n → ρ (TL n n le_rfl) = 0) ∧ ρ (gL n * protG S (Nlev n)) ≠ 0 := by
  by_cases hn : Frozen S n
  · have hT := hn.hasT
    have ht : Prime (⟨T n, dz_le_dq _ _ (T_mem_lev le_rfl)⟩ : DQ (G (Nlev n))) :=
      prime_lvl _ (T_prime hT)
    have htg : ¬ (⟨T n, dz_le_dq _ _ (T_mem_lev le_rfl)⟩ : DQ (G (Nlev n))) ∣
        ⟨(gL n * protG S (Nlev n) : DZ (G (Nlev n))), dz_le_dq _ _ (gL n * protG S (Nlev n)).2⟩ := by
      rintro ⟨c, hc⟩
      have hc' : (gL n : ℝ*) * (protG S (Nlev n) : ℝ*) = T n * (c : ℝ*) := by
        have := congrArg Subtype.val hc
        simpa using this
      have hdvd : (⟨T n, T_mem_D n⟩ : D) ∣
          (∏ m ∈ Finset.range n, (⟨T m, T_mem_D m⟩ : D)) *
            ∏ x ∈ (protSet S (Nlev n)).attach,
              ((protDen (Nlev n) x.1 : D) * ⟨x.1, dq_le_D _ (protSet_level S x.2).1⟩) := by
        refine ⟨⟨c, dq_le_D _ c.2⟩, Subtype.ext ?_⟩
        push_cast
        rw [← gL_val, ← hc', protG_val]
      rcases (T_prime hT).dvd_or_dvd hdvd with h | h
      · exact T_not_dvd_g hT h
      · obtain ⟨x, -, hx⟩ := ((T_prime hT).dvd_finsetProd_iff _).1 h
        exact T_not_dvd_prot S hn x.2 hx
    obtain ⟨ℓ, hℓ, hB, ρ, h1, h2⟩ :=
      fresh_point_D (Nlev n) (TL n n le_rfl) (gL n * protG S (Nlev n)) ht htg B
    exact ⟨ℓ, hℓ, hB, ρ, fun _ => h1, h2⟩
  · obtain ⟨B0, hB0⟩ := filler_point_D (Nlev n) (gL n * protG S (Nlev n))
      (mul_ne_zero (gL_ne n) (protG_ne S _))
    obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (max B B0 + 1)
    obtain ⟨ρ, hρ⟩ := hB0 ℓ hℓ (by omega)
    exact ⟨ℓ, hℓ, by omega, ρ, fun h => absurd h hn, hρ⟩

def hnextℓ (n B : ℕ) : ℕ := (hstage_point S n B).choose

/-- The fresh primes of the hybrid model. -/
def hℓs : ℕ → ℕ
  | 0 => hnextℓ S 0 (max 2 (protB S (Nlev 0)))
  | k + 1 => hnextℓ S (k + 1) (max (hℓs k) (protB S (Nlev (k + 1))))

def hprevB : ℕ → ℕ
  | 0 => max 2 (protB S (Nlev 0))
  | k + 1 => max (hℓs S k) (protB S (Nlev (k + 1)))

lemma hℓs_eq (n : ℕ) : hℓs S n = hnextℓ S n (hprevB S n) := by cases n <;> rfl

lemma hℓs_spec (n : ℕ) : (hℓs S n).Prime ∧ hprevB S n < hℓs S n ∧
    ∃ ρ : DZ (G (Nlev n)) →+* ZMod (hℓs S n),
      (Frozen S n → ρ (TL n n le_rfl) = 0) ∧ ρ (gL n * protG S (Nlev n)) ≠ 0 := by
  rw [hℓs_eq]; exact (hstage_point S n (hprevB S n)).choose_spec

lemma hℓs_prime (n : ℕ) : (hℓs S n).Prime := (hℓs_spec S n).1

lemma hℓs_gt_protB (n : ℕ) : protB S (Nlev n) < hℓs S n := by
  have := (hℓs_spec S n).2.1
  cases n with
  | zero => simp only [hprevB] at this; omega
  | succ k => simp only [hprevB] at this; omega

lemma hℓs_gt_two (n : ℕ) : 2 < hℓs S n := by
  induction n with
  | zero => have := (hℓs_spec S 0).2.1; simp only [hprevB] at this; omega
  | succ k ih => have := (hℓs_spec S (k + 1)).2.1; simp only [hprevB] at this; omega

lemma hℓs_strictMono : StrictMono (hℓs S) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := (hℓs_spec S (k + 1)).2.1
  simp only [hprevB] at this
  omega

def hρs (n : ℕ) : DZ (G (Nlev n)) →+* ZMod (hℓs S n) := (hℓs_spec S n).2.2.choose
lemma hρs_spec (n : ℕ) : (Frozen S n → hρs S n (TL n n le_rfl) = 0) ∧
    hρs S n (gL n * protG S (Nlev n)) ≠ 0 :=
  (hℓs_spec S n).2.2.choose_spec

/-! ### Fillers -/

def hBf (n : ℕ) : ℕ :=
  max (protB S (Nlev n)) (filler_point_D (Nlev n) (gL' n * protG S (Nlev n))
    (mul_ne_zero (gL'_ne n) (protG_ne S _))).choose

lemma hBf_spec (n q : ℕ) (hq : q.Prime) (h : hBf S n < q) :
    ∃ ρ : DZ (G (Nlev n)) →+* ZMod q, ρ (gL' n * protG S (Nlev n)) ≠ 0 :=
  (filler_point_D (Nlev n) (gL' n * protG S (Nlev n))
    (mul_ne_zero (gL'_ne n) (protG_ne S _))).choose_spec q hq ((le_max_right _ _).trans_lt h)

lemma protB_le_hBf (n : ℕ) : protB S (Nlev n) ≤ hBf S n := le_max_left _ _

open Classical in
def hNq (q : ℕ) : ℕ := Nat.findGreatest (fun k => ∀ j < k, hBf S j < q) q

lemma hNq_spec (q : ℕ) : ∀ j < hNq S q, hBf S j < q := by
  classical
  exact Nat.findGreatest_spec (P := fun k => ∀ j < k, hBf S j < q) (Nat.zero_le q)
    (by intro j hj; omega)

def hthr (n : ℕ) : ℕ := n + 1 + ∑ j ∈ Finset.range (n + 1), hBf S j

lemma lt_hNq {n q : ℕ} (hq : hthr S n < q) : n < hNq S q := by
  classical
  have hgood : ∀ j < n + 1, hBf S j < q := by
    intro j hj
    have := Finset.single_le_sum (f := hBf S) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    unfold hthr at hq; omega
  have : n + 1 ≤ hNq S q := Nat.le_findGreatest (by unfold hthr at hq; omega) hgood
  omega

/-! ### The decision at each prime -/

lemma exists_hdec (ℓ : ℕ) [Fact ℓ.Prime] : ∃ d : Dec ℓ,
    (∀ x (hx : x ∈ protSet S d.N),
      ‖hybridTau d ⟨x, dq_le_D _ (protSet_level S hx).1⟩‖ = 1) ∧
    (∀ n, hℓs S n = ℓ → d.N = Nlev n ∧
      (Frozen S n → ‖hybridTau d ⟨T n, T_mem_D n⟩‖ < 1) ∧
      ∀ m < n, ‖hybridTau d ⟨T m, T_mem_D m⟩‖ = 1) ∧
    ((∀ n, hℓs S n ≠ ℓ) → ∀ m < hNq S ℓ, ‖hybridTau d ⟨T m, T_mem_D m⟩‖ = 1) := by
  by_cases h : ∃ n, hℓs S n = ℓ
  · obtain ⟨n, rfl⟩ := h
    have hg := (hρs_spec S n).2
    rw [map_mul] at hg
    refine ⟨⟨Nlev n, hρs S n⟩, fun x hx => ?_, fun n' hn' => ?_, fun hne => absurd rfl (hne n)⟩
    · exact hybrid_unit_of_num _ _ ((protDen_le S hx).trans_lt (hℓs_gt_protB S n))
        (rho_protNum_ne S _ (right_ne_zero_of_mul hg) hx)
    · rw [(hℓs_strictMono S).injective hn']
      refine ⟨rfl, fun hT => ?_, fun m hm => ?_⟩
      · have := hybridTau_res ⟨Nlev n, hρs S n⟩ (T n) (T_mem_lev le_rfl)
        have e : (hρs S n) ⟨T n, T_mem_lev le_rfl⟩ = 0 := (hρs_spec S n).1 hT
        exact (e ▸ this).norm_lt_one
      · exact (hybridTau_res ⟨Nlev n, hρs S n⟩ (T m) (T_mem_lev hm.le)).norm_eq_one
          (rho_T_ne_of_g rfl (hρs S n) (left_ne_zero_of_mul hg) hm)
  · push Not at h
    rcases hK : hNq S ℓ with _ | k
    · refine ⟨⟨0, (base_point ℓ).some⟩, fun x hx => ?_, fun n hn => absurd hn (h n),
        fun _ m hm => by omega⟩
      obtain ⟨i, hi, -⟩ := (mem_protSet S).1 hx
      exact absurd hi (Nat.not_lt_zero _)
    · have hB : hBf S k < ℓ := hNq_spec S ℓ k (by omega)
      obtain ⟨ρ, hρ⟩ := hBf_spec S k ℓ Fact.out hB
      rw [map_mul] at hρ
      refine ⟨⟨Nlev k, ρ⟩, fun x hx => ?_, fun n hn => absurd hn (h n), fun _ m hm => ?_⟩
      · exact hybrid_unit_of_num _ _
          (((protDen_le S hx).trans (protB_le_hBf S k)).trans_lt hB)
          (rho_protNum_ne S _ (right_ne_zero_of_mul hρ) hx)
      · exact (hybridTau_res ⟨Nlev k, ρ⟩ (T m) (T_mem_lev (Nat.lt_succ_iff.1 hm))).norm_eq_one
          (rho_T_ne_of_g' ρ (left_ne_zero_of_mul hρ) (Nat.lt_succ_iff.1 hm))

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The decision of the hybrid model at `ℓ`. -/
def hdec (ℓ : Nat.Primes) : Dec (ℓ : ℕ) := (exists_hdec S ℓ).choose

/-- The residue maps `τ_ℓ : D → ℚ_ℓ` of the hybrid model. -/
def hev (ℓ : Nat.Primes) : D →+* ℚ_[ℓ] := hybridTau (hdec S ℓ)

lemma hev_injective (ℓ : Nat.Primes) : Function.Injective (hev S ℓ) := hybridTau_injective _

lemma hev_prot (ℓ : Nat.Primes) {x : ℝ*} (hx : x ∈ protSet S (hdec S ℓ).N) :
    ‖hev S ℓ ⟨x, dq_le_D _ (protSet_level S hx).1⟩‖ = 1 :=
  (exists_hdec S ℓ).choose_spec.1 x hx

lemma hdec_fresh_N (ℓ : Nat.Primes) {n : ℕ} (h : hℓs S n = ℓ) : (hdec S ℓ).N = Nlev n :=
  ((exists_hdec S ℓ).choose_spec.2.1 n h).1

lemma hev_fresh (n : ℕ) :
    (Frozen S n → ‖hev S ⟨hℓs S n, hℓs_prime S n⟩ ⟨T n, T_mem_D n⟩‖ < 1) ∧
      ∀ m < n, ‖hev S ⟨hℓs S n, hℓs_prime S n⟩ ⟨T m, T_mem_D m⟩‖ = 1 :=
  haveI : Fact (hℓs S n).Prime := ⟨hℓs_prime S n⟩
  ((exists_hdec S (hℓs S n)).choose_spec.2.1 n rfl).2

lemma hev_fresh_prot (n : ℕ) {x : ℝ*} (hx : x ∈ protSet S (Nlev n)) :
    ‖hev S ⟨hℓs S n, hℓs_prime S n⟩ ⟨x, dq_le_D _ (protSet_level S hx).1⟩‖ = 1 := by
  rw [← hdec_fresh_N S ⟨hℓs S n, hℓs_prime S n⟩ rfl] at hx
  exact hev_prot S _ hx

lemma hev_filler (ℓ : Nat.Primes) (h : ∀ n, hℓs S n ≠ ℓ) :
    ∀ m < hNq S ℓ, ‖hev S ℓ ⟨T m, T_mem_D m⟩‖ = 1 :=
  (exists_hdec S ℓ).choose_spec.2.2 h

/-- Every splitting generator is a unit at every prime. -/
lemma hev_gen_unit (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n) :
    ‖hev S ℓ (splitGenD hs)‖ = 1 := by
  by_cases hN : (hdec S ℓ).N ≤ n
  · exact (hybridTau_split (hdec S ℓ) hs hN).1
  · have hx := splitGen_mem_protSet S hs (Nat.lt_of_not_le hN)
    have e : splitGenD hs = ⟨splitGen n, dq_le_D _ (protSet_level S hx).1⟩ := Subtype.ext rfl
    rw [e]; exact hev_prot S ℓ hx

/-- The partner of a plain stage with target outside `S` is a unit wherever the target is even
and integral. -/
lemma hev_other_unit (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n) (hS : PartnerSp S n)
    (h : ‖hev S ℓ (splitTargetD hs) / 2‖ ≤ 1) :
    ‖hev S ℓ (splitTargetD hs - splitGenD hs)‖ = 1 := by
  by_cases hN : (hdec S ℓ).N ≤ n
  · exact (hybridTau_split (hdec S ℓ) hs hN).2.1 hS.2 h
  · have hx := splitOther_mem_protSet S hs (Nat.lt_of_not_le hN) hS
    have e : splitTargetD hs - splitGenD hs =
        ⟨splitTarget n - splitGen n, dq_le_D _ (protSet_level S hx).1⟩ := Subtype.ext rfl
    rw [e]; exact hev_prot S ℓ hx

/-- Beyond the decision at `ℓ`, the generator of a Dirichlet stage of type `(m, b)` is `b`
mod `m` at `ℓ`. -/
lemma hev_dir (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n) (hN : (hdec S ℓ).N ≤ n)
    {m b : ℕ} (h : dirType n = some (m, b)) : ‖(hev S ℓ (splitGenD hs) - b) / m‖ ≤ 1 :=
  (hybridTau_split (hdec S ℓ) hs hN).2.2.1 m b h

/-- Every form in `forms n` of a splitting generator is a unit at every prime. -/
lemma hev_form_unit (ℓ : Nat.Primes) {n : ℕ} (hs : IsSplitStage n) {f : ℕ × ℤ}
    (hf : f ∈ forms n) : ‖hev S ℓ ((f.1 : D) * splitGenD hs + (f.2 : D))‖ = 1 := by
  by_cases hN : (hdec S ℓ).N ≤ n
  · exact (hybridTau_split (hdec S ℓ) hs hN).2.2.2 f hf
  · have hx := splitGenForm_mem_protSet S hs (Nat.lt_of_not_le hN) hf
    have e : (f.1 : D) * splitGenD hs + (f.2 : D) =
        ⟨(f.1 : ℝ*) * splitGen n + f.2, dq_le_D _ (protSet_level S hx).1⟩ :=
      Subtype.ext rfl
    rw [e]; exact hev_prot S ℓ hx

lemma hev_rat (ℓ : Nat.Primes) (q : ℚ) : hev S ℓ (algebraMap ℚ D q) = (q : ℚ_[ℓ]) :=
  eq_ratCast ((hev S ℓ).comp (algebraMap ℚ D)) q

lemma hev_omega_integral (ℓ : Nat.Primes) : ‖hev S ℓ ⟨ω, omega_mem_D⟩‖ ≤ 1 := by
  have hω : ω ∈ DZ (G (hdec S ℓ).N) :=
    dzG_mono (Nat.zero_le _) (Algebra.subset_adjoin (by rw [G_zero]; rfl))
  obtain ⟨h, -⟩ := hybridTau_res (hdec S ℓ) ω hω
  exact h

/-! ### Finite valuation support -/

def hBad (f : D) : Set Nat.Primes := {ℓ | ‖hev S ℓ f‖ ≠ 1}

lemma hbad_mul (f h : D) : hBad S (f * h) ⊆ hBad S f ∪ hBad S h := by
  intro ℓ hℓ
  by_contra hc
  simp only [Set.mem_union, hBad, Set.mem_ofPred_eq, not_or, not_not] at hc
  apply hℓ
  show ‖hev S ℓ (f * h)‖ = 1
  rw [map_mul, norm_mul, hc.1, hc.2, one_mul]

lemma hbad_C {q : ℚ} (hq : q ≠ 0) : (hBad S (algebraMap ℚ D q)).Finite := by
  have h := Failing.bad_C hq
  refine h.subset fun ℓ hℓ => ?_
  simp only [hBad, Set.mem_ofPred_eq, hev_rat] at hℓ
  simp only [Failing.Bad, Set.mem_ofPred_eq, Failing.ev_C]
  exact hℓ

lemma hbad_T (n : ℕ) : (hBad S ⟨T n, T_mem_D n⟩).Finite := by
  refine (Failing.primes_le_finite (max (hℓs S n) (hthr S n))).subset fun ℓ hℓ => ?_
  simp only [hBad, Set.mem_ofPred_eq] at hℓ
  simp only [Set.mem_ofPred_eq]
  by_contra hgt
  push Not at hgt
  by_cases hf : ∃ k, hℓs S k = ℓ
  · obtain ⟨k, hk⟩ := hf
    have hℓ' : ℓ = ⟨hℓs S k, hℓs_prime S k⟩ := Subtype.ext hk.symm
    subst hℓ'
    have hkn : n < k := by
      by_contra hkn; push Not at hkn
      have := (hℓs_strictMono S).monotone hkn
      have : hℓs S k ≤ max (hℓs S n) (hthr S n) := le_max_of_le_left this
      exact absurd hgt (not_lt.2 this)
    exact hℓ ((hev_fresh S k).2 n hkn)
  · push Not at hf
    have : hthr S n < ℓ := lt_of_le_of_lt (le_max_right _ _) hgt
    exact hℓ (hev_filler S ℓ hf n (lt_hNq S this))

/-- **`(*)` holds for the hybrid decisions.** -/
theorem hstar : FailingR.StarR (hev S) := by
  refine ⟨fun f hf ℓ h0 => hf (hev_injective S ℓ (h0.trans (map_zero _).symm)), fun f hf => ?_⟩
  show (hBad S f).Finite
  have := D_ufd
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ x hx =>
    obtain ⟨q, hq, rfl⟩ := D_ratUnits x hx
    exact hbad_C S hq
  | h₃ a p ha hp ih =>
    refine Set.Finite.subset (Set.Finite.union ?_ (ih ha)) (hbad_mul S p a)
    obtain ⟨n, -, u, hu⟩ := T_covers p hp
    obtain ⟨r, hr, hur⟩ := D_ratUnits _ u.isUnit
    have hp' : p = ⟨T n, T_mem_D n⟩ * algebraMap ℚ D r⁻¹ := by
      rw [← hu, hur, mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, mul_one]
    rw [hp']
    exact Set.Finite.subset (Set.Finite.union (hbad_T S n) (hbad_C S (inv_ne_zero hr)))
      (hbad_mul S _ _)

end

end Failing.Pid
