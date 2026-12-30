module

public import Failing.Pid.PositiveLift

@[expose] public section

/-!
# Residue decisions for the hybrid model

As for the positive model (`PositiveLift.lean`), the front of a decision realizes a given finite
residue point, and at later splitting steps an even integral target gets two unit-valued summands.
In addition the new generator is a unit at every later splitting step, whatever the target.

Splitting stages carry a type, read off their level index (`stageCode`). A *Dirichlet* stage of
type `(m, b)`, with `b` prime to `m`, sends its generator into the class `b` mod `m` at every prime
`ℓ ∣ m` (`dirType`, `hybridTau_split`); there the partner gets no unit condition. A *linear* stage
carrying an eligible system `Ψ` of forms `a x + c` makes every `a u + c` a unit at every prime beyond
the decision (`linType`, `forms`). All other stages are *plain*. Every target is split at stages of every type arbitrarily far along the tower
(`typed_stage_exists_ge`).
-/

namespace Failing.Pid

open Polynomial Hyperreal IntermediateField Failing.Skel

noncomputable section

/-! ### Stage types -/

/-- The type code of stage `n`: the first coordinate of its level index. -/
def stageCode (n : ℕ) : ℕ := (n / 2).unpair.1.unpair.1

open Classical in
/-- The Dirichlet type of stage `n`. An odd code `2 ⟪m, b⟫ + 1` with `1 < m` and `b` prime to `m`
gives `some (m, b)`: the stage puts its generator in the class `b` mod `m`. -/
def dirType (n : ℕ) : Option (ℕ × ℕ) :=
  if stageCode n % 2 = 1 ∧ 1 < (stageCode n / 2).unpair.1 ∧
      Nat.Coprime (stageCode n / 2).unpair.2 (stageCode n / 2).unpair.1
  then some (stageCode n / 2).unpair else none

/-- An admissible system of linear forms `a x + c`: at every prime some residue class keeps every
form nonzero. -/
def LAdmissible (Ψ : List (ℕ × ℤ)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ r : ZMod ℓ, ∀ f ∈ Ψ, (f.1 : ZMod ℓ) * r + (f.2 : ZMod ℓ) ≠ 0

/-- A system of forms that a stage can carry: it contains the form `x`, every leading coefficient is
positive, and it is admissible. -/
def LEligible (Ψ : List (ℕ × ℤ)) : Prop := (1, 0) ∈ Ψ ∧ (∀ f ∈ Ψ, 0 < f.1) ∧ LAdmissible Ψ

open Classical in
/-- The linear type of stage `n`. An even code `2 (j + 1)`, where `j` encodes an eligible list `Ψ`
of forms, gives `some Ψ`: the stage makes every form `a u + c` (`(a, c) ∈ Ψ`) of its generator `u`
a unit. -/
def linType (n : ℕ) : Option (List (ℕ × ℤ)) :=
  if stageCode n % 2 = 0 ∧ stageCode n ≠ 0 then
    (Encodable.decode (α := List (ℕ × ℤ)) (stageCode n / 2 - 1)).bind
      (fun Ψ => if LEligible Ψ then some Ψ else none)
  else none

/-- A plain stage: no congruence or linear condition on the generator. -/
def IsPlain (n : ℕ) : Prop := dirType n = none ∧ linType n = none

/-- The forms of the generator of stage `n` that are made units: the forms of a linear stage, and
`[x]` otherwise. -/
def forms (n : ℕ) : List (ℕ × ℤ) := (linType n).getD [(1, 0)]

lemma dirType_spec {n m b : ℕ} (h : dirType n = some (m, b)) : 1 < m ∧ Nat.Coprime b m := by
  unfold dirType at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  obtain ⟨-, h1, h2⟩ := hc
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

lemma linType_spec {n : ℕ} {Ψ : List (ℕ × ℤ)} (h : linType n = some Ψ) :
    LEligible Ψ ∧ stageCode n % 2 = 0 := by
  unfold linType at h
  split_ifs at h with hc
  obtain ⟨Ψ', -, hΨ'⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at hΨ' with hc'
  simp only [Option.some.injEq] at hΨ'
  subst hΨ'
  exact ⟨hc', hc.1⟩

lemma dirType_odd {n : ℕ} {t : ℕ × ℕ} (h : dirType n = some t) : stageCode n % 2 = 1 := by
  unfold dirType at h
  split_ifs at h with hc
  exact hc.1

lemma not_dir_lin {n : ℕ} {t : ℕ × ℕ} {Ψ : List (ℕ × ℤ)} (h1 : dirType n = some t)
    (h2 : linType n = some Ψ) : False := by
  have := dirType_odd h1
  have := (linType_spec h2).2
  omega

lemma one_mem_forms (n : ℕ) : ((1 : ℕ), (0 : ℤ)) ∈ forms n := by
  unfold forms
  cases h : linType n with
  | none => simp
  | some Ψ => exact (linType_spec h).1.1

lemma forms_pos {n : ℕ} {f : ℕ × ℤ} (hf : f ∈ forms n) : 0 < f.1 := by
  unfold forms at hf
  cases h : linType n with
  | none => rw [h] at hf; simp at hf; rw [hf]; exact one_pos
  | some Ψ => rw [h] at hf; exact (linType_spec h).1.2.1 f hf

lemma forms_plain {n : ℕ} {f : ℕ × ℤ} (hp : IsPlain n) (hf : f ∈ forms n) : f = (1, 0) := by
  simpa [forms, hp.2] using hf

/-- Every eligible target is split at stages of every type code, arbitrarily far along. -/
lemma typed_stage_exists_ge (N c : ℕ) {a : ℝ*} (hmem : ∃ m, a ∈ DQ (G m))
    (hpos : 0 < a) (hinf : ¬ Bdd a) :
    ∃ n, N ≤ n ∧ IsSplitStage n ∧ splitTarget n = a ∧ stageCode n = c := by
  obtain ⟨m, hm⟩ := hmem
  set M := Nat.pair c (max N m) with hMdef
  have hM : max N m ≤ M := Nat.right_le_pair c _
  have haM := dq_mono (G_mono ((le_max_right N m).trans hM)) hm
  obtain ⟨k, hk⟩ := enum_surj _ (rq_countable (linv_all M).fin) (dq_le_rq _ _ haM)
  set n := 2 * Nat.pair M k
  have hn2 : n / 2 = Nat.pair M k := by omega
  have hlev : (n / 2).unpair.1 = M := by rw [hn2, Nat.unpair_pair]
  have hMn : M ≤ n := hlev ▸ lvl_le n
  have ht : splitTarget n = a := by
    simp only [splitTarget, tgt, hn2, Nat.unpair_pair]
    exact hk
  refine ⟨n, ((le_max_left N m).trans hM).trans hMn, ⟨by omega, ?_⟩, ht, ?_⟩
  · show IsSplitTarget (G n) (splitTarget n)
    rw [ht]
    exact ⟨dq_mono (G_mono hMn) haM, hpos, hinf⟩
  · simp only [stageCode, hlev, hMdef, Nat.unpair_pair]

/-- Every eligible target is split at plain stages arbitrarily far along. -/
lemma plain_stage_exists_ge (N : ℕ) {a : ℝ*} (hmem : ∃ m, a ∈ DQ (G m))
    (hpos : 0 < a) (hinf : ¬ Bdd a) :
    ∃ n, N ≤ n ∧ IsSplitStage n ∧ splitTarget n = a ∧ IsPlain n := by
  obtain ⟨n, hN, hs, ht, hc⟩ := typed_stage_exists_ge N 0 hmem hpos hinf
  refine ⟨n, hN, hs, ht, ?_, ?_⟩
  · simp [dirType, hc]
  · simp [linType, hc]

/-- Every eligible target is split at Dirichlet stages of each type, arbitrarily far along. -/
lemma dir_stage_exists_ge (N : ℕ) {m b : ℕ} (hm : 1 < m) (hb : Nat.Coprime b m) {a : ℝ*}
    (hmem : ∃ k, a ∈ DQ (G k)) (hpos : 0 < a) (hinf : ¬ Bdd a) :
    ∃ n, N ≤ n ∧ IsSplitStage n ∧ splitTarget n = a ∧ dirType n = some (m, b) := by
  obtain ⟨n, hN, hs, ht, hc⟩ := typed_stage_exists_ge N (2 * Nat.pair m b + 1) hmem hpos hinf
  refine ⟨n, hN, hs, ht, ?_⟩
  have h1 : stageCode n % 2 = 1 := by omega
  have h2 : stageCode n / 2 = Nat.pair m b := by omega
  simp [dirType, h1, h2, Nat.unpair_pair, hm, hb]

/-- Every eligible target is split at linear stages of each eligible system, arbitrarily far
along. -/
lemma linear_stage_exists_ge (N : ℕ) {Ψ : List (ℕ × ℤ)} (hΨ : LEligible Ψ) {a : ℝ*}
    (hmem : ∃ k, a ∈ DQ (G k)) (hpos : 0 < a) (hinf : ¬ Bdd a) :
    ∃ n, N ≤ n ∧ IsSplitStage n ∧ splitTarget n = a ∧ linType n = some Ψ := by
  classical
  obtain ⟨n, hN, hs, ht, hc⟩ :=
    typed_stage_exists_ge N (2 * (Encodable.encode Ψ + 1)) hmem hpos hinf
  refine ⟨n, hN, hs, ht, ?_⟩
  have h1 : stageCode n % 2 = 0 ∧ stageCode n ≠ 0 := by omega
  have h2 : stageCode n / 2 - 1 = Encodable.encode Ψ := by omega
  simp only [linType, h1, h2, Encodable.encodek, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
    Option.bind_some, hΨ]

variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma hybrid_hasRes_sub {x y : ℚ_[ℓ]} {a b : ZMod ℓ}
    (hx : HasRes ℓ x a) (hy : HasRes ℓ y b) : HasRes ℓ (x - y) (a - b) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using
    hx.add ((HasRes.int ℓ (-1)).mul hy)

private lemma hybrid_split_residue (x : ℚ_[ℓ]) (hx : ‖x / 2‖ ≤ 1) :
    ∃ a b : ZMod ℓ, HasRes ℓ x a ∧ b ≠ 0 ∧ a - b ≠ 0 := by
  let z : ℤ_[ℓ] := ⟨x / 2, hx⟩
  let a := (2 : ZMod ℓ) * PadicInt.toZMod z
  have hx' : HasRes ℓ x a := by
    have h2 : HasRes ℓ (2 : ℚ_[ℓ]) (2 : ZMod ℓ) := by exact_mod_cast HasRes.int ℓ 2
    have h := h2.mul (HasRes.padicInt z)
    change HasRes ℓ ((2 : ℚ_[ℓ]) * (x / 2)) a at h
    have he : (2 : ℚ_[ℓ]) * (x / 2) = x := by
      rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
    rwa [he] at h
  by_cases hℓ : ℓ = 2
  · have htwo : (2 : ZMod ℓ) = 0 := by
      change ((2 : ℕ) : ZMod ℓ) = 0
      exact (ZMod.natCast_eq_zero_iff 2 ℓ).2 (by simp [hℓ])
    refine ⟨a, 1, hx', one_ne_zero, ?_⟩
    simp [a, htwo]
  · by_cases ha : a = 1
    · refine ⟨a, 2, hx', ?_, ?_⟩
      · change ((2 : ℕ) : ZMod ℓ) ≠ 0
        intro h
        have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).1 h
        have hp : ℓ.Prime := Fact.out
        exact hℓ (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
      · rw [ha]
        intro h
        exact (one_ne_zero : (1 : ZMod ℓ) ≠ 0) (by linear_combination -h)
    · exact ⟨a, 1, hx', one_ne_zero, sub_ne_zero.mpr ha⟩

private lemma hybrid_split_value {F : Type*} [Field F] [Countable F]
    (σ : F →+* ℚ_[ℓ]) (x : ℚ_[ℓ]) :
    ∃ w : ℤ_[ℓ], (∀ g : F[X], g ≠ 0 → g.eval₂ σ (w : ℚ_[ℓ]) ≠ 0) ∧
      ‖(w : ℚ_[ℓ])‖ = 1 ∧ (‖x / 2‖ ≤ 1 → ‖x - w‖ = 1) := by
  classical
  by_cases hx : ‖x / 2‖ ≤ 1
  · obtain ⟨a, b, ha, hb, hab⟩ := hybrid_split_residue x hx
    obtain ⟨c, hc⟩ := lift_res ℓ b
    obtain ⟨w, hwr, hw⟩ := exists_generic ℓ σ c
    have hwb : HasRes ℓ (w : ℚ_[ℓ]) b := by
      rw [← hwr.trans hc]
      exact HasRes.padicInt w
    exact ⟨w, hw, hwb.norm_eq_one hb, fun _ => (hybrid_hasRes_sub ha hwb).norm_eq_one hab⟩
  · obtain ⟨c, hc⟩ := lift_res ℓ (1 : ZMod ℓ)
    obtain ⟨w, hwr, hw⟩ := exists_generic ℓ σ c
    have hwb : HasRes ℓ (w : ℚ_[ℓ]) 1 := by
      rw [← hwr.trans hc]
      exact HasRes.padicInt w
    exact ⟨w, hw, hwb.norm_eq_one one_ne_zero, fun hx' => (hx hx').elim⟩


/-- The value of a new generator: generic, a unit, with the partner condition at plain stages
and the congruence `w ≡ b` mod `m` at Dirichlet stages of type `(m, b)`. -/
private lemma dir_split_value {F : Type*} [Field F] [Countable F]
    (σ : F →+* ℚ_[ℓ]) (x : ℚ_[ℓ]) (t : Option (ℕ × ℕ))
    (ht : ∀ m b, t = some (m, b) → 1 < m ∧ Nat.Coprime b m) :
    ∃ w : ℤ_[ℓ], (∀ g : F[X], g ≠ 0 → g.eval₂ σ (w : ℚ_[ℓ]) ≠ 0) ∧ ‖(w : ℚ_[ℓ])‖ = 1 ∧
      (t = none → ‖x / 2‖ ≤ 1 → ‖x - w‖ = 1) ∧
      (∀ m b, t = some (m, b) → ‖((w : ℚ_[ℓ]) - b) / m‖ ≤ 1) := by
  classical
  by_cases hd : ∃ m b, t = some (m, b) ∧ ℓ ∣ m
  · obtain ⟨m, b, rfl, hℓm⟩ := hd
    obtain ⟨hm, hb⟩ := ht m b rfl
    obtain ⟨w', -, hw'⟩ := exists_generic ℓ σ 0
    have hm0 : (m : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hmF : (m : F) ≠ 0 := fun h => hm0 (by rw [← map_natCast σ, h, map_zero])
    have e : (((b : ℤ_[ℓ]) + (m : ℤ_[ℓ]) * w' : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (b : ℚ_[ℓ]) + (m : ℚ_[ℓ]) * (w' : ℚ_[ℓ]) := by push_cast; ring
    refine ⟨(b : ℤ_[ℓ]) + (m : ℤ_[ℓ]) * w', ?_, ?_, fun h => (Option.some_ne_none _ h).elim, ?_⟩
    · intro g hg
      have hq : (C (b : F) + C (m : F) * X : F[X]) ≠ C ((C (b : F) + C (m : F) * X).coeff 0) := by
        intro h
        have h1 := congrArg (fun p : F[X] => p.coeff 1) h
        simp only [coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, ite_false, zero_add] at h1
        exact hmF h1
      have hcomp : g.comp (C (b : F) + C (m : F) * X) ≠ 0 := by
        rw [Ne, comp_eq_zero_iff, not_or]
        exact ⟨hg, fun h => hq h.2⟩
      have := hw' _ hcomp
      rw [eval₂_comp, eval₂_add, eval₂_C, eval₂_mul, eval₂_C, eval₂_X, map_natCast,
        map_natCast] at this
      rwa [e]
    · have hb1 : ‖(b : ℚ_[ℓ])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.2 (Nat.Coprime.coprime_dvd_left hℓm hb.symm)
      have hm1 : ‖(m : ℚ_[ℓ])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 hℓm
      have hmw : ‖(m : ℚ_[ℓ]) * (w' : ℚ_[ℓ])‖ < 1 := by
        rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) w'.2) hm1
      rw [e, Padic.add_eq_max_of_ne (by rw [hb1]; exact hmw.ne'), hb1, max_eq_left hmw.le]
    · intro m' b' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e' : ((b : ℚ_[ℓ]) + (m : ℚ_[ℓ]) * (w' : ℚ_[ℓ]) - b) / m = w' := by
        field_simp; ring
      rw [e, e']
      exact w'.2
  · obtain ⟨w, hw, hunit, hpart⟩ := hybrid_split_value σ x
    refine ⟨w, hw, hunit, fun _ => hpart, fun m b hmb => ?_⟩
    have hℓm : ¬ ℓ ∣ m := fun h => hd ⟨m, b, hmb, h⟩
    have hm1 : ‖(m : ℚ_[ℓ])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hℓm)
    rw [norm_div, hm1, div_one, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le hunit.le ?_)
    rw [norm_neg]
    simpa using Padic.norm_int_le_one (p := ℓ) (b : ℤ)

/-- The value of the generator of stage `n`: generic, a unit, with the partner condition at plain
stages, the congruence at Dirichlet stages, and every form a unit at linear stages. -/
private lemma stage_value {F : Type*} [Field F] [Countable F] (σ : F →+* ℚ_[ℓ]) (x : ℚ_[ℓ])
    (n : ℕ) :
    ∃ w : ℤ_[ℓ], (∀ g : F[X], g ≠ 0 → g.eval₂ σ (w : ℚ_[ℓ]) ≠ 0) ∧ ‖(w : ℚ_[ℓ])‖ = 1 ∧
      (IsPlain n → ‖x / 2‖ ≤ 1 → ‖x - w‖ = 1) ∧
      (∀ m b, dirType n = some (m, b) → ‖((w : ℚ_[ℓ]) - b) / m‖ ≤ 1) ∧
      (∀ f ∈ forms n, ‖(f.1 : ℚ_[ℓ]) * w + f.2‖ = 1) := by
  classical
  cases hp : linType n with
  | none =>
    obtain ⟨w, hw, hunit, hpart, hdir⟩ :=
      dir_split_value σ x (dirType n) (fun m b h => dirType_spec h)
    refine ⟨w, hw, hunit, fun h => hpart h.1, hdir, fun f hf => ?_⟩
    have hf0 : f = (1, 0) := by simpa [forms, hp] using hf
    subst hf0
    simpa using hunit
  | some Ψ =>
    obtain ⟨hΨ, -⟩ := linType_spec hp
    obtain ⟨b, hb⟩ := hΨ.2.2 ℓ Fact.out
    obtain ⟨c, hc⟩ := lift_res ℓ b
    obtain ⟨w, hwr, hw⟩ := exists_generic ℓ σ c
    have hwb : HasRes ℓ (w : ℚ_[ℓ]) b := by
      rw [← hwr.trans hc]
      exact HasRes.padicInt w
    have hsh : ∀ f ∈ Ψ, ‖(f.1 : ℚ_[ℓ]) * w + f.2‖ = 1 := by
      intro f hf
      have ha : HasRes ℓ (((f.1 : ℤ) : ℚ_[ℓ])) ((f.1 : ℤ) : ZMod ℓ) := HasRes.int ℓ f.1
      have hc' : HasRes ℓ ((f.2 : ℚ_[ℓ])) (f.2 : ZMod ℓ) := HasRes.int ℓ f.2
      have h := (ha.mul hwb).add hc'
      push_cast at h
      exact h.norm_eq_one (hb f hf)
    have hunit : ‖(w : ℚ_[ℓ])‖ = 1 := by simpa using hsh (1, 0) hΨ.1
    refine ⟨w, hw, hunit, fun h => ?_, fun m b' h => (not_dir_lin h hp).elim, ?_⟩
    · rw [IsPlain, hp] at h
      exact absurd h.2 (by simp)
    · intro f hf
      simp only [forms, hp, Option.getD_some] at hf
      exact hsh f hf

private lemma splitTarget_mem_fq {n : ℕ} (hs : IsSplitStage n) :
    splitTarget n ∈ FQ (G n) :=
  dq_le_fq _ _ (splitTarget_mem hs)



private structure HybridStep (d : Dec ℓ) (n : ℕ) (σ : FQ (G n) →+* ℚ_[ℓ])
    (σ' : FQ (G (n + 1)) →+* ℚ_[ℓ]) : Prop where
  extends_map : ∀ x (hx : x ∈ FQ (G n)),
    σ' ⟨x, fq_mono (G_sub_succ n) hx⟩ = σ ⟨x, hx⟩
  prescribed : ∀ h : n + 1 ≤ d.N, GenRes ℓ h σ' d.ρ
  tail_split : ∀ (hs : IsSplitStage n), d.N ≤ n →
    let x := σ ⟨splitTarget n, splitTarget_mem_fq hs⟩
    let y := σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs)⟩
    ‖y‖ = 1 ∧ (IsPlain n → ‖x / 2‖ ≤ 1 → ‖x - y‖ = 1) ∧
      (∀ m b, dirType n = some (m, b) → ‖(y - b) / m‖ ≤ 1) ∧
      (∀ f ∈ forms n, ‖(f.1 : ℚ_[ℓ]) * y + f.2‖ = 1)

private lemma exists_hybrid_step (d : Dec ℓ) (n : ℕ) (σ : FQ (G n) →+* ℚ_[ℓ])
    (hσ : ∀ h : n ≤ d.N, GenRes ℓ h σ d.ρ) :
    ∃ σ' : FQ (G (n + 1)) →+* ℚ_[ℓ], HybridStep d n σ σ' := by
  classical
  by_cases ht : d.N ≤ n ∧ IsSplitStage n
  · obtain ⟨hn, hs⟩ := ht
    let x := σ ⟨splitTarget n, splitTarget_mem_fq hs⟩
    have : Countable (FQ (G n)) := (fq_countable (linv_all n).fin).to_subtype
    have hle : ∀ y ∈ FQ (G (n + 1)), y ∈ (FQ (G n))⟮splitGen n⟯ := by
      rw [splitGen_shape hs, Set.insert_eq]
      exact fq_le_adj (by rintro y rfl; exact mem_adjoin_simple_self _ _)
    obtain ⟨w, hw, hunit⟩ := stage_value σ x n
    obtain ⟨σ', hcompat, hval⟩ := extend_level σ (transc_fq (splitGen_good hs))
      hle (w : ℚ_[ℓ]) hw
    refine ⟨σ', hcompat, fun h => (Nat.not_succ_le_self n (h.trans hn)).elim, ?_⟩
    intro hs' _
    change ‖σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs')⟩‖ = 1 ∧
      (IsPlain n → ‖x / 2‖ ≤ 1 →
        ‖x - σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs')⟩‖ = 1) ∧
      (∀ m b, dirType n = some (m, b) →
        ‖(σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs')⟩ - b) / m‖ ≤ 1) ∧
      (∀ f ∈ forms n,
        ‖(f.1 : ℚ_[ℓ]) * σ' ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs')⟩ +
          f.2‖ = 1)
    have hy := hval (Subfield.subset_closure (splitGen_mem_generators hs'))
    simpa only [hy] using hunit
  · obtain ⟨σ', hcompat, hprescribed⟩ := step_hom ℓ n d.N d.ρ σ
      (fun h => hσ (Nat.le_of_succ_le h))
    exact ⟨σ', hcompat, hprescribed, fun hs hn => (ht ⟨hn, hs⟩).elim⟩

private noncomputable def hybridSig (d : Dec ℓ) :
    (n : ℕ) → {σ : FQ (G n) →+* ℚ_[ℓ] // ∀ h : n ≤ d.N, GenRes ℓ h σ d.ρ}
  | 0 => ⟨(base_hom ℓ d.N d.ρ).choose, (base_hom ℓ d.N d.ρ).choose_spec⟩
  | n + 1 =>
    let h := exists_hybrid_step d n (hybridSig d n).1 (hybridSig d n).2
    ⟨h.choose, h.choose_spec.prescribed⟩

private lemma hybridSig_step (d : Dec ℓ) (n : ℕ) :
    HybridStep d n (hybridSig d n).1 (hybridSig d (n + 1)).1 :=
  (exists_hybrid_step d n (hybridSig d n).1 (hybridSig d n).2).choose_spec

private lemma hybridSig_mono (d : Dec ℓ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ*)
    (hx : x ∈ FQ (G m)) :
    (hybridSig d n).1 ⟨x, fq_mono (G_mono hmn) hx⟩ = (hybridSig d m).1 ⟨x, hx⟩ := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [← ih]
    exact (hybridSig_step d n).extends_map x (fq_mono (G_mono hmn) hx)

open Classical in
private noncomputable def hybridTauFun (d : Dec ℓ) (x : D) : ℚ_[ℓ] :=
  (hybridSig d (Nat.find (mem_D_lvl x.2))).1 ⟨x, Nat.find_spec (mem_D_lvl x.2)⟩

private lemma hybridTauFun_eq (d : Dec ℓ) (x : D) {n : ℕ} (hx : (x : ℝ*) ∈ FQ (G n)) :
    hybridTauFun d x = (hybridSig d n).1 ⟨x, hx⟩ := by
  classical
  unfold hybridTauFun
  set m := Nat.find (mem_D_lvl x.2)
  have hm := Nat.find_spec (mem_D_lvl x.2)
  rw [← hybridSig_mono d (le_max_left m n) _ hm,
    ← hybridSig_mono d (le_max_right m n) _ hx]

/-- Interpret a finite residue point and impose the unit condition at later splitting steps. -/
@[no_expose]
noncomputable def hybridTau (d : Dec ℓ) : D →+* ℚ_[ℓ] where
  toFun := hybridTauFun d
  map_one' := by
    rw [hybridTauFun_eq d 1 (n := 0) (one_mem _)]
    exact (hybridSig d 0).1.map_one
  map_mul' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx
    have hy' := dq_le_fq _ _ hy
    rw [hybridTauFun_eq d _ (n := n) (mul_mem hx' hy'), hybridTauFun_eq d x hx',
      hybridTauFun_eq d y hy', ← map_mul]
    rfl
  map_zero' := by
    rw [hybridTauFun_eq d 0 (n := 0) (zero_mem _)]
    exact (hybridSig d 0).1.map_zero
  map_add' x y := by
    obtain ⟨n, hx, hy⟩ := two_levels x.2 y.2
    have hx' := dq_le_fq _ _ hx
    have hy' := dq_le_fq _ _ hy
    rw [hybridTauFun_eq d _ (n := n) (add_mem hx' hy'), hybridTauFun_eq d x hx',
      hybridTauFun_eq d y hy', ← map_add]
    rfl

lemma hybridTau_injective (d : Dec ℓ) : Function.Injective (hybridTau d) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn⟩ := mem_D_lvl x.2
  have h0 : (hybridSig d n).1 ⟨x, hn⟩ = 0 := by rw [← hybridTauFun_eq d x hn]; exact hx
  have := (map_eq_zero _).1 h0
  exact Subtype.ext (by simpa using congrArg Subtype.val this)

/-- On the prescribed finite level the map realizes the residue point. -/
lemma hybridTau_res (d : Dec ℓ) (x : ℝ*) (hx : x ∈ DZ (G d.N)) :
    HasRes ℓ (hybridTau d ⟨x, dq_le_D _ (dz_le_dq _ _ hx)⟩) (d.ρ ⟨x, hx⟩) := by
  have h := genRes_dz ℓ le_rfl (hybridSig d d.N).1 d.ρ ((hybridSig d d.N).2 le_rfl) x hx
  show HasRes ℓ (hybridTauFun d _) _
  rw [hybridTauFun_eq d _ (dz_le_fq _ x hx)]
  exact h

/-- At a splitting step after the residue prefix, the generator is a unit; at a plain stage an
even integral target splits into units; at a Dirichlet stage of type `(m, b)` the generator is
`b` mod `m`; at a linear stage every form of the generator is a unit. -/
lemma hybridTau_split (d : Dec ℓ) {n : ℕ} (hs : IsSplitStage n) (hn : d.N ≤ n) :
    ‖hybridTau d (splitGenD hs)‖ = 1 ∧
      (IsPlain n → ‖hybridTau d (splitTargetD hs) / 2‖ ≤ 1 →
        ‖hybridTau d (splitTargetD hs - splitGenD hs)‖ = 1) ∧
      (∀ m b, dirType n = some (m, b) → ‖(hybridTau d (splitGenD hs) - b) / m‖ ≤ 1) ∧
      (∀ f ∈ forms n, ‖hybridTau d ((f.1 : D) * splitGenD hs + (f.2 : D))‖ = 1) := by
  have hx : hybridTau d (splitTargetD hs) =
      (hybridSig d n).1 ⟨splitTarget n, splitTarget_mem_fq hs⟩ :=
    hybridTauFun_eq d _ (splitTarget_mem_fq hs)
  have hy : hybridTau d (splitGenD hs) =
      (hybridSig d (n + 1)).1
        ⟨splitGen n, Subfield.subset_closure (splitGen_mem_generators hs)⟩ :=
    hybridTauFun_eq d (splitGenD hs) (n := n + 1)
      (Subfield.subset_closure (splitGen_mem_generators hs))
  simp only [map_sub, map_add, map_mul, map_natCast, map_intCast]
  rw [hx, hy]
  exact (hybridSig_step d n).tail_split hs hn

end

end Failing.Pid
