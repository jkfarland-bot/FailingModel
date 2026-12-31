module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-!
# Recipes for Goldbach pairs: success sets, density, and the fiber lemma

This is the counting layer of the IE₁ recipe criterion (desk note `ie1_pinf/PINF_NOTE.md`, 31 Dec 2026;
26 Nov environment run, `r5/l5_ie1.md` and `r7/l7_counting.md`).

A *recipe* is a way of producing, from `x`, a candidate summand `t x` for a Goldbach partition of `2x`.
Over the standard model it is just a function `t : ℕ → ℕ`. Its *success set* `Succ t` is the set of `x`
at which `t x` and its mirror `2x - t x` are both prime. In the logic part of the criterion (not
formalised here) the recipes are the terms built from `+`, `·` and least-witness searches with bounded
existential conditions; Theorem C of the 26 Nov run says that a Goldbach-failing hull model of IE₁ exists
relative to a list of recipes when the list *fails together* infinitely often (`FailTogether`).

Main results:

* `failTogether_of_densityZero` (density reduction): a finite list of recipes whose success sets all have
  density zero fails together at infinitely many `x`.
* `densityZero_of_fiber` (**Lemma M**, fibers): if the recipe, or its mirror, takes each value boundedly
  often off a density-zero set, its success set has density zero. The proof counts successes by their
  prime value and uses Chebyshev's bound `π(N) ≪ N / log N` (Mathlib).
* Consequences for injective recipes, recipes that are injective or strictly increasing from some point
  on (polynomial recipes of degree at least `1`, `⌊βx⌋` with `β ≥ 1`), recipes with injective mirrors, and
  recipes whose steps are `0` or `1` from some point on (floors of roots, `⌊x / k⌋`, `x - ⌊x / k⌋`, ...).
-/

open Finset Filter Topology

namespace Failing.Recipes

/-! ## Success sets -/

/-- The *success set* of a recipe `t`: the `x` with `t x` and `2x - t x` both prime, so that `t` finds the
Goldbach partition `2x = t x + (2x - t x)`. Truncated subtraction is harmless: `2x - t x = 0` when
`t x > 2x`, and `0` is not prime. -/
def Succ (t : ℕ → ℕ) : Set ℕ := {x | (t x).Prime ∧ (2 * x - t x).Prime}

lemma mem_succ {t : ℕ → ℕ} {x : ℕ} : x ∈ Succ t ↔ (t x).Prime ∧ (2 * x - t x).Prime := Iff.rfl

/-- A success is a Goldbach partition of `2x`. -/
lemma add_mirror_of_mem_succ {t : ℕ → ℕ} {x : ℕ} (h : x ∈ Succ t) : t x + (2 * x - t x) = 2 * x := by
  have := h.2.pos
  omega

/-- At a success the value is below `2x`. -/
lemma lt_of_mem_succ {t : ℕ → ℕ} {x : ℕ} (h : x ∈ Succ t) : t x < 2 * x := by
  have := h.2.pos
  omega

/-- At a success the mirror is below `2x`. -/
lemma mirror_lt_of_mem_succ {t : ℕ → ℕ} {x : ℕ} (h : x ∈ Succ t) : 2 * x - t x < 2 * x := by
  have := h.1.pos
  have := h.2.pos
  omega

/-! ## Counting and density zero -/

open Classical in
/-- The number of elements of `S` below `N`. -/
noncomputable def cnt (S : Set ℕ) (N : ℕ) : ℕ := #{x ∈ range N | x ∈ S}

/-- `S` has natural density zero. -/
def DensityZero (S : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (cnt S N : ℝ) ≤ ε * N

lemma cnt_mono {S T : Set ℕ} (h : S ⊆ T) (N : ℕ) : cnt S N ≤ cnt T N := by
  unfold cnt
  refine card_le_card ?_
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

lemma cnt_union_le (S T : Set ℕ) (N : ℕ) : cnt (S ∪ T) N ≤ cnt S N + cnt T N := by
  classical
  unfold cnt
  calc _ ≤ #({x ∈ range N | x ∈ S} ∪ {x ∈ range N | x ∈ T}) := by
        refine card_le_card ?_
        intro x hx
        simp only [mem_filter, mem_union, Set.mem_union] at hx ⊢
        tauto
    _ ≤ _ := card_union_le _ _

lemma DensityZero.mono {S T : Set ℕ} (hT : DensityZero T) (h : S ⊆ T) : DensityZero S := by
  intro ε hε
  filter_upwards [hT ε hε] with N hN
  exact le_trans (by exact_mod_cast cnt_mono h N) hN

lemma DensityZero.union {S T : Set ℕ} (hS : DensityZero S) (hT : DensityZero T) :
    DensityZero (S ∪ T) := by
  intro ε hε
  filter_upwards [hS (ε / 2) (by positivity), hT (ε / 2) (by positivity)] with N h1 h2
  calc (cnt (S ∪ T) N : ℝ) ≤ cnt S N + cnt T N := by exact_mod_cast cnt_union_le S T N
    _ ≤ ε / 2 * N + ε / 2 * N := add_le_add h1 h2
    _ = ε * N := by ring

lemma densityZero_empty : DensityZero ∅ := by
  intro ε hε
  filter_upwards with N
  simp [cnt]
  positivity

/-- A finite union of density-zero sets has density zero. -/
lemma DensityZero.biUnion_list {ι : Type*} (l : List ι) {S : ι → Set ℕ}
    (h : ∀ i ∈ l, DensityZero (S i)) : DensityZero (⋃ i ∈ l, S i) := by
  induction l with
  | nil => simpa using densityZero_empty
  | cons a l ih =>
    have e : (⋃ i ∈ a :: l, S i) = S a ∪ ⋃ i ∈ l, S i := by
      ext x
      simp
    rw [e]
    exact (h a (by simp)).union (ih fun i hi => h i (by simp [hi]))

/-- A finite set has density zero. -/
lemma densityZero_of_finite {S : Set ℕ} (hS : S.Finite) : DensityZero S := by
  intro ε hε
  obtain ⟨M, hM⟩ := hS.bddAbove
  have hc : ∀ N, cnt S N ≤ M + 1 := by
    intro N
    unfold cnt
    calc _ ≤ #(range (M + 1)) := by
          refine card_le_card ?_
          intro x hx
          simp only [mem_filter, mem_range] at hx ⊢
          have := hM hx.2
          omega
      _ = M + 1 := card_range _
  have h2 : Tendsto (fun N : ℕ => ε * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hε tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually_ge_atTop ((M : ℝ) + 1)] with N hN
  calc (cnt S N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hc N
    _ = (M : ℝ) + 1 := by push_cast; ring
    _ ≤ ε * N := hN

/-- The complement of a density-zero set is infinite. -/
lemma DensityZero.infinite_compl {S : Set ℕ} (hS : DensityZero S) : (Sᶜ).Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hS (1 / 2) (by norm_num))
  set N := max N₀ (2 * M + 4) with hNdef
  have hN := hN₀ N (le_max_left _ _)
  have hN2 : 2 * M + 4 ≤ N := le_max_right _ _
  have hc : N - (M + 1) ≤ cnt S N := by
    unfold cnt
    calc N - (M + 1) = #(Ico (M + 1) N) := (Nat.card_Ico _ _).symm
      _ ≤ _ := by
        refine card_le_card ?_
        intro x hx
        simp only [mem_Ico] at hx
        simp only [mem_filter, mem_range]
        refine ⟨hx.2, ?_⟩
        by_contra hxS
        have := hM (show x ∈ Sᶜ from hxS)
        omega
  have h1 : ((N - (M + 1) : ℕ) : ℝ) ≤ 1 / 2 * N := le_trans (by exact_mod_cast hc) hN
  rw [Nat.cast_sub (by omega)] at h1
  push_cast at h1
  have h3 : (2 * M + 4 : ℝ) ≤ N := by exact_mod_cast hN2
  linarith

/-- `cnt` of the primes is at most the prime-counting function. -/
lemma cnt_primes_le (N : ℕ) : cnt {p | p.Prime} N ≤ Nat.primeCounting N := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  unfold cnt
  calc _ ≤ #{x ∈ range (N + 1) | x ∈ {p : ℕ | p.Prime}} := by
        refine card_le_card ?_
        intro x hx
        simp only [mem_filter, mem_range] at hx ⊢
        exact ⟨by omega, hx.2⟩
    _ = _ := by
        congr 1

/-- The primes have density zero (Chebyshev's bound `π(N) ≤ (log 4 + 1) N / log N`, Mathlib). -/
theorem densityZero_primes : DensityZero {p | p.Prime} := by
  intro ε hε
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le one_pos)
  have h2 : ∀ᶠ N : ℕ in atTop, (Real.log 4 + 1) / ε ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 2] with N hN hlog hN2
  simp only [Nat.floor_natCast] at hN
  have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hle : Real.log 4 + 1 ≤ Real.log N * ε := (div_le_iff₀ hε).1 hlog
  calc (cnt {p | p.Prime} N : ℝ) ≤ Nat.primeCounting N := by exact_mod_cast cnt_primes_le N
    _ ≤ (Real.log 4 + 1) * N / Real.log N := hN
    _ ≤ ε * N := by
      rw [div_le_iff₀ hlogpos]
      calc (Real.log 4 + 1) * N ≤ (Real.log N * ε) * N :=
            mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N)
        _ = ε * N * Real.log N := by ring

/-- If `S` has density zero, so does `{x | c * x ∈ S}`-type rescaling: here, the count of `S` below
`c * N` is eventually at most `ε * N`. -/
lemma DensityZero.cnt_mul_le {S : Set ℕ} (hS : DensityZero S) (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (cnt S (c * N) : ℝ) ≤ ε * N := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · filter_upwards with N
    simp only [zero_mul, cnt, range_zero, filter_empty, card_empty, CharP.cast_eq_zero]
    positivity
  have ht : Tendsto (fun N : ℕ => c * N) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => le_trans ha (Nat.le_mul_of_pos_left a hc)⟩
  filter_upwards [ht.eventually (hS (ε / c) (by positivity))] with N hN
  calc (cnt S (c * N) : ℝ) ≤ ε / c * ((c * N : ℕ) : ℝ) := hN
    _ = ε * N := by
      push_cast
      field_simp

/-! ## Lemma M: bounded fibers -/

/-- **Lemma M (fibers), general form.** Suppose every element `x` of `S` has a prime "value" `g x` with
`g x < c * x`, and off a density-zero set `Z` the elements of `S` take each value at most `M` times. Then
`S` has density zero. -/
theorem densityZero_of_fiber {S Z : Set ℕ} (g : ℕ → ℕ) (c M : ℕ)
    (hS : ∀ x ∈ S, (g x).Prime ∧ g x < c * x) (hZ : DensityZero Z)
    (hfib : ∀ v, ∀ s : Finset ℕ, (∀ x ∈ s, x ∈ S ∧ x ∉ Z ∧ g x = v) → s.card ≤ M) :
    DensityZero S := by
  have hsub : S ⊆ Z ∪ (S \ Z) := by
    intro x hx
    by_cases h : x ∈ Z
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  refine (hZ.union ?_).mono hsub
  have key : ∀ N, cnt (S \ Z) N ≤ M * cnt {p | p.Prime} (c * N) := by
    intro N
    unfold cnt
    refine card_le_mul_card_image_of_maps_to (f := g) ?_ M ?_
    · intro x hx
      simp only [mem_filter, mem_range, Set.mem_sdiff, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hp, hlt⟩ := hS x hx.2.1
      refine ⟨lt_of_lt_of_le hlt (Nat.mul_le_mul_left c hx.1.le), hp⟩
    · intro v _
      apply hfib v
      intro x hx
      simp only [mem_filter, mem_range, Set.mem_sdiff] at hx
      exact ⟨hx.1.2.1, hx.1.2.2, hx.2⟩
  intro ε hε
  filter_upwards [densityZero_primes.cnt_mul_le c (show 0 < ε / (M + 1) by positivity)] with N hN
  have hM : (M : ℝ) * (ε / (M + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc (cnt (S \ Z) N : ℝ) ≤ M * cnt {p | p.Prime} (c * N) := by exact_mod_cast key N
    _ ≤ M * (ε / (M + 1) * N) := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg M)
    _ = (M * (ε / (M + 1))) * N := by ring
    _ ≤ ε * N := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg N)

/-- **Lemma M, relational form.** Every element `x` of `S` has some prime witness `v < c * x` with
`R x v`, and off a density-zero set `Z` each prime is a witness for at most `M` elements of `S`. Then `S`
has density zero. -/
theorem densityZero_of_rel {S Z : Set ℕ} (R : ℕ → ℕ → Prop) (c M : ℕ)
    (hS : ∀ x ∈ S, ∃ v, v.Prime ∧ v < c * x ∧ R x v) (hZ : DensityZero Z)
    (hfib : ∀ v, v.Prime → ∀ s : Finset ℕ, (∀ x ∈ s, x ∈ S ∧ x ∉ Z ∧ R x v) → s.card ≤ M) :
    DensityZero S := by
  classical
  let g : ℕ → ℕ := fun x => if h : ∃ v, v.Prime ∧ v < c * x ∧ R x v then h.choose else 0
  have hg : ∀ x ∈ S, (g x).Prime ∧ g x < c * x ∧ R x (g x) := by
    intro x hx
    have h := hS x hx
    simp only [g, dite_eq_left h]
    exact h.choose_spec
  refine densityZero_of_fiber g c M (fun x hx => ⟨(hg x hx).1, (hg x hx).2.1⟩) hZ ?_
  intro v s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hv : v.Prime := by
    obtain ⟨h1, -, h3⟩ := hs x₀ hx₀
    exact h3 ▸ (hg x₀ h1).1
  refine hfib v hv s fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := hs x hx
  exact ⟨h1, h2, h3 ▸ (hg x h1).2.2⟩

/-- **Lemma M** for the recipe itself. -/
theorem densityZero_succ_of_fiber {t : ℕ → ℕ} {Z : Set ℕ} (hZ : DensityZero Z) (M : ℕ)
    (hfib : ∀ v, ∀ s : Finset ℕ, (∀ x ∈ s, x ∉ Z ∧ t x = v) → s.card ≤ M) :
    DensityZero (Succ t) :=
  densityZero_of_fiber t 2 M (fun _ hx => ⟨hx.1, lt_of_mem_succ hx⟩) hZ
    fun v s hs => hfib v s fun x hx => (hs x hx).2

/-- **Lemma M** for the mirror `2x - t x`. -/
theorem densityZero_succ_of_mirror_fiber {t : ℕ → ℕ} {Z : Set ℕ} (hZ : DensityZero Z) (M : ℕ)
    (hfib : ∀ v, ∀ s : Finset ℕ, (∀ x ∈ s, x ∉ Z ∧ 2 * x - t x = v) → s.card ≤ M) :
    DensityZero (Succ t) :=
  densityZero_of_fiber (fun x => 2 * x - t x) 2 M
    (fun _ hx => ⟨hx.2, mirror_lt_of_mem_succ hx⟩) hZ fun v s hs => hfib v s fun x hx => (hs x hx).2

/-- A function injective on `[x₀, ∞)` has fibers of size at most `1` off the finite set `[0, x₀)`. -/
lemma fiber_le_one_of_injOn {g : ℕ → ℕ} {x₀ : ℕ} (hg : Set.InjOn g (Set.Ici x₀)) (v : ℕ)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ∉ Set.Iio x₀ ∧ g x = v) : s.card ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  obtain ⟨hx1, hx2⟩ := hs x hx
  obtain ⟨hy1, hy2⟩ := hs y hy
  simp only [Set.mem_Iio, not_lt] at hx1 hy1
  exact hg (Set.mem_Ici.2 hx1) (Set.mem_Ici.2 hy1) (hx2.trans hy2.symm)

/-- Recipes injective from some point on have density-zero success sets. -/
theorem densityZero_succ_of_injOn {t : ℕ → ℕ} (x₀ : ℕ) (ht : Set.InjOn t (Set.Ici x₀)) :
    DensityZero (Succ t) :=
  densityZero_succ_of_fiber (densityZero_of_finite (Set.finite_Iio x₀)) 1
    (fiber_le_one_of_injOn ht)

/-- Injective recipes have density-zero success sets. -/
theorem densityZero_succ_of_injective {t : ℕ → ℕ} (ht : Function.Injective t) :
    DensityZero (Succ t) :=
  densityZero_succ_of_injOn 0 (ht.injOn)

/-- Recipes strictly increasing from some point on (for example polynomial recipes of degree at least
`1` with positive leading coefficient, or `⌊βx⌋` with `β ≥ 1`) have density-zero success sets. -/
theorem densityZero_succ_of_strictMonoOn {t : ℕ → ℕ} (x₀ : ℕ) (ht : StrictMonoOn t (Set.Ici x₀)) :
    DensityZero (Succ t) :=
  densityZero_succ_of_injOn x₀ ht.injOn

/-- Recipes whose mirror is injective from some point on have density-zero success sets. -/
theorem densityZero_succ_of_mirror_injOn {t : ℕ → ℕ} (x₀ : ℕ)
    (ht : Set.InjOn (fun x => 2 * x - t x) (Set.Ici x₀)) : DensityZero (Succ t) :=
  densityZero_succ_of_mirror_fiber (densityZero_of_finite (Set.finite_Iio x₀)) 1
    (fiber_le_one_of_injOn ht)

/-- A function on `ℕ` that increases at every step from `x₁` on is injective on `[x₁, ∞)`. -/
lemma injOn_of_lt_succ {g : ℕ → ℕ} {x₁ : ℕ} (hg : ∀ x, x₁ ≤ x → g x < g (x + 1)) :
    Set.InjOn g (Set.Ici x₁) := by
  have hmono : ∀ x, x₁ ≤ x → ∀ k, g x + k ≤ g (x + k) := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hg (x + k) (by omega)
      rw [show x + (k + 1) = x + k + 1 by omega]
      omega
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hmono x hx (y - x)
    rw [Nat.add_sub_cancel' h.le] at this
    omega
  · have := hmono y hy (x - y)
    rw [Nat.add_sub_cancel' h.le] at this
    omega

/-- **Unit steps.** If from some point on every step of the recipe is `0` or `1` (floors of increasing
functions with slope at most `1`: `⌊√x⌋`, `⌊βx^r⌋` with `r < 1`, `⌊x / k⌋`, `x - ⌊x / k⌋`, ...), then the
mirror increases at every step, so the success set has density zero. -/
theorem densityZero_succ_of_unit_steps {t : ℕ → ℕ} (x₀ : ℕ)
    (ht : ∀ x, x₀ ≤ x → t (x + 1) = t x ∨ t (x + 1) = t x + 1) : DensityZero (Succ t) := by
  have hgrow : ∀ k, t (x₀ + k) ≤ t x₀ + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ht (x₀ + k) (by omega) with h | h <;> rw [← add_assoc, h] <;> omega
  refine densityZero_succ_of_mirror_injOn (x₀ + t x₀) (injOn_of_lt_succ fun x hx => ?_)
  have h1 := hgrow (x - x₀)
  rw [Nat.add_sub_cancel' (by omega)] at h1
  show 2 * x - t x < 2 * (x + 1) - t (x + 1)
  rcases ht x (by omega) with h | h <;> rw [h] <;> omega

/-! ## Density reduction -/

/-- `P∞` for a finite list of recipes: they all fail together at infinitely many `x`. -/
def FailTogether (ts : List (ℕ → ℕ)) : Prop := {x | ∀ t ∈ ts, x ∉ Succ t}.Infinite

/-- **Density reduction.** A finite list of recipes whose success sets all have density zero fails
together at infinitely many `x`. -/
theorem failTogether_of_densityZero (ts : List (ℕ → ℕ)) (h : ∀ t ∈ ts, DensityZero (Succ t)) :
    FailTogether ts := by
  have hU : DensityZero (⋃ t ∈ ts, Succ t) := DensityZero.biUnion_list ts h
  have e : {x | ∀ t ∈ ts, x ∉ Succ t} = (⋃ t ∈ ts, Succ t)ᶜ := by
    ext x
    simp
  unfold FailTogether
  rw [e]
  exact hU.infinite_compl

end Failing.Recipes
