module

public import Failing.Recipes.Basic

@[expose] public section

/-!
# Bertrand windows and Goldbach pairs: the order of the failure conditions

This is the "Order" item of the desk note `ie1_pinf/THEOREM_C_PART2.md` (§0 item 2 and §2, 31 Dec
2026), at the level of recipes over the standard model.

If `x` is not prime and no prime lies in the Bertrand window `(x, 2x]`, then `2x` has no Goldbach
pair: in a pair `p + q = 2x` with `p ≤ q` the larger summand lies in `[x, 2x)`, and it is not `x`.
For recipes, a Goldbach recipe `t` gives the Bertrand recipe
`bigSummand t x = max (t x) (2x - t x)`, which lands in `(x, 2x]` at every success of `t` with `x`
not prime. So density zero for Bertrand
successes gives density zero for Goldbach successes (`Z*_B ⇒ Z*_G`), and failing together in the
window gives failing together for Goldbach (`P∞_B ⇒ P∞_G`).

Main results:

* `no_goldbach_pair_of_no_window_prime`, `not_mem_succ_of_no_window_prime`: the pointwise order.
* `succ_subset_succB_union`, `densityZero_succ_of_succB`: `Z*_B ⇒ Z*_G`, recipe by recipe.
* `failTogether_of_window`, `failTogether_of_densityZero_succB`: the list forms.
* `densityZero_succB_of_fiber`: Lemma M for Bertrand successes.
* `window_of_pair_succ`, `failTogether_of_window_succ`: the primality-free form. A Goldbach pair for
  `2(x + 1)` has its larger summand in `(x, 2x]`, so window failure at `x` of the shifted names
  `bigSummandSucc t` gives Goldbach failure at `x + 1` (this repairs the desk note's "add the names
  `2x - t_j` and `x`", which cannot exclude prime `x`; review REF-1 §3).
* `window_prime_of_succ_succ`, `failTogether_of_window_pair`: REF-1's requests (a) and (b), as
  stated.
-/

namespace Failing.Recipes

/-- The *Bertrand success set* of a recipe `t`: the `x` with `t x` a prime in the window
`(x, 2x]`. -/
def SuccB (t : ℕ → ℕ) : Set ℕ := {x | (t x).Prime ∧ x < t x ∧ t x ≤ 2 * x}

lemma mem_succB {t : ℕ → ℕ} {x : ℕ} : x ∈ SuccB t ↔ (t x).Prime ∧ x < t x ∧ t x ≤ 2 * x :=
  Iff.rfl

/-- **Order, pointwise.** If `x` is not prime and no prime lies in `(x, 2x]`, then `2x` is not a sum
of two primes. -/
theorem no_goldbach_pair_of_no_window_prime {x : ℕ} (hx : ¬ x.Prime)
    (hw : ∀ q, q.Prime → x < q → q ≤ 2 * x → False) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p + q = 2 * x) : False := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rcases le_total p q with h | h
  · rcases (show x ≤ q by omega).lt_or_eq with h' | h'
    · exact hw q hq h' (by omega)
    · exact hx (h' ▸ hq)
  · rcases (show x ≤ p by omega).lt_or_eq with h' | h'
    · exact hw p hp h' (by omega)
    · exact hx (h' ▸ hp)

/-- **Order, for recipes.** If `x` is not prime and no prime lies in `(x, 2x]`, no recipe succeeds
at `x`. -/
theorem not_mem_succ_of_no_window_prime {x : ℕ} (hx : ¬ x.Prime)
    (hw : ∀ q, q.Prime → x < q → q ≤ 2 * x → False) (t : ℕ → ℕ) : x ∉ Succ t := fun h =>
  no_goldbach_pair_of_no_window_prime hx hw h.1 h.2 (add_mirror_of_mem_succ h)

/-- With no prime above `x` at all, no recipe has a Bertrand success at `x` (`P∞_cof ⇒ P∞_B`). -/
theorem not_mem_succB_of_no_prime_above {x : ℕ} (hw : ∀ q, q.Prime → x < q → False)
    (t : ℕ → ℕ) : x ∉ SuccB t := fun h => hw _ h.1 h.2.1

/-- The Bertrand name of a Goldbach recipe: the larger of the two summands. -/
def bigSummand (t : ℕ → ℕ) : ℕ → ℕ := fun x => max (t x) (2 * x - t x)

/-- At a success of `t` with `x` not prime, the larger summand is a prime in `(x, 2x]`. -/
theorem mem_succB_bigSummand {t : ℕ → ℕ} {x : ℕ} (h : x ∈ Succ t) (hx : ¬ x.Prime) :
    x ∈ SuccB (bigSummand t) := by
  have hlt := lt_of_mem_succ h
  have hmlt := mirror_lt_of_mem_succ h
  have hne : t x ≠ x := fun he => hx (he ▸ h.1)
  simp only [mem_succB, bigSummand]
  rcases le_total (t x) (2 * x - t x) with hle | hle
  · rw [max_eq_right hle]
    exact ⟨h.2, by omega, by omega⟩
  · rw [max_eq_left hle]
    exact ⟨h.1, by omega, by omega⟩

/-- Successes of a Goldbach recipe are Bertrand successes of its larger summand, or primes. -/
theorem succ_subset_succB_union (t : ℕ → ℕ) :
    Succ t ⊆ SuccB (bigSummand t) ∪ {x | x.Prime} := by
  intro x hx
  by_cases hp : x.Prime
  · exact Or.inr hp
  · exact Or.inl (mem_succB_bigSummand hx hp)

/-- **`Z*_B ⇒ Z*_G`, recipe by recipe.** If the larger summand of `t` lands a prime in `(x, 2x]`
only on a density-zero set, then `t` finds Goldbach pairs only on a density-zero set. -/
theorem densityZero_succ_of_succB {t : ℕ → ℕ} (h : DensityZero (SuccB (bigSummand t))) :
    DensityZero (Succ t) :=
  (h.union densityZero_primes).mono (succ_subset_succB_union t)

/-- **`P∞_B ⇒ P∞_G`, list form.** If infinitely many non-prime `x` have no Bertrand success of any
larger summand in the list, the list of Goldbach recipes fails together. -/
theorem failTogether_of_window (ts : List (ℕ → ℕ))
    (h : {x | ¬ x.Prime ∧ ∀ t ∈ ts, x ∉ SuccB (bigSummand t)}.Infinite) : FailTogether ts := by
  refine h.mono fun x hx t ht hs => ?_
  exact hx.2 t ht (mem_succB_bigSummand hs hx.1)

/-- **`Z*_B ⇒ P∞_G`, list form.** If every larger summand in the list has density-zero Bertrand
successes, the list of Goldbach recipes fails together at infinitely many `x`. -/
theorem failTogether_of_densityZero_succB (ts : List (ℕ → ℕ))
    (h : ∀ t ∈ ts, DensityZero (SuccB (bigSummand t))) : FailTogether ts :=
  failTogether_of_densityZero ts fun t ht => densityZero_succ_of_succB (h t ht)

/-- **Lemma M for Bertrand successes.** If, off a density-zero set, a recipe takes each value at
most `M` times, its Bertrand successes have density zero. -/
theorem densityZero_succB_of_fiber {t : ℕ → ℕ} {Z : Set ℕ} (hZ : DensityZero Z) (M : ℕ)
    (hfib : ∀ v, ∀ s : Finset ℕ, (∀ x ∈ s, x ∈ SuccB t ∧ x ∉ Z ∧ t x = v) → s.card ≤ M) :
    DensityZero (SuccB t) :=
  densityZero_of_fiber t 3 M (fun _ hx => ⟨hx.1, by have := hx.2; omega⟩) hZ hfib

/-! ## Primality-free form: the window at `x` decides Goldbach at `x + 1` -/

/-- In a Goldbach pair `p + q = 2(x + 1)` with `p ≤ q`, the larger summand lies in `(x, 2x]`. -/
theorem window_of_pair_succ {x p q : ℕ} (hp : p.Prime) (hpq : p ≤ q) (h : p + q = 2 * (x + 1)) :
    x < q ∧ q ≤ 2 * x := by
  have := hp.two_le
  omega

/-- REF-1's request (a), as stated. The hypotheses `x.Prime`, `3 ≤ x` and `q.Prime` are not needed
(`window_of_pair_succ`). -/
theorem window_prime_of_succ_succ {x p q : ℕ} (_hx : x.Prime) (_h3 : 3 ≤ x) (hp : p.Prime)
    (_hq : q.Prime) (hpq : p ≤ q) (h : p + q = 2 * (x + 1)) : x < q ∧ q ≤ 2 * x :=
  window_of_pair_succ hp hpq h

/-- The shifted Bertrand name of a Goldbach recipe: the larger summand of `t` at `x + 1`. -/
def bigSummandSucc (t : ℕ → ℕ) : ℕ → ℕ := fun x => max (t (x + 1)) (2 * (x + 1) - t (x + 1))

/-- A success of `t` at `x + 1` is a Bertrand success of the shifted larger summand at `x`, with no
condition on `x`. -/
theorem mem_succB_bigSummandSucc {t : ℕ → ℕ} {x : ℕ} (h : x + 1 ∈ Succ t) :
    x ∈ SuccB (bigSummandSucc t) := by
  have hsum := add_mirror_of_mem_succ h
  have h1 := h.1.two_le
  have h2 := h.2.two_le
  simp only [mem_succB, bigSummandSucc]
  rcases le_total (t (x + 1)) (2 * (x + 1) - t (x + 1)) with hle | hle
  · rw [max_eq_right hle]
    exact ⟨h.2, by omega, by omega⟩
  · rw [max_eq_left hle]
    exact ⟨h.1, by omega, by omega⟩

/-- **`P∞_B ⇒ P∞_G` with no primality condition.** If the shifted larger summands of a list fail
together in Bertrand windows at infinitely many `x`, the Goldbach list fails together (at the
`x + 1`). -/
theorem failTogether_of_window_succ (ts : List (ℕ → ℕ))
    (h : {x | ∀ t ∈ ts, x ∉ SuccB (bigSummandSucc t)}.Infinite) : FailTogether ts := by
  have hsub : (fun x => x + 1) '' {x | ∀ t ∈ ts, x ∉ SuccB (bigSummandSucc t)} ⊆
      {x | ∀ t ∈ ts, x ∉ Succ t} := by
    rintro _ ⟨x, hx, rfl⟩ t ht hs
    exact hx t ht (mem_succB_bigSummandSucc hs)
  exact (h.image (add_left_injective 1).injOn).mono hsub

/-- REF-1's request (b), as stated: with the Bertrand list
`B = ts.map bigSummand ++ ts.map bigSummandSucc`, failing together of `B` at infinitely many `x`
gives `FailTogether ts`. The first half of `B` is not needed (`failTogether_of_window_succ`). -/
theorem failTogether_of_window_pair (ts : List (ℕ → ℕ))
    (h : {x | ∀ b ∈ ts.map bigSummand ++
      ts.map (fun t x => max (t (x + 1)) (2 * (x + 1) - t (x + 1))), x ∉ SuccB b}.Infinite) :
    FailTogether ts := by
  refine failTogether_of_window_succ ts (h.mono ?_)
  intro x hx t ht
  simp only [Set.mem_ofPred_eq] at hx ⊢
  exact hx (bigSummandSucc t) (List.mem_append_right _ (List.mem_map_of_mem ht))

end Failing.Recipes
