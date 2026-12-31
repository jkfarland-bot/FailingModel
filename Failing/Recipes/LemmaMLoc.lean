module

public import Failing.Recipes.WindowPD

@[expose] public section

/-!
# Lemma M_loc: Lemma M on blocks (v22A R-3, `lanes/R/R-3/CLASSES.md` s.3)

R-3's request (c): cut `ℕ` into blocks `I_n = {x | b x = n}`; on `I_n` the recipe `t` takes each
value at most `M n` times and all its values lie in `[0, L n]`. Then
`#{x < N : t x prime} ≤ ∑_{n meeting [0, N)} M n · π(L n)` (`cnt_prime_le_blocks`), so if that sum
is `o(N)` the Goldbach success set `Succ t` has density zero (`densityZero_succ_of_blocks`). The
condition `|I_n| → ∞` of the desk statement is not needed.
-/

open Finset Filter

namespace Failing.Recipes

/-- **Lemma M_loc, counting form.** -/
theorem cnt_prime_le_blocks {t b M L : ℕ → ℕ} (hval : ∀ x, t x ≤ L (b x))
    (hfib : ∀ n v, ∀ s : Finset ℕ, (∀ x ∈ s, b x = n ∧ t x = v) → s.card ≤ M n) (N : ℕ) :
    cnt {x | (t x).Prime} N ≤ ∑ n ∈ (range N).image b, M n * Nat.primeCounting (L n) := by
  classical
  unfold cnt
  rw [card_eq_sum_card_fiberwise (f := b) (t := (range N).image b) (fun x hx => by
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    exact mem_coe.2 (mem_image_of_mem b (mem_range.2 hx.1)))]
  refine sum_le_sum fun n _ => ?_
  rw [← card_filter_prime_range]
  refine card_le_mul_card_image_of_maps_to (f := t) (fun x hx => ?_) (M n) (fun v _ => ?_)
  · simp only [mem_filter, mem_range, Set.mem_ofPred_eq] at hx
    simp only [mem_filter, mem_range]
    have := hval x
    rw [hx.2] at this
    exact ⟨by omega, hx.1.2⟩
  · apply hfib n v
    intro x hx
    simp only [mem_filter] at hx
    exact ⟨hx.1.2, hx.2⟩

/-- **Lemma M_loc** (R-3 (c)). If `∑_{n meeting [0, N)} M n · π(L n) = o(N)`, then `Succ t` has
density zero. -/
theorem densityZero_succ_of_blocks {t b M L : ℕ → ℕ} (hval : ∀ x, t x ≤ L (b x))
    (hfib : ∀ n v, ∀ s : Finset ℕ, (∀ x ∈ s, b x = n ∧ t x = v) → s.card ≤ M n)
    (hsum : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((∑ n ∈ (range N).image b, M n * Nat.primeCounting (L n) : ℕ) : ℝ) ≤ ε * N) :
    DensityZero (Succ t) := by
  intro ε hε
  filter_upwards [hsum ε hε] with N hN
  have h1 : cnt (Succ t) N ≤ cnt {x | (t x).Prime} N :=
    cnt_mono (fun x (hx : x ∈ Succ t) => hx.1) N
  have h2 := cnt_prime_le_blocks hval hfib N
  calc (cnt (Succ t) N : ℝ)
      ≤ ((∑ n ∈ (range N).image b, M n * Nat.primeCounting (L n) : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ ε * N := hN

end Failing.Recipes
