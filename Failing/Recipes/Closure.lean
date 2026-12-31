module

public import Failing.Recipes.Basic

@[expose] public section

/-!
# Closure lemmas for success sets (v22A R-7, `lanes/R/R-7/TERMS.md` CL-1, CL-3)

* `succ_subset_of_selector` (CL-1, selector): if `h x ∈ {f x, g x}` for every `x`, then `Succ h ⊆
  Succ f ∪ Succ g`.
* `succ_mirror` (CL-2/mirror): `Succ (fun x => 2x - t x) = Succ t` for **every** `t` (if `t x > 2x`
  both sides fail at `x`, since `2x - t x = 0`); `succ_mirror_of_le` is the requested form (`t x ≤
  2x`).
* Thin-image embedding (CL-3): `thinSq t n = t (√n)` if `n` is a square, else `0`. Then `Succ
  (thinSq t) ⊆ {n | ∃ m, n = m*m}`, `thinSq t (x*x) = t x`, so `Succ (fun x => thinSq t (x*x)) =
  Succ t`; and the squares have density zero (`densityZero_squares`), so `Succ (thinSq t)` has
  density zero for every `t` (`densityZero_succ_thinSq`). Hence: if density-zero success sets were
  closed under the substitution `x ↦ x²`, every recipe `t` would have a density-zero success set.
-/

open Finset Filter

namespace Failing.Recipes

/-- **Selector (CL-1).** A recipe that at each `x` takes the value of `f` or of `g` succeeds only
where `f` or `g` succeeds. -/
theorem succ_subset_of_selector (f g h : ℕ → ℕ) (hsel : ∀ x, h x = f x ∨ h x = g x) :
    Succ h ⊆ Succ f ∪ Succ g := by
  intro x hx
  rcases hsel x with e | e
  · left; simpa [mem_succ, e] using hx
  · right; simpa [mem_succ, e] using hx

/-- **Mirror.** `t` and its mirror `2x - t x` have the same success set (no hypothesis on `t`). -/
theorem succ_mirror (t : ℕ → ℕ) : Succ (fun x => 2 * x - t x) = Succ t := by
  ext x
  simp only [mem_succ]
  by_cases h : t x ≤ 2 * x
  · rw [Nat.sub_sub_self h]; exact And.comm
  · have h0 : 2 * x - t x = 0 := by omega
    simp [h0, Nat.not_prime_zero]

/-- The mirror statement in the form requested (`t x ≤ 2x`). -/
theorem succ_mirror_of_le (t : ℕ → ℕ) (_ht : ∀ x, t x ≤ 2 * x) :
    Succ (fun x => 2 * x - t x) = Succ t :=
  succ_mirror t

/-- The thin-image recipe: `t (√n)` on squares `n`, `0` elsewhere. -/
def thinSq (t : ℕ → ℕ) (n : ℕ) : ℕ := if Nat.sqrt n * Nat.sqrt n = n then t (Nat.sqrt n) else 0

theorem thinSq_sq (t : ℕ → ℕ) (x : ℕ) : thinSq t (x * x) = t x := by
  simp [thinSq, Nat.sqrt_eq]

/-- `thinSq t` succeeds only at squares. -/
theorem succ_thinSq_subset (t : ℕ → ℕ) : Succ (thinSq t) ⊆ {n | ∃ m, n = m * m} := by
  intro n hn
  by_cases h : Nat.sqrt n * Nat.sqrt n = n
  · exact ⟨Nat.sqrt n, h.symm⟩
  · have : thinSq t n = 0 := by simp [thinSq, h]
    exact absurd (this ▸ hn.1) Nat.not_prime_zero

/-- Substituting `x ↦ x²` into `thinSq t` gives back the success set of `t`. -/
theorem succ_thinSq_comp_sq (t : ℕ → ℕ) : Succ (fun x => thinSq t (x * x)) = Succ t := by
  simp only [thinSq_sq]

/-- At most `√N + 1` squares below `N`. -/
lemma cnt_squares_le (N : ℕ) : cnt {n | ∃ m, n = m * m} N ≤ Nat.sqrt N + 1 := by
  classical
  unfold cnt
  refine (card_le_card (t := (range (Nat.sqrt N + 1)).image (fun m => m * m)) ?_).trans ?_
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    obtain ⟨hxN, m, rfl⟩ := hx
    simp only [mem_image, mem_range]
    exact ⟨m, Nat.lt_succ_of_le (Nat.le_sqrt.mpr hxN.le), rfl⟩
  · exact card_image_le.trans (by simp)

/-- **The squares have natural density zero.** -/
theorem densityZero_squares : DensityZero {n | ∃ m, n = m * m} := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / ε)
  rw [eventually_atTop]
  refine ⟨(K + 1) * (K + 1), fun N hN => ?_⟩
  have hs : K + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
  have hsN : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hc := cnt_squares_le N
  have hεK : 2 ≤ ε * ((K : ℝ) + 1) := by
    rw [div_le_iff₀ hε] at hK
    nlinarith
  have hs' : ((K : ℝ) + 1) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hs
  have hsN' : ((Nat.sqrt N : ℝ) * Nat.sqrt N) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc (cnt {n | ∃ m, n = m * m} N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by exact_mod_cast hc
    _ ≤ ε * ((Nat.sqrt N : ℝ) * Nat.sqrt N) := by
        have h1 : (2 : ℝ) * Nat.sqrt N ≤ ε * ((K : ℝ) + 1) * Nat.sqrt N :=
          mul_le_mul_of_nonneg_right hεK (Nat.cast_nonneg _)
        have hεs : 0 ≤ ε * (Nat.sqrt N : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
        have h2 : ε * ((K : ℝ) + 1) * Nat.sqrt N ≤ ε * Nat.sqrt N * Nat.sqrt N := by
          nlinarith [mul_le_mul_of_nonneg_left hs' hεs]
        nlinarith
    _ ≤ ε * N := mul_le_mul_of_nonneg_left hsN' hε.le

/-- **Every thin-image recipe has a density-zero success set**; with `succ_thinSq_comp_sq` this
shows that
closure of density-zero success sets under `x ↦ x²` would give density zero for every recipe. -/
theorem densityZero_succ_thinSq (t : ℕ → ℕ) : DensityZero (Succ (thinSq t)) :=
  densityZero_squares.mono (succ_thinSq_subset t)

end Failing.Recipes
