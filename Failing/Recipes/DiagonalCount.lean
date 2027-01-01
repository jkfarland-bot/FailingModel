module

public import Failing.Recipes.WindowPD
public import Failing.Recipes.Diagonal

@[expose] public section

/-!
# Corollary D1 of the diagonal reduction: the count (v22A SK-E3, BP-11 `PROOF.md` s.2 (D-f))

`SuccB t = {x | t x prime, x < t x ≤ 2x}` and `cnt S N = #{x < N | x ∈ S}` (`Recipes/Basic`,
`Recipes/Window`).

* `cnt_succB_le_of_near`: if every Bertrand success `x ≥ k0` has `t x ≤ x + k0`, then
  `#(SuccB t ∩ [0, X]) ≤ k0 · π(X + k0)` (each prime `p` is `t x` for at most the `k0` integers
  `p - k0, …, p - 1`; for `x < k0` nothing is needed, since `t x ≤ 2x < x + k0`).
* `cnt_succB_le_of_window_mem`: the window-name form: `t x` is `≤` every `y ∈ M x ∩ (x, 2x]` and
  `x + k0 ∈ M x` for `x ≥ k0` (any sets `M x`, any default).
* `cnt_succB_le_diagonal` (**Corollary D1**): for `F ∈ ℤ[x, u]` with a root of `F(-k0, ·)` modulo
  every `n ≥ 1`, the window name of the filter `∃u < y, y ∣ F(x, u)` has
  `#(SuccB t ∩ [0, X]) ≤ k0 · π(X + k0)` (via `lemmaD_filter`).
-/

open Finset

namespace Failing.Recipes

/-- **D1, counting form.** If every Bertrand success `x ≥ k0` of `t` has `t x ≤ x + k0`, then
`#(SuccB t ∩ [0, X]) ≤ k0 · π(X + k0)`. -/
theorem cnt_succB_le_of_near {t : ℕ → ℕ} (k0 : ℕ)
    (h : ∀ x, k0 ≤ x → x ∈ SuccB t → t x ≤ x + k0) (X : ℕ) :
    cnt (SuccB t) (X + 1) ≤ k0 * Nat.primeCounting (X + k0) := by
  classical
  have hnear : ∀ x ∈ SuccB t, x < t x ∧ t x ≤ x + k0 := by
    intro x hx
    refine ⟨hx.2.1, ?_⟩
    by_cases hk : k0 ≤ x
    · exact h x hk hx
    · have := hx.2.2
      omega
  unfold cnt
  rw [← card_filter_prime_range, mul_comm]
  calc #{x ∈ range (X + 1) | x ∈ SuccB t}
      ≤ #(({p ∈ range (X + k0 + 1) | p.Prime}) ×ˢ (Icc 1 k0)) := by
        refine card_le_card_of_injOn (fun x => (t x, t x - x)) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
          obtain ⟨hxX, hxS⟩ := hx
          obtain ⟨hlt, hle⟩ := hnear x hxS
          simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq, coe_Icc,
            Set.mem_Icc]
          exact ⟨⟨by omega, hxS.1⟩, by omega, by omega⟩
        · intro x hx y hy hxy
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
          simp only [Prod.mk.injEq] at hxy
          have := (hnear x hx.2).1
          have := (hnear y hy.2).1
          omega
    _ = #{p ∈ range (X + k0 + 1) | p.Prime} * k0 := by
        rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]

/-- **D1, window-name form.** `M x` any sets; `t x ≤ y` for every `y ∈ M x ∩ (x, 2x]` when `x` is a
Bertrand success (e.g. `t x` the least element of `M x ∩ (x, 2x]`, any default otherwise); and
`x + k0 ∈ M x` for every `x ≥ k0`. Then `#(SuccB t ∩ [0, X]) ≤ k0 · π(X + k0)`. -/
theorem cnt_succB_le_of_window_mem {t : ℕ → ℕ} {M : ℕ → Set ℕ} (k0 : ℕ) (hk0 : 1 ≤ k0)
    (hleast : ∀ x, x ∈ SuccB t → ∀ y ∈ M x, x < y → y ≤ 2 * x → t x ≤ y)
    (hmem : ∀ x, k0 ≤ x → x + k0 ∈ M x) (X : ℕ) :
    cnt (SuccB t) (X + 1) ≤ k0 * Nat.primeCounting (X + k0) :=
  cnt_succB_le_of_near k0 (fun x hx hS => hleast x hS _ (hmem x hx) (by omega) (by omega)) X

/-- **Corollary D1** (SK-E3; BP-11 s.2 (D-f)). `F ∈ ℤ[x, u]`, and `F(-k0, ·)` has a root modulo
every `n ≥ 1`. Let `t` be a window name for the `x`-dependent filter `∃u < y, y ∣ F(x, u)`: at a
Bertrand success `x`, `t x ≤ y` for every `y ∈ (x, 2x]` passing the filter (any default). Then
`#(SuccB t ∩ [0, X]) ≤ k0 · π(X + k0)`. -/
theorem cnt_succB_le_diagonal (F : MvPolynomial (Fin 2) ℤ) {t : ℕ → ℕ} (k0 : ℕ) (hk0 : 1 ≤ k0)
    (hroot : ∀ n : ℤ, 1 ≤ n → ∃ u, 0 ≤ u ∧ u < n ∧ n ∣ MvPolynomial.eval ![-(k0 : ℤ), u] F)
    (hleast : ∀ x, x ∈ SuccB t → ∀ y : ℕ,
      (∃ u : ℤ, 0 ≤ u ∧ u < y ∧ (y : ℤ) ∣ MvPolynomial.eval ![(x : ℤ), u] F) →
        x < y → y ≤ 2 * x → t x ≤ y) (X : ℕ) :
    cnt (SuccB t) (X + 1) ≤ k0 * Nat.primeCounting (X + k0) := by
  refine cnt_succB_le_of_window_mem (M := fun x => {y : ℕ | ∃ u : ℤ, 0 ≤ u ∧ u < y ∧
    (y : ℤ) ∣ MvPolynomial.eval ![(x : ℤ), u] F}) k0 hk0 hleast ?_ X
  intro x _
  have h := (lemmaD_filter F (x : ℤ) (k0 : ℤ)).2 (hroot _ (by omega))
  simpa only [Set.mem_ofPred_eq, Nat.cast_add] using h

end Failing.Recipes
