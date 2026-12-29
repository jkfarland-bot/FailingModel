module

public import FailingPNT.FordK1
public import Failing.Ford.Boundary.Residual.Final

@[expose] public section

/-!
# Ford's boundary line at `k = 1`, in Ford's own form

Combining `ford_boundary_k1` (Mathlib only) with the prime number theorem: if `0 ≤ a_n ≤ 2`
satisfies `R(ν)` and Hooley's `H(1 - ν)` (for `c_n = a_n - 1`) with `0 < ν < 1`, on the line
`α + ν = 1`, then `∑_{n ≤ x} a_n Λ(n) ~ x`, given the two classical inputs `DITBounded`
(Dress–Iwaniec–Tenenbaum) and `DivisorWindow` (the divisor-window density).
-/

open Finset Filter Topology

namespace Failing.Ford

/-- **Ford's boundary line, `k = 1`.** -/
theorem ford_boundary_k1_pnt (a : ℕ → ℝ) (ha : ∀ n, |a n - 1| ≤ 1) (ν : ℝ) (hν0 : 0 < ν)
    (hν1 : ν < 1) (hR : LevelR (fun n => a n - 1) ν) (hH : HooleyH (fun n => a n - 1) (1 - ν))
    (hDIT : DITBounded) (hDiv : DivisorWindow) :
    Tendsto (fun x : ℕ => (∑ n ∈ Ioc 0 x, a n * ArithmeticFunction.vonMangoldt n) / x)
      atTop (𝓝 1) := by
  have hrem := ford_boundary_k1 (fun n => a n - 1) ha ν hν0 hν1 hR hH hDIT hDiv
  have := psi_div_tendsto.add hrem
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun x => ?_)
  simp only
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => by ring

end Failing.Ford
