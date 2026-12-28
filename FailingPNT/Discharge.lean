module

public import PrimeNumberTheoremAnd.Consequences
public import Failing.Parity.LiouvilleFromMoebius

@[expose] public section

/-!
# Discharging the prime number theorem hypothesis

The parity-barrier headline `Failing.Parity.parity_barrier_headline` assumed `LiouvillePNT`
(`L(y) = o(y)`). Here it is proved: the Möbius form `M(y) = o(y)` is `mu_pnt` of the
PrimeNumberTheoremAnd project (proved from `WeakPNT` by Wiener–Ikehara; standard axioms only),
and Landau's step `liouvillePNT_of_moebiusPNT` (Mathlib only) transfers it to `λ`.
-/

open Filter Asymptotics Finset

namespace Failing.Parity

/-- `M(y) = o(y)`, from `mu_pnt`. -/
theorem moebiusPNT : MoebiusPNT := by
  intro ε hε
  have h := (mu_pnt).def (c := ε / 2) (by positivity)
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  obtain ⟨y₀, hy₀⟩ := exists_nat_ge a
  refine ⟨max y₀ 1, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_of_max_le_right hy
  have hya : a ≤ ((y + 1 : ℕ) : ℝ) := by
    have : (y₀ : ℝ) ≤ y := by exact_mod_cast le_of_max_le_left hy
    push_cast; linarith
  have h1 := ha _ hya
  rw [Nat.floor_natCast] at h1
  -- the `range (y+1)` sum is `M(y)` (the `n = 0` term vanishes)
  have hsum : ((∑ n ∈ range (y + 1), ArithmeticFunction.moebius n : ℤ) : ℝ) = Mert y := by
    unfold Mert
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos y)]
    have : Finset.Ico (0 + 1) (y + 1) = Icc 1 y := by ext; simp
    simp [this]
  rw [Int.norm_eq_abs, ← Int.cast_abs, Real.norm_eq_abs] at h1
  rw [← hsum, ← Int.cast_abs]
  have hyr : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have : |((y + 1 : ℕ) : ℝ)| = y + 1 := by push_cast; exact abs_of_nonneg (by positivity)
  rw [this] at h1
  push_cast at h1 ⊢
  nlinarith

/-- **PNT for the Liouville function**, unconditionally. -/
theorem liouvillePNT : LiouvillePNT := liouvillePNT_of_moebiusPNT moebiusPNT

/-- **Selberg's parity barrier, unconditional.** For every `ε > 0` there is `y₀` such that for all
`X` and all levels `D ≥ 1` with `D y₀ ≤ X`, the type I input "divisor sums `A_d` of a weight
`0 ≤ a ≤ 2` on `[1, X]` equal `⌊X/d⌋` up to `ε X / d` for every `d ≤ D`"
* is satisfied by the true weight `1_{[1,X]}`,
* proves that the total mass is at least `(1 - ε) X`, yet
* proves **no** positive lower bound for the number of primes. -/
theorem parity_barrier {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ : ℕ, ∀ X D : ℕ, 1 ≤ D → D * y₀ ≤ X →
      (selbergInput X D ε).Consistent (ind (Icc 1 X)) ∧
      (selbergInput X D ε).LowerBound (fun a => ∑ n ∈ Icc 1 X, a n) ((1 - ε) * X) ∧
      ∀ c, (selbergInput X D ε).LowerBound (target (Icc 1 X) Nat.Prime) c → c ≤ 0 :=
  parity_barrier_headline liouvillePNT hε

/-- **Selberg's parity barrier for odd `Ω`, unconditional.** The same input proves no positive
lower bound for the number of `n ≤ X` with an odd number of prime factors counted with
multiplicity, a set of density `1/2`; the primes are a special case. For the primes alone and a
fixed `ε` an elementary witness also exists (`1_{[1,X]}` minus the primes, once `π(X) ≤ ε X` and
`D ≤ ε X`); the weight `1 + λ` is needed for this larger target. -/
theorem parity_barrier_oddOmega {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ : ℕ, ∀ X D : ℕ, D * y₀ ≤ X →
      ∀ c, (selbergInput X D ε).LowerBound
        (target (Icc 1 X) (fun n => Odd (ArithmeticFunction.cardFactors n))) c → c ≤ 0 := by
  obtain ⟨y₀, hy₀⟩ := liouvillePNT ε hε
  exact ⟨y₀, fun X D hlev =>
    (selberg_parity X D y₀ ε hε.le hlev hy₀ _ fun _ h _ => h).2.2.2⟩

end Failing.Parity
