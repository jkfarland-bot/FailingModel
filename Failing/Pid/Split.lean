module

public import Failing.Pid.Union
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Prime summands supplied by the tower

At an eligible stage the tower adjoins a new indeterminate between zero and the target.
The indeterminate and its complement are prime in the polynomial extension, so they remain
prime in the union.
-/

namespace Failing.Pid

open Failing.Skel Hyperreal Polynomial

lemma splitGen_mem_level {n : ℕ} (hs : IsSplitStage n) : splitGen n ∈ DQ (G (n + 1)) :=
  Algebra.subset_adjoin (by rw [splitGen_shape hs]; exact Set.mem_insert _ _)

lemma splitGen_mem {n : ℕ} (hs : IsSplitStage n) : splitGen n ∈ D :=
  dq_le_D (n + 1) (splitGen_mem_level hs)

lemma splitOther_mem {n : ℕ} (hs : IsSplitStage n) : splitTarget n - splitGen n ∈ D :=
  sub_mem (dq_le_D n (splitTarget_mem hs)) (splitGen_mem hs)

private lemma splitSub_prime {n : ℕ} (hs : IsSplitStage n) (a : DQ (G n))
    (hm : splitGen n - (a : ℝ*) ∈ D) : Prime (⟨splitGen n - (a : ℝ*), hm⟩ : D) := by
  have ht : Transcendental (DQ (G n)) (splitGen n) :=
    transcendental_of_good (s := G n) (dq_le_rq _) (splitGen_good hs)
  let E := Algebra.adjoin (DQ (G n)) {splitGen n}
  let e := Polynomial.algEquivOfTranscendental (DQ (G n)) (splitGen n) ht
  have heq : (e (X - C a) : ℝ*) = splitGen n - (a : ℝ*) := by simp [e]
  have hE : splitGen n - (a : ℝ*) ∈ E := heq ▸ (e (X - C a)).2
  have hpE : Prime (⟨splitGen n - (a : ℝ*), hE⟩ : E) := by
    have hp := (MulEquiv.prime_iff e.toMulEquiv).2 (Polynomial.prime_X_sub_C a)
    have he : e (X - C a) = (⟨splitGen n - (a : ℝ*), hE⟩ : E) := Subtype.ext heq
    exact he ▸ hp
  have hcarrier : ∀ x, x ∈ DQ (G (n + 1)) ↔ x ∈ E := by
    intro x
    rw [splitGen_shape hs, DQ, Set.insert_eq, Set.union_comm]
    exact mem_adjoin_union_iff _ _ x
  have hL := (hcarrier _).2 hE
  exact prime_D (n := n + 1) hL (prime_congr hcarrier hL hE hpE)

lemma splitGen_prime {n : ℕ} (hs : IsSplitStage n) :
    Prime (⟨splitGen n, splitGen_mem hs⟩ : D) := by
  simpa using splitSub_prime hs (0 : DQ (G n)) (by simpa using splitGen_mem hs)

lemma splitOther_prime {n : ℕ} (hs : IsSplitStage n) :
    Prime (⟨splitTarget n - splitGen n, splitOther_mem hs⟩ : D) := by
  have hm : splitGen n - splitTarget n ∈ D := sub_mem (splitGen_mem hs) (dq_le_D n (splitTarget_mem hs))
  have hp := (splitSub_prime hs ⟨splitTarget n, splitTarget_mem hs⟩ hm).neg
  have he : -(⟨splitGen n - splitTarget n, hm⟩ : D) = ⟨splitTarget n - splitGen n, splitOther_mem hs⟩ := by
    apply Subtype.ext
    change -(splitGen n - splitTarget n) = splitTarget n - splitGen n
    ring
  exact he ▸ hp

end Failing.Pid
