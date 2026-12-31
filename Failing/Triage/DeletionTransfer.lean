module

public import Mathlib

@[expose] public section

/-!
# Deletion transfer (Lemma D of the conjecture-triage note, 31 Dec 2026)

An abstract statement `sol n S` ("target `n` has a solution in the set `S`") is evaluated on subsets
`S` of a base set `B ⊆ ℕ`. A finite set `H n` *hits* target `n`: every `S ⊆ B` that avoids `H n` has
no solution for `n`. All elements of `H n` are at least `L n`.

If along some targets the hitting sets are small compared with the part of `B` below `L n`
(hypothesis `small`), then deleting the hitting sets of a suitable infinite sequence of targets gives
`B' ⊆ B` such that

* the deleted part `B \ B'` has relative density zero in `B` (`deleted_density`), so every fixed
  subset of `B`, e.g. one residue class, keeps its count up to a factor `1 + o(1)`;
* the statement fails on `B'` for infinitely many targets (`fails_infinitely`).

So no argument that only uses the counting function of `B` up to `1 + o(1)` and the shares of `B`
in fixed classes can prove the statement.
-/

open Classical

namespace Failing.Triage

/-- `cnt S x` = number of elements of `S` in `[0, x]`. -/
noncomputable def cnt (S : Set ℕ) (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter (· ∈ S)).card

lemma cnt_mono_set {S T : Set ℕ} (h : S ⊆ T) (x : ℕ) : cnt S x ≤ cnt T x := by
  unfold cnt
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, h ha.2⟩

lemma cnt_mono {S : Set ℕ} {x y : ℕ} (h : x ≤ y) : cnt S x ≤ cnt S y := by
  unfold cnt
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
  exact ⟨by omega, ha.2⟩

lemma cnt_unbounded {B : Set ℕ} (hB : B.Infinite) (c : ℕ) : ∃ M, c ≤ cnt B M := by
  obtain ⟨F, hFB, hFc⟩ := hB.exists_subset_card_eq c
  refine ⟨F.sup id, ?_⟩
  rw [← hFc]
  unfold cnt
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) ha), hFB ha⟩

section Construction

variable (B : Set ℕ) (T : Set ℕ) (sol : ℕ → Set ℕ → Prop) (H : ℕ → Finset ℕ) (L : ℕ → ℕ)

/-- Hypotheses of the deletion transfer. -/
structure Hyp : Prop where
  infinite : B.Infinite
  hit : ∀ n S, S ⊆ B → (∀ a ∈ H n, a ∉ S) → ¬ sol n S
  low : ∀ n, ∀ a ∈ H n, L n ≤ a
  small : ∀ k M, ∃ n ∈ T, M ≤ L n ∧ (H n).card * 2 ^ k ≤ cnt B (L n)

variable {B T sol H L}

/-- Choice of a target for exponent `k` above `M`. -/
noncomputable def pick (h : Hyp B T sol H L) (k M : ℕ) : ℕ := Classical.choose (h.small k M)

lemma pick_spec (h : Hyp B T sol H L) (k M : ℕ) :
    pick h k M ∈ T ∧ M ≤ L (pick h k M) ∧ (H (pick h k M)).card * 2 ^ k ≤ cnt B (L (pick h k M)) :=
  Classical.choose_spec (h.small k M)

/-- A height at which `B` has at least `c` elements. -/
noncomputable def height (h : Hyp B T sol H L) (c : ℕ) : ℕ := Classical.choose (cnt_unbounded h.infinite c)

lemma height_spec (h : Hyp B T sol H L) (c : ℕ) : c ≤ cnt B (height h c) :=
  Classical.choose_spec (cnt_unbounded h.infinite c)

/-- The sequence: `(seq k).1 = n_k`, `(seq k).2 = Σ_{j ≤ k} |H n_j|`. -/
noncomputable def seq (h : Hyp B T sol H L) : ℕ → ℕ × ℕ
  | 0 => (pick h 0 0, (H (pick h 0 0)).card)
  | k + 1 =>
    let p := seq h k
    let n := pick h (k + 1) (max (L p.1 + 1) (height h (p.2 * 2 ^ (k + 1))))
    (n, p.2 + (H n).card)

/-- The targets `n_k`. -/
noncomputable def tgt (h : Hyp B T sol H L) (k : ℕ) : ℕ := (seq h k).1

lemma tgt_mem (h : Hyp B T sol H L) (k : ℕ) : tgt h k ∈ T := by
  cases k with
  | zero => exact (pick_spec h 0 0).1
  | succ k => exact (pick_spec h _ _).1

lemma tgt_small (h : Hyp B T sol H L) (k : ℕ) : (H (tgt h k)).card * 2 ^ k ≤ cnt B (L (tgt h k)) := by
  cases k with
  | zero => exact (pick_spec h 0 0).2.2
  | succ k => exact (pick_spec h _ _).2.2

lemma L_step (h : Hyp B T sol H L) (k : ℕ) : L (tgt h k) + 1 ≤ L (tgt h (k + 1)) := by
  have := (pick_spec h (k + 1) (max (L (seq h k).1 + 1) (height h ((seq h k).2 * 2 ^ (k + 1))))).2.1
  exact le_trans (le_max_left _ _) this

lemma prev_small (h : Hyp B T sol H L) (k : ℕ) :
    (seq h k).2 * 2 ^ (k + 1) ≤ cnt B (L (tgt h (k + 1))) := by
  have h1 := (pick_spec h (k + 1) (max (L (seq h k).1 + 1) (height h ((seq h k).2 * 2 ^ (k + 1))))).2.1
  have h2 : height h ((seq h k).2 * 2 ^ (k + 1)) ≤ L (tgt h (k + 1)) := le_trans (le_max_right _ _) h1
  exact le_trans (height_spec h _) (cnt_mono h2)

lemma seq_snd (h : Hyp B T sol H L) (k : ℕ) :
    (seq h k).2 = ∑ j ∈ Finset.range (k + 1), (H (tgt h j)).card := by
  induction k with
  | zero => simp [seq, tgt]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

lemma L_strictMono (h : Hyp B T sol H L) : StrictMono (fun k => L (tgt h k)) :=
  strictMono_nat_of_lt_succ (fun k => Nat.lt_of_succ_le (L_step h k))

lemma le_L (h : Hyp B T sol H L) (k : ℕ) : k ≤ L (tgt h k) := (L_strictMono h).id_le k

/-- The deleted set and the thinned base. -/
def deleted (h : Hyp B T sol H L) : Set ℕ := {a | ∃ k, a ∈ H (tgt h k)}

def thinned (h : Hyp B T sol H L) : Set ℕ := B \ deleted h

theorem thinned_subset (h : Hyp B T sol H L) : thinned h ⊆ B := Set.sdiff_subset

/-- The statement fails on the thinned base at every chosen target. -/
theorem fails_at (h : Hyp B T sol H L) (k : ℕ) : ¬ sol (tgt h k) (thinned h) := by
  apply h.hit _ _ (thinned_subset h)
  intro a ha hmem
  exact hmem.2 ⟨k, ha⟩

theorem fails_infinitely (h : Hyp B T sol H L) : {n | n ∈ T ∧ ¬ sol n (thinned h)}.Infinite := by
  have hinj : Function.Injective (tgt h) := by
    intro i j hij
    exact (L_strictMono h).injective (by simp only [hij])
  exact Set.infinite_of_injective_forall_mem hinj (fun k => ⟨tgt_mem h k, fails_at h k⟩)

/-- Elements of the deleted set up to `x`, when `x < L n_{K+1}`, come from `H n_0, …, H n_K`. -/
lemma cnt_deleted_le (h : Hyp B T sol H L) (K x : ℕ) (hx : x < L (tgt h (K + 1))) :
    cnt (deleted h) x ≤ (seq h K).2 := by
  rw [seq_snd]
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨hax, k, hk⟩ := ha
  rw [Finset.mem_biUnion]
  refine ⟨k, ?_, hk⟩
  rw [Finset.mem_range]
  by_contra hkK
  have hle : L (tgt h (K + 1)) ≤ L (tgt h k) := (L_strictMono h).monotone (by omega)
  have := h.low _ a hk
  omega

/-- The deleted part has relative density zero in `B`: for every `k`, eventually
`2^k · #(deleted ∩ [0,x]) ≤ #(B ∩ [0,x])`. -/
theorem deleted_density (h : Hyp B T sol H L) (k : ℕ) :
    ∃ X, ∀ x ≥ X, cnt (deleted h) x * 2 ^ k ≤ cnt B x := by
  refine ⟨L (tgt h (k + 1)), fun x hx => ?_⟩
  -- K = least index with x < L n_{K+1}
  have hex : ∃ K, x < L (tgt h (K + 1)) := ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (le_L h (x + 1))⟩
  let K := Nat.find hex
  have hK : x < L (tgt h (K + 1)) := Nat.find_spec hex
  -- K ≥ k + 1, and L n_K ≤ x
  have hKk : k + 1 ≤ K := by
    by_contra hc
    have hmin := Nat.find_min' hex (show x < L (tgt h (K + 1)) from hK)
    have : L (tgt h (K + 1)) ≤ L (tgt h (k + 1)) := (L_strictMono h).monotone (by omega)
    omega
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hLK : L (tgt h K) ≤ x := by
    have hnot := Nat.find_min hex (show K' < K by omega)
    rw [hK'] at *
    simpa using hnot
  have hdel := cnt_deleted_le h K x hK
  -- (seq K).2 = (seq K').2 + |H n_K|
  have hsplit : (seq h K).2 = (seq h K').2 + (H (tgt h K)).card := by
    rw [hK']; rfl
  have hA : (seq h K').2 * 2 ^ K ≤ cnt B (L (tgt h K)) := by
    have := prev_small h K'; rw [hK']; simpa using this
  have hB' : (H (tgt h K)).card * 2 ^ K ≤ cnt B (L (tgt h K)) := tgt_small h K
  have hmono : cnt B (L (tgt h K)) ≤ cnt B x := cnt_mono hLK
  have hpow : 2 ^ k * 2 ≤ 2 ^ K := by
    calc 2 ^ k * 2 = 2 ^ (k + 1) := by ring
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hKk
  have key : cnt (deleted h) x * 2 ^ K ≤ 2 * cnt B x := by
    calc cnt (deleted h) x * 2 ^ K ≤ (seq h K).2 * 2 ^ K := Nat.mul_le_mul_right _ hdel
      _ = (seq h K').2 * 2 ^ K + (H (tgt h K)).card * 2 ^ K := by rw [hsplit, add_mul]
      _ ≤ cnt B x + cnt B x := add_le_add (hA.trans hmono) (hB'.trans hmono)
      _ = 2 * cnt B x := by ring
  have : cnt (deleted h) x * 2 ^ k * 2 ≤ 2 * cnt B x :=
    le_trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpow) key
  omega

/-- Every subset of `B` (e.g. `B` in one residue class) loses at most the deleted count. -/
theorem class_share (h : Hyp B T sol H L) (P : Set ℕ) (x : ℕ) :
    cnt (B ∩ P) x ≤ cnt (thinned h ∩ P) x + cnt (deleted h) x := by
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Set.mem_inter_iff] at ha ⊢
  by_cases hd : a ∈ deleted h
  · exact Or.inr ⟨ha.1, hd⟩
  · exact Or.inl ⟨ha.1, ⟨ha.2.1, hd⟩, ha.2.2⟩

/-- Lemma D, packaged. -/
theorem deletion_transfer (h : Hyp B T sol H L) :
    ∃ B' ⊆ B, (∀ k, ∃ X, ∀ x ≥ X, cnt (B \ B') x * 2 ^ k ≤ cnt B x) ∧
      {n | n ∈ T ∧ ¬ sol n B'}.Infinite := by
  refine ⟨thinned h, thinned_subset h, fun k => ?_, fails_infinitely h⟩
  obtain ⟨X, hX⟩ := deleted_density h k
  refine ⟨X, fun x hx => le_trans (Nat.mul_le_mul_right _ (cnt_mono_set ?_ x)) (hX x hx)⟩
  intro a ha
  by_contra hd
  exact ha.2 ⟨ha.1, hd⟩

end Construction

end Failing.Triage
