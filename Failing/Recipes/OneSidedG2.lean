module

public import Failing.Recipes.Window

@[expose] public section

/-!
# Proposition G2 as two separate bounds (v22A SK-E3 `SITTING3.md` item 7; BP-11 `COMPARE.md`)

`S` any set, `t x` the least `y ∈ [1, x]` with `2x - y ∈ S` when there is one (any value otherwise;
hypothesis `hmin`). SK-E3 wrote `|Succ_G(t)| ≤ |Succ_B(2x - t)| ≤ …`; BP-11 found that the middle
step is not an inclusion and asked for two separate bounds. Both are proved here with the same
right side

  `∑_{w ∈ S prime, w < 2X} gapCount S X w + emptyCount S X`,

`gapCount S X w = #{x ∈ [1, X] : w < 2x, no s ∈ S with w < s < 2x}` and
`emptyCount S X = #{x ∈ [1, X] : S ∩ [x, 2x) = ∅}` (the default term); and
`gapCount S X w ≤ ⌈(v - w)/2⌉` for every `v ∈ S` above `w` (`gapCount_le`), so with `v = w⁺` (the
successor of `w` in `S`) this is SK-E3's `∑ ⌈(w⁺ - w)/2⌉`. Only `2x - t x` prime is used.

* `card_le_of_big_prime`: any `A ⊆ {x | (2x - t x).Prime}`.
* `card_succ_le_g2` (Goldbach side, `Succ t`) and `card_succB_mirror_le_g2` (Bertrand side,
  `SuccB (2x - t)`): the two separate bounds.
-/

open Finset

namespace Failing.Recipes

open Classical in
/-- `#{x ∈ [1, X] : w < 2x, no s ∈ S with w < s < 2x}`. -/
noncomputable def gapCount (S : Set ℕ) (X w : ℕ) : ℕ :=
  #{x ∈ Icc 1 X | w < 2 * x ∧ ∀ s ∈ S, w < s → 2 * x ≤ s}

open Classical in
/-- `#{x ∈ [1, X] : S ∩ [x, 2x) = ∅}`. -/
noncomputable def emptyCount (S : Set ℕ) (X : ℕ) : ℕ :=
  #{x ∈ Icc 1 X | ∀ s ∈ S, ¬ (x ≤ s ∧ s < 2 * x)}

/-- `gapCount S X w ≤ ⌈(v - w)/2⌉` for every `v ∈ S` with `w < v`. -/
theorem gapCount_le {S : Set ℕ} {X w v : ℕ} (hv : v ∈ S) (hwv : w < v) :
    gapCount S X w ≤ (v - w + 1) / 2 := by
  classical
  unfold gapCount
  calc #{x ∈ Icc 1 X | w < 2 * x ∧ ∀ s ∈ S, w < s → 2 * x ≤ s}
      ≤ #(Ioc (w / 2) (v / 2)) := by
        refine card_le_card fun x hx => ?_
        simp only [mem_filter, mem_Icc] at hx
        have h2 := hx.2.2 v hv hwv
        simp only [mem_Ioc]
        omega
    _ ≤ (v - w + 1) / 2 := by
        rw [Nat.card_Ioc]
        omega

section Bounds

open Classical

/-- **The common bound.** `hmin`: whenever some `y ∈ [1, x]` has `2x - y ∈ S`, `t x` is such a `y`
and is the least one. Then every `A ⊆ {x | 2x - t x prime}` has
`#(A ∩ [1, X]) ≤ ∑_{w ∈ S prime, w < 2X} gapCount S X w + emptyCount S X`. -/
theorem card_le_of_big_prime {S : Set ℕ} {t : ℕ → ℕ} (A : Set ℕ)
    (hmin : ∀ x y, 1 ≤ y → y ≤ x → 2 * x - y ∈ S → 1 ≤ t x ∧ t x ≤ y ∧ 2 * x - t x ∈ S)
    (hA : ∀ x ∈ A, (2 * x - t x).Prime) (X : ℕ) :
    #{x ∈ Icc 1 X | x ∈ A} ≤
      (∑ w ∈ (range (2 * X)).filter (fun w => w.Prime ∧ w ∈ S), gapCount S X w) +
        emptyCount S X := by
  classical
  unfold gapCount emptyCount
  set W := (range (2 * X)).filter (fun w => w.Prime ∧ w ∈ S)
  set E := (Icc 1 X).filter (fun x => ∀ s ∈ S, ¬ (x ≤ s ∧ s < 2 * x))
  set G := fun w => (Icc 1 X).filter (fun x => w < 2 * x ∧ ∀ s ∈ S, w < s → 2 * x ≤ s)
  have hsub : (Icc 1 X).filter (fun x => x ∈ A) ⊆ W.biUnion G ∪ E := by
    intro x hx
    simp only [mem_filter, mem_Icc] at hx
    obtain ⟨⟨hx1, hxX⟩, hxA⟩ := hx
    by_cases hw : ∃ y, 1 ≤ y ∧ y ≤ x ∧ 2 * x - y ∈ S
    · obtain ⟨y, hy1, hyx, hyS⟩ := hw
      obtain ⟨ht1, hty, htS⟩ := hmin x y hy1 hyx hyS
      refine mem_union_left _ (mem_biUnion.2 ⟨2 * x - t x, ?_, ?_⟩)
      · simp only [W, mem_filter, mem_range]
        exact ⟨by omega, hA x hxA, htS⟩
      · simp only [G, mem_filter, mem_Icc]
        refine ⟨⟨hx1, hxX⟩, by omega, fun s hs hws => ?_⟩
        by_contra hlt
        have := (hmin x (2 * x - s) (by omega) (by omega)
          (by rwa [show 2 * x - (2 * x - s) = s by omega])).2.1
        omega
    · refine mem_union_right _ ?_
      simp only [E, mem_filter, mem_Icc]
      refine ⟨⟨hx1, hxX⟩, fun s hs hxs => hw ⟨2 * x - s, by omega, by omega, ?_⟩⟩
      rwa [show 2 * x - (2 * x - s) = s by omega]
  calc #((Icc 1 X).filter (fun x => x ∈ A)) ≤ #(W.biUnion G ∪ E) := card_le_card hsub
    _ ≤ #(W.biUnion G) + #E := card_union_le _ _
    _ ≤ (∑ w ∈ W, #(G w)) + #E := by gcongr; exact card_biUnion_le

/-- **G2, Goldbach side.** `#(Succ t ∩ [1, X]) ≤ ∑_{w ∈ S prime, w < 2X} gapCount S X w +
emptyCount S X`. -/
theorem card_succ_le_g2 {S : Set ℕ} {t : ℕ → ℕ}
    (hmin : ∀ x y, 1 ≤ y → y ≤ x → 2 * x - y ∈ S → 1 ≤ t x ∧ t x ≤ y ∧ 2 * x - t x ∈ S)
    (X : ℕ) :
    #{x ∈ Icc 1 X | x ∈ Succ t} ≤
      (∑ w ∈ (range (2 * X)).filter (fun w => w.Prime ∧ w ∈ S), gapCount S X w) +
        emptyCount S X :=
  card_le_of_big_prime (Succ t) hmin (fun _ hx => hx.2) X

/-- **G2, Bertrand side.** `#(SuccB (2x - t) ∩ [1, X]) ≤ ∑_{w ∈ S prime, w < 2X} gapCount S X w +
emptyCount S X`. -/
theorem card_succB_mirror_le_g2 {S : Set ℕ} {t : ℕ → ℕ}
    (hmin : ∀ x y, 1 ≤ y → y ≤ x → 2 * x - y ∈ S → 1 ≤ t x ∧ t x ≤ y ∧ 2 * x - t x ∈ S)
    (X : ℕ) :
    #{x ∈ Icc 1 X | x ∈ SuccB (fun x => 2 * x - t x)} ≤
      (∑ w ∈ (range (2 * X)).filter (fun w => w.Prime ∧ w ∈ S), gapCount S X w) +
        emptyCount S X :=
  card_le_of_big_prime (SuccB (fun x => 2 * x - t x)) hmin (fun _ hx => hx.1) X

end Bounds

end Failing.Recipes
