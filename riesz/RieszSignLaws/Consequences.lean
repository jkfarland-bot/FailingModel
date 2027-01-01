/-
# Sign laws for other characters: the logical shape of Theorems 43, 10, 12 and MEM(-3)
(note s.9)

Everything here is for a general real sequence `a` (think `a_p = χ(p) log p` for a real
primitive character `χ`), with GRH(χ) an abstract proposition `P`. The analytic inputs are the
same two as for Theorem C (the prime-square input and Landau's step, which for a general real
character also needs `L(σ, χ) ≠ 0` on `(1/2, 1)`: "Lemma L"), plus, per theorem, the
certificate that the note computes in interval arithmetic (a Fejér-kernel value, a `Vsup`
bound and an explicit `X₀`, a finite check), each entering as a named hypothesis.
-/
import RieszSignLaws.Averaging
import RieszSignLaws.TheoremC

open Set

namespace RieszSignLaws

variable {a : ℕ → ℝ}

/-- **Theorems 43, 10, 12 (logical form).** Suppose the prime-square input and Landau's step
hold for `a`, and that GRH forces `G_k < 0` for arbitrarily large `X` (the Fejér certificate
`liminf R_1/X < 0` under GRH). Then, unconditionally, `G_k` changes sign for ever: it is
`< 0` for arbitrarily large `X` and `> 0` for arbitrarily large `X`. -/
theorem sign_changes_forever {P : Prop} (ha : AbsAbel a) (hns : NotSqrtSmall a)
    (hland : ConstSignNearZero a → P) (k : ℕ)
    (hcert : P → ∀ X₀, ∃ X ≥ X₀, G a k X < 0) :
    (∀ X₀, ∃ X ≥ X₀, G a k X < 0) ∧ (∀ X₀, ∃ X ≥ X₀, 0 < G a k X) := by
  refine ⟨fun X₀ => ?_, G_pos_frequently ha hns k⟩
  by_cases hP : P
  · exact hcert hP X₀
  · -- not GRH: by Theorem C, `G_k` cannot be `≥ 0` from `X₀` on
    by_contra h
    push Not at h
    exact hP (theoremC_abstract ha hns hland k X₀ h)

/-- **All-`X` sign law (shape of Theorem E-EXPLICIT and MEM(-3)).** Suppose `G_k(X) = 0` for
`X ≤ X₁`, the prime-square input and Landau's step hold, GRH gives `G_k > 0` beyond some
explicit `X₀` (certificate), and a finite check gives `G_k > 0` on `(X₁, X₀]`. Then
GRH ⟺ `G_j(X) > 0` for every real `X > X₁`, for every `j ≥ k`. -/
theorem all_X_law {P : Prop} (ha : AbsAbel a) (hns : NotSqrtSmall a)
    (hland : ConstSignNearZero a → P) (k : ℕ) {X₁ X₀ : ℝ}
    (hzero : ∀ X ≤ X₁, G a k X = 0)
    (hcert : P → ∀ X > X₀, 0 < G a k X)
    (hfinite : ∀ X > X₁, X ≤ X₀ → 0 < G a k X) (j : ℕ) (hj : k ≤ j) :
    P ↔ ∀ X > X₁, 0 < G a j X := by
  constructor
  · intro hP
    have hpos : ∀ X > X₁, 0 < G a k X := fun X hX => by
      rcases le_or_gt X X₀ with h | h
      · exact hfinite X hX h
      · exact hcert hP X h
    have hnn : ∀ t, 0 ≤ G a k t := fun t => by
      rcases le_or_gt t X₁ with h | h
      · rw [hzero t h]
      · exact (hpos t h).le
    exact (G_pos_of_le k hnn hpos j hj).2
  · intro hpos
    exact theoremC_abstract ha hns hland j (X₁ + 1) fun X hX => (hpos X (by linarith)).le

end RieszSignLaws
