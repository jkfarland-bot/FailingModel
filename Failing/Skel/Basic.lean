module

public import Failing.Skel.Hyper

@[expose] public section

/-!
# Bounded and tame hyperreals; the residue lemma

`Bdd y`: `y` is finite.  `Tame y`: `y = 0` or `ω^{-k} ≤ |y| ≤ ω^k` for some `k`.
The residue lemma: if `δ` is real and avoids the roots of every nonzero real polynomial whose
coefficients are standard parts of finite elements of a subfield `R`, then
`|∑ c_k δ^k| ≥ ε · max |c_k|` for `c_k ∈ R`.
-/

open Polynomial ArchimedeanClass Hyperreal

namespace Failing.Skel

/-- Finite elements. -/
def Bdd (y : ℝ*) : Prop := 0 ≤ mk y

lemma bdd_iff {y : ℝ*} : Bdd y ↔ ∃ n : ℕ, |y| ≤ n := by
  constructor
  · intro h
    have : 0 ≤ mk |y| := by rwa [mk_abs]
    exact exists_nat_ge_of_mk_nonneg this
  · rintro ⟨n, hn⟩
    have h1 : mk (1 : ℝ*) ≤ mk y := by
      rw [mk_le_mk_iff_ratCast]
      refine ⟨1 / (n + 1), by positivity, ?_⟩
      rw [abs_one]; push_cast
      have hn1 : (0 : ℝ*) < n + 1 := by positivity
      calc 1 / ((n : ℝ*) + 1) * |y| ≤ 1 / ((n : ℝ*) + 1) * n := by gcongr
        _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hn1]; linarith
    simpa [Bdd] using h1

lemma bdd_zero : Bdd 0 := by simp [Bdd]
lemma bdd_add {x y : ℝ*} (hx : Bdd x) (hy : Bdd y) : Bdd (x + y) :=
  (le_min hx hy).trans (min_le_mk_add x y)
lemma bdd_neg {x : ℝ*} (hx : Bdd x) : Bdd (-x) := by rwa [Bdd, mk_neg]
lemma bdd_sub {x y : ℝ*} (hx : Bdd x) (hy : Bdd y) : Bdd (x - y) := by
  rw [sub_eq_add_neg]; exact bdd_add hx (bdd_neg hy)
lemma bdd_mul {x y : ℝ*} (hx : Bdd x) (hy : Bdd y) : Bdd (x * y) := by
  rw [Bdd, mk_mul]; exact add_nonneg hx hy
lemma bdd_real (r : ℝ) : Bdd (r : ℝ*) := mk_map_nonneg_of_archimedean Hyperreal.coeRingHom r
lemma bdd_rat (q : ℚ) : Bdd (q : ℝ*) := mk_ratCast_nonneg q
lemma bdd_of_abs_le {x y : ℝ*} (hy : Bdd y) (h : |x| ≤ |y|) : Bdd x := by
  obtain ⟨n, hn⟩ := bdd_iff.1 hy
  exact bdd_iff.2 ⟨n, h.trans hn⟩

lemma not_bdd_omega : ¬ Bdd ω := by
  rw [Bdd, not_le]; exact archimedeanClassMk_omega_neg

/-- If `|z| ≥ r |w|` with `r > 0` real and `w` infinite, then `z` is infinite. -/
lemma not_bdd_of_ge {w z : ℝ*} {r : ℝ} (hr : 0 < r) (h : (r : ℝ*) * |w| ≤ |z|) (hw : ¬ Bdd w) :
    ¬ Bdd z := by
  intro hz
  apply hw
  obtain ⟨n, hn⟩ := bdd_iff.1 hz
  have hr' : (0 : ℝ*) < r := coe_pos.2 hr
  have h1 : |w| ≤ (n : ℝ*) / r := by
    rw [le_div_iff₀ hr', mul_comm]
    exact h.trans hn
  have h2 : ((n / r : ℝ) : ℝ*) = (n : ℝ*) / r := by rw [coe_div]; rfl
  have : |w| ≤ |((n / r : ℝ) : ℝ*)| := by rw [h2]; exact h1.trans (le_abs_self _)
  exact bdd_of_abs_le (bdd_real _) this

lemma one_le_omega : (1 : ℝ*) ≤ ω := (coe_lt_omega 1).le.trans' (by simp)
lemma omega_pos' : (0 : ℝ*) < ω := omega_pos
lemma natCast_lt_omega (n : ℕ) : (n : ℝ*) < ω := by exact_mod_cast coe_lt_omega n

/-! ### Tame elements -/

/-- `y = 0` or `ω^{-k} ≤ |y| ≤ ω^k`. -/
def Tame (y : ℝ*) : Prop := y = 0 ∨ ∃ k : ℕ, (ω ^ k)⁻¹ ≤ |y| ∧ |y| ≤ ω ^ k

lemma omega_pow_pos (k : ℕ) : (0 : ℝ*) < ω ^ k := pow_pos omega_pos _

lemma omega_pow_mono {k l : ℕ} (h : k ≤ l) : (ω : ℝ*) ^ k ≤ ω ^ l :=
  pow_le_pow_right₀ one_le_omega h

lemma omega_pow_inv_mono {k l : ℕ} (h : k ≤ l) : ((ω : ℝ*) ^ l)⁻¹ ≤ (ω ^ k)⁻¹ :=
  inv_anti₀ (omega_pow_pos _) (omega_pow_mono h)

lemma tame_of_bounds {y : ℝ*} (k : ℕ) (h1 : (ω ^ k)⁻¹ ≤ |y|) (h2 : |y| ≤ ω ^ k) : Tame y :=
  Or.inr ⟨k, h1, h2⟩

lemma tame_mono {y : ℝ*} (hy : y ≠ 0) (h : Tame y) : ∃ k : ℕ, ∀ l, k ≤ l →
    (ω ^ l)⁻¹ ≤ |y| ∧ |y| ≤ ω ^ l := by
  rcases h with h | ⟨k, h1, h2⟩
  · exact absurd h hy
  · exact ⟨k, fun l hl => ⟨(omega_pow_inv_mono hl).trans h1, h2.trans (omega_pow_mono hl)⟩⟩

lemma tame_mul {x y : ℝ*} (hx : Tame x) (hy : Tame y) : Tame (x * y) := by
  rcases hx with rfl | ⟨k, hk1, hk2⟩
  · simp [Tame]
  rcases hy with rfl | ⟨l, hl1, hl2⟩
  · simp [Tame]
  refine Or.inr ⟨k + l, ?_, ?_⟩
  · rw [abs_mul, pow_add, mul_inv]
    exact mul_le_mul hk1 hl1 (inv_pos.2 (omega_pow_pos _)).le (abs_nonneg _)
  · rw [abs_mul, pow_add]
    exact mul_le_mul hk2 hl2 (abs_nonneg _) (omega_pow_pos _).le

lemma tame_inv {x : ℝ*} (hx : Tame x) : Tame x⁻¹ := by
  rcases hx with rfl | ⟨k, hk1, hk2⟩
  · simp [Tame]
  have hx0 : 0 < |x| := lt_of_lt_of_le (inv_pos.2 (omega_pow_pos k)) hk1
  refine Or.inr ⟨k, ?_, ?_⟩
  · rw [abs_inv]; exact inv_anti₀ hx0 hk2
  · rw [abs_inv]
    calc |x|⁻¹ ≤ ((ω ^ k)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (omega_pow_pos k)) hk1
      _ = ω ^ k := inv_inv _

lemma tame_div {x y : ℝ*} (hx : Tame x) (hy : Tame y) : Tame (x / y) := by
  rw [div_eq_mul_inv]; exact tame_mul hx (tame_inv hy)

lemma tame_real (r : ℝ) : Tame (r : ℝ*) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Tame]
  refine Or.inr ⟨1, ?_, ?_⟩
  · rw [pow_one, inv_omega, ← coe_abs]
    exact (epsilon_lt_of_pos (abs_pos.2 hr)).le
  · rw [pow_one, ← coe_abs]; exact (coe_lt_omega _).le

lemma tame_rat (q : ℚ) : Tame (q : ℝ*) := by
  have : ((q : ℝ) : ℝ*) = (q : ℝ*) := map_ratCast Hyperreal.coeRingHom q
  rw [← this]; exact tame_real _

/-- Comparability: `ε |c| ≤ |y| ≤ N |c|` with `c` tame and nonzero gives `y` tame. -/
lemma tame_of_comparable {c y : ℝ*} (hc : Tame c) (hc0 : c ≠ 0) {e : ℝ} (he : 0 < e) (N : ℕ)
    (h1 : (e : ℝ*) * |c| ≤ |y|) (h2 : |y| ≤ N * |c|) : Tame y := by
  obtain ⟨k, hk⟩ := tame_mono hc0 hc
  obtain ⟨hk1, hk2⟩ := hk k le_rfl
  refine Or.inr ⟨k + 1, ?_, ?_⟩
  · rw [pow_succ, mul_inv]
    have he' : ω⁻¹ ≤ (e : ℝ*) := by rw [inv_omega]; exact (epsilon_lt_of_pos he).le
    calc (ω ^ k)⁻¹ * ω⁻¹ ≤ |c| * e := mul_le_mul hk1 he' (inv_pos.2 omega_pos).le (abs_nonneg _)
      _ = e * |c| := mul_comm _ _
      _ ≤ |y| := h1
  · rw [pow_succ]
    calc |y| ≤ N * |c| := h2
      _ ≤ ω * ω ^ k := mul_le_mul (natCast_lt_omega N).le hk2 (abs_nonneg _) omega_pos'.le
      _ = ω ^ k * ω := mul_comm _ _

/-- Tame elements are bounded by a power of `ω`. -/
lemma tame_le {y : ℝ*} (hy : Tame y) : ∃ k : ℕ, |y| ≤ ω ^ k := by
  rcases hy with rfl | ⟨k, -, hk⟩
  · exact ⟨0, by simp⟩
  · exact ⟨k, hk⟩

def TameField (R : Subfield ℝ*) : Prop := ∀ y ∈ R, Tame y

/-! ### Standard part as a ring homomorphism -/

/-- The standard part on finite elements. -/
noncomputable def std : FiniteElement ℝ* →+* ℝ where
  toFun x := stdPart x.val
  map_one' := stdPart_one
  map_mul' x y := stdPart_mul x.2 y.2
  map_zero' := stdPart_zero
  map_add' x y := stdPart_add x.2 y.2

/-- The inclusion of finite elements as a ring homomorphism. -/
def valHom : FiniteElement ℝ* →+* ℝ* where
  toFun x := x.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Residues of a subfield. -/
def Res (R : Subfield ℝ*) : Set ℝ := {r | ∃ y ∈ R, Bdd y ∧ stdPart y = r}

/-- `δ` is not a root of any nonzero real polynomial with coefficients in `S`. -/
def Avoids (S : Set ℝ) (δ : ℝ) : Prop :=
  ∀ q : ℝ[X], q ≠ 0 → (∀ i, q.coeff i ∈ S) → q.eval δ ≠ 0

lemma le_abs_of_std {x : ℝ*} (hx : Bdd x) (h : stdPart x ≠ 0) :
    ((|stdPart x| / 2 : ℝ) : ℝ*) ≤ |x| := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hx' : Bdd (-x) := bdd_neg hx
    have : |stdPart x| / 2 < stdPart (-x) := by
      rw [stdPart_neg, abs_of_neg hneg]; linarith
    have := lt_of_lt_stdPart Hyperreal.coeRingHom hx' this
    exact this.le.trans (neg_le_abs x)
  · have : |stdPart x| / 2 < stdPart x := by rw [abs_of_pos hpos]; linarith
    have := lt_of_lt_stdPart Hyperreal.coeRingHom hx this
    exact this.le.trans (le_abs_self x)

/-- **Residue lemma.** -/
lemma residue (R : Subfield ℝ*) {δ : ℝ} (hδ : Avoids (Res R) δ) (d : ℕ) (c : ℕ → ℝ*)
    (hc : ∀ k, c k ∈ R) {j : ℕ} (hcj : c j ≠ 0) (hmax : ∀ k ≤ d, |c k| ≤ |c j|) (hj : j ≤ d) :
    ∃ e : ℝ, 0 < e ∧ (e : ℝ*) * |c j| ≤ |∑ k ∈ Finset.range (d + 1), c k * (δ : ℝ*) ^ k| := by
  classical
  set u : ℕ → ℝ* := fun k => if k ≤ d then c k / c j else 0
  have hu : ∀ k, Bdd (u k) := by
    intro k; simp only [u]; split_ifs with hk
    · rw [bdd_iff]; refine ⟨1, ?_⟩
      rw [abs_div, div_le_iff₀ (abs_pos.2 hcj)]; simpa using hmax k hk
    · exact bdd_zero
  have huR : ∀ k, u k ∈ R := by
    intro k; simp only [u]; split_ifs
    · exact div_mem (hc k) (hc j)
    · exact zero_mem _
  set U : ℕ → FiniteElement ℝ* := fun k => FiniteElement.mk (u k) (hu k)
  set D : FiniteElement ℝ* := FiniteElement.mk (δ : ℝ*) (bdd_real δ)
  set s : FiniteElement ℝ* := ∑ k ∈ Finset.range (d + 1), U k * D ^ k
  have hs : s.val = ∑ k ∈ Finset.range (d + 1), u k * (δ : ℝ*) ^ k := by
    change valHom s = _
    simp only [s, map_sum, map_mul, map_pow]
    rfl
  set q : ℝ[X] := ∑ k ∈ Finset.range (d + 1), C (stdPart (u k)) * X ^ k
  have hqc : ∀ i, q.coeff i = if i < d + 1 then stdPart (u i) else 0 := by
    intro i
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  have hq_eval : q.eval δ = std s := by
    simp only [q, s, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_mul,
      map_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    change δ = stdPart (δ : ℝ*)
    rw [stdPart_coe]
  have hqcoeff : ∀ i, q.coeff i ∈ Res R := by
    intro i; rw [hqc]; split_ifs
    · exact ⟨u i, huR i, hu i, rfl⟩
    · exact ⟨0, zero_mem _, bdd_zero, stdPart_zero⟩
  have hq0 : q ≠ 0 := by
    intro h
    have := hqc j
    rw [h, coeff_zero, if_pos (by omega)] at this
    simp only [u, if_pos hj, div_self hcj, stdPart_one] at this
    exact one_ne_zero this.symm
  have hne : stdPart s.val ≠ 0 := by
    have := hδ q hq0 hqcoeff
    rwa [hq_eval] at this
  refine ⟨|stdPart s.val| / 2, by positivity, ?_⟩
  have hsum : ∑ k ∈ Finset.range (d + 1), c k * (δ : ℝ*) ^ k = c j * s.val := by
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := by simp at hk; omega
    simp only [u, if_pos hk']
    field_simp
  rw [hsum, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_abs_of_std s.2 hne) (abs_nonneg _)

/-- The trivial upper bound. -/
lemma sum_le (d : ℕ) (c : ℕ → ℝ*) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {j : ℕ}
    (hmax : ∀ k ≤ d, |c k| ≤ |c j|) :
    |∑ k ∈ Finset.range (d + 1), c k * (δ : ℝ*) ^ k| ≤ ((d + 1 : ℕ) : ℝ*) * |c j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ Finset.range (d + 1), |c k * (δ : ℝ*) ^ k| ≤ |c j| := by
    intro k hk
    have hk' : k ≤ d := by simp at hk; omega
    rw [abs_mul, abs_pow]
    have h1 : |(δ : ℝ*)| ^ k ≤ 1 := by
      apply pow_le_one₀ (abs_nonneg _)
      rw [← coe_abs, ← coe_one, coe_le_coe, abs_of_nonneg hδ0]; exact hδ1
    calc |c k| * |(δ : ℝ*)| ^ k ≤ |c k| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |c j| := by rw [mul_one]; exact hmax k hk'
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- A maximal coefficient. -/
lemma exists_max (d : ℕ) (c : ℕ → ℝ*) {i : ℕ} (hi : i ≤ d) (hci : c i ≠ 0) :
    ∃ j ≤ d, c j ≠ 0 ∧ ∀ k ≤ d, |c k| ≤ |c j| := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (d + 1)) (fun k => |c k|)
    ⟨i, by simp; omega⟩
  have hj' : j ≤ d := by simp at hj; omega
  refine ⟨j, hj', ?_, fun k hk => hmax k (by simp; omega)⟩
  intro h0
  have := hmax i (by simp; omega)
  rw [h0, abs_zero] at this
  exact hci (abs_nonpos_iff.1 this)

end Failing.Skel
