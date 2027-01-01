module

public import Failing.Recipes.PropE
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Bertrand windows: Lemma M_B, prime divisors of polynomial values (Theorem PD), and 3P

Seat SK-E1's window results (v22A run, 31 Dec 2026), as blind-proved by seat BP-5
(`proof/BP-5/PROOF.md` §§1, 2, 4), over the standard model.

* `cnt_succB_le_of_fiber` (**Lemma M_B**, counting form): if, off a set `Z`, a recipe takes each
  value at most `M` times on its Bertrand successes, then the number of Bertrand successes in
  `[0, X]` is at most `M · π(2X) + #(Z ∩ [0, X])`.
* `card_le_natDegree_of_dvd`: a prime `p` divides the value `G(x)` of a primitive integer polynomial
  `G` at no more than `deg G` of the `x < p` (they are distinct residues mod `p`).
* `cnt_succB_le_of_polys` (**Theorem PD**): if `t x`, whenever it is a prime in `(x, 2x]`, divides
  `G j x` for some `j < J`, with every `G j` primitive of degree at most `D`, then
  `#{x ≤ X : x ∈ SuccB t} ≤ D · J · π(2X)`. No additive constant is needed.
* `densityZero_succB_of_polys`, `densityZero_succB_of_dvd_poly`: density zero for fixed `J`, `D`.
* `cnt_succB_le_of_polys_growing`, `densityZero_succB_of_polys_growing` (**Corollary PD2**): with
  `j < J x`, `J` monotone and `J N = o(log N)`, still density zero (e.g. searches over `x² + j`).
* `tW` (the least divisor of `x² + 1` in `(x, 2x]`, or `0`) and `densityZero_succB_tW`,
  `cnt_succB_tW_le`; `cnt_succB_tE_le` is the quantitative form of `PropE.densityZero_succB_tE`.
* `add_eq_succ_of_window`, `threeP` (**3P**): if `u · v = x` and `u + v ∈ (x, 2x]` then
  `u + v = x + 1`; in particular `d₁d₂ + d₃` with `x = d₁d₂d₃`. `succB_subset_of_sum_of_cofactors`:
  such recipes succeed only at `x` with `x + 1` prime.
* `sophie_germain`, `sq_add_one_dvd_pow_four_add_four`: `X⁴ + 4 = ((X + 1)² + 1)((X − 1)² + 1)`.
-/

open Finset Polynomial

namespace Failing.Recipes

/-! ## Lemma M_B -/

/-- The primes up to `n`, as a `Finset`, have `π(n)` elements. -/
lemma card_filter_prime_range (n : ℕ) : #{p ∈ range (n + 1) | p.Prime} = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- **Lemma M_B** (counting form). If, off a set `Z`, the recipe `t` takes each value at most `M`
times on its Bertrand successes, then `#(SuccB t ∩ [0, X]) ≤ M · π(2X) + #(Z ∩ [0, X])`. No recipe
structure is used: this is a statement about any function `t`. -/
theorem cnt_succB_le_of_fiber {t : ℕ → ℕ} {Z : Set ℕ} (M : ℕ)
    (hfib : ∀ v, ∀ s : Finset ℕ, (∀ x ∈ s, x ∈ SuccB t ∧ x ∉ Z ∧ t x = v) → s.card ≤ M)
    (X : ℕ) : cnt (SuccB t) (X + 1) ≤ M * Nat.primeCounting (2 * X) + cnt Z (X + 1) := by
  have hsub : SuccB t ⊆ (SuccB t \ Z) ∪ Z := by
    intro x hx
    by_cases h : x ∈ Z
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have key : cnt (SuccB t \ Z) (X + 1) ≤ M * Nat.primeCounting (2 * X) := by
    rw [← card_filter_prime_range]
    unfold cnt
    refine card_le_mul_card_image_of_maps_to (f := t) ?_ M ?_
    · intro x hx
      simp only [mem_filter, mem_range, Set.mem_sdiff] at hx ⊢
      obtain ⟨hp, -, hle⟩ := hx.2.1
      exact ⟨by omega, hp⟩
    · intro v _
      apply hfib v
      intro x hx
      simp only [mem_filter, mem_range, Set.mem_sdiff] at hx
      exact ⟨hx.1.2.1, hx.1.2.2, hx.2⟩
  calc cnt (SuccB t) (X + 1) ≤ cnt ((SuccB t \ Z) ∪ Z) (X + 1) := cnt_mono hsub _
    _ ≤ cnt (SuccB t \ Z) (X + 1) + cnt Z (X + 1) := cnt_union_le _ _ _
    _ ≤ _ := Nat.add_le_add_right key _

/-- **Lemma M_B** with no exceptional set. -/
theorem cnt_succB_le_of_fiber' {t : ℕ → ℕ} (M : ℕ)
    (hfib : ∀ v, ∀ s : Finset ℕ, (∀ x ∈ s, x ∈ SuccB t ∧ t x = v) → s.card ≤ M)
    (X : ℕ) : cnt (SuccB t) (X + 1) ≤ M * Nat.primeCounting (2 * X) := by
  have h := cnt_succB_le_of_fiber (Z := ∅) M (fun v s hs => hfib v s fun x hx =>
    ⟨(hs x hx).1, (hs x hx).2.2⟩) X
  have h0 : cnt (∅ : Set ℕ) (X + 1) = 0 := by simp [cnt]
  omega

/-! ## Prime divisors of polynomial values -/

/-- A primitive integer polynomial does not vanish mod any prime. -/
lemma map_ne_zero_of_isPrimitive {G : ℤ[X]} (hG : G.IsPrimitive) {p : ℕ} (hp : p.Prime) :
    G.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hC : C (p : ℤ) ∣ G := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    have := congrArg (fun q => q.coeff n) h
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
  have hu := hG _ hC
  rw [Int.isUnit_iff] at hu
  have := hp.two_le
  omega

/-- **Root count.** A prime `p` divides `G(x)`, for a primitive `G ∈ ℤ[X]`, at no more than `deg G`
of the `x < p`: these `x` are distinct residues mod `p` and roots of `G mod p ≠ 0`. -/
theorem card_le_natDegree_of_dvd {G : ℤ[X]} (hG : G.IsPrimitive) {p : ℕ} (hp : p.Prime)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x < p ∧ (p : ℤ) ∣ G.eval (x : ℤ)) : s.card ≤ G.natDegree := by
  have := Fact.mk hp
  have h0 := map_ne_zero_of_isPrimitive hG hp
  set Gp := G.map (Int.castRingHom (ZMod p)) with hGp
  calc s.card = (s.image (fun x : ℕ => (x : ZMod p))).card := by
        rw [card_image_of_injOn]
        intro x hx y hy hxy
        have := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
        rwa [Nat.mod_eq_of_lt (hs x hx).1, Nat.mod_eq_of_lt (hs y hy).1] at this
    _ ≤ Gp.roots.toFinset.card := by
        apply card_le_card
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, hGp, eval_natCast_map]
        simp only [eq_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (by exact_mod_cast (hs x hx).2)
    _ ≤ Multiset.card Gp.roots := Multiset.toFinset_card_le _
    _ ≤ Gp.natDegree := card_roots' _
    _ ≤ G.natDegree := natDegree_map_le

/-- The family form: if every `x ∈ s` is below the prime `p` and `p ∣ G j x` for some `j < J`,
with every `G j` primitive of degree at most `D`, then `#s ≤ D · J`. -/
theorem card_le_of_dvd_family {J D : ℕ} {G : ℕ → ℤ[X]}
    (hG : ∀ j < J, (G j).IsPrimitive ∧ (G j).natDegree ≤ D) {p : ℕ} (hp : p.Prime)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x < p ∧ ∃ j < J, (p : ℤ) ∣ (G j).eval (x : ℤ)) :
    s.card ≤ D * J := by
  classical
  have hsub : s ⊆ (range J).biUnion fun j =>
      s.filter fun x : ℕ => (p : ℤ) ∣ (G j).eval (x : ℤ) := by
    intro x hx
    obtain ⟨j, hj, hd⟩ := (hs x hx).2
    exact mem_biUnion.2 ⟨j, mem_range.2 hj, mem_filter.2 ⟨hx, hd⟩⟩
  calc s.card ≤ _ := card_le_card hsub
    _ ≤ ∑ j ∈ range J, (s.filter fun x : ℕ => (p : ℤ) ∣ (G j).eval (x : ℤ)).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range J, D := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.1 hj
        refine le_trans (card_le_natDegree_of_dvd (hG j hj').1 hp _ fun x hx => ?_) (hG j hj').2
        rw [mem_filter] at hx
        exact ⟨(hs x hx.1).1, hx.2⟩
    _ = D * J := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-- The fibers of a recipe on its Bertrand successes, under the PD hypothesis, have at most
`D · J` elements: a prime `p = t x` with `x < p ≤ 2x` is served by at most `D` values `x < p` per
polynomial. -/
theorem fiber_le_of_polys {t : ℕ → ℕ} {J D : ℕ} {G : ℕ → ℤ[X]}
    (hG : ∀ j < J, (G j).IsPrimitive ∧ (G j).natDegree ≤ D)
    (ht : ∀ x ∈ SuccB t, ∃ j < J, (t x : ℤ) ∣ (G j).eval (x : ℤ)) (v : ℕ) (s : Finset ℕ)
    (hs : ∀ x ∈ s, x ∈ SuccB t ∧ t x = v) : s.card ≤ D * J := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hv : v.Prime := (hs x₀ hx₀).2 ▸ (hs x₀ hx₀).1.1
  refine card_le_of_dvd_family hG hv s fun x hx => ?_
  obtain ⟨h1, h2⟩ := hs x hx
  refine ⟨h2 ▸ h1.2.1, ?_⟩
  obtain ⟨j, hj, hd⟩ := ht x h1
  exact ⟨j, hj, h2 ▸ hd⟩

/-- **Theorem PD** (BP-5 §4). Let `G 0, …, G (J-1)` be primitive integer polynomials of degree at
most `D`, and suppose that whenever `t x` is a prime in `(x, 2x]` it divides some `G j x`. Then
`#{x ≤ X : t x prime, x < t x ≤ 2x} ≤ D · J · π(2X)` for every `X`. -/
theorem cnt_succB_le_of_polys {t : ℕ → ℕ} {J D : ℕ} {G : ℕ → ℤ[X]}
    (hG : ∀ j < J, (G j).IsPrimitive ∧ (G j).natDegree ≤ D)
    (ht : ∀ x ∈ SuccB t, ∃ j < J, (t x : ℤ) ∣ (G j).eval (x : ℤ)) (X : ℕ) :
    cnt (SuccB t) (X + 1) ≤ D * J * Nat.primeCounting (2 * X) :=
  cnt_succB_le_of_fiber' (D * J) (fiber_le_of_polys hG ht) X

/-- **Theorem PD, density form.** For a fixed finite family of primitive polynomials, the Bertrand
successes of `t` have density zero. -/
theorem densityZero_succB_of_polys {t : ℕ → ℕ} {J D : ℕ} {G : ℕ → ℤ[X]}
    (hG : ∀ j < J, (G j).IsPrimitive ∧ (G j).natDegree ≤ D)
    (ht : ∀ x ∈ SuccB t, ∃ j < J, (t x : ℤ) ∣ (G j).eval (x : ℤ)) : DensityZero (SuccB t) :=
  densityZero_succB_of_fiber densityZero_empty (D * J) fun v s hs =>
    fiber_le_of_polys hG ht v s fun x hx => ⟨(hs x hx).1, (hs x hx).2.2⟩

/-- **Corollary PD1** (one polynomial, any rule among its divisors). If `t x`, whenever it is a
prime in `(x, 2x]`, divides `g(x)` for one fixed primitive `g`, then
`#{x ≤ X : x ∈ SuccB t} ≤ deg g · π(2X)`. -/
theorem cnt_succB_le_of_dvd_poly {t : ℕ → ℕ} {g : ℤ[X]} (hg : g.IsPrimitive)
    (ht : ∀ x ∈ SuccB t, (t x : ℤ) ∣ g.eval (x : ℤ)) (X : ℕ) :
    cnt (SuccB t) (X + 1) ≤ g.natDegree * Nat.primeCounting (2 * X) := by
  have := cnt_succB_le_of_polys (J := 1) (D := g.natDegree) (G := fun _ => g)
    (fun _ _ => ⟨hg, le_rfl⟩) (fun x hx => ⟨0, one_pos, ht x hx⟩) X
  simpa using this

/-- **Corollary PD1, density form.** -/
theorem densityZero_succB_of_dvd_poly {t : ℕ → ℕ} {g : ℤ[X]} (hg : g.IsPrimitive)
    (ht : ∀ x ∈ SuccB t, (t x : ℤ) ∣ g.eval (x : ℤ)) : DensityZero (SuccB t) :=
  densityZero_succB_of_polys (J := 1) (D := g.natDegree) (G := fun _ => g)
    (fun _ _ => ⟨hg, le_rfl⟩) (fun x hx => ⟨0, one_pos, ht x hx⟩)

/-- `cnt` is monotone in the cut-off. -/
lemma cnt_le_cnt_succ (S : Set ℕ) (N : ℕ) : cnt S N ≤ cnt S (N + 1) := by
  unfold cnt
  refine card_le_card fun x hx => ?_
  simp only [mem_filter, mem_range] at hx ⊢
  exact ⟨by omega, hx.2⟩

/-- **Theorem PD with a growing family** (the counting step of BP-5's Corollary PD2). If `t x`,
whenever it is a prime in `(x, 2x]`, divides `G j x` for some `j < J x`, with `J` monotone and every
`G j` primitive of degree at most `D`, then `#{x ≤ X : x ∈ SuccB t} ≤ D · J X · π(2X)`. -/
theorem cnt_succB_le_of_polys_growing {t : ℕ → ℕ} {D : ℕ} {G : ℕ → ℤ[X]} {J : ℕ → ℕ}
    (hG : ∀ j, (G j).IsPrimitive ∧ (G j).natDegree ≤ D) (hJ : Monotone J)
    (ht : ∀ x ∈ SuccB t, ∃ j < J x, (t x : ℤ) ∣ (G j).eval (x : ℤ)) (X : ℕ) :
    cnt (SuccB t) (X + 1) ≤ D * J X * Nat.primeCounting (2 * X) := by
  have h := cnt_succB_le_of_fiber (t := t) (Z := {x | X < x}) (D * J X) (fun v s hs => ?_) X
  · have h0 : cnt {x | X < x} (X + 1) = 0 := by
      unfold cnt
      simp
    omega
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hv : v.Prime := (hs x₀ hx₀).2.2 ▸ (hs x₀ hx₀).1.1
  refine card_le_of_dvd_family (J := J X) (fun j _ => hG j) hv s fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := hs x hx
  simp only [Set.mem_ofPred_eq, not_lt] at h2
  refine ⟨h3 ▸ h1.2.1, ?_⟩
  obtain ⟨j, hj, hd⟩ := ht x h1
  exact ⟨j, lt_of_lt_of_le hj (hJ h2), h3 ▸ hd⟩

/-- **Corollary PD2** (BP-5 §4). If `t x`, whenever it is a prime in `(x, 2x]`, divides `G j x` for
some `j < J x`, with `J` monotone and `J N = o(log N)`, and every `G j` primitive of degree at most
`D` (for example `G j = X² + j`, `J x ≤ (log x)^(1-ε)`), then the Bertrand successes of `t` have
density zero. -/
theorem densityZero_succB_of_polys_growing {t : ℕ → ℕ} {D : ℕ} {G : ℕ → ℤ[X]} {J : ℕ → ℕ}
    (hG : ∀ j, (G j).IsPrimitive ∧ (G j).natDegree ≤ D) (hJ : Monotone J)
    (ht : ∀ x ∈ SuccB t, ∃ j < J x, (t x : ℤ) ∣ (G j).eval (x : ℤ))
    (hlog : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop, (J N : ℝ) ≤ δ * Real.log N) :
    DensityZero (SuccB t) := by
  intro ε hε
  set K : ℝ := Real.log 4 + 1 with hK
  have hK0 : 0 < K := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  set δ : ℝ := ε / (2 * K * (D + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : (D : ℝ) * δ * (2 * K) ≤ ε := by
    rw [hδ, show (D : ℝ) * (ε / (2 * K * (D + 1))) * (2 * K) = ε * (D / (D + 1)) by
      field_simp]
    have : (D : ℝ) / (D + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le one_pos)
  have ht2 : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  filter_upwards [hlog δ hδ0, ht2.eventually h1, Filter.eventually_ge_atTop 2] with N hJN hπ hN2
  simp only [Nat.floor_natCast] at hπ
  push_cast at hπ
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hN1 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hLL : Real.log N ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by linarith)
  have hπ2 : (Nat.primeCounting (2 * N) : ℝ) * Real.log N ≤ K * (2 * N) := by
    have hπ' := (le_div_iff₀ (hL.trans_le hLL)).1 hπ
    calc (Nat.primeCounting (2 * N) : ℝ) * Real.log N
          ≤ (Nat.primeCounting (2 * N) : ℝ) * Real.log (2 * N) :=
          mul_le_mul_of_nonneg_left hLL (Nat.cast_nonneg _)
      _ ≤ K * (2 * N) := hπ'
  have hc := cnt_succB_le_of_polys_growing hG hJ ht N
  calc (cnt (SuccB t) N : ℝ) ≤ cnt (SuccB t) (N + 1) := by
        exact_mod_cast cnt_le_cnt_succ _ N
    _ ≤ (D * J N * Nat.primeCounting (2 * N) : ℕ) := by exact_mod_cast hc
    _ = D * (J N : ℝ) * Nat.primeCounting (2 * N) := by push_cast; ring
    _ ≤ D * (δ * Real.log N) * Nat.primeCounting (2 * N) := by gcongr
    _ = D * δ * ((Nat.primeCounting (2 * N) : ℝ) * Real.log N) := by ring
    _ ≤ D * δ * (K * (2 * N)) := by gcongr
    _ = (D * δ * (2 * K)) * N := by ring
    _ ≤ ε * N := mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg N)

/-- `X² + 1` is primitive. -/
lemma isPrimitive_X_sq_add_one : (X ^ 2 + 1 : ℤ[X]).IsPrimitive :=
  (monic_X_pow_add_C (1 : ℤ) two_ne_zero).isPrimitive

lemma natDegree_X_sq_add_one : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
  simp

/-- Divisibility of `x² + 1` in `ℕ`, read in `ℤ[X]`. -/
lemma dvd_eval_X_sq_add_one {d x : ℕ} (h : d ∣ x ^ 2 + 1) :
    (d : ℤ) ∣ (X ^ 2 + 1 : ℤ[X]).eval (x : ℤ) := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  exact_mod_cast h

/-! ## The least divisor of `x² + 1` in the Bertrand window -/

open Classical in
/-- The least divisor of `x² + 1` in the window `(x, 2x]`, or `0` if there is none. -/
noncomputable def tW (x : ℕ) : ℕ :=
  if h : ∃ d, x < d ∧ d ≤ 2 * x ∧ d ∣ x ^ 2 + 1 then Nat.find h else 0

/-- Whenever `tW x` is a prime in `(x, 2x]`, it divides `x² + 1`. -/
lemma tW_dvd_of_mem_succB {x : ℕ} (hx : x ∈ SuccB tW) : tW x ∣ x ^ 2 + 1 := by
  classical
  unfold tW at hx ⊢
  split_ifs with h
  · exact (Nat.find_spec h).2.2
  · exfalso
    simp only [mem_succB, h, ↓reduceDIte] at hx
    exact Nat.not_prime_zero hx.1

/-- **Corollary.** The least divisor of `x² + 1` in `(x, 2x]` is a prime on at most `2 π(2X)` of the
`x ≤ X`. -/
theorem cnt_succB_tW_le (X : ℕ) : cnt (SuccB tW) (X + 1) ≤ 2 * Nat.primeCounting (2 * X) := by
  have := cnt_succB_le_of_dvd_poly isPrimitive_X_sq_add_one
    (fun _ hx => dvd_eval_X_sq_add_one (tW_dvd_of_mem_succB hx)) X
  rwa [natDegree_X_sq_add_one] at this

/-- **Corollary.** The Bertrand successes of the least divisor of `x² + 1` in `(x, 2x]` have
density zero. -/
theorem densityZero_succB_tW : DensityZero (SuccB tW) :=
  densityZero_succB_of_dvd_poly isPrimitive_X_sq_add_one
    fun _ hx => dvd_eval_X_sq_add_one (tW_dvd_of_mem_succB hx)

/-- Quantitative form of `PropE.densityZero_succB_tE` (least divisor of `x² + 1` above `x`). -/
theorem cnt_succB_tE_le (X : ℕ) :
    cnt (SuccB PropE.tE) (X + 1) ≤ 2 * Nat.primeCounting (2 * X) := by
  have := cnt_succB_le_of_dvd_poly isPrimitive_X_sq_add_one
    (fun x _ => dvd_eval_X_sq_add_one (PropE.tE_dvd x)) X
  rwa [natDegree_X_sq_add_one] at this

/-! ## 3P -/

/-- For `u, v ≥ 1`, `u + v ≤ u v + 1`. -/
lemma add_le_mul_add_one {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) : u + v ≤ u * v + 1 := by
  nlinarith [Nat.mul_le_mul (Nat.sub_le_sub_right hu 1) (Nat.sub_le_sub_right hv 1)]

/-- **3P, general form** (BP-5 §1). If `u · v = x` and `u + v ∈ (x, 2x]`, then `u + v = x + 1`. -/
theorem add_eq_succ_of_window {u v x : ℕ} (h : u * v = x) (h1 : x < u + v) (h2 : u + v ≤ 2 * x) :
    u + v = x + 1 := by
  have hu : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp at h; omega
    · exact hu
  have hv : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp at h; omega
    · exact hv
  have := add_le_mul_add_one hu hv
  omega

/-- **3P.** For `x = d₁ d₂ d₃`, the value `d₁ d₂ + d₃` lies in `(x, 2x]` only when it is `x + 1`. -/
theorem threeP {d₁ d₂ d₃ x : ℕ} (h : d₁ * d₂ * d₃ = x) (h1 : x < d₁ * d₂ + d₃)
    (h2 : d₁ * d₂ + d₃ ≤ 2 * x) : d₁ * d₂ + d₃ = x + 1 :=
  add_eq_succ_of_window h h1 h2

/-- **3P for recipes.** If every window value of `t` is a sum `u + v` of complementary divisors
(`u v = x`), then `t` has Bertrand successes only at `x` with `x + 1` prime. -/
theorem succB_subset_of_sum_of_cofactors {t : ℕ → ℕ}
    (ht : ∀ x, x < t x → t x ≤ 2 * x → ∃ u v, u * v = x ∧ t x = u + v) :
    SuccB t ⊆ {x | (x + 1).Prime} := by
  intro x hx
  obtain ⟨u, v, huv, he⟩ := ht x hx.2.1 hx.2.2
  have := add_eq_succ_of_window huv (he ▸ hx.2.1) (he ▸ hx.2.2)
  show (x + 1).Prime
  rw [← this, ← he]
  exact hx.1

/-! ## Sophie Germain's identity -/

/-- **Sophie Germain's identity** `X⁴ + 4 = ((X + 1)² + 1)((X − 1)² + 1)`, in any commutative
ring. -/
theorem sophie_germain {R : Type*} [CommRing R] (x : R) :
    x ^ 4 + 4 = ((x + 1) ^ 2 + 1) * ((x - 1) ^ 2 + 1) := by
  ring

/-- `(x ± 1)² + 1` divides `x⁴ + 4` (integers). -/
theorem sq_add_one_dvd_pow_four_add_four_int (x : ℤ) :
    (x + 1) ^ 2 + 1 ∣ x ^ 4 + 4 ∧ (x - 1) ^ 2 + 1 ∣ x ^ 4 + 4 := by
  rw [sophie_germain]
  exact ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩

/-- `(x + 1)² + 1` and `(x − 1)² + 1` divide `x⁴ + 4` (natural numbers, truncated subtraction;
at `x = 0` the second divisor is `1`). -/
theorem sq_add_one_dvd_pow_four_add_four (x : ℕ) :
    (x + 1) ^ 2 + 1 ∣ x ^ 4 + 4 ∧ (x - 1) ^ 2 + 1 ∣ x ^ 4 + 4 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · norm_num
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · exact ⟨y ^ 2 + 1, by ring⟩
  · exact ⟨(y + 2) ^ 2 + 1, by ring⟩

end Failing.Recipes
