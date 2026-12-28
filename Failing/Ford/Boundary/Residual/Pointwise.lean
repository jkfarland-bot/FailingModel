module

public import Failing.Ford.Boundary.Assembly

@[expose] public section

/-!
# Lemma N, pointwise part

For `n` not squarefree, `Λ_{n^θ}(n)` depends only on the radical `R = rad n` and the level
`L = θ log n`. Reflection `d ↦ R / d` turns the level `L` into `log R - L` at the cost of `Λ(n)`.
Splitting off a prime `p ∣ R` and summing by parts in the divisor gives

  `|Λ_{n^θ}(n)| ≤ Λ(n) + Σ_t w_t |M_t(R / p)|`,  `M_t(k) = Σ_{f ∣ k, f ≤ t} μ(f)`,

with weights `w_t ≥ 0` of total mass `≤ log p`, supported on `t < e^L < p (t + 1)`.
-/

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

namespace Failing.Ford

noncomputable section

/-- The radical `∏_{p ∣ n} p`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_ne_zero (n : ℕ) : rad n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem squarefree_rad (n : ℕ) : Squarefree (rad n) := Nat.squarefree_prod_primeFactors n

theorem primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

theorem divisors_filter_squarefree_eq_rad {n : ℕ} (hn : n ≠ 0) :
    n.divisors.filter Squarefree = (rad n).divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hsq⟩
    refine ⟨?_, rad_ne_zero n⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    have h := (Nat.prod_primeFactors_dvd_iff (n := d) (rad_ne_zero n)).2
    rw [primeFactors_rad] at h
    exact h (Nat.primeFactors_mono hd hn)
  · rintro ⟨hd, -⟩
    exact ⟨⟨hd.trans (rad_dvd n), hn⟩, (squarefree_rad n).squarefree_of_dvd hd⟩

theorem sum_moebius_rad {n : ℕ} (hn : n ≠ 0) (h : ℕ → ℝ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * h d = ∑ d ∈ (rad n).divisors, (μ d : ℝ) * h d := by
  rw [← sum_filter_of_ne (p := Squarefree), divisors_filter_squarefree_eq_rad hn]
  intro d _ hd
  by_contra hs
  apply hd
  rw [moebius_eq_zero_of_not_squarefree hs]; simp

/-- `V(n, L) = Σ_{d ∣ n} μ(d) max(L - log d, 0)`. -/
def Vf (n : ℕ) (L : ℝ) : ℝ := ∑ d ∈ n.divisors, (μ d : ℝ) * max (L - Real.log d) 0

/-- `T(n, L) = Σ_{d ∣ n} μ(d) max(log d - L, 0)`. -/
def Tf (n : ℕ) (L : ℝ) : ℝ := ∑ d ∈ n.divisors, (μ d : ℝ) * max (Real.log d - L) 0

theorem Vf_rad {n : ℕ} (hn : n ≠ 0) (L : ℝ) : Vf n L = Vf (rad n) L :=
  sum_moebius_rad hn _

theorem Tf_rad {n : ℕ} (hn : n ≠ 0) (L : ℝ) : Tf n L = Tf (rad n) L :=
  sum_moebius_rad hn _

/-- Reflection `d ↦ R / d` on a squarefree `R`. -/
theorem Tf_of_squarefree {R : ℕ} (hR : Squarefree R) (L : ℝ) :
    Tf R L = (μ R : ℝ) * Vf R (Real.log R - L) := by
  have hR0 : R ≠ 0 := hR.ne_zero
  unfold Tf Vf
  rw [← Nat.sum_div_divisors R, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmR : m ∣ R := Nat.dvd_of_mem_divisors hm
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hR0 hmR
  obtain ⟨k, rfl⟩ := hmR
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hR0
  have hdiv : m * k / m = k := Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm0)
  rw [hdiv]
  have hcop : m.Coprime k := Nat.coprime_of_squarefree_mul hR
  have hmu : (μ (m * k) : ℝ) = (μ m : ℝ) * μ k := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop]; push_cast; ring
  have hm2 : (μ m : ℝ) * μ m = 1 := by
    have hsm : Squarefree m := hR.of_mul_left
    rw [← Int.cast_mul, ← sq, moebius_sq_eq_one_of_squarefree hsm]; simp
  have hlog : Real.log ((m * k : ℕ) : ℝ) = Real.log m + Real.log k := by
    push_cast; exact Real.log_mul (by exact_mod_cast hm0) (by exact_mod_cast hk0)
  rw [hmu, hlog]
  have e : Real.log m + Real.log k - L - Real.log m = Real.log k - L := by ring
  rw [e]
  calc (μ k : ℝ) * max (Real.log k - L) 0
      = ((μ m : ℝ) * μ m) * ((μ k : ℝ) * max (Real.log k - L) 0) := by rw [hm2, one_mul]
    _ = (μ m : ℝ) * μ k * ((μ m : ℝ) * max (Real.log k - L) 0) := by ring

theorem abs_moebius_le (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  rcases moebius_eq_or n with h | h | h <;> simp [h]

/-- **Two levels.** For `n ≠ 0`, `|Λ_{n^θ}(n)|` is at most `|V(rad n, θ log n)|`, and at most
`Λ(n) + |V(rad n, log rad n - θ log n)|`. -/
theorem abs_LamV_le_level (θ : ℝ) {n : ℕ} (hn : n ≠ 0) (L : ℝ)
    (hL : L = θ * Real.log n ∨ L = Real.log (rad n) - θ * Real.log n) :
    |LamV θ n| ≤ Λ n + |Vf (rad n) L| := by
  rcases hL with rfl | rfl
  · have : LamV θ n = Vf (rad n) (θ * Real.log n) := Vf_rad hn _
    rw [this]; linarith [vonMangoldt_nonneg (n := n)]
  · have hT : LamT θ n = (μ (rad n) : ℝ) * Vf (rad n) (Real.log (rad n) - θ * Real.log n) := by
      have : LamT θ n = Tf n (θ * Real.log n) := rfl
      rw [this, Tf_rad hn, Tf_of_squarefree (squarefree_rad n)]
    have hV : LamV θ n = Λ n + LamT θ n := by
      have := vonMangoldt_eq_LamV_sub θ n; linarith
    rw [hV, hT]
    calc |Λ n + (μ (rad n) : ℝ) * Vf (rad n) (Real.log (rad n) - θ * Real.log n)|
        ≤ |Λ n| + |(μ (rad n) : ℝ) * Vf (rad n) (Real.log (rad n) - θ * Real.log n)| :=
          abs_add_le _ _
      _ ≤ Λ n + 1 * |Vf (rad n) (Real.log (rad n) - θ * Real.log n)| := by
          rw [abs_of_nonneg vonMangoldt_nonneg, abs_mul]
          gcongr
          exact abs_moebius_le _
      _ = _ := by ring


/-! ### Splitting off a prime -/

/-- `φ_p(t) = max(t, 0) - max(t - log p, 0)`, the clamp of `t` to `[0, log p]`. -/
def phiP (p : ℕ) (t : ℝ) : ℝ := max t 0 - max (t - Real.log p) 0

theorem phiP_eq {p : ℕ} (hp : 1 ≤ p) (t : ℝ) : phiP p t = min (max t 0) (Real.log p) := by
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  unfold phiP
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left hl]; ring
  rcases le_total t (Real.log p) with h' | h'
  · rw [max_eq_left h, max_eq_right (by linarith), min_eq_left h']; ring
  · rw [max_eq_left h, max_eq_left (by linarith), min_eq_right h']
    ring

theorem phiP_mono {p : ℕ} (hp : 1 ≤ p) : Monotone (phiP p) := by
  intro a b hab
  rw [phiP_eq hp, phiP_eq hp]
  exact min_le_min_right _ (max_le_max_right 0 hab)

theorem phiP_nonneg {p : ℕ} (hp : 1 ≤ p) (t : ℝ) : 0 ≤ phiP p t := by
  rw [phiP_eq hp]
  exact le_min (le_max_right _ _) (Real.log_nonneg (by exact_mod_cast hp))

theorem phiP_le {p : ℕ} (hp : 1 ≤ p) (t : ℝ) : phiP p t ≤ Real.log p := by
  rw [phiP_eq hp]; exact min_le_right _ _

theorem phiP_of_nonpos {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : t ≤ 0) : phiP p t = 0 := by
  rw [phiP_eq hp, max_eq_right ht, min_eq_left (Real.log_nonneg (by exact_mod_cast hp))]

theorem phiP_of_ge {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : Real.log p ≤ t) :
    phiP p t = Real.log p := by
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  rw [phiP_eq hp, max_eq_left (by linarith), min_eq_right ht]

theorem phiP_sub_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (hab : a ≤ b) : phiP p b - phiP p a ≤ b - a := by
  rw [phiP_eq hp, phiP_eq hp]
  have h1 := abs_min_sub_min_le_max (max b 0) (Real.log p) (max a 0) (Real.log p)
  have h2 := abs_max_sub_max_le_abs b a 0
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max b 0 - max a 0))] at h1
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at h2
  linarith [le_abs_self (min (max b 0) (Real.log p) - min (max a 0) (Real.log p))]

/-- For a prime `p ∤ k`: `V(pk, L) = Σ_{f ∣ k} μ(f) φ_p(L - log f)`. -/
theorem Vf_prime_mul {p k : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) (L : ℝ) :
    Vf (p * k) L = ∑ f ∈ k.divisors, (μ f : ℝ) * phiP p (L - Real.log f) := by
  have hcop : p.Coprime k := (Nat.Prime.coprime_iff_not_dvd hp).2 hpk
  unfold Vf
  rw [Nat.divisors_mul, Finset.mul_def, sum_image hcop.mul_injOn_divisors, sum_product,
    hp.divisors, sum_pair hp.one_lt.ne, ← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  have hf0 : f ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hf)
  have hfk := Nat.dvd_of_mem_divisors hf
  have hpf : p.Coprime f := hcop.coprime_dvd_right hfk
  have hmu : (μ (p * f) : ℝ) = - μ f := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hpf, moebius_apply_prime hp]; push_cast; ring
  have hlog : Real.log ((p * f : ℕ) : ℝ) = Real.log p + Real.log f := by
    push_cast; exact Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hf0)
  simp only [one_mul]
  rw [hmu, hlog]
  unfold phiP
  have : L - (Real.log p + Real.log f) = L - Real.log f - Real.log p := by ring
  rw [this]; ring

/-! ### Summation by parts in the divisor -/

/-- `M_t(k) = Σ_{f ≤ t, f ∣ k} μ(f)`. -/
def Mpart (t k : ℕ) : ℝ := ∑ f ∈ Ioc 0 t, if f ∣ k then (μ f : ℝ) else 0

theorem sum_divisors_eq_Ioc {k N : ℕ} (hk : k ≠ 0) (hkN : k ≤ N) (F : ℕ → ℝ) :
    ∑ f ∈ k.divisors, F f = ∑ f ∈ Ioc 0 N, if f ∣ k then F f else 0 := by
  rw [← sum_filter]
  congr 1
  ext f
  simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hf, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hf (Nat.pos_of_ne_zero hk),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hf).trans hkN⟩, hf⟩
  · rintro ⟨-, hf⟩; exact ⟨hf, hk⟩

theorem abel_divisors {k N : ℕ} (hk : k ≠ 0) (hkN : k ≤ N) (b : ℕ → ℝ) (hbN : b N = 0) :
    ∑ f ∈ k.divisors, (μ f : ℝ) * b f = ∑ t ∈ Ico 1 N, Mpart t k * (b t - b (t + 1)) := by
  rw [sum_divisors_eq_Ioc hk hkN]
  have h1 : ∀ f ∈ Ioc 0 N, (if f ∣ k then (μ f : ℝ) * b f else 0) =
      (if f ∣ k then (μ f : ℝ) else 0) * b f := by
    intro f _; split_ifs <;> simp
  rw [sum_congr rfl h1, abel_sum, hbN, mul_zero, zero_sub, ← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold Mpart; ring

/-- The Abel weights `w_t = φ_p(L - log t) - φ_p(L - log (t + 1))`. -/
def wt (p : ℕ) (L : ℝ) (t : ℕ) : ℝ :=
  phiP p (L - Real.log t) - phiP p (L - Real.log (t + 1 : ℕ))

theorem log_le_log_succ (t : ℕ) : Real.log t ≤ Real.log (t + 1 : ℕ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  exact Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast Nat.le_succ t)

theorem wt_nonneg {p : ℕ} (hp : 1 ≤ p) (L : ℝ) (t : ℕ) : 0 ≤ wt p L t := by
  unfold wt
  have := phiP_mono hp (show L - Real.log (t + 1 : ℕ) ≤ L - Real.log t by
    linarith [log_le_log_succ t])
  linarith

theorem wt_le {p : ℕ} (hp : 1 ≤ p) (L : ℝ) (t : ℕ) :
    wt p L t ≤ Real.log (t + 1 : ℕ) - Real.log t := by
  unfold wt
  have := phiP_sub_le hp (show L - Real.log (t + 1 : ℕ) ≤ L - Real.log t by
    linarith [log_le_log_succ t])
  linarith

theorem wt_ne_zero {p : ℕ} (hp : 1 ≤ p) {L : ℝ} {t : ℕ} (ht : 1 ≤ t) (h : wt p L t ≠ 0) :
    (t : ℝ) < Real.exp L ∧ Real.exp L < p * (t + 1) := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  constructor
  · by_contra hc
    replace hc := not_lt.mp hc
    apply h
    have hL : L ≤ Real.log t := (Real.le_log_iff_exp_le htr).2 hc
    unfold wt
    rw [phiP_of_nonpos hp (by linarith), phiP_of_nonpos hp (by linarith [log_le_log_succ t])]
    ring
  · by_contra hc
    replace hc := not_lt.mp hc
    apply h
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hL : Real.log ((p : ℝ) * (t + 1)) ≤ L := (Real.log_le_iff_le_exp (by positivity)).2 hc
    rw [Real.log_mul hp'.ne' (by positivity)] at hL
    have e : Real.log ((t : ℝ) + 1) = Real.log (t + 1 : ℕ) := by push_cast; rfl
    rw [e] at hL
    unfold wt
    rw [phiP_of_ge hp (by linarith [log_le_log_succ t]), phiP_of_ge hp (by linarith)]
    ring

theorem sum_Ico_telescope (b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ t ∈ Ico 1 N, (b t - b (t + 1)) = b 1 - b N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [sum_Ico_succ_top hN, ih]; ring

theorem sum_wt_le {p : ℕ} (hp : 1 ≤ p) (L : ℝ) (N : ℕ) :
    ∑ t ∈ Ico 1 N, wt p L t ≤ Real.log p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; exact Real.log_nonneg (by exact_mod_cast hp)
  unfold wt
  rw [sum_Ico_telescope (fun t => phiP p (L - Real.log t)) hN]
  linarith [phiP_le hp (L - Real.log (1 : ℕ)), phiP_nonneg hp (L - Real.log N)]

/-- **Pointwise bound.** For a prime `p ∤ k`, `k ≤ N` and `e^L ≤ N`,
`|V(pk, L)| ≤ Σ_{1 ≤ t < N} w_t |M_t(k)|`. -/
theorem abs_Vf_prime_mul_le {p k : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) (hk : k ≠ 0) (L : ℝ)
    {N : ℕ} (hkN : k ≤ N) (hLN : Real.exp L ≤ N) :
    |Vf (p * k) L| ≤ ∑ t ∈ Ico 1 N, wt p L t * |Mpart t k| := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hN : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero hk) hkN
  rw [Vf_prime_mul hp hpk, abel_divisors hk hkN (fun f => phiP p (L - Real.log f)) ?_]
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))
    have hw : phiP p (L - Real.log t) - phiP p (L - Real.log (t + 1 : ℕ)) = wt p L t := rfl
    rw [hw, abs_mul, abs_of_nonneg (wt_nonneg hp1 L t)]; ring
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have : L ≤ Real.log N := (Real.le_log_iff_exp_le hNr).2 hLN
    exact phiP_of_nonpos hp1 (by linarith)

/-! ### When `M_t(k)` vanishes -/

/-- If a prime `q` divides the squarefree `k` and no divisor of `k` lies in `(t/q, t]`, then
`M_t(k) = 0`: the divisors `f ≤ t` pair off as `f ↔ qf`. -/
theorem Mpart_eq_zero {t k q : ℕ} (hk : Squarefree k) (hq : q.Prime) (hqk : q ∣ k)
    (hgap : ∀ g ∈ k.divisors, ¬ (t < q * g ∧ g ≤ t)) : Mpart t k = 0 := by
  have hk0 : k ≠ 0 := hk.ne_zero
  unfold Mpart
  rw [← sum_filter]
  set D := (Ioc 0 t).filter (· ∣ k) with hD
  rw [← sum_filter_add_sum_filter_not D (q ∣ ·)]
  have key : ∑ f ∈ D.filter (q ∣ ·), (μ f : ℝ) = ∑ f ∈ D.filter (¬ q ∣ ·), (μ (q * f) : ℝ) := by
    symm
    refine sum_nbij' (fun f => q * f) (fun f => f / q) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [hD, mem_filter, mem_Ioc] at hf ⊢
      obtain ⟨⟨⟨hf0, hft⟩, hfk⟩, hqf⟩ := hf
      have hcop : q.Coprime f := (Nat.Prime.coprime_iff_not_dvd hq).2 hqf
      have hle : q * f ≤ t := by
        by_contra hc
        exact hgap f (Nat.mem_divisors.2 ⟨hfk, hk0⟩) ⟨by omega, hft⟩
      exact ⟨⟨⟨Nat.mul_pos hq.pos hf0, hle⟩, hcop.mul_dvd_of_dvd_of_dvd hqk hfk⟩,
        dvd_mul_right q f⟩
    · intro f hf
      simp only [hD, mem_filter, mem_Ioc] at hf ⊢
      obtain ⟨⟨⟨hf0, hft⟩, hfk⟩, hqf⟩ := hf
      obtain ⟨g, rfl⟩ := hqf
      have hg : q * g / q = g := Nat.mul_div_cancel_left g hq.pos
      rw [hg]
      have hg0 : 0 < g := Nat.pos_of_mul_pos_left hf0
      refine ⟨⟨⟨hg0, le_trans (Nat.le_mul_of_pos_left g hq.pos) hft⟩,
        (dvd_mul_left g q).trans hfk⟩, ?_⟩
      intro hqg
      have : q * q ∣ k := (mul_dvd_mul_left q hqg).trans hfk
      exact hq.not_isUnit (hk q this)
    · intro f _; exact Nat.mul_div_cancel_left f hq.pos
    · intro f hf
      simp only [hD, mem_filter] at hf
      exact Nat.mul_div_cancel' hf.2
    · intro f _; rfl
  rw [key, ← sum_add_distrib]
  refine sum_eq_zero fun f hf => ?_
  simp only [mem_filter] at hf
  have hcop : q.Coprime f := (Nat.Prime.coprime_iff_not_dvd hq).2 hf.2
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hq]
  push_cast; ring

end

end Failing.Ford
