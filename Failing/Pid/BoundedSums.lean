module

public import Failing.Pid.OrderD

@[expose] public section

/-! For each fixed multiplicity bound on nonstandard positive primes, the PID has
cofinally many even and odd counterexamples to representation by finite prime lists.
This includes representations by any fixed number of positive primes. -/

namespace Failing.Pid

open Failing.Skel Hyperreal

noncomputable section

/-- The inclusion of the PID model into the ordered hyperreals. -/
def modelVal : MD →+* ℝ* := D.val.toRingHom.comp MD.subtype

private lemma modelVal_injective : Function.Injective modelVal :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private lemma mem_W_of_nsmul {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : ¬ ℓ ∣ m)
    {a : ℝ*} (ha : m • a ∈ W ℓ hℓ) : a ∈ W ℓ hℓ := by
  obtain ⟨d, hd, hda⟩ := ha
  refine ⟨d * m, fun h => (hℓ.dvd_mul.mp h).elim hd hm, ?_⟩
  simpa only [Nat.cast_mul, nsmul_eq_mul, mul_assoc] using hda

private lemma sum_sub_count (W₀ : AddSubgroup ℝ*) (a : MD) (s : List MD)
    (hs : ∀ x ∈ s, x = a ∨ modelVal x ∈ W₀) :
    modelVal s.sum - s.count a • modelVal a ∈ W₀ := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have hsum := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    by_cases hx : x = a
    · subst x
      convert hsum using 1
      simp only [List.sum_cons, List.count_cons_self, modelVal.map_add, succ_nsmul]
      abel
    · have hxW := (hs x List.mem_cons_self).resolve_left hx
      simpa only [List.sum_cons, List.count_cons_of_ne hx, modelVal.map_add, add_sub_assoc]
        using W₀.add_mem hxW hsum

private def stageRank (a : MD) : ℕ := by
  classical
  exact if h : ∃ n, NonstdD n (modelVal a) then h.choose + 1 else 0

private lemma stageRank_spec {a : MD} (ha : ∃ n, NonstdD n (modelVal a)) :
    0 < stageRank a ∧ NonstdD (stageRank a - 1) (modelVal a) := by
  classical
  simp only [stageRank, dite_eq_left ha, Nat.succ_pos, Nat.add_sub_cancel, true_and]
  exact ha.choose_spec

private lemma stageRank_zero {a : MD} (ha : ¬ ∃ n, NonstdD n (modelVal a)) :
    stageRank a = 0 := by
  classical
  simp [stageRank, ha]

private lemma latest_stage (s : List MD) (hs : ∀ a ∈ s, Prime a)
    (hn : ∃ a ∈ s, ∃ n, NonstdD n (modelVal a)) :
    ∃ a ∈ s, ∃ n, NonstdD n (modelVal a) ∧
      ∀ b ∈ s, FailingR.StdPrimeR (b : D) ∨ ∃ k ≤ n, NonstdD k (modelVal b) := by
  classical
  let ranks := s.toFinset.image stageRank
  obtain ⟨c, hc, hcstage⟩ := hn
  have hcr : stageRank c ∈ ranks := Finset.mem_image.mpr ⟨c, by simpa using hc, rfl⟩
  have hne : ranks.Nonempty := ⟨_, hcr⟩
  obtain ⟨a, ha, hmax⟩ := Finset.mem_image.mp (ranks.max'_mem hne)
  have ha' : a ∈ s := by simpa using ha
  have har : 0 < stageRank a := (stageRank_spec hcstage).1.trans_le
    (hmax.symm ▸ ranks.le_max' _ hcr)
  have hastage : ∃ n, NonstdD n (modelVal a) := by
    by_contra h
    exact (Nat.ne_of_gt har) (stageRank_zero h)
  refine ⟨a, ha', stageRank a - 1, (stageRank_spec hastage).2, ?_⟩
  intro b hb
  rcases classify (hs b hb) with h | h
  · exact Or.inl h
  · have hbr : stageRank b ∈ ranks := Finset.mem_image.mpr ⟨b, by simpa using hb, rfl⟩
    exact Or.inr ⟨stageRank b - 1, Nat.sub_le_sub_right (hmax.symm ▸ ranks.le_max' _ hbr) 1,
      (stageRank_spec h).2⟩

private lemma std_mem_DZω {p : MD} (hp : FailingR.StdPrimeR (p : D)) : modelVal p ∈ DZω := by
  obtain ⟨z, hz⟩ := std_DZ hp
  change modelVal p = (z : ℝ*) at hz
  rw [hz]
  exact intCast_mem _ _

private lemma not_stdPrime_of_nonstd {a : MD} {n : ℕ} (ha : NonstdD n (modelVal a)) :
    ¬ FailingR.StdPrimeR (a : D) :=
  fun h => nonstd_bad ha (dz_W (ℓs_prime n) (std_mem_DZω h))

private lemma eq_of_same_positive_stage {a b : MD} {n : ℕ}
    (ha : NonstdD n (modelVal a)) (hb : NonstdD n (modelVal b))
    (ha0 : 0 < modelVal a) (hb0 : 0 < modelVal b) : b = a := by
  rcases nonstd_same ha hb with h | h
  · exact modelVal_injective h
  · rw [h, neg_pos] at hb0
    exact ((not_lt_of_ge ha0.le) hb0).elim

/-- If a list of positive primes has an integral-form sum, the fresh denominator
prime of its latest nonstandard summand divides that summand's multiplicity. -/
theorem fresh_prime_dvd_multiplicity {s : List MD} {a : MD} {n : ℕ}
    (ha : a ∈ s) (han : NonstdD n (modelVal a))
    (hpos : ∀ b ∈ s, 0 < modelVal b)
    (hlatest : ∀ b ∈ s, FailingR.StdPrimeR (b : D) ∨ ∃ k ≤ n, NonstdD k (modelVal b))
    (hZ : modelVal s.sum ∈ DZω) : ℓs n ∣ s.count a := by
  by_contra hdvd
  let W₀ := W (ℓs n) (ℓs_prime n)
  have hw : ∀ b ∈ s, b = a ∨ modelVal b ∈ W₀ := by
    intro b hb
    rcases hlatest b hb with hs | ⟨k, hk, hkb⟩
    · exact Or.inr (dz_W _ (std_mem_DZω hs))
    · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact Or.inr (nonstd_good hlt hkb)
      · exact Or.inl (eq_of_same_positive_stage han hkb (hpos a ha) (hpos b hb))
  have hmW : s.count a • modelVal a ∈ W₀ := by
    convert W₀.sub_mem (dz_W (ℓs_prime n) hZ) (sum_sub_count W₀ a s hw) using 1
    abel
  exact nonstd_bad han (mem_W_of_nsmul (ℓs_prime n) hdvd hmW)

private lemma sum_stdPrimes {s : List MD} (hs : ∀ a ∈ s, FailingR.StdPrimeR (a : D)) :
    ∃ z : ℤ, modelVal s.sum = z := by
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨z, hz⟩ := std_DZ (hs a List.mem_cons_self)
    obtain ⟨w, hw⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    change modelVal a = (z : ℝ*) at hz
    exact ⟨z + w, by simp only [List.sum_cons, modelVal.map_add, hz, hw, Int.cast_add]⟩

private lemma intCast_le_omega (z : ℤ) : (z : ℝ*) ≤ ω := by
  have h := natCast_lt_omega z.natAbs
  rw [Nat.cast_natAbs, Int.cast_abs] at h
  exact (le_abs_self _).trans h.le

private lemma nonstd_mem_D {n : ℕ} {a : ℝ*} (ha : NonstdD n a) : a ∈ D := by
  obtain ⟨q, -, -, rfl⟩ := ha
  exact mul_mem (by simpa using (algebraMap ℚ D q).2) (T_mem_D n)

private lemma bounded_stages (r : ℕ) : ∃ B ∈ D, ω ≤ B ∧
    ∀ n < r, ∀ a, NonstdD n a → a ≤ B := by
  induction r with
  | zero => exact ⟨ω, omega_mem_D, le_rfl, by simp⟩
  | succ r ih =>
    obtain ⟨B, hBD, hB, hprev⟩ := ih
    by_cases h : ∃ a, NonstdD r a
    · obtain ⟨a, ha⟩ := h
      have hD : |a| ∈ D := by
        rcases le_or_gt 0 a with h | h
        · rw [abs_of_nonneg h]
          exact nonstd_mem_D ha
        · rw [abs_of_neg h]
          exact neg_mem (nonstd_mem_D ha)
      refine ⟨max B |a|, ?_, hB.trans (le_max_left _ _), ?_⟩
      · rcases le_total B |a| with h | h
        · simpa only [max_eq_right h] using hD
        · simpa only [max_eq_left h] using hBD
      · intro n hn b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
        · exact (hprev n h b hb).trans (le_max_left _ _)
        · rcases nonstd_same ha hb with rfl | rfl
          · exact (le_abs_self _).trans (le_max_right _ _)
          · exact (neg_le_abs _).trans (le_max_right _ _)
    · refine ⟨B, hBD, hB, ?_⟩
      intro n hn a ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · exact hprev n hn a ha
      · exact (h ⟨a, ha⟩).elim

private lemma lt_fresh_stage (n : ℕ) : n < ℓs n := by
  induction n with
  | zero => exact (ℓs_prime 0).pos
  | succ n ih => exact lt_of_le_of_lt ih (ℓs_strictMono (Nat.lt_succ_self n))

private lemma stageRank_eq_of_nonstd {a : MD} {n : ℕ} (hn : NonstdD n (modelVal a)) :
    stageRank a - 1 = n := by
  have hr := (stageRank_spec ⟨n, hn⟩).2
  rcases lt_trichotomy (stageRank a - 1) n with hlt | heq | hgt
  · exact (nonstd_bad hn (nonstd_good hlt hr)).elim
  · exact heq
  · exact (nonstd_bad hr (nonstd_good hgt hn)).elim

private lemma classify_of_bounded_multiplicity {k : ℕ} {s : List MD}
    (hpr : ∀ a ∈ s, Prime a ∧ 0 < modelVal a)
    (hmult : ∀ a ∈ s, ¬ FailingR.StdPrimeR (a : D) → s.count a ≤ k)
    (hZ : modelVal s.sum ∈ DZω) :
    ∀ a ∈ s, FailingR.StdPrimeR (a : D) ∨ ∃ n, ℓs n ≤ k ∧ NonstdD n (modelVal a) := by
  by_cases hn : ∃ a ∈ s, ∃ n, NonstdD n (modelVal a)
  · obtain ⟨p, hp, n, hnp, hlatest⟩ := latest_stage s (fun b hb => (hpr b hb).1) hn
    have hdiv := fresh_prime_dvd_multiplicity hp hnp (fun b hb => (hpr b hb).2) hlatest hZ
    have hℓ : ℓs n ≤ k := (Nat.le_of_dvd (List.count_pos_iff.mpr hp) hdiv).trans
      (hmult p hp (not_stdPrime_of_nonstd hnp))
    intro a ha
    rcases hlatest a ha with h | ⟨j, hj, hja⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, (ℓs_strictMono.monotone hj).trans hℓ, hja⟩
  · intro a ha
    exact Or.inl ((classify (hpr a ha).1).resolve_right (fun h => hn ⟨a, ha, h⟩))

/-- When each nonstandard summand occurs at most twice, every positive prime in
an integral-form sum is standard. -/
theorem stdPrime_of_prime_sum_of_multiplicity_le_two {s : List MD}
    (hpr : ∀ a ∈ s, Prime a ∧ 0 < modelVal a)
    (hmult : ∀ a ∈ s, ¬ FailingR.StdPrimeR (a : D) → s.count a ≤ 2)
    (hZ : modelVal s.sum ∈ DZω) : ∀ a ∈ s, FailingR.StdPrimeR (a : D) := by
  intro a ha
  exact (classify_of_bounded_multiplicity hpr hmult hZ a ha).resolve_right
    (fun ⟨n, hn, _⟩ => (not_le_of_gt (ℓs_gt_two n)) hn)

/-- With a multiplicity bound of two on each nonstandard summand, any integral-form
sum of positive primes is an ordinary integer. -/
theorem intCast_of_prime_sum_of_multiplicity_le_two {s : List MD}
    (hpr : ∀ a ∈ s, Prime a ∧ 0 < modelVal a)
    (hmult : ∀ a ∈ s, ¬ FailingR.StdPrimeR (a : D) → s.count a ≤ 2)
    (hZ : modelVal s.sum ∈ DZω) : ∃ z : ℤ, modelVal s.sum = z :=
  sum_stdPrimes (stdPrime_of_prime_sum_of_multiplicity_le_two hpr hmult hZ)

private lemma length_le_card_mul {t : List MD} {k : ℕ}
    (hmult : ∀ a ∈ t, t.count a ≤ k) : t.length ≤ t.toFinset.card * k := by
  classical
  have hcount (a : MD) (l : List MD) : @List.count MD instBEqOfDecidableEq a l = l.count a := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      by_cases h : b = a
      · subst b
        simp only [List.count_cons_self, ih]
      · have hdec : @List.count MD instBEqOfDecidableEq a (b :: l) =
            @List.count MD instBEqOfDecidableEq a l :=
          @List.count_cons_of_ne MD instBEqOfDecidableEq inferInstance (a := a) (b := b) h l
        exact (hdec.trans ih).trans (List.count_cons_of_ne h).symm
  calc
    t.length = ∑ a ∈ t.toFinset, t.count a := by
      simpa only [hcount] using (List.sum_toFinset_count_eq_length t).symm
    _ ≤ ∑ a ∈ t.toFinset, k := Finset.sum_le_sum (fun a ha => hmult a (List.mem_toFinset.mp ha))
    _ = t.toFinset.card * k := by simp

private lemma length_of_nonstd_prime_list {t : List MD} {k : ℕ}
    (hstage : ∀ a ∈ t, ∃ n < k, NonstdD n (modelVal a))
    (hpos : ∀ a ∈ t, 0 < modelVal a)
    (hmult : ∀ a ∈ t, t.count a ≤ k) : t.length ≤ k * k := by
  classical
  let u := t.toFinset
  let f (a : MD) := stageRank a - 1
  have hf {a : MD} (ha : a ∈ u) : f a < k ∧ NonstdD (f a) (modelVal a) := by
    obtain ⟨n, hnk, hna⟩ := hstage a (List.mem_toFinset.mp ha)
    simpa only [f, stageRank_eq_of_nonstd hna] using And.intro hnk hna
  have hinj : Set.InjOn f (u : Set MD) := by
    intro a ha b hb hab
    have hna := (hf ha).2
    have hnb := (hf hb).2
    rw [← hab] at hnb
    exact eq_of_same_positive_stage hnb hna
      (hpos b (List.mem_toFinset.mp hb)) (hpos a (List.mem_toFinset.mp ha))
  have hcard : u.card ≤ k := by
    have hsub : u.image f ⊆ Finset.range k := by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hf ha).1
    simpa only [Finset.card_image_of_injOn hinj, Finset.card_range] using Finset.card_le_card hsub
  exact (length_le_card_mul hmult).trans (Nat.mul_le_mul_right _ hcard)

private lemma modelVal_sum_le {s : List MD} {B : ℝ*} (h : ∀ a ∈ s, modelVal a ≤ B) :
    modelVal s.sum ≤ (s.length : ℝ*) * B := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := h a List.mem_cons_self
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.sum_cons, modelVal.map_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    linarith

private lemma sum_filter_add_sum_filter_not (s : List MD) (f : MD → Bool) :
    (s.filter f).sum + (s.filter fun a => !(f a)).sum = s.sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    cases h : f a <;> simp [h] <;> rw [← ih] <;> ac_rfl

private lemma prime_sum_le_of_bounded_multiplicity {k : ℕ} {s : List MD} {B : ℝ*}
    (hB : ω ≤ B) (hstage : ∀ n < k, ∀ a, NonstdD n a → a ≤ B)
    (hpr : ∀ a ∈ s, Prime a ∧ 0 < modelVal a)
    (hmult : ∀ a ∈ s, ¬ FailingR.StdPrimeR (a : D) → s.count a ≤ k)
    (hZ : modelVal s.sum ∈ DZω) : modelVal s.sum ≤ ω + ((k * k : ℕ) : ℝ*) * B := by
  classical
  let isStd (a : MD) : Bool := decide (FailingR.StdPrimeR (a : D))
  let std := s.filter isStd
  let nonstd := s.filter (fun a => !(isStd a))
  have hstd {a : MD} (ha : a ∈ std) : FailingR.StdPrimeR (a : D) := by
    simpa [isStd] using (List.mem_filter.mp ha).2
  have hnon {a : MD} (ha : a ∈ nonstd) : a ∈ s ∧ ¬ FailingR.StdPrimeR (a : D) := by
    simpa [isStd] using List.mem_filter.mp ha
  have htag {a : MD} (ha : a ∈ nonstd) : ∃ n < k, NonstdD n (modelVal a) := by
    obtain ⟨n, hn, hna⟩ :=
      (classify_of_bounded_multiplicity hpr hmult hZ a (hnon ha).1).resolve_left (hnon ha).2
    exact ⟨n, (lt_fresh_stage n).trans_le hn, hna⟩
  have hnlen : nonstd.length ≤ k * k :=
    length_of_nonstd_prime_list (fun _ ha => htag ha) (fun a ha => (hpr a (hnon ha).1).2)
      (fun a ha => (List.Sublist.count_le a (show List.Sublist nonstd s from List.filter_sublist)).trans
        (hmult a (hnon ha).1 (hnon ha).2))
  have hnsum : modelVal nonstd.sum ≤ ((k * k : ℕ) : ℝ*) * B := by
    refine (modelVal_sum_le (s := nonstd) (B := B) (fun a ha => ?_)).trans ?_
    · obtain ⟨n, hnk, hna⟩ := htag ha
      exact hstage n hnk a hna
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnlen) (omega_pos'.le.trans hB)
  obtain ⟨z, hz⟩ := sum_stdPrimes (s := std) (fun _ ha => hstd ha)
  have hsplit : std.sum + nonstd.sum = s.sum := sum_filter_add_sum_filter_not _ _
  rw [← hsplit, modelVal.map_add, hz]
  exact add_le_add (intCast_le_omega z) hnsum

/-- Even and odd failures are cofinal when every nonstandard positive prime may
occur at most k times. Standard positive primes have unrestricted multiplicity. -/
theorem cofinal_no_prime_sums_of_bounded_multiplicity (k : ℕ) (b : MD) :
    ∃ u : MD, max (modelVal b) 2 < 2 * modelVal u ∧
      ∀ s : List MD, (∀ a ∈ s, Prime a ∧ 0 < modelVal a) →
        (∀ a ∈ s, ¬ FailingR.StdPrimeR (a : D) → s.count a ≤ k) →
        modelVal s.sum ≠ 2 * modelVal u ∧ modelVal s.sum ≠ 2 * modelVal u + 1 := by
  obtain ⟨B, hBD, hB, hstage⟩ := bounded_stages k
  let x : ℝ* := max (max (modelVal b) 2) (ω + ((k * k : ℕ) : ℝ*) * B)
  have hxD : x ∈ D := by
    have hmax (a c : ℝ*) (ha : a ∈ D) (hc : c ∈ D) : max a c ∈ D := by
      rcases le_total a c with h | h
      · simpa only [max_eq_right h] using hc
      · simpa only [max_eq_left h] using ha
    exact hmax _ _ (hmax _ _ (b : D).2 (by simp))
      (add_mem omega_mem_D (mul_mem (natCast_mem D (k * k)) hBD))
  obtain ⟨n, hn⟩ := mem_D.mp hxD
  obtain ⟨d, hd⟩ := tame_le ((linv_all n).tame _ (dq_le_rq _ _ hn))
  have hωd : 0 < ω ^ d := omega_pow_pos _
  have hxb : x < 2 * ω ^ d := (le_abs_self x).trans_lt (hd.trans_lt (by linarith))
  have hZ := pow_mem omega_mem_DZ0 d
  let u : MD := ⟨⟨_, DZ_le_D _ (dz_le_DZ 0 hZ)⟩, mem_M_of_DZ0 hZ⟩
  have hu : modelVal u = ω ^ d := rfl
  refine ⟨u, (le_max_left _ _).trans_lt (hu ▸ hxb), ?_⟩
  intro s hpr hmult
  have hsbound (hsZ : modelVal s.sum ∈ DZω) : modelVal s.sum < 2 * modelVal u :=
    (prime_sum_le_of_bounded_multiplicity hB hstage hpr hmult hsZ).trans_lt
      ((le_max_right _ _).trans_lt (hu ▸ hxb))
  have he : 2 * modelVal u ∈ DZω := mul_mem (by simp)
    (hu ▸ dz_le_DZ 0 hZ)
  refine ⟨fun h => (hsbound (h ▸ he)).ne h, ?_⟩
  intro h
  have hodd := hsbound (h ▸ add_mem he (one_mem DZω))
  linarith

/-- Above any given model element there are an even and an odd element, each with no
representation as a sum of at most r positive primes. A single model works for every r. -/
theorem cofinal_no_bounded_prime_sums (r : ℕ) (b : MD) :
    ∃ u : MD, max (modelVal b) 2 < 2 * modelVal u ∧
      ∀ s : List MD, s.length ≤ r → (∀ a ∈ s, Prime a ∧ 0 < modelVal a) →
        modelVal s.sum ≠ 2 * modelVal u ∧ modelVal s.sum ≠ 2 * modelVal u + 1 := by
  obtain ⟨u, hub, hu⟩ := cofinal_no_prime_sums_of_bounded_multiplicity r b
  exact ⟨u, hub, fun s hs hpr => hu s hpr (fun _ _ _ => List.count_le_length.trans hs)⟩

end

end Failing.Pid
