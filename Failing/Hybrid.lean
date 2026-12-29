module

public import Failing.Eventual
public import Failing.Pid.HybridSum

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Hybrid models: Goldbach can fail exactly on a chosen set

The hybrid residue maps (`Pid/HybridFreeze.lean`) freeze every prime of the tower except the two
summands of each splitting stage, and they leave the partner unfrozen only when the target is
outside a chosen set `S`. In the resulting PID (`Pid/HybridSum.lean`):

* every positive non-integer element of `S ∩ ℤ[ω]` is not a sum of two primes (Lemma A);
* every other positive infinite even element is a sum of two positive primes (Lemma B);
* an element `s` of `S` is `p + q r` with `p, q, r` positive primes, for any odd prime `q` at which
  `s` is a unit with `s / q ∉ S` (Lemma C).

Here these become first-order statements over `theoryT`.

* `S = {2 ω^d : d ≥ 1}`: the model satisfies `theoryT` and eventual Chen ("every large even
  element is `p + q` or `p + q r`"), and eventual Goldbach fails. So
  `theoryT + eventualChen ⊬ eventualGoldbach`.
* `S = {2 ω}`: Goldbach fails at `2 ω` and nowhere else above the integers, so eventual Goldbach
  holds and Goldbach fails: `theoryT + eventualGoldbach ⊬ goldbach`.
-/

open FirstOrder FirstOrder.Language Failing.Shep Failing.Pid Failing.Skel Hyperreal
open scoped FirstOrder

namespace Failing.FirstOrder

noncomputable section

attribute [local instance] orderedRingStructure

local instance (R : Type*) [Ring R] [LE R] : Lor.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

local instance {α : Type} : One (Lor.Term α) :=
  ⟨Constants.term (.inl Ring.oneFunc)⟩
local instance {α : Type} : Add (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.addFunc)⟩
local instance {α : Type} : Mul (Lor.Term α) :=
  ⟨Functions.apply₂ (L := Lor) (.inl Ring.mulFunc)⟩

/-! ### Eventual Chen -/

/-- There is a threshold above which every even element is `p + q` or `p + q r` with `p, q, r`
positive primes. -/
def eventualChen : Lor.Sentence :=
  ∃' ∀' (((&0).lt &1 ⊓ divides two &1) ⟹
    (∃' ∃' ∃' (positivePrimeFormula &2 ⊓ positivePrimeFormula &3 ⊓
      ((&1 =' (&2 + &3)) ⊔ (positivePrimeFormula &4 ⊓ (&1 =' (&2 + &3 * &4)))))))

section Realization

variable {α : Type} {R : Type*} [Ring R] [LE R]

@[local simp] private theorem realize_one' (v : α → R) : (1 : Lor.Term α).realize v = 1 := rfl
@[local simp] private theorem realize_add' (v : α → R) (a b : Lor.Term α) :
    (a + b).realize v = a.realize v + b.realize v := rfl
@[local simp] private theorem realize_mul' (v : α → R) (a b : Lor.Term α) :
    (a * b).realize v = a.realize v * b.realize v := rfl

variable (R : Type*) [CommRing R] [LinearOrder R]

theorem realize_eventualChen :
    R ⊨ eventualChen ↔ ∃ b : R, ∀ x : R, b < x → 2 ∣ x →
      ∃ p q r, (0 < p ∧ Prime p) ∧ (0 < q ∧ Prime q) ∧
        (x = p + q ∨ (0 < r ∧ Prime r ∧ x = p + q * r)) := by
  simp [eventualChen, Sentence.Realize, Formula.Realize, Fin.snoc, two, one_add_one_eq_two,
    and_assoc, and_imp, realize_divides, realize_positivePrimeFormula]

end Realization

/-! ### The hybrid model in the language of ordered rings -/

section Hybrid

variable (S : Set ℝ*)

/-- The hybrid model as a subring of `ℝ*`. -/
def hybridModel : Subring ℝ* := residueModel (hev S)

/-- The hybrid PID is isomorphic to its image in `ℝ*`. -/
def hybridEquiv : MH S ≃+* hybridModel S :=
  (MH S).equivMapOfInjective (D.val : D →ₐ[ℚ] ℝ*).toRingHom Subtype.val_injective

@[simp] lemma coe_hybridEquiv (x : MH S) : (hybridEquiv S x : ℝ*) = ((x : D) : ℝ*) := rfl

@[simp] lemma coe_hybridEquiv_symm (x : hybridModel S) :
    (((hybridEquiv S).symm x : D) : ℝ*) = (x : ℝ*) := by
  rw [← coe_hybridEquiv, RingEquiv.apply_symm_apply]

lemma hybrid_prime_iff (x : MH S) : Prime (hybridEquiv S x) ↔ Prime x :=
  MulEquiv.prime_iff (hybridEquiv S).toMulEquiv

lemma hybrid_prime_iff' (x : hybridModel S) : Prime x ↔ Prime ((hybridEquiv S).symm x) := by
  rw [← hybrid_prime_iff, RingEquiv.apply_symm_apply]

/-- **The hybrid model satisfies `theoryT`.** -/
theorem hybridModel_T : hybridModel S ⊨ theoryT := by
  let _ := MH_isPID S
  let _ : IsPrincipalIdealRing (hybridModel S) :=
    IsPrincipalIdealRing.of_surjective (hybridEquiv S).toRingHom (hybridEquiv S).surjective
  refine models_theoryT_of (hybridModel S) (discrete_residueModel (hev S))
    (rootFloors_residueModel (hev S) (hstar S)) fun b => ?_
  obtain ⟨p, hp, hbp, hp0⟩ := hybrid_cofinal S ((hybridEquiv S).symm b)
  refine ⟨hybridEquiv S p, ?_, ?_, (hybrid_prime_iff S p).2 hp⟩
  · change (b : ℝ*) < ((p : D) : ℝ*)
    simpa using hbp
  · change (0 : ℝ*) < ((p : D) : ℝ*)
    exact hp0

/-- A divisor of `x` by `2` in the model. -/
lemma hybrid_half {x : hybridModel S} (h : (2 : hybridModel S) ∣ x) :
    ∃ y : MH S, ((hybridEquiv S).symm x : D) = 2 * (y : D) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(hybridEquiv S).symm y, ?_⟩
  have he := congrArg (hybridEquiv S).symm hy
  rw [map_mul, map_ofNat] at he
  exact congrArg (fun z : MH S => (z : D)) he

/-- **Lemma A in the model.** -/
theorem hybridModel_no_sum {s : ℝ*} (hsS : s ∈ S) (hs0 : s ∈ DZ (G 0)) (hpos : 0 < s)
    (hnz : ∀ z : ℤ, s ≠ z) {p q : hybridModel S} (hp : Prime p) (hq : Prime q) :
    (p : ℝ*) + (q : ℝ*) ≠ s := by
  have := no_sum_S S hsS hs0 hpos hnz ((hybrid_prime_iff' S p).1 hp) ((hybrid_prime_iff' S q).1 hq)
  simpa using this

/-- **Lemma B in the model.** -/
theorem hybridModel_goldbach {x : hybridModel S} (hx : 0 < x) (hinf : ¬ Bdd (x : ℝ*))
    (heven : (2 : hybridModel S) ∣ x) (hS : (x : ℝ*) ∉ S) :
    ∃ p q : hybridModel S, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q := by
  obtain ⟨y, hy⟩ := hybrid_half S heven
  have hx' : 0 < (((hybridEquiv S).symm x : D) : ℝ*) := by rw [coe_hybridEquiv_symm]; exact hx
  obtain ⟨n, hs, p, q, hp, hq, hsum, hpv, hqv⟩ := hybrid_pair S hy hx' (by simpa using hinf)
    (by simpa using hS)
  refine ⟨hybridEquiv S p, hybridEquiv S q, ?_, (hybrid_prime_iff S p).2 hp, ?_,
    (hybrid_prime_iff S q).2 hq, ?_⟩
  · change (0 : ℝ*) < ((p : D) : ℝ*)
    rw [hpv]; exact (splitGen_pos_lt hs).1
  · change (0 : ℝ*) < ((q : D) : ℝ*)
    rw [hqv]; exact sub_pos.mpr (splitGen_pos_lt hs).2
  · calc x = hybridEquiv S ((hybridEquiv S).symm x) := ((hybridEquiv S).apply_symm_apply x).symm
      _ = hybridEquiv S (p + q) := congrArg _ hsum
      _ = hybridEquiv S p + hybridEquiv S q := (hybridEquiv S).map_add p q

/-- **Lemma C in the model.** If `x ∈ S` is positive, infinite and even, and `x / q ∉ S` for
every odd prime `q`, then `x = p + q r` with `p, q, r` positive primes. -/
theorem hybridModel_chen {x : hybridModel S} (hx : 0 < x) (hinf : ¬ Bdd (x : ℝ*))
    (heven : (2 : hybridModel S) ∣ x)
    (hS : ∀ q : ℕ, q.Prime → q ≠ 2 → ((1 / (q : ℚ) : ℚ) : ℝ*) * (x : ℝ*) ∉ S) :
    ∃ p q r : hybridModel S, (0 < p ∧ Prime p) ∧ (0 < q ∧ Prime q) ∧ 0 < r ∧ Prime r ∧
      x = p + q * r := by
  classical
  obtain ⟨y, hy⟩ := hybrid_half S heven
  set sD := ((hybridEquiv S).symm x : D) with hsD
  have hx' : 0 < (sD : ℝ*) := by rw [hsD, coe_hybridEquiv_symm]; exact hx
  have hs0 : sD ≠ 0 := fun h => by rw [h] at hx'; simp at hx'
  have hfin := (hstar S).finite sD hs0
  obtain ⟨q, hq⟩ := (hfin.union (Set.finite_singleton (⟨2, Nat.prime_two⟩ : Nat.Primes))).infinite_compl.nonempty
  have hq1 : ‖hev S q sD‖ = 1 := by
    by_contra h; exact hq (Or.inl h)
  have hq2 : (q : ℕ) ≠ 2 := fun h => hq (Or.inr (Subtype.ext h))
  obtain ⟨n, hs, p, r, hp, hr, hsum, hrv, hpv⟩ :=
    Failing.Pid.hybrid_chen S hy hx' (by simpa [hsD] using hinf) q hq2 hq1
      (by rw [coe_hybridEquiv_symm]; exact hS q q.2 hq2)
  refine ⟨hybridEquiv S p, ((q : ℕ) : hybridModel S), hybridEquiv S r,
    ⟨?_, (hybrid_prime_iff S p).2 hp⟩, ⟨?_, ?_⟩, ?_, (hybrid_prime_iff S r).2 hr, ?_⟩
  · change (0 : ℝ*) < ((p : D) : ℝ*)
    rw [hpv, Subalgebra.coe_mul]
    exact mul_pos (by exact_mod_cast q.2.pos) (sub_pos.mpr (splitGen_pos_lt hs).2)
  · change (0 : ℝ*) < ((q : ℕ) : ℝ*)
    exact_mod_cast q.2.pos
  · have h := (hybrid_prime_iff S ((q : ℕ) : MH S)).2 (FailingR.std_prime (hev S) q)
    rwa [map_natCast] at h
  · change (0 : ℝ*) < ((r : D) : ℝ*)
    rw [hrv]; exact (splitGen_pos_lt hs).1
  · calc x = hybridEquiv S ((hybridEquiv S).symm x) := ((hybridEquiv S).apply_symm_apply x).symm
      _ = hybridEquiv S (p + ((q : ℕ) : MH S) * r) := congrArg _ hsum
      _ = hybridEquiv S p + ((q : ℕ) : hybridModel S) * hybridEquiv S r := by
        rw [(hybridEquiv S).map_add, (hybridEquiv S).map_mul, map_natCast]

/-- An element of `ℤ[ω]` gives an element of the hybrid model. -/
def hybridOfDZ0 {x : ℝ*} (hx : x ∈ DZ (G 0)) : hybridModel S :=
  hybridEquiv S ⟨⟨x, DZ_le_D x (dz_le_DZ 0 hx)⟩, mem_MH_of_DZ0 S hx⟩

@[simp] lemma coe_hybridOfDZ0 {x : ℝ*} (hx : x ∈ DZ (G 0)) :
    ((hybridOfDZ0 S hx : hybridModel S) : ℝ*) = x := rfl

/-- Every element of the model lies below some power of `ω`. -/
lemma hybrid_le_omega_pow (b : hybridModel S) : ∃ d : ℕ, |(b : ℝ*)| ≤ ω ^ d := by
  have hb := ((hybridEquiv S).symm b : D).2
  obtain ⟨n, hn⟩ := mem_D.mp hb
  obtain ⟨d, hd⟩ := tame_le ((linv_all n).tame _ (dq_le_rq _ _ hn))
  rw [coe_hybridEquiv_symm] at hd
  exact ⟨d, hd⟩

end Hybrid

/-! ### Infinite elements -/

lemma not_bdd_of_omega_le {x : ℝ*} (h : ω ≤ x) : ¬ Bdd x := by
  intro hb
  obtain ⟨k, hk⟩ := bdd_iff.mp hb
  exact (not_lt_of_ge ((le_abs_self _).trans hk)) ((natCast_lt_omega k).trans_le h)

lemma omega_pow_not_int {d : ℕ} (hd : 0 < d) (z : ℤ) : 2 * ω ^ d ≠ (z : ℝ*) := by
  intro h
  have h1 : (z.natAbs : ℝ*) < ω := natCast_lt_omega _
  have h2 : ω ≤ ω ^ d := by simpa using omega_pow_mono (show 1 ≤ d from hd)
  have h3 : (z : ℝ*) ≤ (z.natAbs : ℝ*) := by
    have : (z : ℝ*) ≤ |(z : ℝ*)| := le_abs_self _
    rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at this
  have := omega_pos'
  linarith

lemma two_omega_pow_mem (d : ℕ) : 2 * ω ^ d ∈ DZ (G 0) :=
  mul_mem (by simp) (pow_mem omega_mem_DZ0 d)

/-! ### `S = {2 ω^d : d ≥ 1}`: eventual Chen without eventual Goldbach -/

/-- The powers `2 ω^d`, `d ≥ 1`. -/
def powSet : Set ℝ* := {x | ∃ d : ℕ, 0 < d ∧ x = 2 * ω ^ d}

/-- No `2 ω^d / q` (`q ≥ 2`) is again of the form `2 ω^e`. -/
lemma powSet_div {q : ℕ} (hq : 2 ≤ q) (x : ℝ*) (hx : x ∈ powSet) :
    ((1 / (q : ℚ) : ℚ) : ℝ*) * x ∉ powSet := by
  rintro ⟨e, -, he⟩
  obtain ⟨d, -, rfl⟩ := hx
  have hq0 : (0 : ℝ*) < q := by exact_mod_cast (show 0 < q by omega)
  have key : ω ^ d = (q : ℝ*) * ω ^ e := by
    have : (q : ℝ*) * (((1 / (q : ℚ) : ℚ) : ℝ*) * (2 * ω ^ d)) = (q : ℝ*) * (2 * ω ^ e) := by
      rw [he]
    push_cast at this
    field_simp at this
    linarith
  have hq2 : (2 : ℝ*) ≤ q := by exact_mod_cast hq
  rcases le_or_gt d e with hde | hde
  · have hmono : ω ^ d ≤ ω ^ e := omega_pow_mono hde
    have hpos := omega_pow_pos e
    nlinarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hde
    have hk : ω ≤ ω ^ (k + 1) := by simpa using omega_pow_mono (show 1 ≤ k + 1 by omega)
    have hqω : (q : ℝ*) < ω := natCast_lt_omega q
    have hpos := omega_pow_pos e
    have : ω ^ (e + k + 1) = ω ^ e * ω ^ (k + 1) := by rw [← pow_add]; ring_nf
    rw [this] at key
    nlinarith

/-- **In the model for `powSet`, no `2 ω^d` (`d ≥ 1`) is a sum of two primes.** -/
theorem pow_no_sum {d : ℕ} (hd : 0 < d) {p q : hybridModel powSet} (hp : Prime p)
    (hq : Prime q) : (p : ℝ*) + (q : ℝ*) ≠ 2 * ω ^ d :=
  hybridModel_no_sum powSet ⟨d, hd, rfl⟩ (two_omega_pow_mem d) (mul_pos two_pos (omega_pow_pos d))
    (omega_pow_not_int hd) hp hq

/-- Eventual Goldbach fails in the model for `powSet`. -/
theorem pow_not_eventualGoldbach : ¬ hybridModel powSet ⊨ eventualGoldbach := by
  intro h
  obtain ⟨b, hb⟩ := (realize_eventualGoldbach _).1 h
  obtain ⟨d, hd⟩ := hybrid_le_omega_pow powSet b
  let x := hybridOfDZ0 powSet (two_omega_pow_mem (d + 1))
  have hbx : b < x := by
    change (b : ℝ*) < 2 * ω ^ (d + 1)
    have h1 : ω ^ d < ω ^ (d + 1) := by
      rw [pow_succ]; exact lt_mul_of_one_lt_right (omega_pow_pos d) (by
        simpa using natCast_lt_omega 1)
    have := le_abs_self (b : ℝ*)
    have := omega_pow_pos (d + 1)
    linarith
  have heven : (2 : hybridModel powSet) ∣ x :=
    ⟨hybridOfDZ0 powSet (pow_mem omega_mem_DZ0 (d + 1)), Subtype.ext (by simp; rfl)⟩
  obtain ⟨p, q, -, hp, -, hq, hsum⟩ := hb x hbx heven
  apply pow_no_sum (Nat.succ_pos d) hp hq
  have := congrArg (fun z : hybridModel powSet => (z : ℝ*)) hsum
  simpa [x] using this.symm

/-- Eventual Chen holds in the model for `powSet`, with threshold `ω`. -/
theorem pow_eventualChen : hybridModel powSet ⊨ eventualChen := by
  rw [realize_eventualChen]
  refine ⟨hybridOfDZ0 powSet omega_mem_DZ0, fun x hx heven => ?_⟩
  have hωx : ω ≤ (x : ℝ*) := le_of_lt hx
  have hx0 : 0 < x := by
    change (0 : ℝ*) < (x : ℝ*); exact omega_pos'.trans_le hωx
  have hinf := not_bdd_of_omega_le hωx
  by_cases hS : (x : ℝ*) ∈ powSet
  · obtain ⟨p, q, r, hp, hq, hr0, hr, hsum⟩ :=
      hybridModel_chen powSet hx0 hinf heven (fun q hq _ => powSet_div hq.two_le _ hS)
    exact ⟨p, q, r, hp, hq, Or.inr ⟨hr0, hr, hsum⟩⟩
  · obtain ⟨p, q, hp0, hp, hq0, hq, hsum⟩ := hybridModel_goldbach powSet hx0 hinf heven hS
    exact ⟨p, q, q, ⟨hp0, hp⟩, ⟨hq0, hq⟩, Or.inl hsum⟩

/-- **`theoryT` together with eventual Chen does not entail eventual Goldbach.** -/
theorem chen_not_entails_eventualGoldbach :
    ¬ (insert eventualChen theoryT ⊨ᵇ eventualGoldbach) := by
  intro h
  let _ : hybridModel powSet ⊨ insert eventualChen theoryT :=
    Theory.model_insert_iff.2 ⟨pow_eventualChen, hybridModel_T powSet⟩
  exact pow_not_eventualGoldbach (h.realize_sentence (hybridModel powSet))

/-! ### `S = {2 ω}`: a single exception -/

/-- The single number `2 ω`. -/
def oneSet : Set ℝ* := {2 * ω}

/-- In the model for `{2 ω}`, `2 ω` is not a sum of two primes. -/
theorem one_no_sum {p q : hybridModel oneSet} (hp : Prime p) (hq : Prime q) :
    (p : ℝ*) + (q : ℝ*) ≠ 2 * ω := by
  have h := omega_pow_not_int (d := 1) one_pos
  rw [pow_one] at h
  refine hybridModel_no_sum oneSet rfl (by simpa using two_omega_pow_mem 1) (mul_pos two_pos omega_pos') h hp hq

/-- **In the model for `{2 ω}`, every positive infinite even element other than `2 ω` is a sum of
two positive primes.** -/
theorem one_goldbach {x : hybridModel oneSet} (hx : 0 < x) (hinf : ¬ Bdd (x : ℝ*))
    (heven : (2 : hybridModel oneSet) ∣ x) (hne : (x : ℝ*) ≠ 2 * ω) :
    ∃ p q : hybridModel oneSet, 0 < p ∧ Prime p ∧ 0 < q ∧ Prime q ∧ x = p + q :=
  hybridModel_goldbach oneSet hx hinf heven hne

/-- Eventual Goldbach holds in the model for `{2 ω}`, with threshold `2 ω`. -/
theorem one_eventualGoldbach : hybridModel oneSet ⊨ eventualGoldbach := by
  rw [realize_eventualGoldbach]
  refine ⟨hybridOfDZ0 oneSet (by simpa using two_omega_pow_mem 1), fun x hx heven => ?_⟩
  have hx' : 2 * ω < (x : ℝ*) := hx
  have hωx : ω ≤ (x : ℝ*) := by have := omega_pos'; linarith
  have hx0 : 0 < x := by change (0 : ℝ*) < (x : ℝ*); linarith [omega_pos']
  exact one_goldbach hx0 (not_bdd_of_omega_le hωx) heven hx'.ne'

/-- Goldbach fails in the model for `{2 ω}`, at `2 ω`. -/
theorem one_not_goldbach : ¬ hybridModel oneSet ⊨ goldbach := by
  intro h
  let x := hybridOfDZ0 oneSet (by simpa using two_omega_pow_mem 1)
  have hx2 : (2 : hybridModel oneSet) < x := by
    change (2 : ℝ*) < 2 * ω
    have := natCast_lt_omega 1
    push_cast at this
    linarith
  have heven : (2 : hybridModel oneSet) ∣ x :=
    ⟨hybridOfDZ0 oneSet omega_mem_DZ0, Subtype.ext (by simp; rfl)⟩
  obtain ⟨p, q, -, hp, -, hq, hsum⟩ := (realize_goldbach _).1 h x hx2 heven
  apply one_no_sum hp hq
  have := congrArg (fun z : hybridModel oneSet => (z : ℝ*)) hsum
  simpa [x] using this.symm

/-- **`theoryT` together with eventual Goldbach does not entail Goldbach.** -/
theorem eventualGoldbach_not_entails_goldbach :
    ¬ (insert eventualGoldbach theoryT ⊨ᵇ goldbach) := by
  intro h
  let _ : hybridModel oneSet ⊨ insert eventualGoldbach theoryT :=
    Theory.model_insert_iff.2 ⟨one_eventualGoldbach, hybridModel_T oneSet⟩
  exact one_not_goldbach (h.realize_sentence (hybridModel oneSet))

/-- Neither statement has a derivation in any sound calculus. -/
theorem hybrid_unprovable (proves : Lor.Theory → Lor.Sentence → Prop)
    (sound : ∀ {T φ}, proves T φ → T ⊨ᵇ φ) :
    ¬ proves (insert eventualChen theoryT) eventualGoldbach ∧
      ¬ proves (insert eventualGoldbach theoryT) goldbach :=
  ⟨not_provable_of_not_entails proves sound chen_not_entails_eventualGoldbach,
    not_provable_of_not_entails proves sound eventualGoldbach_not_entails_goldbach⟩

end

end Failing.FirstOrder
