# RieszSignLaws (subproject `riesz/`)

Lean 4 formalization of the exact and logical parts of the Riesz sign-law note
(the Riesz-mean sign laws for the alternating Goldbach sum, note v3 of 1 Jan 2027; v3 folds in the
v2 errata and adds Theorem TW12, the GRH(χ₁₂) equivalence).

Toolchain: Lean `v4.38.0-rc2`, Mathlib `e7d43ba` (the same pin as GoldbachObservations).
This is a separate Lake project with its own pin: `cd riesz && lake exe cache get && lake build`; then `lake env lean verification/Axioms.lean` prints the axioms of
the main theorems. Every one depends only on `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, no new
`axiom`, and no `native_decide`.

## Objects

- `a4 n = χ₋₄(n) log n` on primes, `0` elsewhere. `S a σ = Σ a_n e^{-nσ}` (Abel sum).
- `G a k X = Σ_{m,n} a_m a_n (X - m - n)_+^k`. `G4 k X = G a4 k X`.
- `GRH4`: every zero of Mathlib's `DirichletCharacter.LFunction` for χ₋₄ in `0 < Re s < 1` has `Re s = 1/2`.

## What is proved outright (no hypotheses)

| Note | Lean | File |
|---|---|---|
| s.1 sign identity: χ(p)χ(q) = (-1)^((p+q)/2+1) | `chi4_mul_chi4_of_odd`, `ds_eq_alternating` | Sign |
| s.1 G_k is the Riesz sum of the alternating Goldbach sum (-1)^(N/2+1) r_θ(N) | `G_eq_riesz_conv`, `conv_a4`, `G4_eq_alternating_riesz` | Bridge |
| Laplace identity (L): ∫ G_k e^{-sX} = k!/s^{k+1} · S(s)² | `laplace_G`, `integrable_G` | Laplace |
| Theorem C, Step 1: S² = O(σ^{k+1}) at zeros when G_k ≥ 0 eventually | `sq_bound_of_eventually_nonneg_of_zeros`, `abel_no_zeros_near_zero` | StepOne |
| Riesz averaging G_{k+1} = (k+1)∫G_k; positivity climbs to every j ≥ k | `G_succ_eq_integral`, `G_pos_of_le` | Averaging |
| EQ3: G_3 = 6∫Θ₁(x)Θ₁(X-x) dx, and the sign step | `G3_eq_integral`, `G3_pos_of_Theta1_neg`, `Gk_pos_of_Theta1_neg` | EQ3 |
| TW (i): A_M(s) = S(s)·T_M(s), every M | `TW_factor` | TW |
| TW (i): T_1(s) = 1/(2 cosh s); A_1 = S/(2 cosh s) | `TM_one`, `TM_one_cosh`, `AM_one` | TW |
| TW (i): T_M(s) = Σ_{e∣M} μ(e)χ(e)/(2 cosh es) | `TM_mobius` | TWMobius |
| s.8.5: general twisted factorisation A^χ_M = S_χ·T^χ_M for any χ with a sign law χ(p)χ(d) = e(p+d), and its Möbius form | `twist_factor`, `Tχ_mobius` | Twists |
| s.8.5: sign laws for χ₋₃ (e3) and χ₁₂ (e12), and their factorisations (χ₋₃ with d coprime to 3M, as written in v3) | `signLaw_chi3`, `twist_factor_chi3`, `signLaw_chi12`, `twist_factor_chi12` | Twists |
| s.8.5: T12_1(u) = e^{-u}(1 - e^{-4u})/(1 + e^{-6u}) > 0; T12_M(s)/s → c_M = 2∏_{l∣M}(1 - χ₁₂(l)l) ≠ 0; T12_M has the fixed sign of c_M near 0 | `T12_one`, `T12_one_pos`, `tendsto_T12_div`, `c12_eq_prod`, `c12_ne_zero`, `T12_sign` | TW12 |

## What is proved from named inputs (hypotheses, not axioms)

Mathlib does not yet have these analytic facts, so they enter as hypotheses:

- `NotSqrtSmall a`: S(σ)² is not O(σ) as σ → 0⁺ (the prime-square pole at 1/2).
- `LandauStep4`: constant sign of S near 0 implies GRH(χ₋₄) (Landau's theorem, Step 2 of Theorem C).
- `ThetaLaw4`: GRH(χ₋₄) implies Θ₁(x) < 0 for x > 3 (the note's EQ3 input).
- For TW12, GRH(χ₁₂) is a `Prop` parameter `GRH12`, because Mathlib has no χ₁₂ as a Dirichlet character yet; the
  two analytic steps of the note's proof are the hypotheses `hland` and `hexp`.

| Note | Lean |
|---|---|
| Theorem C (χ₋₄): G_k ≥ 0 eventually ⟹ GRH | `theoremC` (abstract form `theoremC_abstract`) |
| Theorem C'(a): G_k > 0 for arbitrarily large X | `theoremC'_a`, `G_pos_frequently` |
| EQ3 / EQk: for k ≥ 3, GRH(χ₋₄) ⟺ G_k(X) > 0 for every X > 6 | `EQk` |
| Theorems 43, 10, 12 (logical form): sign changes forever | `sign_changes_forever` (certificate as hypothesis `hcert`) |
| E-EXPLICIT, MEM(-3) (logical form): all-X law | `all_X_law` (hypotheses `hzero`, `hcert`, `hfinite`) |
| Theorem TW12 (v3): for every M ≥ 1, A12_M has constant sign near 0 ⟺ GRH(χ₁₂), with sign -sign(c_M) under GRH | `TW12`, `TW12_sign` (hypotheses `hland`: Landau's step for S₁₂; `hexp`: S₁₂ < 0 near 0 under GRH, from the explicit formula) |

## Not formalized

The numerical certificates (certified zeros, Vsup, the finite check to 10⁷, band constants), the TW-D2
asymptotics, the TW (ii) Euler-number expansion, the χ₋₃ constants (T3_M(0), the s² collapse), the "only if"
half of the character classification (conductors 1, 3, 4, 12), the key lemma L(σ, χ₁₂) > 0, and the
converses that need Landau's theorem for a general twist. None of the v3 corrections changes a statement
formalized here: they concern constants, wording of asymptotics, and prior art.
