# M04 — Reduction to the Gaussian model (Lemmas 5.2, 5.3)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** Reduction's own copies of
> `sFinite_dA` (local instance), `dA_ball`, `lintegral_dA`, `tendsto_radius` and
> `measurable_setLIntegral_ball` were removed: the code uses `CS.lintegral_dA` and the Haar
> instance `CS.isAddHaarMeasure_dA` (`Kernel.lean`) and `CS.dA_ball`, `CS.tendsto_radius`,
> `CS.measurable_setLIntegral_ball` (`Gaussian.lean`). The inline `unfold dA` steps now use
> `CS.ae_dA` and `CS.integrable_dA_iff` (`Kernel.lean`).

File: `CountingStatistics/Reduction.lean` (single file, ~25 declarations). Paper: PDF pp. 21–23
(Lemmas 5.2, 5.3 and their proofs). Background: pp. 10–12 (Section 2, the estimates (14)–(21)).

**Depends on**

| Module | Lean names used |
|---|---|
| M00 `Defs.lean` | `dA`, `qLap`, `pairEnergy`; `BulkPotential` (fields `contDiff`, `growth`, `isOpen`, `obstacle_le`, `obstacle_growth`); `IsReproducingFamily` (fields `measurable`, `norm_symm`); `KernelEstimates` (field `offdiag_le` only) |
| M00 `GaussEnergy.lean` | `modelKernel`, `gaussEnergy`, `gaussEnergy3` |
| M04a `Polarization.lean` | `norm_sq_sub_modelKernel_le` (only; `norm_diag_sub_le` is **not** used) |
| M03 `Gaussian.lean` | `lintegral_norm_rpow_mul_exp_dA` (with `k = 0`), in `lintegral_exp_neg_mul_norm_sub_sq` only |
| M01 `Kernel.lean` | nothing (imported by the stub; see Requests) |

**Provides**: `CS.exists_pairEnergy_gaussEnergy` (pinned, used by M06). Auxiliary declarations
live in the namespace `CS.Reduction`. Some of them are general and M06 may want them:
`continuous_qLap`, `dA_ball`, `lintegral_dA`, `tendsto_radius`, `sFinite_dA`,
`exists_measurable_ae_eq`, `pairEnergy_congr_ae`, `gaussEnergy_congr_ae`,
`gaussEnergy3_congr_ae` (see Requests).

Notation in this document: `a = qLap Q`, `r_n = M log n / √n`, `F_n(f) = pairEnergy (K n) f`,
`G_n(f) = gaussEnergy a n r_n f`, `G³_n(f) = gaussEnergy3 a n r_n f`,
`‖f‖₁ = ∫⁻ z, ‖f z‖ₑ` (**volume**), `‖f‖_{dA} = ∫⁻ z, ‖f z‖ₑ ∂dA = π⁻¹ ‖f‖₁`,
`ρ_n(h) = |h| + n|h|³ + 1/n` (the relative weight of `gaussEnergy3`). All `n : ℕ` are cast to
`ℝ` where needed. In ENNReal statements `ofReal` is `ENNReal.ofReal`.

---------------------------------------------------------------------------------------------------

## 1. Overview

**What is proved.** For `Q` satisfying `BulkPotential Q Qc U`, a reproducing family `K` with
`KernelEstimates Q Qc U K`, and a compact `L ⊆ U`, there are `M > 0`, `C`, `n₀` such that for all
`n ≥ n₀` and all `f ∈ L¹` with `support f ⊆ L`:

    F_n(f) ≤ G_n(f) + C G³_n(f) + (C/n) ‖f‖₁,      G_n(f) ≤ F_n(f) + C G³_n(f) + (C/n) ‖f‖₁.

**Proof route** (README §5.1; the paper's Lemma 5.2 = steps 1–2, Lemma 5.3 = step 3).

0. *Measurable representative.* All three energies and `‖f‖₁` depend only on the a.e.-class of
   `f`; replace `f` by `g = L.indicator (AEStronglyMeasurable.mk f)` (measurable, `support g ⊆ L`).
   From now on `f` is measurable.
1. *Neighbourhood.* `δ > 0` with `cthickening δ L ⊆ U`; `L₁ := cthickening δ L` (compact,
   `L ⊆ L₁ ⊆ U`). For `n ≥ n₀`: `0 ≤ r_n < min δ 1`.
2. *Off-diagonal (Lemma 5.2).* From (17) on `L` (not `L₁` as in README §5.1: only points of
   `support f ⊆ L` enter the far part) with constants `C, ε, d`, take `M = 3/(2ε)`; for
   `w ∈ L`, `|z - w| ≥ r_n`, `r_n ≤ d`: `|K_n(z,w)|² ≤ (C²/n) e^{-n(Q - Q̌)(z)}`
   (because `e^{-2ε√n r_n} = n^{-3}`); and `∫ e^{-n(Q - Q̌)} dA ≤ C_I` for `n ≥ n₀` (growth
   (2) of `Q` and `Q̌ ≤ log|z|² + O(1)`). So `∫_{|z-w| ≥ r_n} |K_n(z,w)|² dA(z) ≤ C_off/n`.
   With `|f(z) - f(w)| ≤ |f(z)| + |f(w)|`, symmetry and Tonelli the far part of `F_n(f)` is
   `≤ 2 (C_off/n) ‖f‖_{dA}`.
3. *Near-diagonal (Lemma 5.3).* For `w ∈ L₁`, `|z - w| ≤ r_n`, M04a gives
   `||K_n(z,w)|² - modelKernel a n w z| ≤ C ρ_n(z-w) modelKernel + C e^{-cn|z-w|²} + C/n²`.
   If `f(z) ≠ f(w)` and `|z - w| < r_n < δ`, then `w ∈ L₁` (one of `z, w` lies in `L`). Integrate:
   near part of `F_n(f)` vs `G_n(f)` up to `C G³_n(f)` and
   `C ∫∫_{|z-w|<r_n} |f(z)-f(w)| (e^{-cn|z-w|²} + n⁻²) ≤ 2C ((1/c + 1)/n) ‖f‖_{dA}`.
4. *Assembly* (`ℝ≥0∞` bookkeeping; `π⁻¹ ≤ 1`).

**Differences with the paper** (details in §5 NOTEBOOK candidates):
- The Berezin kernel `B_n^{(w)} = |K|²/K(w,w)` is not used: Lemma 5.2 bounds `|K_n(z,w)|²`
  directly with the square of (17) (no lower bound on `K_n(w,w)` is needed, no (18)), and
  Lemma 5.3 compares `|K_n(z,w)|²` directly with `modelKernel = n² ΔQ(w)² e^{-nΔQ(w)|z-w|²}`
  (M04a has done the replacement `K_n(w,w) ≈ nΔQ(w)`).
- `M = 3/(2ε)` exactly (the paper: `δ > 3/(2ε)`), so the far part is `O(‖f‖₁/n)`, not only
  `o(√n)`.
- The relative error of (21) is kept inside the energy (`gaussEnergy3`) instead of being pulled
  out as `(1 + O(1/√n))`; it includes the term `|z - w|` that (21) drops (N-12).
- No smoothness of `f` anywhere: the additive errors are bounded by `‖f‖₁` (the paper uses
  `‖∇f‖_{L¹}` for the `O(n⁻³)` term of Lemma 5.3).
- The open set `Ω` of the paper is replaced by the compact `L₁ = cthickening δ L`.

---------------------------------------------------------------------------------------------------

## 2. Conventions used in the proofs

- `sFinite_dA` is made a **local** instance (`attribute [local instance] sFinite_dA`), needed by
  `lintegral_lintegral_swap` and `Measurable.lintegral_prod_right'`. `SigmaFinite dA` does
  **not** synthesize (checked), `SFinite dA` does after `unfold dA`.
- `‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2)`: `rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]`.
  (`ofReal_norm : ENNReal.ofReal ‖x‖ = ‖x‖ₑ`.)
- Current Mathlib names (this Mathlib renamed `enorm` lemmas): `eNorm_sub_le`
  (`‖a - b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ`), `eNorm_sub_rev`, `Measurable.eNorm`, `smul_apply` (not
  `Measure.smul_apply`), `Real.exp_natCast_mul : rexp (↑n * x) = rexp x ^ n`.
- `Complex.volume_ball a r : volume (ball a r) = ENNReal.ofReal r ^ 2 * NNReal.pi` (so with `open
  Complex` write the full name).
- Constants delivered by `∃ C, …` hypotheses may be negative: replace them by `max C 0` before
  any `ENNReal.ofReal_mul`. All helper lemmas below return nonnegative constants.
- `n₀ ≥ 1` everywhere (take `max _ 1`); `n = 0` never occurs in the estimates.
- Edge cases: `r_1 = 0` (`log 1 = 0`): balls are empty and every lemma remains true (none needs
  `r > 0`). `Real.log 0 = 0`, `√0 = 0`.

---------------------------------------------------------------------------------------------------

## 3. Detailed proofs

### 3.1 Generalities

**`sFinite_dA`** (proved). `unfold dA; infer_instance`.

**`dA_ball`** (proved): `dA (ball w r) = ofReal r ^ 2`. `simp only [dA, smul_apply,
Complex.volume_ball, smul_eq_mul]`, then `ofReal π` from `NNReal.pi` and cancel `π⁻¹ π`.

**`lintegral_dA`** (proved): `∫⁻ g ∂dA = (ofReal π)⁻¹ * ∫⁻ g` (`lintegral_smul_measure`).

**`inv_ofReal_pi_le_one`** (proved): `ENNReal.inv_le_one`, `ENNReal.one_le_ofReal`, `π > 3`.

**`continuous_qLap`** (proved): `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`
rewrites `Δ Q` as `fun x => iteratedFDeriv ℝ 2 Q x ![1,1] + iteratedFDeriv ℝ 2 Q x ![I, I]`;
continuity by `fun_prop` from `hQ.continuous_iteratedFDeriv' (m := 2)`.

**`tendsto_radius`** (proved): `isLittleO_log_rpow_atTop (r = 1/2)`,
`Asymptotics.IsLittleO.tendsto_div_nhds_zero`, compose with `tendsto_natCast_atTop_atTop`, `Tendsto.const_mul`,
and `Real.sqrt_eq_rpow`.

**`lintegral_exp_neg_mul_norm_sub_sq`**: `∫⁻ z, ofReal (e^{-b|z-w|²}) ∂dA = ofReal (1/b)` for
`b > 0`.
1. `haveI : IsAddRightInvariant dA := by unfold dA; infer_instance` (instance
   `MeasureTheory.isAddRightInvariant_smul`; `volume` on `ℂ` is an add Haar measure).
2. `lintegral_sub_right_eq_self (g) w : ∫⁻ z, g (z - w) ∂dA = ∫⁻ z, g z ∂dA` with
   `g h = ofReal (rexp (-(b * ‖h‖ ^ 2)))` (to_additive of `lintegral_div_right_eq_self`).
3. M03 `lintegral_norm_rpow_mul_exp_dA (k := 0) le_rfl hb`:
   `∫⁻ h, ofReal (‖h‖ ^ (0:ℝ) * rexp (-(b * ‖h‖ ^ 2))) ∂dA = ofReal (Γ(0/2+1) / b ^ (0/2+1))`.
   Simplify with `Real.rpow_zero`, `one_mul`, `zero_div`, `zero_add`, `Real.Gamma_one`,
   `Real.rpow_one`. (Fallback if M03 is not ready:
   `GaussianFourier.integral_rexp_neg_mul_sq_norm (hb : 0 < b) :
   ∫ v : V, rexp (-b * ‖v‖ ^ 2) = (π / b) ^ (Module.finrank ℝ V / 2 : ℝ)`
   (`Analysis/SpecialFunctions/Gaussian/FourierTransform.lean`; with `V = ℂ`, finrank `2`, so
   `π / b`); integrability of the Gaussian, `ofReal_integral_eq_lintegral_ofReal` and
   `lintegral_dA` give `π⁻¹ · π/b = 1/b`.)

### 3.2 The tail integral (proof of Lemma 5.2, p. 22, last paragraph)

`Qc` has **no measurability hypothesis**. Never split or Tonelli an integral containing `Qc`;
only use `lintegral_mono` (no measurability needed) against the measurable majorant of 3.2.3.

**`sub_obstacle_nonneg`** (proved): `0 ≤ Q z - Qc z` from `hQ.obstacle_le`.

**3.2.2 `exists_log_le_sub_obstacle`**: `∃ η > 0, ∃ R ≥ 1, ∀ z, R ≤ ‖z‖ → η log‖z‖ ≤ Q z - Qc z`.
- From `hQ.growth`: `η₀ > 0`, `R₀`, `∀ z, R₀ ≤ ‖z‖ → (1 + η₀) log(‖z‖²) ≤ Q z`.
- From `hQ.obstacle_growth`: `C₀`, `∀ z, 1 ≤ ‖z‖ → Qc z ≤ log(‖z‖²) + C₀`.
- Take `η = η₀`, `R = max R₀ (max 1 (rexp (C₀ / η₀)))` (so `1 ≤ R` by `le_max_of_le_right
  (le_max_left _ _)`).
- For `‖z‖ ≥ R`: `‖z‖ > 0`; `log (‖z‖²) = 2 log ‖z‖` (`Real.log_pow`, cast `((2:ℕ):ℝ) = 2`);
  `ℓ := log ‖z‖ ≥ C₀/η₀` (`(Real.le_log_iff_exp_le hpos).2` with `rexp (C₀/η₀) ≤ R ≤ ‖z‖`).
  Then `Q z - Qc z ≥ (1+η₀)·2ℓ - (2ℓ + C₀) = 2η₀ℓ - C₀ ≥ η₀ ℓ` because
  `η₀ ℓ ≥ η₀ (C₀/η₀) = C₀` (`mul_div_cancel₀`, `η₀ ≠ 0`). `nlinarith`/`linarith` after these facts.

**3.2.3 `exists_exp_neg_sub_obstacle_le`**:
`∃ B ≥ 0, ∃ n₀, ∀ n ≥ n₀, ∀ z, rexp (-(n (Q z - Qc z))) ≤ B * ((1 + ‖z‖)^3)⁻¹`.
- `η, R` from 3.2.2; `n₀ := ⌈3 / η⌉₊`; `B := 8 + (1 + R)^3` (`≥ 0`).
- For `n ≥ n₀`: `3 ≤ n η` (`Nat.le_ceil (3/η)`, `Nat.cast_le`, `div_le_iff₀ hη`).
- Write `D = Q z - Qc z ≥ 0` (3.2.1) and `s = 1 + ‖z‖ > 0`.
- *Case `‖z‖ < R`*: `rexp (-(n D)) ≤ 1` (`Real.exp_le_one_iff`, `-(n D) ≤ 0` since `n ≥ 0`,
  `D ≥ 0`), and `1 ≤ (1+R)^3 * (s^3)⁻¹` (`s^3 ≤ (1+R)^3` by `pow_le_pow_left₀`; `le_mul_inv_iff₀`
  or `one_le_div`), and `(1+R)^3 ≤ B`.
- *Case `R ≤ ‖z‖`* (`‖z‖ ≥ 1`, `ℓ = log ‖z‖ ≥ 0` by `Real.log_nonneg`):
  `n D ≥ n η ℓ ≥ 3 ℓ` (`mul_le_mul_of_nonneg_left`, then `mul_le_mul_of_nonneg_right` with
  `3 ≤ nη`, `ℓ ≥ 0`), so `rexp (-(n D)) ≤ rexp (-(3 ℓ))` (`Real.exp_le_exp`).
  `rexp (-(3 ℓ)) = (‖z‖^3)⁻¹`: `Real.exp_neg`, `Real.exp_natCast_mul 3 ℓ` (after
  `(3:ℝ) = ((3:ℕ):ℝ)`), `Real.exp_log hpos`.
  `(‖z‖^3)⁻¹ ≤ 8 * (s^3)⁻¹`: `s ≤ 2‖z‖` (as `1 ≤ ‖z‖`), so `s^3 ≤ 8 ‖z‖^3`; conclude by
  `inv_le_of_inv_le₀`-style algebra or `rw [div_le_div_iff₀]` after writing both as quotients.
  Finally `8 ≤ B`.

**3.2.4 `exists_lintegral_exp_neg_sub_obstacle_le`**:
`∃ C ≥ 0, ∃ n₀, ∀ n ≥ n₀, ∫⁻ z, ofReal (rexp (-(n (Q z - Qc z)))) ∂dA ≤ ofReal C`.
- `B, n₀` from 3.2.3; `φ z := B * (1 + ‖z‖) ^ (-(3:ℝ))`; `C := ∫ z, φ z ∂dA`.
- `φ z = B * ((1+‖z‖)^3)⁻¹`: `Real.rpow_neg (by positivity) 3`, and `(1+‖z‖)^(3:ℝ) =
  (1+‖z‖)^3` by `Real.rpow_ofNat` (or `Real.rpow_natCast` with `(3:ℝ) = ((3:ℕ):ℝ)`).
- Integrability: `integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3) h3` with
  `h3 : (Module.finrank ℝ ℂ : ℝ) < 3` (`rw [Complex.finrank_real_complex]; norm_num`), then
  `.const_mul B`, then (after `unfold dA` / `show`) `.smul_measure` with
  `(ENNReal.ofReal π)⁻¹ ≠ ⊤` (`ENNReal.inv_ne_top.2`, `ENNReal.ofReal_pos.2 Real.pi_pos`).
- `0 ≤ C`: `integral_nonneg` (`φ ≥ 0`: `mul_nonneg`, `Real.rpow_nonneg`).
- Bound: `lintegral_mono` (pointwise `ENNReal.ofReal_le_ofReal` with 3.2.3), then
  `(ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hφ0)).symm`.

### 3.3 Off-diagonal part (Lemma 5.2)

**3.3.1 `sq_le_of_offDiag_bound`** (pure real). Hypotheses: `ε > 0`, `1 ≤ n`, `0 ≤ k`,
`r := 3/(2ε) · log n / √n ≤ d`, `r ≤ t`, `k ≤ C n e^{-ε√n min d t} e^{-nΔ/2}`. Claim
`k² ≤ (C²/n) e^{-nΔ}`.
1. `X := C n e^{-ε√n min d t} e^{-nΔ/2}`; `0 ≤ k ≤ X`, so `k² ≤ X²` (`pow_le_pow_left₀ hk hkC 2`).
2. `X² = C² n² e^{-2ε√n min d t} e^{-nΔ}`: `mul_pow`, `(rexp a)^2 = rexp a * rexp a =
   rexp (a + a)` (`sq`, `← Real.exp_add`), then `ring_nf` on the exponents.
3. `min d t ≥ r` (`le_min hd ht`), `ε√n ≥ 0`, so `e^{-2ε√n min d t} ≤ e^{-2ε√n r}`.
4. `2ε√n r = 3 log n`: `√n > 0` (`Real.sqrt_pos.2`, `n ≥ 1`); `field_simp; ring`.
5. `e^{-3 log n} = (n^3)⁻¹`: `Real.exp_neg`, `Real.exp_natCast_mul`, `Real.exp_log (n > 0)`.
6. `C² n² (n³)⁻¹ = C²/n`: `field_simp; ring`. Monotonicity steps with `mul_le_mul_of_nonneg_left`
   (`C² n² ≥ 0`, `e^{-nΔ} ≥ 0`).

**3.3.2 `exists_offDiag_lintegral_le`**:
`∃ M > 0, ∃ C ≥ 0, ∃ n₀, ∀ n ≥ n₀, ∀ w ∈ L, ∫⁻ z in (ball w (M log n/√n))ᶜ, ‖K n z w‖ₑ^2 ∂dA ≤
ofReal (C/n)`.
1. `hE.offdiag_le L hL hLU` gives `C₀ ε d`, `hε : 0 < ε`, `hd : 0 < d`, `n₁`, and the bound
   `hb : ∀ n ≥ n₁, ∀ w ∈ L, ∀ z, ‖K n z w‖ ≤ C₀ n e^{-ε√n min d ‖z-w‖} e^{-n(Q z - Qc z)/2}`.
2. `M := 3/(2ε)` (`> 0` by `positivity`).
3. 3.2.4 gives `C_I ≥ 0`, `n₂`.
4. `tendsto_radius M` and `hd`: `∀ᶠ n in atTop, M log n/√n < d`
   (`(tendsto_radius M).eventually (gt_mem_nhds hd)`), `Filter.eventually_atTop` gives `n₃`.
5. `n₀ := max (max n₁ n₂) (max n₃ 1)`; `C := C₀² · C_I` (`≥ 0`).
6. Fix `n ≥ n₀`, `w ∈ L`, `r := M log n/√n`. For `z ∈ (ball w r)ᶜ`: `r ≤ ‖z - w‖`
   (`mem_ball`, `not_lt`, `dist_eq_norm`). By 3.3.1 (with `k = ‖K n z w‖`, `t = ‖z - w‖`,
   `Δ = Q z - Qc z`): `‖K n z w‖² ≤ (C₀²/n) e^{-n(Q z - Qc z)}`, hence
   `‖K n z w‖ₑ^2 ≤ ofReal (C₀²/n) * ofReal (e^{-n(Q z - Qc z)})` (§2 conversion,
   `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul (by positivity)`).
7. `calc`: `setLIntegral_mono' measurableSet_ball.compl` (pointwise bound of step 6) `≤`
   `setLIntegral_le_lintegral` `= ofReal (C₀²/n) * ∫⁻ ofReal (e^{…}) ∂dA`
   (`lintegral_const_mul' _ _ ENNReal.ofReal_ne_top`) `≤ ofReal (C₀²/n) * ofReal C_I`
   (`gcongr`) `= ofReal (C/n)` (`← ENNReal.ofReal_mul (by positivity)`, `ring`).

**`mem_cthickening_of_ne`** (proved): if `f w = 0` then `f z ≠ 0`, so `z ∈ L` and
`dist w z = dist z w < r ≤ δ` (`mem_cthickening_of_dist_le`); otherwise `w ∈ L ⊆ cthickening δ L`
(`self_subset_cthickening`).

### 3.4 Measurability and Tonelli

Let `S_r := {p : ℂ × ℂ | dist p.2 p.1 < r}`, `T_r := {p | r ≤ dist p.2 p.1}`. Both measurable:
`measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const` and `measurableSet_le`.
Key identity (pointwise, by `simp [Set.indicator, mem_ball, Function.uncurry]` or `by_cases`):
`(ball w r).indicator (F w) z = S_r.indicator (Function.uncurry F) (w, z)`, similarly with
`(ball w r)ᶜ` and `T_r` (`not_lt`).

**`measurable_setLIntegral_ball`**: rewrite `∫⁻ z in ball w r, F w z ∂dA =
∫⁻ z, S_r.indicator (uncurry F) (w, z) ∂dA` (`(lintegral_indicator measurableSet_ball _).symm`
and the key identity, under `funext`), then `Measurable.lintegral_prod_right'
(hF.indicator hS)`.

**`measurable_setLIntegral_compl_ball`**: same with `measurableSet_ball.compl` and `T_r`.

**`lintegral_setLIntegral_ball_swap`**: rewrite both sides with the indicator of `S_r`
(on the right, `w ∈ ball z r ↔ dist w z < r ↔ dist z w < r`, `dist_comm`, so the integrand is
`S_r.indicator (uncurry F) (w, z)` again), then
`lintegral_lintegral_swap ((hF.indicator hS).comp measurable_id).aemeasurable` (the function of
`(w, z)` is `S_r.indicator (uncurry F)`).

**`lintegral_setLIntegral_compl_ball_swap`**: same with `T_r`.

**`lintegral_ball_le_add`** (`H`, `E` jointly measurable; `F`, `G` arbitrary):
1. Inner: for each `w`, `setLIntegral_mono' measurableSet_ball (h w)` gives
   `∫⁻_{B} F ≤ ∫⁻_{B} (G + c H + e E)`.
2. Split the inner integral: `lintegral_add_right _ (hE_w.const_mul e)` then
   `lintegral_add_right _ (hH_w.const_mul c)`, `lintegral_const_mul c hH_w`,
   `lintegral_const_mul e hE_w`, where `hH_w : Measurable (H w ·) :=
   hH.comp (measurable_const.prodMk measurable_id)` (similarly `hE_w`). (Measurability of `G w ·`
   is never needed: `lintegral_add_right` only needs the right summand measurable.)
3. Outer: `lintegral_mono` (step 1–2 pointwise in `w`), then the same splitting with
   `(measurable_setLIntegral_ball hH r).const_mul c` and `(measurable_setLIntegral_ball hE r)
   .const_mul e`, and `lintegral_const_mul`.

### 3.5 The pair energy, the far part (Lemma 5.2)

**`pairEnergy_eq_lintegral_comm`** (proved): rename bound variables; pointwise
`‖f x - f y‖ₑ ‖K x y‖ₑ² = ‖f y - f x‖ₑ ‖K y x‖ₑ²` by `eNorm_sub_rev` and `hK.norm_symm`
(through `ofReal_norm`). No measurability, no Tonelli.

**`pairEnergy_eq_near_add_far`**: `rw [pairEnergy_eq_lintegral_comm hK]`; pointwise in `w`,
`(lintegral_add_compl _ measurableSet_ball).symm` (`∫⁻_{B} + ∫⁻_{Bᶜ} = ∫⁻`); then
`lintegral_add_left (measurable_setLIntegral_ball hF r)` with
`F w z = ‖f z - f w‖ₑ * ‖K n z w‖ₑ^2`,
`hF : Measurable (uncurry F)`: `((hf.comp measurable_snd).sub (hf.comp measurable_fst)).eNorm
.mul (((hK.measurable n).comp measurable_swap).eNorm.pow_const 2)` (note
`K n z w = (fun p => K n p.1 p.2) (Prod.swap (w, z))`; `fun_prop`/`measurability` may close it).

**`far_le`**: for `w ∈ L` the hypothesis `hoff` bounds `∫⁻_{(ball w r)ᶜ} ‖K n z w‖ₑ² dA(z)`.
1. Pointwise `‖f z - f w‖ₑ ≤ ‖f z‖ₑ + ‖f w‖ₑ` (`eNorm_sub_le`), so (`lintegral_mono`,
   `setLIntegral_mono'`, `add_mul`) the left side is
   `≤ ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, (‖f z‖ₑ ‖K n z w‖ₑ² + ‖f w‖ₑ ‖K n z w‖ₑ²)`.
2. Split inner (`lintegral_add_left`, the left summand measurable in `z`) and outer
   (`lintegral_add_left` with `measurable_setLIntegral_compl_ball`): `= T₁ + T₂`.
3. `T₂ = ∫⁻ w, ‖f w‖ₑ * ∫⁻ z in (ball w r)ᶜ, ‖K n z w‖ₑ² ∂dA` (`lintegral_const_mul'`,
   `eNorm_ne_top`). Pointwise `≤ ofReal C * ‖f w‖ₑ`: if `w ∈ L`, `gcongr` and `hoff`;
   if `w ∉ L`, `f w = 0` (`Function.notMem_support.1 (fun h => hw (hfL h))`) so both sides are
   `0`. Hence `T₂ ≤ ofReal C * ‖f‖_{dA}` (`lintegral_const_mul'`).
4. `T₁ = ∫⁻ z, ∫⁻ w in (ball z r)ᶜ, ‖f z‖ₑ ‖K n z w‖ₑ²` (`lintegral_setLIntegral_compl_ball_swap`
   with `F w z = ‖f z‖ₑ * ‖K n z w‖ₑ^2`) `= ∫⁻ z, ‖f z‖ₑ * ∫⁻ w in (ball z r)ᶜ, ‖K n w z‖ₑ²`
   (`lintegral_const_mul'`, and `‖K n z w‖ₑ = ‖K n w z‖ₑ` from `hK.norm_symm`). This is the same
   shape as `T₂` with the variables renamed, so `T₁ ≤ ofReal C * ‖f‖_{dA}`.
5. `T₁ + T₂ ≤ 2 * ofReal C * ‖f‖_{dA}` (`two_mul`, `add_mul`).

### 3.6 The near-diagonal part (Lemma 5.3)

**`ofReal_le_of_abs_sub_le`** (proved): `abs_le`, `ENNReal.ofReal_le_ofReal`,
`ENNReal.ofReal_add_le` (twice), `ENNReal.ofReal_mul` (needs `c₁, c₂ ≥ 0`; no sign conditions on
`m, e₁, e₂`).

**`near_le`** (generic in one kernel `K : ℂ → ℂ → ℂ` and in `a`; `a` measurable, `f` measurable,
pointwise hypothesis `hpt` on the strip wherever `f z ≠ f w`; no sign condition on `C₁, C₂`).
Abbreviations: `m = modelKernel a n w z`, `ρ = ‖z-w‖ + n‖z-w‖³ + 1/n`,
`τ = rexp (-(c n ‖z-w‖²)) + 1/n²`, `Δf = ‖f z - f w‖ₑ`.
0. *Signs.* `m ≥ 0` (`modelKernel` is `n² a² e^{…}`; `unfold modelKernel; positivity`),
   `ρ ≥ 0`, `τ ≥ 0` (`positivity`). Put `C₁' = max C₁ 0`, `C₂' = max C₂ 0`; then
   `C₁ (ρ m) ≤ C₁' (ρ m)` and `C₂ τ ≤ C₂' τ` (`mul_le_mul_of_nonneg_right (le_max_left _ _)`), so
   `hpt` holds with `C₁', C₂' ≥ 0`, and `ENNReal.ofReal C₁' = ENNReal.ofReal C₁` (case split
   `le_total C₁ 0`: `ENNReal.ofReal_of_nonpos` on both sides, or `max_eq_left`), same for `C₂`.
   Work with `C₁', C₂'` below and rewrite back at the end.
1. Pointwise for `z ∈ ball w r`:
   - if `f z = f w`: `Δf = 0` (`sub_self`, `eNorm_zero`), every term with factor `Δf` is `0`, both
     inequalities are `0 ≤ …` (`zero_le`) after `simp`.
   - else `hpt` (with `C₁', C₂'`, step 0) and `ofReal_le_of_abs_sub_le` (`0 ≤ C₁'`, `0 ≤ C₂'`)
     with `x = ‖K z w‖²`, `e₁ = ρ m`, `e₂ = τ`
     give `‖K z w‖ₑ² ≤ ofReal m + ofReal C₁ * ofReal (ρ m) + ofReal C₂ * ofReal τ` and
     `ofReal m ≤ ‖K z w‖ₑ² + …` (§2 conversion of `‖K z w‖ₑ ^ 2`). Multiply by `Δf`
     (`gcongr`), distribute (`mul_add`) and commute (`mul_left_comm`) to get
     `Δf ‖K‖ₑ² ≤ Δf ofReal m + ofReal C₁ (Δf ofReal (ρ m)) + ofReal C₂ (Δf ofReal τ)` and the
     symmetric one.
2. Apply `lintegral_ball_le_add` twice:
   - upper: `F = Δf ‖K‖ₑ²`, `G = Δf ofReal m` (the `gaussEnergy` integrand, verbatim:
     `‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z)`), `H = Δf ofReal (ρ m)` (the
     `gaussEnergy3` integrand, verbatim), `E = Δf ofReal τ`, `c = ofReal C₁`, `e = ofReal C₂`;
   - lower: `F = Δf ofReal m`, `G = Δf ‖K‖ₑ²`, same `H, E`.
   Then `rfl`/`unfold gaussEnergy gaussEnergy3` identifies the double integrals.
3. Measurability of `uncurry H`, `uncurry E` in `(w, z)`: `ha : Measurable a`,
   `hf : Measurable f`; `modelKernel a n w z = n^2 * a w ^ 2 * rexp (-(n * a w * ‖z - w‖^2))`;
   `fun_prop` should close `Measurable fun p : ℂ × ℂ => ‖f p.2 - f p.1‖ₑ * ENNReal.ofReal (…)`
   after `unfold modelKernel Function.uncurry` (else chain `Measurable.mul`, `.pow_const`,
   `Real.measurable_exp.comp`, `measurable_snd.sub measurable_fst |>.norm`,
   `ENNReal.measurable_ofReal.comp`). `F`, `G` need no measurability.

**`setLIntegral_ball_tail_le`**: `c > 0`, `1 ≤ n`, `r ≤ 1`:
`∫⁻ z in ball w r, ofReal (e^{-cn|z-w|²} + 1/n²) ∂dA ≤ ofReal ((1/c + 1)/n)`.
1. `ENNReal.ofReal_add` (both nonnegative) and `lintegral_add_left` (measurable) split into
   `∫⁻_{B} ofReal (e^{…}) + ∫⁻_{B} ofReal (1/n²)`.
2. First: `≤ ∫⁻ z, ofReal (e^{-(cn)|z-w|²}) ∂dA = ofReal (1/(cn))`
   (`setLIntegral_le_lintegral`, `lintegral_exp_neg_mul_norm_sub_sq` with `b = c n > 0`;
   rewrite `c * n * ‖z-w‖^2 = (c * n) * ‖z-w‖^2` is syntactic).
3. Second: `setLIntegral_const` and `dA_ball`: `ofReal (1/n²) * ofReal r ^ 2 ≤ ofReal (1/n²)`
   since `ofReal r ^ 2 ≤ 1` (`ENNReal.ofReal_le_one.2 hr`, `pow_le_one₀`).
4. `ofReal (1/(cn)) + ofReal (1/n²) = ofReal (1/(cn) + 1/n²) ≤ ofReal ((1/c + 1)/n)`:
   `ENNReal.ofReal_add` (nonneg), `ENNReal.ofReal_le_ofReal`, and
   `1/(cn) + 1/n² ≤ 1/(cn) + 1/n = (1/c + 1)/n` (`1/n² ≤ 1/n` as `n ≤ n²` for `n ≥ 1`;
   `one_div_le_one_div_of_le`, then `field_simp`/`ring`).

**`lintegral_ball_enorm_sub_mul_le`**: `k` measurable, `k (-h) = k h`,
`∀ w, ∫⁻ z in ball w r, k (z - w) ∂dA ≤ B`. Claim `∫∫_{strip} ‖f z - f w‖ₑ k (z - w) ≤
2 B ‖f‖_{dA}`.
1. Pointwise `‖f z - f w‖ₑ k(z-w) ≤ ‖f z‖ₑ k(z-w) + ‖f w‖ₑ k(z-w)` (`eNorm_sub_le`, `add_mul`);
   `lintegral_mono`/`setLIntegral_mono'`.
2. Split inner and outer (`lintegral_add_left`, `measurable_setLIntegral_ball`; measurability
   of `(w, z) ↦ ‖f z‖ₑ * k (z - w)`: `(hf.comp measurable_snd).eNorm.mul (hk.comp
   (measurable_snd.sub measurable_fst))`).
3. Second term: `∫⁻ w, ∫⁻ z in ball w r, ‖f w‖ₑ * k (z - w) = ∫⁻ w, ‖f w‖ₑ * ∫⁻ z in ball w r,
   k (z - w)` (`lintegral_const_mul' _ _ eNorm_ne_top` inside). Pointwise
   `‖f w‖ₑ * (…) ≤ B * ‖f w‖ₑ` (`hB w`, `gcongr`, `mul_comm`); then `lintegral_mono` and
   `lintegral_const_mul B hf.eNorm` (the measurable version: `B` may be `⊤`, so do **not** use
   `lintegral_const_mul'`). Result `≤ B * ‖f‖_{dA}`.
4. First term: `lintegral_setLIntegral_ball_swap` → `∫⁻ z, ∫⁻ w in ball z r, ‖f z‖ₑ k (z - w)`
   `= ∫⁻ z, ‖f z‖ₑ * ∫⁻ w in ball z r, k (w - z)` (`lintegral_const_mul'`; `k (z - w) =
   k (-(w - z)) = k (w - z)` by `neg_sub` and `hk_neg`) `≤ B ‖f‖_{dA}` as in step 3.
5. Sum: `two_mul`, `add_mul`.

### 3.7 Reduction to a measurable `f`

**`exists_measurable_ae_eq`**: `g := L.indicator (hf.mk f)`.
- `Measurable g`: `hf.stronglyMeasurable_mk.measurable.indicator hL`.
- `support g ⊆ L`: `Set.support_indicator_subset`.
- `f =ᵐ g`: `f = L.indicator f` (`(Set.indicator_eq_self.2 hfL).symm`; `Set.indicator_eq_self :
  s.indicator f = f ↔ support f ⊆ s` is the additive form of `Set.mulIndicator_eq_self` in
  `Mathlib/Algebra/Notation/Indicator.lean`), and
  `L.indicator f =ᵐ L.indicator (hf.mk f)` by `hf.ae_eq_mk.indicator`
  (`Filter.EventuallyEq.indicator`).

**`pairEnergy_congr_ae`**: `h' : ∀ᵐ x ∂dA, f x = g x` from `h` via
`(Measure.ae_ennreal_smul_measure_iff hc).2 h` with `hc : (ENNReal.ofReal π)⁻¹ ≠ 0`
(`ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top`) after `unfold dA` / `show`. Then
`lintegral_congr_ae` on the outer integral: for `z` with `f z = g z`, the inner integrals agree
by `lintegral_congr_ae (h'.mono fun w hw => by rw [hz, hw])`.

**`lintegral_ball_congr_ae`**: same, with the inner a.e. statement transported to
`dA.restrict (ball w r)` by `ae_restrict_of_ae`.

**`gaussEnergy_congr_ae`, `gaussEnergy3_congr_ae`** (proved from the previous one, by
definitional unfolding).

### 3.8 Assembly

**`assemble_upper`**: from `P ≤ N + F`,
`N ≤ G + ofReal C₁ G3 + ofReal C₂ D`, `D ≤ 2 ofReal (C₄/n) (π⁻¹ I)`,
`F ≤ 2 ofReal (C₃/n) (π⁻¹ I)` and `C₁ ≤ C`, `2C₂C₄ + 2C₃ ≤ C`, `C₂, C₃, C₄ ≥ 0`:
1. `π⁻¹ I ≤ I` (`inv_ofReal_pi_le_one`, `mul_le_of_le_one_left`).
2. `ofReal C₂ * D ≤ ofReal C₂ * (2 ofReal (C₄/n) I) = ofReal (2 C₂ C₄ / n) * I`
   (`ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `mul_comm`, `ring_nf` on reals inside `ofReal`;
   all factors nonnegative).
3. `F ≤ ofReal (2 C₃ / n) * I`.
4. `ofReal (2C₂C₄/n) + ofReal (2C₃/n) = ofReal ((2C₂C₄ + 2C₃)/n) ≤ ofReal (C/n)`
   (`← ENNReal.ofReal_add` with nonnegativity, `ENNReal.ofReal_le_ofReal`,
   `div_le_div_of_nonneg_right hC (Nat.cast_nonneg n)`).
5. `ofReal C₁ ≤ ofReal C`; combine with `add_le_add`, `gcongr`, `add_mul`,
   `add_assoc`. (`calc` is clearest.)

**`assemble_lower`**: analogous, with `N ≤ P`. Case split `le_or_gt 0 C₂`:
if `C₂ < 0`, `ENNReal.ofReal_of_nonpos` makes the `D` term `0`; if `0 ≤ C₂`,
`ofReal C₂ * D ≤ ofReal (2 C₂ C₄/n) * I ≤ ofReal (C/n) * I` (`ENNReal.ofReal_mul` with
`0 ≤ C₂`; no sign condition on `C₄` is needed since `ofReal` is monotone).

**`exists_pairEnergy_gaussEnergy_of_measurable`**:
1. `hL.exists_cthickening_subset_open hQ.isOpen hLU` → `δ > 0`, `hδ : cthickening δ L ⊆ U`.
   `L₁ := cthickening δ L`; `hL₁ : IsCompact L₁ := hL.cthickening`;
   `hLL₁ : L ⊆ L₁ := self_subset_cthickening L`.
2. `exists_offDiag_lintegral_le hQ hE hL hLU` → `M > 0`, `C₃ ≥ 0`, `n₁` (far part on `L`).
3. `norm_sq_sub_modelKernel_le hQ hE hL₁ hδ M` (M04a) → `C₀`, `c > 0`, `n₂`, `hnear`.
   Put `C₁ := max C₀ 0` (used both as the relative and the additive constant; `0 ≤ C₁` is
   needed by `assemble_upper`). Rewriting `hnear` into the shape of `near_le`'s `hpt`:
   `C₀ ρ m + C₀ e^{-cn|h|²} + C₀/n² ≤ C₁ (ρ m) + C₁ (e^{-cn|h|²} + 1/n²)` since `ρ m ≥ 0`
   (`modelKernel` is `n² a² e^{…} ≥ 0`: `positivity`), `e^{…} ≥ 0`, `1/n² ≥ 0`
   and `C₀ ≤ C₁` (`mul_le_mul_of_nonneg_right`, `div_le_div_of_nonneg_right`; note
   `C₀ * ρ * m = C₀ * (ρ * m)` by `mul_assoc`).
4. `tendsto_radius M` → `n₃` with `M log n/√n < min δ 1` for `n ≥ n₃`
   (`gt_mem_nhds (lt_min hδpos one_pos)`).
5. `n₀ := max (max n₁ n₂) (max n₃ 1)`;
   `C := max C₁ (2 * C₁ * (1/c + 1) + 2 * C₃)`.
6. Fix `n ≥ n₀`, `f` measurable with `support f ⊆ L`; `r := M log n/√n`, `hrδ : r < δ`,
   `r < 1`, `1 ≤ n` (no lower bound on `r` is needed).
7. Pointwise hypothesis of `near_le` for `K n`, `a = qLap Q` (`ha := (continuous_qLap
   hQ.contDiff).measurable`): let `z ∈ ball w r` (`dist z w < r`, i.e. `‖z - w‖ < r` by
   `mem_ball`, `dist_eq_norm`) with `f z ≠ f w`. Then `w ∈ L₁` by
   `mem_cthickening_of_ne hfL hrδ.le hz hne` (proved helper). Apply step 3 with `‖z - w‖ ≤ r`.
8. Upper bound: `pairEnergy_eq_near_add_far hK n hf r` (`P = N + F`, use `le_of_eq`);
   `N` bound: `(near_le … ).1`; `D` bound: `lintegral_ball_enorm_sub_mul_le hf hk hk_neg r
   (B := ofReal ((1/c + 1)/n)) (fun w => setLIntegral_ball_tail_le hc hn hr1 w)` with
   `k h := ofReal (rexp (-(c * n * ‖h‖^2)) + 1/n^2)` (symmetric by `norm_neg`; measurable by
   `fun_prop`/`Measurable.ennreal_ofReal`), then `lintegral_dA` to write `‖f‖_{dA} = π⁻¹ ‖f‖₁`
   (the `k (z - w)` form is syntactically the integrand of `near_le`). `F` bound: `far_le hK hf
   hfL (C := C₃ / n)` with the off-diagonal hypothesis from step 2, then `lintegral_dA`.
   Conclude with `assemble_upper` (`C₂ := C₁`, `C₄ := 1/c + 1`).
9. Lower bound: `N ≤ P` from step 8's equality (`le_add_right le_rfl` after rewriting);
   `(near_le …).2`; `assemble_lower`.

**`exists_pairEnergy_gaussEnergy`** (pinned; proved from the previous lemma): take the measurable
representative `g` (§3.7) and rewrite all four quantities with `pairEnergy_congr_ae`,
`gaussEnergy_congr_ae`, `gaussEnergy3_congr_ae` and `lintegral_congr_ae`. `Integrable f` is used
only through `hf.aestronglyMeasurable`.

---------------------------------------------------------------------------------------------------

## 4. Lean statements

(Verbatim copy of `CountingStatistics/Reduction.lean`, proofs elided.)

```lean
open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

namespace Reduction

/-! ### Generalities -/

/-- `dA = π⁻¹ • volume` is s-finite (used for Tonelli; a local instance in this file). -/
theorem sFinite_dA : SFinite dA := …

attribute [local instance] sFinite_dA

/-- `dA(B(w, r)) = r²` (for `r < 0` both sides are `0`). -/
theorem dA_ball (w : ℂ) (r : ℝ) : dA (ball w r) = ENNReal.ofReal r ^ 2 := …

/-- Lebesgue integrals with respect to `dA` are `π⁻¹` times those with respect to `volume`. -/
theorem lintegral_dA (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z, g z := …

/-- `π⁻¹ ≤ 1` in `ℝ≥0∞`. -/
theorem inv_ofReal_pi_le_one : (ENNReal.ofReal π)⁻¹ ≤ 1 := …

/-- The quarter Laplacian of a `C²` function is continuous. -/
theorem continuous_qLap {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q) : Continuous (qLap Q) := …

/-- `r_n = M log n / √n → 0`. -/
theorem tendsto_radius (M : ℝ) :
    Tendsto (fun n : ℕ => M * Real.log n / √n) atTop (𝓝 0) := …

/-- The Gaussian integral `∫ e^{-b|z-w|²} dA(z) = 1/b` (`dA = dx dy / π`). -/
theorem lintegral_exp_neg_mul_norm_sub_sq {b : ℝ} (hb : 0 < b) (w : ℂ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(b * ‖z - w‖ ^ 2))) ∂dA = ENNReal.ofReal (1 / b) := …

/-! ### The tail integral `∫ e^{-n(Q - Q̌)} dA` (proof of Lemma 5.2) -/

/-- `Q̌ ≤ Q`. -/
theorem sub_obstacle_nonneg {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U) (z : ℂ) :
    0 ≤ Q z - Qc z := …

/-- Growth of `Q - Q̌` (from (2) and `Q̌ = log |z|² + O(1)`):
`Q - Q̌ ≥ η log |z|` for `|z| ≥ R`. -/
theorem exists_log_le_sub_obstacle {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U) :
    ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → η * Real.log ‖z‖ ≤ Q z - Qc z := …

/-- An integrable majorant of `e^{-n(Q - Q̌)}`, uniform in `n ≥ n₀`. -/
theorem exists_exp_neg_sub_obstacle_le {Q Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z : ℂ,
      Real.exp (-(n * (Q z - Qc z))) ≤ B * ((1 + ‖z‖) ^ 3)⁻¹ := …

/-- `∫ e^{-n(Q - Q̌)} dA ≤ C` for `n ≥ n₀` (proof of Lemma 5.2, p. 22). -/
theorem exists_lintegral_exp_neg_sub_obstacle_le {Q Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(n * (Q z - Qc z)))) ∂dA ≤ ENNReal.ofReal C := …

/-! ### The off-diagonal part (Lemma 5.2) -/

/-- The pointwise consequence of (17) off the diagonal, for `M = 3/(2ε)`:
if `r_n ≤ d` and `r_n ≤ t = |z - w|`, then `|K_n(z,w)|² ≤ C² n⁻¹ e^{-n(Q - Q̌)(z)}`. -/
theorem sq_le_of_offDiag_bound {k C ε d t Δ : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 1 ≤ n)
    (hk : 0 ≤ k) (hd : 3 / (2 * ε) * Real.log n / √n ≤ d)
    (ht : 3 / (2 * ε) * Real.log n / √n ≤ t)
    (hkC : k ≤ C * n * Real.exp (-(ε * √n * min d t)) * Real.exp (-(n * Δ) / 2)) :
    k ^ 2 ≤ C ^ 2 / n * Real.exp (-(n * Δ)) := …

/-- Lemma 5.2, kernel part: `∫_{|z-w| ≥ r_n} |K_n(z,w)|² dA(z) ≤ C / n` for `w ∈ L`,
`n ≥ n₀`, with `r_n = M log n / √n`, `M = 3/(2ε)`. -/
theorem exists_offDiag_lintegral_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L,
      ∫⁻ z in (ball w (M * Real.log n / √n))ᶜ, ‖K n z w‖ₑ ^ 2 ∂dA ≤ ENNReal.ofReal (C / n) := …

/-- If `f(z) ≠ f(w)`, `|z - w| < r ≤ δ` and `support f ⊆ L`, then `w ∈ cthickening δ L`: one of
`z, w` lies in `L`. -/
theorem mem_cthickening_of_ne {f : ℂ → ℝ} {L : Set ℂ} (hfL : Function.support f ⊆ L)
    {δ r : ℝ} (hr : r ≤ δ) {w z : ℂ} (hz : z ∈ ball w r) (hne : f z ≠ f w) :
    w ∈ cthickening δ L := …

/-! ### Measurability and Tonelli -/

/-- `w ↦ ∫_{B(w,r)} F(w, z) dA(z)` is measurable for jointly measurable `F`. -/
theorem measurable_setLIntegral_ball {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable fun w => ∫⁻ z in ball w r, F w z ∂dA := …

/-- `w ↦ ∫_{B(w,r)ᶜ} F(w, z) dA(z)` is measurable for jointly measurable `F`. -/
theorem measurable_setLIntegral_compl_ball {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable fun w => ∫⁻ z in (ball w r)ᶜ, F w z ∂dA := …

/-- Tonelli on the strip `{|z - w| < r}`. -/
theorem lintegral_setLIntegral_ball_swap {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    ∫⁻ w, ∫⁻ z in ball w r, F w z ∂dA ∂dA = ∫⁻ z, ∫⁻ w in ball z r, F w z ∂dA ∂dA := …

/-- Tonelli on the complement `{|z - w| ≥ r}` of the strip. -/
theorem lintegral_setLIntegral_compl_ball_swap {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, F w z ∂dA ∂dA = ∫⁻ z, ∫⁻ w in (ball z r)ᶜ, F w z ∂dA ∂dA := …

/-- Integrating a pointwise inequality `F ≤ G + c H + e E` over the strip `|z - w| < r`
(`H`, `E` jointly measurable; `F`, `G` arbitrary). -/
theorem lintegral_ball_le_add {F G H E : ℂ → ℂ → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    (hE : Measurable (Function.uncurry E)) (c e : ℝ≥0∞) {r : ℝ}
    (h : ∀ w z, z ∈ ball w r → F w z ≤ G w z + c * H w z + e * E w z) :
    ∫⁻ w, ∫⁻ z in ball w r, F w z ∂dA ∂dA ≤
      ∫⁻ w, ∫⁻ z in ball w r, G w z ∂dA ∂dA + c * ∫⁻ w, ∫⁻ z in ball w r, H w z ∂dA ∂dA +
        e * ∫⁻ w, ∫⁻ z in ball w r, E w z ∂dA ∂dA := …

/-! ### The pair energy: splitting and the far part (Lemma 5.2) -/

/-- The pair energy with `w` as the outer variable (renaming the variables and using the
symmetry `|K(z,w)| = |K(w,z)|`; no Tonelli, no measurability needed). -/
theorem pairEnergy_eq_lintegral_comm {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) (f : ℂ → ℝ) :
    pairEnergy (K n) f = ∫⁻ w, ∫⁻ z, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA := …

/-- The pair energy splits into the near-diagonal part `|z - w| < r` and the rest. -/
theorem pairEnergy_eq_near_add_far {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {f : ℂ → ℝ} (hf : Measurable f) (r : ℝ) :
    pairEnergy (K n) f =
      ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA +
        ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA := …

/-- Lemma 5.2: the part `|z - w| ≥ r` of the pair energy is `≤ 2 C ∫ |f| dA` when
`∫_{|z-w| ≥ r} |K(z,w)|² dA(z) ≤ C` for `w ∈ L ⊇ support f`. -/
theorem far_le {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) {n : ℕ} {f : ℂ → ℝ}
    (hf : Measurable f) {L : Set ℂ} (hfL : Function.support f ⊆ L) {r C : ℝ}
    (hoff : ∀ w ∈ L, ∫⁻ z in (ball w r)ᶜ, ‖K n z w‖ₑ ^ 2 ∂dA ≤ ENNReal.ofReal C) :
    ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA ≤
      2 * ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂dA := …

/-! ### The near-diagonal part (Lemma 5.3) -/

/-- A two-sided real estimate `|x - m| ≤ c₁ e₁ + c₂ e₂` in `ℝ≥0∞` form. -/
theorem ofReal_le_of_abs_sub_le {x m c₁ e₁ c₂ e₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : |x - m| ≤ c₁ * e₁ + c₂ * e₂) :
    ENNReal.ofReal x ≤ ENNReal.ofReal m + ENNReal.ofReal c₁ * ENNReal.ofReal e₁ +
        ENNReal.ofReal c₂ * ENNReal.ofReal e₂ ∧
      ENNReal.ofReal m ≤ ENNReal.ofReal x + ENNReal.ofReal c₁ * ENNReal.ofReal e₁ +
        ENNReal.ofReal c₂ * ENNReal.ofReal e₂ := …

/-- Lemma 5.3, integrated: a pointwise two-sided comparison of `|K(z,w)|²` with the model
kernel on the strip `|z - w| < r` (wherever `f(z) ≠ f(w)`), with relative error
`|z-w| + n|z-w|³ + 1/n` and additive error `C₂ (e^{-cn|z-w|²} + n⁻²)`, gives the two-sided
comparison of the near-diagonal pair energy with the Gaussian energy. -/
theorem near_le {K : ℂ → ℂ → ℂ} {a : ℂ → ℝ} (ha : Measurable a) {n : ℕ} {r C₁ C₂ c : ℝ}
    {f : ℂ → ℝ} (hf : Measurable f)
    (hpt : ∀ w z, z ∈ ball w r → f z ≠ f w →
      |‖K z w‖ ^ 2 - modelKernel a n w z| ≤
        C₁ * ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z) +
          C₂ * (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2)) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ∂dA ∂dA ≤
        gaussEnergy a n r f + ENNReal.ofReal C₁ * gaussEnergy3 a n r f +
          ENNReal.ofReal C₂ * ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ *
            ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) ∂dA ∂dA ∧
      gaussEnergy a n r f ≤
        ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ∂dA ∂dA +
          ENNReal.ofReal C₁ * gaussEnergy3 a n r f +
            ENNReal.ofReal C₂ * ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ *
              ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) ∂dA ∂dA := …

/-- The additive error of `norm_sq_sub_modelKernel_le` integrated over a ball of radius
`r ≤ 1`: `∫_{B(w,r)} (e^{-cn|z-w|²} + n⁻²) dA(z) ≤ (1/c + 1)/n` for `n ≥ 1`. -/
theorem setLIntegral_ball_tail_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ≤ 1) (w : ℂ) :
    ∫⁻ z in ball w r, ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) ∂dA ≤
      ENNReal.ofReal ((1 / c + 1) / n) := …

/-- For a symmetric kernel `k(z - w)` whose integral over the balls `B(w, r)` is at most `B`,
`∫∫_{|z-w|<r} |f(z) - f(w)| k(z - w) dA dA ≤ 2 B ∫ |f| dA`. -/
theorem lintegral_ball_enorm_sub_mul_le {f : ℂ → ℝ} (hf : Measurable f) {k : ℂ → ℝ≥0∞}
    (hk : Measurable k) (hk_neg : ∀ h, k (-h) = k h) (r : ℝ) {B : ℝ≥0∞}
    (hB : ∀ w, ∫⁻ z in ball w r, k (z - w) ∂dA ≤ B) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * k (z - w) ∂dA ∂dA ≤
      2 * B * ∫⁻ z, ‖f z‖ₑ ∂dA := …

/-! ### Reduction to a measurable `f` -/

/-- An a.e.-strongly measurable `f` supported in a measurable `L` agrees a.e. with a measurable
function supported in `L`. -/
theorem exists_measurable_ae_eq {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume) {L : Set ℂ}
    (hL : MeasurableSet L) (hfL : Function.support f ⊆ L) :
    ∃ g : ℂ → ℝ, Measurable g ∧ Function.support g ⊆ L ∧ f =ᵐ[volume] g := …

/-- The pair energy only depends on the a.e.-class of `f`. -/
theorem pairEnergy_congr_ae (K : ℂ → ℂ → ℂ) {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    pairEnergy K f = pairEnergy K g := …

/-- Energies over the strip `|z - w| < r` only depend on the a.e.-class of `f`. -/
theorem lintegral_ball_congr_ae (k : ℂ → ℂ → ℝ≥0∞) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * k w z ∂dA ∂dA =
      ∫⁻ w, ∫⁻ z in ball w r, ‖g z - g w‖ₑ * k w z ∂dA ∂dA := …

/-- The Gaussian energy only depends on the a.e.-class of `f`. -/
theorem gaussEnergy_congr_ae (a : ℂ → ℝ) (n : ℕ) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) : gaussEnergy a n r f = gaussEnergy a n r g := …

/-- The weighted Gaussian energy only depends on the a.e.-class of `f`. -/
theorem gaussEnergy3_congr_ae (a : ℂ → ℝ) (n : ℕ) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) : gaussEnergy3 a n r f = gaussEnergy3 a n r g := …

/-! ### Assembly -/

/-- `ℝ≥0∞` bookkeeping for the upper bound. -/
theorem assemble_upper {P N F G G3 D I : ℝ≥0∞} {n : ℕ} {C₁ C₂ C₃ C₄ C : ℝ} (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₁C : C₁ ≤ C) (hC : 2 * C₂ * C₄ + 2 * C₃ ≤ C)
    (hP : P ≤ N + F) (hN : N ≤ G + ENNReal.ofReal C₁ * G3 + ENNReal.ofReal C₂ * D)
    (hD : D ≤ 2 * ENNReal.ofReal (C₄ / n) * ((ENNReal.ofReal π)⁻¹ * I))
    (hF : F ≤ 2 * ENNReal.ofReal (C₃ / n) * ((ENNReal.ofReal π)⁻¹ * I)) :
    P ≤ G + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * I := …

/-- `ℝ≥0∞` bookkeeping for the lower bound. -/
theorem assemble_lower {P N G G3 D I : ℝ≥0∞} {n : ℕ} {C₁ C₂ C₄ C : ℝ} (hC₁C : C₁ ≤ C)
    (hC : 2 * C₂ * C₄ ≤ C) (hNP : N ≤ P)
    (hG : G ≤ N + ENNReal.ofReal C₁ * G3 + ENNReal.ofReal C₂ * D)
    (hD : D ≤ 2 * ENNReal.ofReal (C₄ / n) * ((ENNReal.ofReal π)⁻¹ * I)) :
    G ≤ P + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * I := …

/-- `exists_pairEnergy_gaussEnergy` for measurable `f` (Lemmas 5.2 and 5.3). -/
theorem exists_pairEnergy_gaussEnergy_of_measurable {Q Qc : ℂ → ℝ} {U : Set ℂ}
    {K : ℕ → ℂ → ℂ → ℂ} (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K)
    (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Measurable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤ gaussEnergy (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ ∧
        gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤ pairEnergy (K n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ := …

end Reduction

/-- **Lemmas 5.2 and 5.3** (pp. 21–23), in the form used in Section 5: for `f ∈ L¹` supported
in a compact subset `L` of the bulk, with `r_n = M log n / √n`, the pair energy
`∫∫ |f(z) - f(w)| |K_n(z,w)|² dA dA` and the Gaussian energy
`∫∫_{|z-w|<r_n} |f(z) - f(w)| n² ΔQ(w)² e^{-nΔQ(w)|z-w|²} dA dA` differ by at most
`C · gaussEnergy3 + (C/n) ‖f‖₁`, where `gaussEnergy3` carries the relative error
`|z-w| + n|z-w|³ + 1/n` (the term `|z-w|` is missing in (21), NOTEBOOK N-12).  The additive
error needs no smoothness of `f` (compare the proof of Lemma 5.3), and `n ≥ n₀` (N-11). -/
theorem exists_pairEnergy_gaussEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤ gaussEnergy (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ ∧
        gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤ pairEnergy (K n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ := …

end CS
```

---------------------------------------------------------------------------------------------------

## 5. NOTEBOOK candidates (pp. 10–12, 21–23; all checked against the PDF)

**NC-1 (= NOTEBOOK N-12; error, the main finding of this module; now recorded). p. 12, (21), second line.** Printed:
`B_n^{(w)}(z) = (n²|B₀(w, z̄)|² + O(n))/(nΔQ(w) + O(1)) e^{-nΔQ(w)|z-w|² + O(n|z-w|³)} + O(n⁻²)
= (1 + O(n|z-w|³) + O(n⁻¹)) nΔQ(w) e^{-nΔQ(w)|z-w|²} + O(n⁻²)`, uniformly for `w ∈ K`,
`|z - w| = O(log n/√n)`. The first line is correct, but the second line is not:
`|B₀(w, z̄)|² = ΔQ(w)² (1 + 2 Re(∂ΔQ(w)(z - w))/ΔQ(w) + O(|z - w|²))`, and the first-order term
is `O(|z - w|)`, not `O(n|z - w|³ + 1/n)` (take `|z - w| = n^{-3/4}`: `n^{-3/4}` versus `n^{-5/4} +
n^{-1}`). Correct: relative error `O(|z - w|) + O(n|z-w|³) + O(1/n)`.
*Evidence.* Exact kernel for `Q = |z|⁴` (radial, so `p_j = z^j/√h_j`,
`h_j = ½ n^{-(j+1)/2} Γ((j+1)/2)`), bulk point `w = 1/2` (droplet radius `2^{-1/4}`,
`ΔQ(w) = 1`, `∂ΔQ(w) = 2`), `t = n^{-3/4}`, mpmath with 40 digits:
`[B(w+t) - B(w-t)] / (g·(nt³ + 1/n))` with `g = nΔQ e^{-nΔQ t²}` equals 18.3, 37.6, 56.1 for
`n = 100, 1000, 4000`. It grows like `n^{1/4}`, matching the prediction `8t/(nt³+1/n)`
(19.2, 38.2, 56.5). Controls: Ginibre gives a relative error of about `1e-27`. For `|z|⁴` with
`h = ±it` the error is `≈ 4t² ≤ nt³ + 1/n`, because the linear term `4 Re h` vanishes there. The
closed form `|B₀(w+h, w̄)|²/ΔQ(w)² = |1 + h/w|²` holds for `|z|⁴`.
*Source.* AHM (Ameur–Hedenmalm–Makarov, CPAM 2010, arXiv 0807.0369 v4) (7.5), p. 25, §7.2:
`B_n^{⟨z₀⟩}(z) = (n²|b₀(z₀, z̄)|² + O(n))/(nΔQ(z₀) + O(1)) · e^{-nΔQ(z₀)|z-z₀|² + O(log³ n/√n)}
+ O(n⁻²)` on `D(z₀; δ_n)`, `δ_n = ε log n/√n`. This keeps `|b₀|²` and agrees with the first line
of (21). The paper's "refinement" of the exponent error to `O(n|z-w|³)` follows from AHM (7.2)–(7.3)
(`|R(z₀, z)| ≤ C|z - z₀|³`). The second line of (21) is the authors' simplification and is not
in AHM.
*Consequence.* None for the results: in the rescaled variables of Lemma 5.3 the new term is
`O(|z|/√n)`, of the same order as `O(|z|³/√n)`, and `∫|h| · n²a²e^{-na|h|²} dA(h) = O(n^{-1/2})`.
The formalization uses the relative weight `|z-w| + n|z-w|³ + 1/n` (`gaussEnergy3`, M04a).

**NC-2 (part of NOTEBOOK N-11; proof gap). p. 21–22, Lemma 5.2: "uniformly for n = 1, 2, …".** The proof works
only for `n ≥ n₀`, in two places. First, "for n big enough" the integral over `Ω^c × B(w, δ_n)`
vanishes, which needs `δ_n < d_K/2`. Second, `∫_{|z|≥R} e^{-n(Q-Q̌)/2} dA ≤ ∫ |z|^{-nC_Q/2} dA` is
finite only for `n C_Q/2 > 2`. The statement for all `n ≥ 1` is still true, with a larger
constant: for each fixed `n`, the left side minus the near-diagonal integral is at most
`∫∫ |f(z) - f(w)| |K_n|² ≤ 2∫ |f(w)| K_n(w,w) dA(w) ≤ 2Cn ‖f‖_{L¹(dA)}`, by symmetry, the
reproducing property and (18). So finitely many `n` cost a constant. This is a gap, not an error.
The formalization states `n ≥ n₀`. (At `n = 1`, `δ_1 = 0`.)

**NC-3 (part of NOTEBOOK N-11; unclear step / simplification). p. 22, proof of Lemma 5.2, the bound for
`∫_{B(w,δ_n)^c} B_n^{(w)} dA`.** Printed:
`∫_{B(w,δ_n)^c} B_n^{(w)}(z) dA(z) ≤ Cn ∫_{B(w,δ_n)^c} e^{-ε√n δ_n} e^{-n(Q(z)-Q̌(z))/2} dA(z)`.
`B_n^{(w)} = |K_n|²/K_n(w,w)` is quadratic in `K_n`, but the bound is (17) for `|K_n|` itself.
Squaring (17) gives `|K_n|² ≤ C²n² e^{-2ε√n min(d,|z-w|)} e^{-n(Q-Q̌)}`, and dividing by
`K_n(w,w)` needs the lower bound `K_n(w,w) ≥ cn` on `K`, which follows from (16) but is not
mentioned. The printed bound is still true: it follows from the squared one because
`e^{-n(Q-Q̌)} ≤ e^{-n(Q-Q̌)/2}`, `e^{-2ε√nδ_n} ≤ e^{-ε√nδ_n}` and `K_n(w,w) ≥ cn`. It is just
weaker than needed. *Simplification:* the Berezin kernel is unnecessary here. Directly,
`∫_{|z-w|≥δ_n} |K_n(z,w)|² dA(z) ≤ C²n^{2-2εδ} ∫ e^{-n(Q-Q̌)} dA` for `δ_n ≤ d`. So
`δ = 3/(2ε)` already gives `O(n^{-1}) ‖f‖₁`, with no (16) and no (18). The printed exponent
`n^{2-εδ}` with `δ > 3/(2ε)` is only `o(√n)`, which suffices for Proposition 5.1 after division
by `√n`.

**NC-4 (minor clarification). p. 22, last paragraph of the proof of Lemma 5.2.** "`Q(z+w) -
Q̌(z+w) ≥ C_Q log|z|` for all `|z| ≥ R` and `w ∈ K`". This follows from (2) and
`Q̌ = log|z|² + O(1)`, and gives `Q - Q̌ ≥ η log|z|² - C` for large `|z|`. The additive constant
needs `R` large (`R ≥ e^{C/η}`) to be absorbed. The shift by `w` is unnecessary: the bound on
`|K_n(z,w)|²` in terms of `Q(z) - Q̌(z)` is integrated in `z` directly. Since `Q - Q̌ ≥ 0`,
`n ↦ ∫ e^{-n(Q-Q̌)} dA` is nonincreasing, so finiteness for one `n₀` gives the uniform bound.

**NC-5 (part of NOTEBOOK N-22; wrong cross-reference). p. 23, proof of Lemma 5.3.** "The second estimate was proved in
the previous lemma" refers to `∫_ℂ |f(w+z) - f(w)| dA(w) ≤ C ‖∇f‖_{L¹} |z|`. The previous lemma
is Lemma 5.2, which contains no such estimate. The estimate is elementary
(`f(w+z) - f(w) = ∫₀¹ ∇f(w+tz)·z dt`, then Fubini) and is used again in the proofs of
Lemmas 5.6/5.9 (cf. README (B7)).

**NC-6 (new; simplification). p. 23, proof of Lemma 5.3, the `O(n⁻³)` term.** No smoothness of `f` is
needed. With `K_n(w,w) ≤ Cn` and `|f(w + z/√(nΔQ)) - f(w)| ≤ |f(w + …)| + |f(w)|`, the term is
`≤ Cn · n⁻³ · 2 (max ΔQ) (δ log n)² ‖f‖_{L¹(dA)} = O(n⁻² log² n) ‖f‖₁`. In the original variables
the additive error of `|K_n|² = K_n(w,w) B_n^{(w)}` is `K_n(w,w) · O(n⁻²) = O(n⁻¹)`, and
`C n⁻¹ ∫∫_{|z-w|<δ_n} (|f(z)| + |f(w)|) dA dA = O(n⁻¹ δ_n²) ‖f‖₁ = O(n⁻² log² n) ‖f‖₁`. So the additive error of
Lemma 5.3 holds for every `f ∈ L¹`, which is what the formalization proves.

**NC-7 (= NOTEBOOK N-22; unclear step). p. 22, statement of Lemma 5.3: `(1 + O(1/√n))` "where the implied
constant is independent of f".** The proof gives the relative error inside the integral,
`e^{-|z|²}(1 + O(|z|³/√n) + O(1/n))`, with `|z|` up to `δ_n√(nΔQ(w)) ≍ log n`. Pulled out
uniformly this is only `1 + O(log³ n/√n)`. The claimed `O(1/√n)`, uniformly in `f`, needs an
argument that the paper does not give. For smooth `f`, Gaussian moments (Lemma 5.4/5.6) give it
with constants depending on `∇f`. The formalization keeps the weighted energy (`gaussEnergy3`)
separate and bounds it in M05/M06. With NC-1 the weight also contains `|z|/√n`, which is of the
same order.

**NC-8 (clarification). p. 21, Lemma 5.2: `‖f‖_{L¹} O(n^{2-εδ})`.** `‖f‖_{L¹}` is the `dx dy`
norm (p. 21), while `dA = dx dy/π`, so `∫ |f| dA = ‖f‖_{L¹}/π`. The constant absorbs the `π`.
The formalization uses `∫⁻ ‖f‖ₑ` with respect to `volume`, as in the pinned statement.

Also relevant: NOTEBOOK N-19 ((18) is not a consequence of (17); M04 does not use (18) at all).
(No issue found in (17) as used here. The formalization replaces `d_K` by some `d > 0`, which is
the coordinator's choice, recorded in `Defs.lean`.)

---------------------------------------------------------------------------------------------------

## 6. Requests

- **R-1 (coordinator, shared helpers).** These general facts are in `CS.Reduction` to avoid name
  clashes with parallel modules. Consider moving them to `GaussEnergy.lean` (or a small shared
  file) as public lemmas/instances: `sFinite_dA` (as an instance; `SigmaFinite dA` is not found by
  `infer_instance` even after `unfold dA`), `Measure.IsAddRightInvariant dA` (from
  `isAddRightInvariant_smul`), `dA_ball`, `lintegral_dA`, `continuous_qLap`, `tendsto_radius`.
- **R-2 (M03).** `lintegral_norm_rpow_mul_exp_dA` at `k = 0` is used once
  (`lintegral_exp_neg_mul_norm_sub_sq`). A Mathlib fallback is given in §3.1.
- **R-3 (M04a).** Only `norm_sq_sub_modelKernel_le` is used, with `L₁ = cthickening δ L` and the
  `M` from `exists_offDiag_lintegral_le`. Its constants `C` may be negative; M04 takes `max C 0`.
- **R-4 (imports).** `Reduction.lean` uses nothing from `Kernel.lean` (M01). The import
  `CountingStatistics.Kernel` can be dropped if M06 imports `Kernel` directly. Left unchanged.

## Review rv1 (applied by the coordinator)

`reviews/rv1_M04.md`: verdict *minor fixes*, no blocker. For implementers:
- F2: in §3.8 write `rw [lintegral_dA (fun z => ‖f z‖ₑ)] at hD` (a bare `rw` hits the wrong integral).
- F3: the instance is `Measure.IsAddRightInvariant dA`.
- F4: in `pairEnergy_congr_ae` use `simp only [hz, hw]`, not `rw [hz, hw]`.
- F5: `fun_prop` does not prove the joint measurability involving `K`; use the explicit term given
  in the proof (`(hK.measurable n).comp …`).
- F8: `Reduction.lean` does not need `import CountingStatistics.Kernel` (keep it only if a later
  proof uses Kernel's `dA` API).

## Implementation notes

All declarations of `Reduction.lean` are proved; no statement changed, no new helper declarations.
Deviations from the blueprint:
- `lintegral_exp_neg_mul_norm_sub_sq` uses `CS.lintegral_exp_dA` (M03) directly (the `k = 0` case).
- `far_le`, `lintegral_ball_enorm_sub_mul_le`: the joint measurability terms are built from
  `hf.comp measurable_snd` and `(hK.measurable n).comp measurable_swap` bound to named `have`s;
  composing `hA.comp (measurable_const.prodMk measurable_id)` against the concrete `fun z => ...`
  target made `whnf` time out, so the slices `z ↦ ...` are built directly.
  `simp_rw` with the symmetry `‖K n z w‖ₑ = ‖K n w z‖ₑ` also loops/times out; use `congr 1` +
  `lintegral_congr` instead.
- `pairEnergy_congr_ae`: the a.e. statement for `dA` comes from
  `Measure.smul_absolutelyContinuous.ae_le` after `unfold dA`.
- Name: the lemma is `eNorm_ne_top` (root namespace), not `ENNReal.eNorm_ne_top`.
