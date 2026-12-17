# M03 — Gaussian moments and the Gaussian energy (`CountingStatistics/Gaussian.lean`)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** The `dA` API is in `Kernel.lean`
> (Request 2 settled): `setLIntegral_dA` moved there; the instances `isAddLeftInvariant_dA`,
> `isAddRightInvariant_dA` are inferred from the Haar instance `CS.isAddHaarMeasure_dA`
> (`Kernel.lean`), and `dA_lt_top` is Mathlib's `IsCompact.measure_lt_top`. `dA_ball`,
> `measurable_setLIntegral_ball` and `tendsto_radius` stay here (Reduction's copies were
> removed). `apply_eq_of_notMem_thickening` was replaced by the general
> `apply_eq_of_support_subset_of_notMem_thickening`, moved here from `Bulk/Energy.lean`.

Paper: Section 5, pp. 22–26 (the Gaussian computations inside the proofs of Lemmas 5.3, 5.4,
5.6: `∫ |z| e^{-|z|²} dA = √π/2`, `∫_0^{2π} |∇f(w)·(cos θ, sin θ)| dθ = 4‖∇f(w)‖`,
`∫_0^∞ r² e^{-r²} dr = √π/4`).

**Depends on.** M00: `CS.dA` (`Defs.lean`); `CS.modelKernel`, `CS.gaussEnergy`,
`CS.gaussEnergy3` (`GaussEnergy.lean`). M01 (`Kernel.lean`, only its `dA` API):
`CS.sFinite_dA`, `CS.lintegral_dA` (to avoid duplicate declarations; see Requests). Mathlib.

**Provides** (used by M04, M05, M06; names in namespace `CS`):
- instances `isAddLeftInvariant_dA`, `isAddRightInvariant_dA`;
  `setLIntegral_dA`, `dA_ball`, `dA_lt_top`, `setLIntegral_ball_eq`,
  `measurable_setLIntegral_ball`, `tendsto_radius` (`M log n/√n → 0`, used by M04 and M05);
- moments: `lintegral_norm_rpow_mul_exp_dA` (pinned), `lintegral_exp_dA`,
  `lintegral_norm_sq_mul_exp_dA`, `lintegral_norm_pow_four_mul_exp_dA`,
  `lintegral_compl_ball_norm_rpow_mul_exp_dA_le`, `lintegral_abs_clm_mul_exp_dA` (pinned),
  `lintegral_compl_ball_abs_clm_mul_exp_dA_le`,
  `ofReal_le_setLIntegral_ball_abs_clm_mul_exp_dA`; auxiliary `lintegral_abs_mul_exp_real`,
  `lintegral_exp_real`, `lintegral_abs_re_mul_exp`, `exists_norm_eq_one_clm_mul`,
  `lintegral_comp_mul_left_of_norm_eq_one`;
- model kernel: `modelKernel_nonneg`, `modelKernel_add`, `measurable_modelKernel`,
  `continuous_modelKernel`, `lintegral_modelKernel_dA`,
  `lintegral_enorm_clm_mul_modelKernel_dA`, `majKernel`, `majKernel_nonneg`,
  `modelKernel_le_majKernel`;
- Gaussian energy: `gaussEnergy3_le` (pinned), `gaussEnergy_eq`, `gaussEnergy3_eq`,
  `apply_eq_of_notMem_thickening`, `gaussEnergy_congr`, `gaussEnergy3_congr`,
  `gaussEnergy_mono_radius`, `gaussEnergy_le_add`, `gaussEnergy_le_lintegral`.

## 1. Overview

All integrals are `ℝ≥0∞`-valued lintegrals. `dA = (ofReal π)⁻¹ • volume`; every moment is
first computed for `volume` and then divided by `π` (`lintegral_dA`). The two key constants:

- radial: `∫ |h|^k e^{-b|h|²} dA(h) = Γ(k/2+1) / b^{k/2+1}` (Mathlib's
  `Complex.integral_rpow_mul_exp_neg_mul_rpow` with `p = 2` gives `π b^{-(k+2)/2} Γ((k+2)/2)` for
  `volume`);
- directional: `∫ |ℓ(h)| e^{-b|h|²} dA(h) = ‖ℓ‖ / (√π b^{3/2})`.

The paper computes the directional moment in polar coordinates with `∫_0^{2π}|cos θ| dθ = 4`.
We avoid polar coordinates and angular integrals: by the Riesz representation
(`InnerProductSpace.toDual`) `ℓ(h) = ⟪v, h⟫ = Re(h v̄)` with `‖v‖ = ‖ℓ‖`; with
`u = e^{i arg v}`, `ℓ(u h) = ‖ℓ‖ Re h`, and the rotation `h ↦ u h` preserves Lebesgue measure
(`LinearIsometryEquiv.measurePreserving (rotation c)`). Then Fubini on `ℂ ≅ ℝ × ℝ`
(`Complex.volume_preserving_equiv_real_prod`, `lintegral_prod_mul`) gives
`∫ |x| e^{-b(x²+y²)} dx dy = (1/b) · √(π/b)`. Dividing by `π`: `‖ℓ‖/(√π b^{3/2})`.
**Check of the constant of Lemma 5.4 (NOTEBOOK N-01):** with `b = n a`,
`∫ |∇g(w)·h| n² a² e^{-n a|h|²} dA(h) = n² a² ‖∇g(w)‖/(√π (na)^{3/2}) = √n √a ‖∇g(w)‖/√π`,
and integrating in `w` against `dA(w) = dx dy/π` gives
`n^{-1/2} G_n(g) ≈ (1/(π√π)) ∫ |∇g| √a dx dy`. The paper's value `1/(2π√π)` is off by `2`
(its last equality on p. 24: `(4/π)·(√π/4) = 1/√π`, not `1/(2√π)`).

Tau Ceti: its `Analysis/Bochner/Gaussian` files concern positive-definite Gaussians and Bochner's
theorem; nothing there computes these moments, so M03/M05 use Mathlib only.

Status in the scaffold: everything is **proved** except `measurable_setLIntegral_ball`,
`lintegral_modelKernel_dA`, `lintegral_enorm_clm_mul_modelKernel_dA`, `gaussEnergy3_le` (proof
known, blocked by an unused pinned hypothesis, see Requests), `gaussEnergy_le_add`,
`gaussEnergy_le_lintegral` (§2). In particular both pinned moments, the corollaries `k = 0, 2, 4`
(`1/b`, `1/b²`, `2/b³`), the radial and directional tails and the truncated directional moment
are machine-checked, so the constants `4`, `16`, `√(2π)` used in M05 rest on proved lemmas.

General Lean hints for this file.
- `open Complex` shadows the real Gamma integral: write `_root_.integral_rpow_mul_exp_neg_mul_rpow`.
- `Measure.smul_apply` is deprecated: use `smul_apply`. `enorm_*` lemmas are being renamed
  `eNorm_*` (`Real.eNorm_eq_ofReal_abs : ‖r‖ₑ = ENNReal.ofReal |r|`,
  `eNorm_integral_le_lintegral_eNorm`); `push_neg` is deprecated, use `push Not`.
- `ofReal_integral_eq_lintegral_ofReal (hfi : Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f)` converts
  Bochner to Lebesgue integrals; integrability of a nonnegative function with known nonzero
  integral: `Integrable.of_integral_ne_zero`.
- `ENNReal.ofReal_mul (hp : 0 ≤ p) : ofReal (p * q) = ofReal p * ofReal q`,
  `ENNReal.ofReal_add`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`.
- Translation invariance: `lintegral_add_left_eq_self f g : ∫⁻ x, f (g + x) ∂μ = ∫⁻ x, f x ∂μ`,
  `lintegral_sub_right_eq_self f g : ∫⁻ x, f (x - g) ∂μ = ∫⁻ x, f x ∂μ` (instances for `dA`
  provided here).
- Constants out of lintegrals: `lintegral_const_mul (r) (hf : Measurable f)`,
  `lintegral_const_mul' (r) (f) (hr : r ≠ ∞)`, `lintegral_mul_const`.
- Restricted lintegrals: `setLIntegral_mono' (hs : MeasurableSet s) (hfg : ∀ x ∈ s, f x ≤ g x)`
  (no measurability needed), `setLIntegral_le_lintegral`, `lintegral_add_compl f hs :
  ∫⁻ x in s, f x ∂μ + ∫⁻ x in sᶜ, f x ∂μ = ∫⁻ x, f x ∂μ`.

## 2. Proofs

### 2.1 `dA` basics (proved)

`lintegral_dA` (in `Kernel.lean`), `setLIntegral_dA`: `lintegral_smul_measure`,
`Measure.restrict_smul`.
`dA_ball`: `Complex.volume_ball : volume (ball a r) = ofReal r ^ 2 * NNReal.pi`, and
`(ofReal π)⁻¹ * (ofReal r ^ 2 * π) = ofReal r ^ 2`. `dA_lt_top`: `IsCompact.measure_lt_top`.
`setLIntegral_ball_eq` (`z = w + h`): write both sides with `lintegral_indicator
measurableSet_ball`, apply `lintegral_add_left_eq_self _ w`, and note
`w + h ∈ ball w r ↔ h ∈ ball 0 r`.

#### `measurable_setLIntegral_ball` (to prove)
Statement (identical to the one in the M04 draft, which should be deleted there at merge):
`F : ℂ → ℂ → ℝ≥0∞` with `Measurable (Function.uncurry F)` ⟹
`w ↦ ∫⁻ z in ball w r, F w z ∂dA` measurable.
Proof. Let `S = {p : ℂ × ℂ | dist p.2 p.1 < r}`, measurable (`measurableSet_lt (by fun_prop)
measurable_const`). For each `w`, `∫⁻ z in ball w r, F w z ∂dA =
∫⁻ z, S.indicator (Function.uncurry F) (w, z) ∂dA` (`lintegral_indicator measurableSet_ball`,
then `lintegral_congr` with `indicator_apply`/`mem_ball`: `(w, z) ∈ S ↔ z ∈ ball w r`). Conclude
with `Measurable.lintegral_prod_right' (hF.indicator hS)` (needs `SFinite dA`, from M01).

#### `tendsto_radius` (proved)
`isLittleO_log_rpow_atTop (r := 1/2)`, `IsLittleO.tendsto_div_nhds_zero`, composed with
`tendsto_natCast_atTop_atTop`, times `M`; `√x = x^{1/2}` (`Real.sqrt_eq_rpow`).

### 2.2 Radial moments

`lintegral_norm_rpow_mul_exp_dA` (pinned; **proved**). For the record: Mathlib
`Complex.integral_rpow_mul_exp_neg_mul_rpow (hp : 1 ≤ p) (hq : -2 < q) (hb : 0 < b) :
∫ x : ℂ, ‖x‖ ^ q * rexp (-b * ‖x‖ ^ p) = (2π/p) b^{-(q+2)/p} Γ((q+2)/p)` with `p = 2`, `q = k`
(`-2 < k` from `hk`); rewrite `-b * ‖x‖ ^ (2:ℝ) = -(b * ‖x‖ ^ 2)` (`Real.rpow_two`, `neg_mul`);
`π b^{-(k/2+1)} Γ(k/2+1) = π · Γ(k/2+1)/b^{k/2+1}` (`Real.rpow_neg`); integrability from
`Integrable.of_integral_ne_zero` (the value is `> 0`: `Real.Gamma_pos_of_pos`); then
`ofReal_integral_eq_lintegral_ofReal` and `(ofReal π)⁻¹ * ofReal (π * X) = ofReal X`.

#### `lintegral_exp_dA`, `lintegral_norm_sq_mul_exp_dA`, `lintegral_norm_pow_four_mul_exp_dA` (proved)
The pinned lemma with `k = 0, 2, 4`: `Γ 1 = 1`, `Γ 2 = 1`, `Γ 3 = 2`
(`Real.Gamma_nat_eq_factorial 2`), `x ^ (4:ℝ) = x ^ 4`, `b ^ (3:ℝ) = b ^ 3`
(`Real.rpow_natCast`), `Real.rpow_two`.

#### `lintegral_compl_ball_norm_rpow_mul_exp_dA_le` (proved)
For `‖h‖ ≥ R ≥ 0`: `e^{-b‖h‖²} ≤ e^{-bR²/2} e^{-(b/2)‖h‖²}`; `setLIntegral_mono'`,
`setLIntegral_le_lintegral`, `lintegral_const_mul'`, the pinned moment at `b/2`.
(`hR : 0 ≤ R` is needed: for `R < 0` the set is `univ` and `e^{-bR²/2} < 1`.)

### 2.3 Directional moments (proved)

`lintegral_abs_mul_exp_real`: `∫_ℝ |x| e^{-bx²} = 1/b` via `integral_comp_abs`
(`∫ f |x| = 2 ∫_{x>0} f x`) and `_root_.integral_rpow_mul_exp_neg_mul_rpow` with `p = 2, q = 1`
(`∫_{x>0} x e^{-bx²} = b^{-1} (1/2) Γ 1 = 1/(2b)`). `lintegral_exp_real`: `integral_gaussian`.
`lintegral_abs_re_mul_exp`: pull back by `Complex.measurableEquivRealProd.symm`
(`MeasurePreserving.lintegral_comp_emb`), `‖x + iy‖² = x² + y²`, factor the integrand,
`Measure.volume_eq_prod`, `lintegral_prod_mul` (give `f` and `g` explicitly), and
`√(π/b) · (1/b) = √π / b^{3/2}` (`b^{3/2} = b · √b`).
`exists_norm_eq_one_clm_mul`: `v = (toDual ℝ ℂ).symm ℓ`, `u = exp(i arg v)`,
`ℓ(u h) = ⟪v, u h⟫ = Re(u h v̄) = ‖v‖ Re(h u ū) = ‖ℓ‖ Re h` (`Complex.inner`,
`Complex.norm_mul_exp_arg_mul_I`, `Complex.mul_conj`).
`lintegral_comp_mul_left_of_norm_eq_one`: `LinearIsometryEquiv.measurePreserving (rotation c)`.
`lintegral_abs_clm_mul_exp_dA` (pinned): rotate by `u`, `|ℓ(uh)| = ‖ℓ‖ |Re h|`, `‖uh‖ = ‖h‖`,
factor `ofReal ‖ℓ‖`, use `lintegral_abs_re_mul_exp`, and `‖ℓ‖ √π/(π b^{3/2}) = ‖ℓ‖/(√π b^{3/2})`.

#### `lintegral_compl_ball_abs_clm_mul_exp_dA_le`, `ofReal_le_setLIntegral_ball_abs_clm_mul_exp_dA` (proved)
`|ℓ h| ≤ ‖ℓ‖ ‖h‖`, the radial tail with `k = 1`, and
`Γ(3/2)/(b/2)^{3/2} = (√π/2)(2√2)/b^{3/2} = √(2π)/b^{3/2}`; the truncated lower bound is
`lintegral_add_compl` plus the tail.

### 2.4 The model kernel

`modelKernel_nonneg`, `modelKernel_add` (`modelKernel a n w (w+h) = n² a(w)² e^{-n a(w)‖h‖²}`),
`measurable_modelKernel` (if `a` measurable), `continuous_modelKernel` (in `z`, any `a`): proved.

#### `lintegral_modelKernel_dA` (to prove): `∫⁻ z, ofReal (modelKernel a n w z) ∂dA = ofReal (n a(w))` if `a w > 0`
- `n = 0`: `modelKernel a 0 w z = 0` (`simp [modelKernel]`), both sides `0`.
- `n ≥ 1`: `b := n * a w > 0`. Translate: `∫⁻ z, F z ∂dA = ∫⁻ h, F (w + h) ∂dA`
  (`(lintegral_add_left_eq_self F w).symm`), `modelKernel_add`; note
  `(n:ℝ) * a w * ‖h‖ ^ 2 = b * ‖h‖ ^ 2` syntactically (left associativity). Then
  `ofReal(n² a² e^{-b‖h‖²}) = ofReal(n² a²) * ofReal(e^{-b‖h‖²})`, `lintegral_const_mul`
  (measurable: `by fun_prop`), `lintegral_exp_dA`, and `n² a² · (1/(n a)) = n a` (`field_simp`).

#### `lintegral_enorm_clm_mul_modelKernel_dA` (to prove): `= ofReal (‖ℓ‖ √(n a(w)) / √π)`
- `n = 0`: both sides `0` (`Real.sqrt_zero`).
- `n ≥ 1`, `b := n a(w)`: `‖ℓ h‖ₑ = ofReal |ℓ h|` (`Real.eNorm_eq_ofReal_abs`);
  `ofReal |ℓh| * ofReal(n²a² e^{-b‖h‖²}) = ofReal(n²a²) * ofReal(|ℓh| e^{-b‖h‖²})`
  (`← ENNReal.ofReal_mul`, `mul_left_comm`); `lintegral_const_mul` (continuous integrand);
  pinned directional moment; the real identity `n²a² · ‖ℓ‖/(√π b^{3/2}) = ‖ℓ‖ √b/√π`, i.e.
  `b²/b^{3/2} = √b`: `b^{3/2} = b · √b` (`show (3/2:ℝ) = 1 + 1/2`, `Real.rpow_add hb`,
  `Real.rpow_one`, `← Real.sqrt_eq_rpow`) and `b² /(b √b) = √b` (`Real.div_sqrt`, `field_simp`,
  `Real.sq_sqrt`).

#### `majKernel`, `modelKernel_le_majKernel` (proved)
`majKernel a₀ x e n h = (1 + e/a₀)² n² x² e^{-n(x - e)‖h‖²}`. If `a₀ ≤ a v`, `|a w - a v| ≤ e`,
`e ≥ 0`: `|a w| ≤ a v + e ≤ (1 + e/a₀) a v` (as `e ≤ (e/a₀) a v`), so
`a(w)² ≤ (1 + e/a₀)² a(v)²`; and `a w ≥ a v - e` gives
`e^{-n a(w)‖h‖²} ≤ e^{-n(a(v) - e)‖h‖²}`. This is the comparison of the paper's p. 25
(`ΔQ(w - zt/√n) = ΔQ(w) + O(|z|/√n)`, `e^{-ΔQ(w - zt/√n)|z|²} = e^{-ΔQ(w)|z|²}(1 + O(|z|³/√n))`),
in a form that needs no `O`.

### 2.5 The Gaussian energy

`gaussEnergy_eq`, `gaussEnergy3_eq` (change of variables `z = w + h`, `setLIntegral_ball_eq`),
`apply_eq_of_notMem_thickening` (if `w ∉ thickening r (tsupport f)` and `z ∈ ball w r`, then
`w, z ∉ tsupport f`, so `f z = f w = 0`), `gaussEnergy_congr`, `gaussEnergy3_congr`
(pointwise `lintegral_congr`; for `w ∈ S` the kernels agree since `modelKernel a n w z` only
involves `a w`; for `w ∉ S` the integrand vanishes on the ball, `setLIntegral_congr_fun`),
`gaussEnergy_mono_radius` (`lintegral_mono_set (ball_subset_ball _)`): proved.
`gaussEnergy_congr` is the device by which every user replaces an arbitrary coefficient `a`
(only continuous on `V`, possibly non-measurable elsewhere) by a measurable surrogate before
using Tonelli: take `S = cthickening δ L` and `hf` from `apply_eq_of_notMem_thickening`
(see M05 `gaussEnergy_eq_of_eqOn_cthickening`).

#### `gaussEnergy3_le` (pinned; PROVED — `hr` dropped by the coordinator)
Proof (checked in Lean, but it leaves `hr` unused, which the linter flags; so the scaffold keeps
`sorry` until the coordinator decides):
```lean
  unfold gaussEnergy3 gaussEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
  have hz' : ‖z - w‖ < r := by simpa [dist_eq_norm] using hz
  rw [ENNReal.ofReal_mul (by positivity), mul_left_comm]
  gcongr
```
(the last `gcongr` must prove `‖z - w‖ + n‖z - w‖³ + 1/n ≤ r + n r³ + 1/n` from `hz'`; this is
`gcongr` + `hz'.le`, no use of `hr`.)

#### `gaussEnergy_le_add` (to prove): `G(f) ≤ G(g) + G(f - g)` for `a`, `g` measurable
1. Pointwise: `f z - f w = (g z - g w) + ((f - g) z - (f - g) w)` (`Pi.sub_apply`, `ring`), so
   `‖f z - f w‖ₑ * k ≤ ‖g z - g w‖ₑ * k + ‖(f-g) z - (f-g) w‖ₑ * k` (`eNorm_add_le`,
   `add_mul`), `k = ofReal (modelKernel a n w z)`.
2. Inner integral, fixed `w`: `lintegral_mono` then `lintegral_add_left` with the measurable
   first summand `z ↦ ‖g z - g w‖ₑ * ofReal (modelKernel a n w z)` (`hg`,
   `continuous_modelKernel`).
3. Outer integral: `lintegral_mono`, then `lintegral_add_left` with the first summand
   `w ↦ ∫⁻ z in ball w r, ‖g z - g w‖ₑ * ofReal (modelKernel a n w z) ∂dA`, measurable by
   `measurable_setLIntegral_ball` applied to
   `F w z = ‖g z - g w‖ₑ * ofReal (modelKernel a n w z)` (`Measurable (Function.uncurry F)`
   from `hg`, `measurable_modelKernel ha n`).
No measurability of `f` is needed (only one summand must be measurable in `lintegral_add_left`).

#### `gaussEnergy_le_lintegral` (to prove): `G(f) ≤ ofReal(n(a₁ + a₁²/a₀)) ∫⁻ ‖f‖ₑ dA`
Hypotheses: `0 < a₀`, `a₀ ≤ a ≤ a₁` everywhere, `f` a.e.-measurable for `dA`. No measurability of
`a` is needed: the kernel is bounded pointwise *before* Tonelli.
Notation: `k(w,z) = ofReal (modelKernel a n w z)`, `k̄(u) = ofReal (n² a₁² e^{-n a₀ ‖u‖²})`.
- `n = 0`: `modelKernel a 0 w z = 0`, so `G = 0` (`simp [gaussEnergy, modelKernel]`).
- `n ≥ 1`:
  1. Pointwise, for all `w, z`:
     `‖f z - f w‖ₑ * k(w,z) ≤ ‖f z‖ₑ * k̄(w - z) + ‖f w‖ₑ * k(w,z)`, from `eNorm_sub_le`,
     `add_mul`, and `k(w,z) ≤ k̄(w - z)`: `a(w)² ≤ a₁²` (`0 < a₀ ≤ a w ≤ a₁`,
     `pow_le_pow_left₀`) and `e^{-n a(w)‖z-w‖²} ≤ e^{-n a₀‖w-z‖²}` (`norm_sub_rev`,
     `Real.exp_le_exp`, `a₀ ≤ a w`).
  2. Drop the ball (`setLIntegral_le_lintegral`), `lintegral_mono` with step 1, and split the
     inner integral with `lintegral_add_right` (the summand `z ↦ ‖f w‖ₑ * k(w,z)` is measurable,
     `continuous_modelKernel`): inner `= ∫⁻ z, ‖f z‖ₑ k̄(w - z) + ‖f w‖ₑ * ∫⁻ z, k(w,z)`
     (`lintegral_const_mul`), and `∫⁻ z, k(w,z) ∂dA = ofReal (n a w) ≤ ofReal (n a₁)`
     (`lintegral_modelKernel_dA`).
  3. Outer integral: `lintegral_mono` (with step 2), then `lintegral_add_right'` with the
     a.e.-measurable summand `w ↦ ‖f w‖ₑ * ofReal (n a₁)` (`hf.eNorm.mul_const _`):
     `G ≤ ∫⁻ w, ∫⁻ z, ‖f z‖ₑ k̄(w - z) + ofReal (n a₁) * ∫⁻ ‖f‖ₑ` (`lintegral_mul_const''`).
  4. Tonelli: `lintegral_lintegral_swap` for `F(w, z) = ‖f z‖ₑ * k̄(w - z)` on `dA.prod dA`,
     a.e.-measurable as the product of `(hf.eNorm).comp_snd` (`AEMeasurable.comp_snd :
     AEMeasurable f ν → AEMeasurable (fun z : α × β => f z.2) (μ.prod ν)`) and the measurable
     `(w, z) ↦ k̄(w - z)` (`by fun_prop`). Then
     `∫⁻ z, ‖f z‖ₑ * ∫⁻ w, k̄(w - z) ∂dA` (`lintegral_const_mul'`), and
     `∫⁻ w, k̄(w - z) ∂dA = ∫⁻ u, k̄ u ∂dA` (`lintegral_sub_right_eq_self`)
     `= ofReal (n² a₁²) * ofReal (1/(n a₀)) = ofReal (n a₁²/a₀)` (`lintegral_exp_dA`).
  5. Sum: `ofReal (n a₁²/a₀) + ofReal (n a₁) = ofReal (n (a₁ + a₁²/a₀))` (`← ENNReal.ofReal_add`,
     `a₁ ≥ a₀ > 0` from `hbd 0`), `add_mul`.

## 3. Lean statements

Verbatim from the scaffold (proofs removed; regenerate with the extraction script after any statement change).

```lean
-- CountingStatistics/Gaussian.lean
instance isAddLeftInvariant_dA : dA.IsAddLeftInvariant

instance isAddRightInvariant_dA : dA.IsAddRightInvariant

/-- `∫_s f dA = π⁻¹ ∫_s f dx dy`. -/
theorem setLIntegral_dA (f : ℂ → ℝ≥0∞) (s : Set ℂ) :
    ∫⁻ z in s, f z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z in s, f z

/-- The `dA`-area of a disc of radius `r` is `r²`. -/
theorem dA_ball (w : ℂ) (r : ℝ) : dA (ball w r) = ENNReal.ofReal r ^ 2

/-- Compact sets have finite `dA`-area. -/
theorem dA_lt_top {K : Set ℂ} (hK : IsCompact K) : dA K < ∞

/-- Translation `z = w + h` in a disc integral (translation invariance of `dA`). -/
theorem setLIntegral_ball_eq (F : ℂ → ℝ≥0∞) (w : ℂ) (r : ℝ) :
    ∫⁻ z in ball w r, F z ∂dA = ∫⁻ h in ball (0 : ℂ) r, F (w + h) ∂dA

/-- `w ↦ ∫_{B(w,r)} F(w, z) dA(z)` is measurable for jointly measurable `F`. -/
theorem measurable_setLIntegral_ball {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable fun w => ∫⁻ z in ball w r, F w z ∂dA

/-- `r_n = M log n / √n → 0`. -/
theorem tendsto_radius (M : ℝ) :
    Tendsto (fun n : ℕ => M * Real.log n / √n) atTop (𝓝 0)

/-- Radial Gaussian moments (used in the proofs of Lemmas 5.4 and 5.6, pp. 24–26):
`∫ |h|^k e^{-b|h|²} dA(h) = Γ(k/2 + 1) / b^{k/2+1}`. -/
theorem lintegral_norm_rpow_mul_exp_dA {k : ℝ} (hk : 0 ≤ k) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (Real.Gamma (k / 2 + 1) / b ^ (k / 2 + 1))

/-- `∫ e^{-b|h|²} dA(h) = 1/b`. -/
theorem lintegral_exp_dA {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (Real.exp (-(b * ‖h‖ ^ 2))) ∂dA = ENNReal.ofReal (1 / b)

/-- `∫ |h|² e^{-b|h|²} dA(h) = 1/b²`. -/
theorem lintegral_norm_sq_mul_exp_dA {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ 2 * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (1 / b ^ 2)

/-- `∫ |h|⁴ e^{-b|h|²} dA(h) = 2/b³`. -/
theorem lintegral_norm_pow_four_mul_exp_dA {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ 4 * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (2 / b ^ 3)

/-- Tail of the radial moments: `∫_{|h| ≥ R} |h|^k e^{-b|h|²} dA(h) ≤
e^{-bR²/2} Γ(k/2+1) / (b/2)^{k/2+1}`. -/
theorem lintegral_compl_ball_norm_rpow_mul_exp_dA_le {k : ℝ} (hk : 0 ≤ k) {b : ℝ} (hb : 0 < b)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA ≤
      ENNReal.ofReal
        (Real.exp (-(b * R ^ 2 / 2)) * (Real.Gamma (k / 2 + 1) / (b / 2) ^ (k / 2 + 1)))

/-- `∫_ℝ |x| e^{-bx²} dx = 1/b`. -/
theorem lintegral_abs_mul_exp_real {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal (|x| * Real.exp (-(b * x ^ 2))) = ENNReal.ofReal (1 / b)

/-- `∫_ℝ e^{-bx²} dx = √(π/b)`. -/
theorem lintegral_exp_real {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(b * x ^ 2))) = ENNReal.ofReal (√(π / b))

/-- `∫ |Re h| e^{-b|h|²} dx dy = √π / b^{3/2}` (Lebesgue measure). -/
theorem lintegral_abs_re_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (|h.re| * Real.exp (-(b * ‖h‖ ^ 2))) =
      ENNReal.ofReal (√π / b ^ (3 / 2 : ℝ))

/-- Every real linear functional on `ℂ` is, after a rotation, `‖ℓ‖ Re`. -/
theorem exists_norm_eq_one_clm_mul (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ h : ℂ, ℓ (u * h) = ‖ℓ‖ * h.re

/-- Lebesgue measure on `ℂ` is invariant under rotations `h ↦ u h`, `|u| = 1`. -/
theorem lintegral_comp_mul_left_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (F : ℂ → ℝ≥0∞) :
    ∫⁻ h, F (u * h) = ∫⁻ h, F h

/-- Directional Gaussian moment: `∫ |ℓ(h)| e^{-b|h|²} dA(h) = ‖ℓ‖ / (√π b^{3/2})` for a real
linear functional `ℓ` (in the paper, `∫_0^{2π} |cos θ| dθ = 4` and `∫_0^∞ r² e^{-r²} dr = √π/4`,
p. 26; the value shows that the constant of Lemmas 5.4, 5.6 is `1/(π√π)`, NOTEBOOK N-01). -/
theorem lintegral_abs_clm_mul_exp_dA (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (‖ℓ‖ / (√π * b ^ (3 / 2 : ℝ)))

/-- Tail of the directional moment: `∫_{|h| ≥ R} |ℓ(h)| e^{-b|h|²} dA(h) ≤
‖ℓ‖ √(2π) b^{-3/2} e^{-bR²/2}`. -/
theorem lintegral_compl_ball_abs_clm_mul_exp_dA_le (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA ≤
      ENNReal.ofReal (‖ℓ‖ * √(2 * π) / b ^ (3 / 2 : ℝ) * Real.exp (-(b * R ^ 2 / 2)))

/-- Truncated directional moment (lower bound, in additive form). -/
theorem ofReal_le_setLIntegral_ball_abs_clm_mul_exp_dA (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b)
    {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (‖ℓ‖ / (√π * b ^ (3 / 2 : ℝ))) ≤
      ∫⁻ h in ball (0 : ℂ) R, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA +
        ENNReal.ofReal (‖ℓ‖ * √(2 * π) / b ^ (3 / 2 : ℝ) * Real.exp (-(b * R ^ 2 / 2)))

/-- The model kernel is nonnegative. -/
theorem modelKernel_nonneg (a : ℂ → ℝ) (n : ℕ) (w z : ℂ) : 0 ≤ modelKernel a n w z

/-- The model kernel in the variable `h = z - w`. -/
theorem modelKernel_add (a : ℂ → ℝ) (n : ℕ) (w h : ℂ) :
    modelKernel a n w (w + h) =
      (n : ℝ) ^ 2 * a w ^ 2 * Real.exp (-((n : ℝ) * a w * ‖h‖ ^ 2))

/-- Joint measurability of the model kernel for a measurable coefficient. -/
theorem measurable_modelKernel {a : ℂ → ℝ} (ha : Measurable a) (n : ℕ) :
    Measurable fun p : ℂ × ℂ => modelKernel a n p.1 p.2

/-- The model kernel is continuous in `z` (for any coefficient `a`). -/
theorem continuous_modelKernel (a : ℂ → ℝ) (n : ℕ) (w : ℂ) :
    Continuous (modelKernel a n w)

/-- Mass of the model kernel: `∫ n² a(w)² e^{-n a(w)|z-w|²} dA(z) = n a(w)`. -/
theorem lintegral_modelKernel_dA {a : ℂ → ℝ} (n : ℕ) {w : ℂ} (hw : 0 < a w) :
    ∫⁻ z, ENNReal.ofReal (modelKernel a n w z) ∂dA = ENNReal.ofReal (n * a w)

/-- Directional moment of the model kernel:
`∫ |ℓ(h)| n² a(w)² e^{-n a(w)|h|²} dA(h) = ‖ℓ‖ √(n a(w)) / √π`. -/
theorem lintegral_enorm_clm_mul_modelKernel_dA (ℓ : ℂ →L[ℝ] ℝ) {a : ℂ → ℝ} (n : ℕ) {w : ℂ}
    (hw : 0 < a w) :
    ∫⁻ h, ‖ℓ h‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA =
      ENNReal.ofReal (‖ℓ‖ * √(n * a w) / √π)

/-- The majorant `(1 + e/a₀)² n² x² e^{-n (x - e) |h|²}` of the model kernel whose coefficient
`y` satisfies `|y - x| ≤ e`, `x ≥ a₀ > 0` (proof of Lemma 5.6, p. 25). -/
noncomputable def majKernel (a₀ x e : ℝ) (n : ℕ) (h : ℂ) : ℝ :=
  (1 + e / a₀) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * (x - e) * ‖h‖ ^ 2)))

/-- The majorant kernel is nonnegative. -/
theorem majKernel_nonneg {a₀ e : ℝ} (ha₀ : 0 < a₀) (he : 0 ≤ e) (x : ℝ) (n : ℕ) (h : ℂ) :
    0 ≤ majKernel a₀ x e n h

/-- Comparison of model kernels with nearby coefficients (proof of Lemma 5.6, p. 25):
if `a₀ ≤ a(v)` and `|a(w) - a(v)| ≤ e`, then
`n² a(w)² e^{-n a(w)|h|²} ≤ (1 + e/a₀)² n² a(v)² e^{-n (a(v) - e)|h|²}`. -/
theorem modelKernel_le_majKernel {a : ℂ → ℝ} {a₀ e : ℝ} (ha₀ : 0 < a₀) (he : 0 ≤ e) {v w : ℂ}
    (hv : a₀ ≤ a v) (hvw : |a w - a v| ≤ e) (n : ℕ) (h : ℂ) :
    modelKernel a n w (w + h) ≤ majKernel a₀ (a v) e n h

/-- On `|z - w| < r` the relative error weight `|z-w| + n|z-w|³ + 1/n` of (21) (NOTEBOOK N-12) is
at most `r + n r³ + 1/n` (proof of Lemma 5.3, p. 23). -/
theorem gaussEnergy3_le (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f ≤ ENNReal.ofReal (r + n * r ^ 3 + 1 / n) * gaussEnergy a n r f

/-- The Gaussian energy in the variables `(w, h)`, `z = w + h`. -/
theorem gaussEnergy_eq (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy a n r f = ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r,
      ‖f (w + h) - f w‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA ∂dA

/-- `gaussEnergy3` in the variables `(w, h)`, `z = w + h`. -/
theorem gaussEnergy3_eq (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f = ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r,
      ‖f (w + h) - f w‖ₑ *
        ENNReal.ofReal ((‖h‖ + n * ‖h‖ ^ 3 + 1 / n) * modelKernel a n w (w + h)) ∂dA ∂dA

/-- Outside the `r`-thickening of `tsupport f`, `f` vanishes on the disc of radius `r`. -/
theorem apply_eq_of_notMem_thickening {f : ℂ → ℝ} {r : ℝ} {w : ℂ}
    (hw : w ∉ thickening r (tsupport f)) {z : ℂ} (hz : z ∈ ball w r) : f z = f w

/-- The Gaussian energy only depends on the values of `a` at the points `w` near which `f` is
not constant. -/
theorem gaussEnergy_congr {a a' : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ} {r : ℝ} (haa' : EqOn a a' S)
    (hf : ∀ w ∉ S, ∀ z ∈ ball w r, f z = f w) (n : ℕ) :
    gaussEnergy a n r f = gaussEnergy a' n r f

/-- `gaussEnergy3` only depends on the values of `a` at the points `w` near which `f` is not
constant. -/
theorem gaussEnergy3_congr {a a' : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ} {r : ℝ} (haa' : EqOn a a' S)
    (hf : ∀ w ∉ S, ∀ z ∈ ball w r, f z = f w) (n : ℕ) :
    gaussEnergy3 a n r f = gaussEnergy3 a' n r f

/-- The Gaussian energy is monotone in the radius. -/
theorem gaussEnergy_mono_radius (a : ℂ → ℝ) (n : ℕ) {r r' : ℝ} (hrr' : r ≤ r') (f : ℂ → ℝ) :
    gaussEnergy a n r f ≤ gaussEnergy a n r' f

/-- Triangle inequality `G(f) ≤ G(g) + G(f - g)` (only `g` needs to be measurable). -/
theorem gaussEnergy_le_add {a : ℂ → ℝ} (ha : Measurable a) {g : ℂ → ℝ} (hg : Measurable g)
    (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy a n r f ≤ gaussEnergy a n r g + gaussEnergy a n r (f - g)

/-- Finiteness: `G(f) ≤ n (a₁ + a₁²/a₀) ‖f‖_{L¹(dA)}` when `a₀ ≤ a ≤ a₁`. -/
theorem gaussEnergy_le_lintegral {a : ℂ → ℝ} {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (hbd : ∀ w, a₀ ≤ a w ∧ a w ≤ a₁) {f : ℂ → ℝ} (hf : AEMeasurable f dA) (n : ℕ) (r : ℝ) :
    gaussEnergy a n r f ≤ ENNReal.ofReal (n * (a₁ + a₁ ^ 2 / a₀)) * ∫⁻ w, ‖f w‖ₑ ∂dA
```

## 4. NOTEBOOK candidates (pp. 22–26; verified on the PDF page images)

One list for both modules is in `M05_Smooth.md` §4. Those concerning the Gaussian computations
are already in the consolidated NOTEBOOK and are confirmed here by a Lean proof:
- **N-01** (p. 24, last display of the proof of Lemma 5.4; p. 26, `2/π` for `4/π` in Lemma 5.6):
  `lintegral_abs_clm_mul_exp_dA` (proved) gives `∫ |ℓ(h)| n²a² e^{-na|h|²} dA(h) =
  ‖ℓ‖ √(na)/√π`, hence the constant `1/(π√π)` after `dA(w) = dx dy/π`.
- **N-13** (p. 24): the value of the majorant integral is `√c_Q ‖∇f‖_{L¹}/(2√π)`, not
  `½√π√c_Q‖∇f‖_{L¹}` (`∫ |z| e^{-|z|²} dA(z) = Γ(3/2) = √π/2` by
  `lintegral_norm_rpow_mul_exp_dA` with `k = 1`, and `∫ ‖∇f‖ dA = ‖∇f‖_{L¹}/π`).
- New simplification (S): the directional moment without polar coordinates (rotation + Fubini),
  see `M05_Smooth.md` §4 item 4.

## 5. Requests

1. **`gaussEnergy3_le` (pinned): the hypothesis `hr : 0 ≤ r` is unused.** On the ball,
   `‖z - w‖ < r` already gives the weight bound; for `r ≤ 0` the ball is empty. A complete proof
   without `hr` is in §2.5 and was compiled; with `hr` in the statement the
   `unusedVariables` linter fires. Proposal: drop `hr` from the pinned statement (it only
   generalizes; callers passing `hr` must drop the argument).
2. **`dA` API placement.** `CS.sFinite_dA` and `CS.lintegral_dA` already exist in `Kernel.lean`
   (M01, on `main`) with the same names (and the same statement for `lintegral_dA`); to avoid a
   duplicate-declaration clash, `Gaussian.lean` now imports `CountingStatistics.Kernel` and uses
   them, which adds the dependency M03 → M01 (harmless: `Kernel.lean` imports only `Defs.lean`).
   Proposal: move the `dA` API (`sFinite_dA`, `lintegral_dA`, `integral_dA`, `integrable_dA_iff`,
   and M03's `isAddLeftInvariant_dA`, `isAddRightInvariant_dA`, `setLIntegral_dA`, `dA_ball`,
   `dA_lt_top`, `setLIntegral_ball_eq`) to one shared file (e.g. `GaussEnergy.lean` or a new
   `AreaMeasure.lean`). `SigmaFinite dA` and `IsOpenPosMeasure dA` are not inferable by
   `unfold dA; infer_instance`.
3. **Duplicates with the M04 draft (`g4-reduction`, `Reduction.lean`, which imports
   `Gaussian.lean`).** `dA_ball`, `tendsto_radius` and `measurable_setLIntegral_ball` are declared
   there too. M03's statements are now *identical* to M04's (same names, binders and
   conclusions; `measurable_setLIntegral_ball` was switched to M04's curried form), so at merge
   M04 should simply delete its three copies. `dA_ball` and `tendsto_radius` are proved here.

## Review rv3 (applied by the coordinator)

`reviews/rv3_M03_M05.md`: M03 and M05 minor fixes, no blocker. For implementers:
- F1: `gaussEnergy3_le` is already proved (no `hr`).
- F2: `mul_le_mul_left'`/`mul_le_mul_right'` do not exist in this Mathlib (and `add_le_add_left` has
  changed meaning): use `gcongr`, `mul_le_mul_of_nonneg_left/right`, `ENNReal.mul_le_mul_left`,
  checking the side with `exact?`.
- F3: after the coordinator's drops, `gaussEnergy_smooth_le` takes `(M : ℝ)` and its binder list is
  `intro n hn g hg hgL` (no `HasCompactSupport`); §2.5, §2.8 and the old Requests 1–3 are stale.
- F5: dead declarations (`lintegral_enorm_clm_mul_modelKernel_dA`, `gaussEnergy_le_add`,
  `majKernel_nonneg`, `gaussEnergy_mono_radius`): prove them only if cheap; the quality pass removes
  unused ones. `measurable_setLIntegral_ball` exists also in `CS.Reduction` (proved there): reuse
  that proof.
- F6: split the three long proofs as proposed in rv3 (statements typechecked there; see
  `/tmp/claude-1000/s/569030443773/scratchpad/Splits.lean`, `Lip.lean`, `Setup.lean`).
- F8: §2.2 needs `C ≥ 0` (take `max C 0`).
- The finiteness `gaussEnergy (qLap Q) n r f < ⊤` for `f ∈ L¹` (F4) is `gaussEnergy_lt_top` in
  `Bulk/Energy.lean` (M06); rv3 also compiled a version (`LtTop.lean` in the scratchpad).

## Implementation notes

- All five `sorry`s are proved as in §2.4–§2.5 and §2.1 (`measurable_setLIntegral_ball`: the
  M04 proof). `gaussEnergy_le_lintegral` uses three private helpers `kbar`, `measurable_kbar`,
  `modelKernel_le_kbar` (the majorant `n² a₁² e^{-n a₀ |u|²}`).
- Lean details: `eNorm_sub_le` takes no explicit arguments; `Real.eNorm_eq_ofReal_abs`,
  `Measurable.eNorm`; `mul_le_mul_right h a : a * b ≤ a * c` in this Mathlib.
