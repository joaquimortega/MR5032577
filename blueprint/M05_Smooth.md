# M05 — The smooth case: Lemmas 5.4, 5.6, Corollary 5.5 (`CountingStatistics/Smooth.lean`, `Smooth/Transport.lean`, `Smooth/Majorant.lean`)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** `sFinite_dA`,
> `isAddRightInvariant_dA` and `dA_lt_top` no longer exist: Lean infers the instances from the
> Haar instance `CS.isAddHaarMeasure_dA` (`Kernel.lean`, with the rest of the `dA` API), and
> `dA_lt_top` is Mathlib's `IsCompact.measure_lt_top`.

Paper: Section 5, pp. 23–26 (Lemma 5.4 and its proof p. 24; Corollary 5.5 p. 24; Lemma 5.6 and
its proof pp. 24–26), for the Gaussian model energy, with the corrected constant `1/(π√π)`
(NOTEBOOK N-01).

**Depends on.**
- M00: `dA` (`Defs.lean`); `modelKernel`, `gaussEnergy`, `gaussEnergy3` (`GaussEnergy.lean`).
- M01 (`Kernel.lean`, through `Gaussian.lean`): `sFinite_dA`, `lintegral_dA`.
- M03 (`Gaussian.lean`): instance `isAddRightInvariant_dA`; `tendsto_radius`, `dA_lt_top`, `gaussEnergy_eq`, `gaussEnergy3_eq`, `gaussEnergy_congr`, `gaussEnergy3_congr`,
  `apply_eq_of_notMem_thickening`, `modelKernel_add`, `measurable_modelKernel`, `majKernel`,
  `majKernel_nonneg`, `modelKernel_le_majKernel`, `lintegral_abs_clm_mul_exp_dA`,
  `lintegral_norm_sq_mul_exp_dA`, `lintegral_norm_pow_four_mul_exp_dA`,
  `lintegral_enorm_clm_mul_modelKernel_dA`, `ofReal_le_setLIntegral_ball_abs_clm_mul_exp_dA`.

**Provides.** For M06: `tendsto_gaussEnergy_smooth` (Lemma 5.4; also used with a constant
coefficient `a ≡ a₁`, `V = univ`, for the frozen-exponent energy of README §5.4),
`gaussEnergy_smooth_le` (Lemma 5.6 and the bound for `gaussEnergy3`). Reusable helpers:
`gaussEnergyW`, `gaussEnergyW_le_transport`, `gaussEnergyW_le_majKernel` (transport along
segments, e.g. for the mollification comparison of Lemma 5.9), `lintegral_lintegral_lintegral_swap`,
`enorm_sub_le_lintegral_fderiv`, `abs_fderiv_apply_le`, `exists_measurable_eqOn`,
`gaussEnergy_eq_of_eqOn_cthickening`, `gaussEnergy3_eq_of_eqOn_cthickening`,
`lintegral_enorm_fderiv_congr`, `lintegral_enorm_fderiv_mul_sqrt_lt_top`,
`radius_nonneg`, `natCast_mul_radius_sq`, `tendsto_exp_neg_mul_log_sq`,
`tendsto_of_le_add_of_le_mul`.

Notation: `r_n = M log n/√n`, `G_n(g) = gaussEnergy a n r_n g`, `G³_n(g) = gaussEnergy3 a n r_n g`,
`I(a) = ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ofReal √(a z)` (Lebesgue measure), `c = 1/(π√π)`,
`ℓ = fderiv ℝ g v` (a real linear functional), `s = ‖h‖`.

## 1. Overview and differences with the paper

**What is proved.**
- `gaussEnergy_smooth_le` (Lemma 5.6): `a` locally Lipschitz and positive on an open `V`,
  `L ⊆ V` compact. There are `C`, `n₀` such that for all `n ≥ n₀` and all `g ∈ C¹` with
  `tsupport g ⊆ L`: `n^{-1/2} G_n(g) ≤ (c + C/√n) I(a)` and `n^{-1/2} G³_n(g) ≤ (C/√n) I(a)`.
- `tendsto_gaussEnergy_smooth` (Lemma 5.4 + Cor. 5.5 for the model): `a` only *continuous* and
  positive on `V`, `g ∈ C²_c`, `tsupport g ⊆ V`: `n^{-1/2} G_n(g) → c I(a)`.

**Route (README §5.3), different from the paper's.**
1. *Measurable surrogate.* `a` is arbitrary (possibly non-measurable) off `V`. Since
   `modelKernel a n w z` only involves `a w` and `|g(z) - g(w)| = 0` unless `w` is within `r` of
   `tsupport g`, `G_n(g)` does not change if `a` is replaced by any `ã` with `ã = a` on
   `cthickening δ L` and `r ≤ δ` (`gaussEnergy_eq_of_eqOn_cthickening`). The surrogate
   `ã = (cthickening δ L).piecewise a (const a₀)` is measurable (`exists_measurable_eqOn`). All
   Tonelli arguments use `ã`.
2. *Upper bound by transport along segments* (the paper's proof of Lemma 5.6, p. 25):
   `|g(w+h) - g(w)| ≤ ∫_0^1 |Dg(w+th)h| dt`, Tonelli, `v = w + th` (translation invariance of
   `dA`), and the pointwise comparison of model kernels
   `modelKernel a n (v - th) (v - th + h) ≤ majKernel a₀ (a v) e n h` when `|a(v - th) - a(v)| ≤ e`
   (`modelKernel_le_majKernel`). The paper's `O(·)` expansions on p. 25 become:
   - Lipschitz `a` (`e = K|h|`): `majKernel = (1 + K'|h|)² e^{X} n² a² e^{-na|h|²}`,
     `X = nK|h|³`; pointwise `(1+K's)²e^X ≤ 1 + (X + (2K'+K'²)s)e^X` and `X ≤ na|h|²/2` on
     `|h| < r ≤ a₀/(2K)`, so the error is `≲ ‖ℓ‖ ∫ (n|h|⁴ + |h|²) n²a² e^{-na|h|²/2} = O(‖ℓ‖)`,
     against the main term `‖ℓ‖√(na)/√π`. This gives `C/√n` without any `log n` loss.
   - Continuous `a` (`e = ε`, from uniform continuity of `ã` on a compact neighbourhood):
     `majKernel = (1+ε/a₀)² n²a² e^{-n(a - ε)|h|²}` and the *exact* directional moment with
     `b = n(a - ε)`: relative factor `(1+ε/a₀)²(a/(a - ε))^{3/2} ≤ (1 + 2ε/a₀)⁴ → 1`.
3. *Lower bound* (limit only): `Dg` is `B`-Lipschitz (`g ∈ C²_c`), so
   `|Dg(w)h| ≤ |g(w+h) - g(w)| + B|h|²` (`abs_fderiv_apply_le`); the truncated directional
   moment `∫_{|h|<r} |ℓh| e^{-b|h|²} ≥ ‖ℓ‖/(√π b^{3/2}) - ‖ℓ‖√(2π) b^{-3/2} e^{-br²/2}`
   (M03) with `b r_n² ≥ a₀ M² log² n → ∞`; the `B|h|²` term integrates to `B·|tsupport g|_{dA}`,
   which is `o(√n)`.
4. *Limit in `ℝ≥0∞`*: lower bound `cI ≤ X_n + E_n`, `E_n → 0`; upper bounds
   `X_n ≤ (1+u)⁴ c I` for every `u ∈ (0,1]` eventually; squeeze with `liminf`/`limsup`
   (`tendsto_of_le_add_of_le_mul`). **No dominated convergence** (the paper's majorant depends on
   `n`, N-13).
5. *Constant.* `∫ |ℓ h| n²a² e^{-na|h|²} dA(h) = ‖ℓ‖ √(na)/√π` (M03), so after
   `dA(w) = dx dy/π`: `c = 1/(π√π)` (N-01).

**Status.** Proved in the scaffold: all of `Smooth/Transport.lean` except
`lintegral_enorm_fderiv_mul_sqrt_lt_top`; in `Smooth/Majorant.lean`: `sq_mul_exp_le`,
`majKernel_lip_le`, `majKernel_lip_le_uniform`, `majKernel_const_ineq`,
`lintegral_majKernel_const_le`; in `Smooth.lean`: `radius_nonneg`,
`natCast_mul_radius_sq`, `tendsto_exp_neg_mul_log_sq`, `tendsto_of_le_add_of_le_mul`.
To prove (each ≤ ~60 lines): §2.2, the five remaining moments of §2.3, §2.4–§2.7.

**General Lean hints.**
- **`‖(0 : ℂ →L[ℝ] ℝ)‖ₑ` does not simplify with `simp`/`eNorm_zero`** (instance-path mismatch
  for `ContinuousLinearMap` in this Mathlib). Use
  `rw [fderiv_of_notMem_tsupport ℝ hz, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]`
  (`ofReal_norm (x : E) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ`). For real numbers `‖(0:ℝ)‖ₑ = 0` is fine
  (`simp`), and `Real.eNorm_eq_ofReal_abs`.
- `fderiv_of_notMem_tsupport ℝ hz : fderiv ℝ g z = 0` (𝕜 explicit).
- `Continuous.enorm` is deprecated: `Continuous.eNorm`. `push_neg` deprecated: `push Not`.
- Measurability: `fun_prop` proves measurability of `z ↦ ‖fderiv ℝ g z‖ₑ` (via
  `measurable_fderiv`) and of expressions in `a`, `e` when `ha : Measurable a` is in context; for
  compositions with `measurable_modelKernel`, give the inner map explicitly
  (`(measurable_modelKernel ha n).comp (f := fun p => (p.1, p.1 + p.2.1)) (by fun_prop)`),
  otherwise unification times out.
- `lintegral_mul_const' (r) (f) (hr : r ≠ ∞)` and `lintegral_const_mul'` need no measurability.
- `(ENNReal.ofReal √n)⁻¹ = ENNReal.ofReal (√n)⁻¹` for `n ≥ 1`:
  `(ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))).symm`.
- `limsup_le_of_le` has an auto-param first: write `limsup_le_of_le (h := …)`.

## 2. Proofs

### 2.1 Transport (`Smooth/Transport.lean`; proved, recorded for reference)

- `gaussEnergyW ρ a n r f = ∫⁻ w, ∫⁻ h in ball 0 r, ‖f(w+h) - f w‖ₑ * (ρ h * ofReal (modelKernel
  a n w (w+h)))`; `gaussEnergy_eq_gaussEnergyW` (`ρ = 1`), `gaussEnergy3_eq_gaussEnergyW`
  (`ρ h = ofReal (‖h‖ + n‖h‖³ + 1/n)`, `ENNReal.ofReal_mul`).
- `exists_measurable_eqOn`: `a₀` from `IsCompact.exists_forall_le'` (positive lower bound of a
  positive continuous function on a compact, works for `K = ∅`), `C` from
  `IsCompact.exists_bound_of_continuousOn`, `a₁ = max a₀ C`,
  `ã = K.piecewise a (fun _ => a₀)`, measurable by `ContinuousOn.measurable_piecewise`.
- `gaussEnergy_eq_of_eqOn_cthickening`, `gaussEnergy3_eq_of_eqOn_cthickening`:
  `gaussEnergy_congr` with `S = cthickening δ L`; if `w ∉ S` then
  `w ∉ thickening r (tsupport g)` (`thickening_subset_of_subset`,
  `thickening_subset_cthickening_of_le`), and `apply_eq_of_notMem_thickening`.
- `lintegral_enorm_fderiv_congr`: pointwise; off `tsupport g` the derivative is `0`.
- `enorm_sub_le_lintegral_fderiv`: FTC `intervalIntegral.integral_eq_sub_of_hasDerivAt` for
  `t ↦ g(w + t h)` (derivative `fderiv ℝ g (w + t•h) h`), `intervalIntegral.integral_of_le`,
  `eNorm_integral_le_lintegral_eNorm`.
- `abs_fderiv_apply_le`: `Convex.norm_image_sub_le_of_norm_fderiv_le'` on `closedBall w ‖h‖` with
  `φ = Dg(w)`, `‖Dg(x) - Dg(w)‖ ≤ B‖x - w‖ ≤ B‖h‖`; reverse triangle inequality.
- `lintegral_lintegral_lintegral_swap`: three `lintegral_lintegral_swap`, the middle one with
  `Measurable.lintegral_prod_right'`.
- `gaussEnergyW_le_transport` (Steps: FTC pointwise and `lintegral_mul_const`; Tonelli
  `(w,h,t) → (t,h,w)`; for fixed `t ∈ (0,1]`, `h ∈ B(0,r)`:
  `∫⁻ w, D w h t = ∫⁻ v, D (v - t•h) h t` (`lintegral_sub_right_eq_self`) and the comparison
  `hcomp` for `v ∈ tsupport g` (else `Dg v = 0`); the `t`-integral of a constant over `(0,1]`
  is the constant (`Real.volume_Ioc`); swap `h ↔ v`).
- `gaussEnergyW_le_majKernel`: transport with `Φ v h = ofReal (majKernel a₀ (a v) (e h) n h)`;
  `hcomp` from `modelKernel_le_majKernel` with `w = v - t•h`, `dist w v = t‖h‖ ≤ ‖h‖`.

### 2.2 `lintegral_enorm_fderiv_mul_sqrt_lt_top` (to prove)
Hypotheses: `g ∈ C¹`, compact support, `a ≤ a₁` on `tsupport g`.
1. `obtain ⟨C, hC⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv
   one_ne_zero)` (`HasCompactSupport.exists_bound_of_continuous`: `∀ z, ‖fderiv ℝ g z‖ ≤ C`).
2. Pointwise: `‖Dg z‖ₑ * ofReal √(a z) ≤ (tsupport g).indicator (fun _ => ofReal (C * √a₁)) z`:
   on `tsupport g`, `‖Dg z‖ₑ = ofReal ‖Dg z‖ ≤ ofReal C` (`← ofReal_norm`) and `√(a z) ≤ √a₁`
   (`Real.sqrt_le_sqrt`), `← ENNReal.ofReal_mul`; off it, the left side is `0` (hint above;
   `indicator_of_notMem`).
3. `lintegral_mono`, `lintegral_indicator_const (isClosed_tsupport g).measurableSet`, and
   `ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgc.isCompact.measure_lt_top`.

### 2.3 Moments of the majorant (`Smooth/Majorant.lean`)

Common setup: `K' = K/a₀ ≥ 0`, `C₁ = 2K' + K'²`, `C_L = 24K' + 4K'²`. Case `n = 0`:
`majKernel a₀ x e 0 h = 0` (factor `(0:ℝ)^2`), so the left sides are `0` (`simp [majKernel]`),
and the right sides are `≥ 0`. Below `n ≥ 1`, `b = n x > 0`. All integrands are continuous in `h`
(`by fun_prop` after `unfold majKernel`; `|ℓ h|` is continuous), hence measurable.
Proved already: `sq_mul_exp_le`, `majKernel_lip_le`, `majKernel_lip_le_uniform`,
`majKernel_const_ineq`, `lintegral_majKernel_const_le`.

#### `majKernel_lip_le`, `majKernel_lip_le_uniform` (proved; the pointwise bounds)
For `‖h‖ < r ≤ 1`, `Kr ≤ a₀/2`, `x ≥ a₀ > 0`, `K ≥ 0`, with `s = ‖h‖` and `X = nKs³`:
`e^{-n(x - Ks)s²} = e^{-nxs²} e^X`, `X ≤ (nx/2)s²` (as `Ks ≤ Kr ≤ x/2`), and `sq_mul_exp_le`:
- `majKernel a₀ x (Ks) n h ≤ n²x² e^{-nxs²} + n²x² (nKs³ + C₁ s) e^{-(nx/2)s²}`;
- `majKernel a₀ x (Ks) n h ≤ (1 + K')² · n²x² e^{-(nx/2)s²}`.

#### `lintegral_ball_majKernel_lip_le` (to prove)
`∫⁻_{B(0,r)} ‖ℓ h‖ₑ * ofReal (majKernel a₀ x (K‖h‖) n h) ∂dA ≤
ofReal (‖ℓ‖ √(nx)/√π) + ofReal (‖ℓ‖ C_L)`.
1. Pointwise on `ball 0 r` (`mem_ball_zero_iff`): by `majKernel_lip_le` and
   `|ℓh| ≤ ‖ℓ‖ s` (`ℓ.le_opNorm h`, `Real.norm_eq_abs`) in the second term,
   `|ℓh| · majKernel ≤ n²x² · (|ℓh| e^{-bs²}) + (‖ℓ‖n³x²K) · (s⁴ e^{-(b/2)s²})
   + (‖ℓ‖n²x²C₁) · (s² e^{-(b/2)s²})` (note `-(n x/2 · s²) = -((b/2) s²)`; `ring_nf` or
   `show`). Pass to `ℝ≥0∞` with `Real.eNorm_eq_ofReal_abs`, `← ENNReal.ofReal_mul`,
   `ENNReal.ofReal_le_ofReal`, and split the right side with `ENNReal.ofReal_add` (three
   nonnegative terms) and `ENNReal.ofReal_mul`.
2. `setLIntegral_mono' measurableSet_ball`, `setLIntegral_le_lintegral`, `lintegral_add_left`
   twice, `lintegral_const_mul` three times.
3. Values: `lintegral_abs_clm_mul_exp_dA ℓ hb` with
   `n²x² · ‖ℓ‖/(√π b^{3/2}) = ‖ℓ‖√b/√π` (`b^{3/2} = b√b`: `show (3/2:ℝ) = 1 + 1/2`,
   `Real.rpow_add`, `Real.rpow_one`, `← Real.sqrt_eq_rpow`; `n²x² = b²`; `b²/(b√b) = √b` by
   `field_simp` and `Real.sq_sqrt`); `lintegral_norm_pow_four_mul_exp_dA (half_pos hb)`:
   `‖ℓ‖n³x²K · 2/(b/2)³ = 16‖ℓ‖K/x ≤ 16‖ℓ‖K'`; `lintegral_norm_sq_mul_exp_dA (half_pos hb)`:
   `‖ℓ‖n²x²C₁ · 1/(b/2)² = 4‖ℓ‖C₁`.
4. `16K' + 4C₁ = C_L`; combine the two error terms (`← ENNReal.ofReal_add`,
   `ENNReal.ofReal_le_ofReal`, `add_le_add_left`).

#### `lintegral_ball_majKernel_lip_weight_le` (to prove)
Bound `ofReal (‖ℓ‖ (1+K')² (4 + 16/a₀))`. Pointwise on `ball 0 r`: `majKernel_lip_le_uniform`
and `|ℓh| ≤ ‖ℓ‖s` give `|ℓh|(s + ns³) majKernel ≤ (‖ℓ‖(1+K')²n²x²) · (s² e^{-(b/2)s²}) +
(‖ℓ‖(1+K')²n³x²) · (s⁴ e^{-(b/2)s²})`. Integrate over `ℂ` (as in steps 2–3 above):
`‖ℓ‖(1+K')²(n²x² · 4/b² + n³x² · 16/b³) = ‖ℓ‖(1+K')²(4 + 16/x) ≤ ‖ℓ‖(1+K')²(4 + 16/a₀)`.

#### `lintegral_ball_majKernel_lip_le_sqrt` (to prove; per-point form)
`lintegral_ball_majKernel_lip_le`, then the real inequality
`‖ℓ‖√(nx)/√π + ‖ℓ‖C_L ≤ ‖ℓ‖ √x (√n/√π + C_L/√a₀)` (`Real.sqrt_mul (Nat.cast_nonneg n) x`;
`C_L ≤ √x · C_L/√a₀` since `√a₀ ≤ √x` (`Real.sqrt_le_sqrt hx`), `√a₀ > 0`, `C_L ≥ 0`),
`← ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, and
`ofReal (‖ℓ‖ √x κ) = ‖ℓ‖ₑ * ofReal √x * ofReal κ` (`ENNReal.ofReal_mul`, `ofReal_norm`).

#### `lintegral_ball_majKernel_lip_weight3_le_sqrt` (to prove; per-point form)
`ofReal (‖h‖ + n‖h‖³ + 1/n) = ofReal (‖h‖ + n‖h‖³) + ofReal (1/n)` (`ENNReal.ofReal_add`), so
the integrand is `‖ℓh‖ₑ * (ofReal (‖h‖ + n‖h‖³) * Φ) + ofReal (1/n) * (‖ℓh‖ₑ * Φ)`
(`add_mul`, `mul_add`, `mul_left_comm`); `lintegral_add_left` (first summand measurable),
`lintegral_const_mul'`, then `lintegral_ball_majKernel_lip_weight_le` and
`lintegral_ball_majKernel_lip_le_sqrt`:
`≤ ofReal (‖ℓ‖ (1+K')²(4+16/a₀)) + ofReal (1/n) * (‖ℓ‖ₑ * ofReal √x * ofReal κ)`,
`κ = √n/√π + C_L/√a₀`; with `‖ℓ‖ ≤ ‖ℓ‖ √x/√a₀` this is
`≤ ‖ℓ‖ₑ * ofReal √x * ofReal (A₃ + 1/n · κ)`, `A₃ = (1+K')²(4+16/a₀)/√a₀`.

#### `setLIntegral_ball_majKernel_const_le_sqrt` (to prove; per-point form)
`setLIntegral_le_lintegral`, `lintegral_majKernel_const_le`, and
`(1+2ε/a₀)⁴ ‖ℓ‖ √(nx)/√π = ‖ℓ‖ √x · ((1+2ε/a₀)⁴ √n/√π)` (`Real.sqrt_mul`), converted with
`ENNReal.ofReal_mul`, `ofReal_norm`.

### 2.4 Setup lemmas (`Smooth.lean`)

#### `exists_lip_setup` (to prove)
1. `obtain ⟨δ, hδ, hδV⟩ := hL.exists_cthickening_subset_open hV hLV`; `K₁ := cthickening δ L`,
   compact (`hL.cthickening`), `K₁ ⊆ V`.
2. `obtain ⟨K, hK⟩ := (hal.mono hδV).exists_lipschitzOnWith_of_compact hL.cthickening`
   (`K : ℝ≥0`, `LipschitzOnWith K a K₁`; `LocallyLipschitzOn.mono`,
   `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`).
3. `obtain ⟨a₀, a₁, ha₀, ã, hm, hb, heq⟩ := exists_measurable_eqOn hL.cthickening
   (hal.continuousOn.mono hδV) (fun z hz => hapos z (hδV hz))`.
4. Output `δ, a₀, (K : ℝ), ã`: `a₀ ≤ ã z` for all `z`; `EqOn ã a K₁`; for `v ∈ L`,
   `dist w v < δ`: `w ∈ K₁` (`mem_cthickening_of_dist_le w v δ L hv h.le`), `v ∈ K₁`
   (`self_subset_cthickening L hv`), so `|ã w - ã v| = |a w - a v| = dist (a w) (a v) ≤ K dist w v`
   (`heq`, `Real.dist_eq`, `LipschitzOnWith.dist_le_mul hK w hw v hv`).

#### `exists_cont_setup` (to prove)
Steps 1 and 3 as above (with `ha.mono hδV`). `ã` is continuous on `K₁`
(`ContinuousOn.congr (ha.mono hδV) heq`), hence uniformly continuous there
(`hL.cthickening.uniformContinuousOn_of_continuous`). Given `ε > 0`,
`Metric.uniformContinuousOn_iff` gives `η₀ > 0` with `∀ x ∈ K₁, ∀ y ∈ K₁, dist x y < η₀ →
dist (ã x) (ã y) < ε`; take `η = min η₀ δ`: for `v ∈ L`, `dist w v < η` gives `w, v ∈ K₁` and
`|ã w - ã v| < ε` (`Real.dist_eq`). Bounds on `L` from the global bounds.

### 2.5 Lemma 5.6 (fixed `n`), and the pinned `gaussEnergy_smooth_le`

#### `gaussEnergy_le_lip` (to prove)
`κ = √n/√π + C_L/√a₀`.
1. `rw [gaussEnergy_eq_gaussEnergyW]`; `gaussEnergyW_le_majKernel` with `ρ = fun _ => 1`
   (`measurable_const`), `e h = K * ‖h‖` (`by fun_prop`, `≥ 0` by positivity) and `hae`: for
   `v ∈ tsupport g`, `h ∈ ball 0 r`, `dist w v ≤ ‖h‖`: `dist w v < r` (`mem_ball_zero_iff`), so
   `|a w - a v| ≤ K dist w v ≤ K ‖h‖`.
2. Per `v`: `∫⁻ h in ball 0 r, ‖Dg v h‖ₑ * (1 * Φ v h) ≤ ‖Dg v‖ₑ * ofReal √(a v) * ofReal κ`:
   if `v ∈ tsupport g`, `simp only [one_mul]` and `lintegral_ball_majKernel_lip_le_sqrt` with
   `x = a v`; otherwise `Dg v = 0` and the integrand is `‖(0:ℝ)‖ₑ * … = 0` (after
   `rw [fderiv_of_notMem_tsupport ℝ hv]`, `simp`), so the integral is `0`.
3. `lintegral_mono`, `lintegral_mul_const' _ _ ENNReal.ofReal_ne_top`, `lintegral_dA`:
   `G_n(g) ≤ ofReal κ * ((ofReal π)⁻¹ * I(a))`.
4. Multiply by `(ofReal √n)⁻¹` (`mul_le_mul_left'`) and identify the constant: rewrite
   `(ofReal √n)⁻¹ = ofReal (√n)⁻¹`, `(ofReal π)⁻¹ = ofReal π⁻¹` (`ENNReal.ofReal_inv_of_pos`),
   gather with `← ENNReal.ofReal_mul` (nonnegative factors), `mul_comm`/`mul_assoc`, and
   `(√n)⁻¹ · κ · π⁻¹ = 1/(π√π) + C_L/(π√a₀)/√n` (`field_simp`, `ring`).

#### `gaussEnergy3_le_lip` (to prove)
As above with `gaussEnergy3_eq_gaussEnergyW`, `ρ h = ofReal (‖h‖ + n‖h‖³ + 1/n)` (measurable),
and per `v ∈ tsupport g` the bound `lintegral_ball_majKernel_lip_weight3_le_sqrt`:
`≤ ‖Dg v‖ₑ * ofReal √(a v) * ofReal κ₃`, `κ₃ = A₃ + (1/n) κ`. After integrating and multiplying by
`(ofReal √n)⁻¹`: `(√n)⁻¹ κ₃ π⁻¹ = (A₃/√n + 1/(n√π) + C_L/(n√n √a₀))/π ≤
(A₃ + 1/√π + C_L/√a₀)/π/√n`, using `1/n ≤ 1/√n` and `1/(n√n) ≤ 1/√n` for `n ≥ 1`
(`Real.sqrt_le_self_iff`: `√n ≤ n`; `1 ≤ √n`). Finish with `ENNReal.ofReal_le_ofReal`.

#### `gaussEnergy_smooth_le` (pinned; to prove)
1. `obtain ⟨δ, hδ, a₀, ha₀, K, hK, ã, hm, hbd, heq, hlip⟩ := exists_lip_setup hV hal hapos hL hLV`.
2. `ρ₀ = min δ (min 1 (a₀/(2(K+1)))) > 0`. `obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
   (((tendsto_radius M).eventually (ge_mem_nhds hρ₀)).and (eventually_ge_atTop 1))`. For
   `n ≥ n₀`: `r_n ≤ δ`, `r_n ≤ 1`, `K r_n ≤ a₀/2` (`K r_n ≤ K a₀/(2(K+1)) ≤ a₀/2` when `r_n ≥ 0`;
   `K r_n ≤ 0` otherwise; or: `K * r_n ≤ K * (a₀/(2(K+1)))` by `mul_le_mul_of_nonneg_left`, then
   `K a₀/(2(K+1)) ≤ a₀/2` by `div_le_iff₀` and `nlinarith`).
3. `C₁ = C_L/(π√a₀)`, `C₃ = (A₃ + 1/√π + C_L/√a₀)/π` (with `K' = K/a₀`), `C = max C₁ C₃`.
4. For `n ≥ n₀` and `g` (`intro n hn g hg _ hgL`; the `HasCompactSupport g` argument is not
   needed, see Requests):
   - `rw [gaussEnergy_eq_of_eqOn_cthickening hr heq hgL, gaussEnergy3_eq_of_eqOn_cthickening hr
     heq hgL, lintegral_enorm_fderiv_congr (a := a) (a' := ã) h']` with
     `h' : EqOn a ã (tsupport g)` (from `heq.symm` and
     `hgL.trans (self_subset_cthickening L)`).
   - `gaussEnergy_le_lip`/`gaussEnergy3_le_lip` for `ã`, with `hbd` restricted to
     `tsupport g ⊆ L` and `hlip` restricted to `v ∈ tsupport g`, `dist w v < r_n ≤ δ`.
   - Constants: `ENNReal.ofReal_le_ofReal` + `gcongr` (`C₁ ≤ C`, `C₃ ≤ C`: `le_max_left`,
     `le_max_right`; `0 ≤ √n`), then `mul_le_mul_right'`.
   `hM` is not used (see Requests).

### 2.6 Lemma 5.4: upper and lower bounds (fixed `n`)

#### `gaussEnergy_le_cont` (to prove)
As `gaussEnergy_le_lip` with `e h = ε` (constant, `measurable_const`), `ρ = 1`; `hae` from
`hcont` (`dist w v ≤ ‖h‖ < r`). Per `v ∈ tsupport g`: `setLIntegral_ball_majKernel_const_le_sqrt`
with `x = a v`: `≤ ‖Dg v‖ₑ * ofReal √(a v) * ofReal ((1+2ε/a₀)⁴ √n/√π)`. Integrate
(`lintegral_mul_const'`, `lintegral_dA`) and multiply by `(ofReal √n)⁻¹`:
`(√n)⁻¹ (1+2ε/a₀)⁴ (√n/√π) π⁻¹ = (1+2ε/a₀)⁴/(π√π)`.

#### `enorm_fderiv_mul_le_setLIntegral_add` (to prove; per-point lower bound)
Let `L = tsupport g`, `k h = ofReal (modelKernel a n w (w + h))`, `E = e^{-n a₀ r²/2}`.
- `w ∉ L`: `Dg w = 0`, the left side is `0` (`‖0‖ₑ` hint), `zero_le`.
- `w ∈ L`: `ℓ = Dg w`, `x = a w ≥ a₀ > 0`, `b = n x > 0` (`hn`).
  (a) From `ofReal_le_setLIntegral_ball_abs_clm_mul_exp_dA ℓ hb hr`, multiplied by
  `ofReal (n²x²)` (`mul_le_mul_left'`, `mul_add`, `← lintegral_const_mul'`), and
  `modelKernel_add` (`ofReal (n²x²) * ofReal (|ℓh| e^{-b‖h‖²}) = ‖ℓh‖ₑ * k h`):
  `ofReal (‖ℓ‖ √b/√π) ≤ ∫⁻_{B(0,r)} ‖ℓh‖ₑ * k h + ofReal (‖ℓ‖ √(2π) √b e^{-br²/2})`
  (real identities `n²x² · ‖ℓ‖/(√π b^{3/2}) = ‖ℓ‖√b/√π` and
  `n²x² · ‖ℓ‖√(2π)/b^{3/2} = ‖ℓ‖√(2π)√b`, as in §2.3).
  (b) `e^{-br²/2} ≤ E` (`b ≥ n a₀`, `Real.exp_le_exp`), and
  `ofReal (‖ℓ‖ √b/√π) = ‖ℓ‖ₑ * ofReal √x * ofReal (√n/√π)`,
  `ofReal (‖ℓ‖ √(2π) √b E) = ‖ℓ‖ₑ * ofReal √x * ofReal (√n √(2π) E)` (`Real.sqrt_mul`).
  (c) `‖ℓh‖ₑ ≤ ‖g(w+h) - g w‖ₑ + ofReal (B ‖h‖²)` (`abs_fderiv_apply_le hg hB w h`,
  `Real.eNorm_eq_ofReal_abs`, `ENNReal.ofReal_add`), so (`add_mul`, `lintegral_add_right` with
  the continuous summand, `setLIntegral_le_lintegral`)
  `∫⁻_{B} ‖ℓh‖ₑ k ≤ ∫⁻_{B} ‖g(w+h) - g w‖ₑ k + ∫⁻ ofReal (B‖h‖²) k`, and
  `∫⁻ ofReal (B‖h‖²) k = ofReal (B n²x²) * ofReal (1/b²) = ofReal B`
  (`modelKernel_add`, `lintegral_norm_sq_mul_exp_dA hb`).
  (d) `L.indicator (fun _ => ofReal B) w = ofReal B` (`indicator_of_mem`); assemble with
  `add_le_add`, `add_assoc`.

#### `gaussEnergy_ge` (to prove)
1. `gaussEnergy_eq`; `lintegral_mono` with `enorm_fderiv_mul_le_setLIntegral_add`, then
   `lintegral_add_right` (the second summand `w ↦ L.indicator … w + ‖Dg w‖ₑ * ofReal √(a w) *
   ofReal (…)` is measurable: `measurable_const.indicator (isClosed_tsupport g).measurableSet`,
   `by fun_prop` with `ha`).
2. Evaluate: `∫⁻ ‖Dg‖ₑ * ofReal √a * ofReal κ ∂dA = ofReal κ * ((ofReal π)⁻¹ * I)`
   (`lintegral_mul_const'`, `lintegral_dA`), `∫⁻ L.indicator (fun _ => ofReal B) ∂dA =
   ofReal B * dA L` (`lintegral_indicator_const`), `lintegral_add_left` for the sum.
3. Multiply by `(ofReal √n)⁻¹` (`mul_le_mul_left'`, `mul_add`) and simplify:
   `(√n)⁻¹(√n/√π)π⁻¹ = 1/(π√π)`, `(√n)⁻¹ B = B/√n`, `(√n)⁻¹ √n √(2π) E π⁻¹ = √(2π)/π · E`
   (convert with `ENNReal.ofReal_inv_of_pos`, `← ENNReal.ofReal_mul`, then `congr 1; field_simp`).
   (`n a₀ r²/2` is written `n * a₀ * r ^ 2 / 2` in the statement.)

### 2.7 Lemma 5.4: the limit

#### `tendsto_of_le_add_of_le_mul` (proved)
`liminf`: `c - E_n ≤ X_n` and `c - E_n → c` (`ENNReal.Tendsto.sub`, `0 ≠ ∞`);
`limsup ≤ (1+u)⁴ c` for all `u ∈ (0,1]` and `(1+u)⁴ c → c` as `u → 0⁺`.

#### `tendsto_gaussEnergy_smooth_aux` (to prove)
`L = tsupport g`, `I = I(a) < ∞` (`lintegral_enorm_fderiv_mul_sqrt_lt_top (hg.of_le
(by norm_num)) hgc` with the upper bound `a₁` from `hbd`).
`obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hgc.fderiv ℝ)
(hg.fderiv_right (m := 1) (by norm_num)) one_ne_zero` (signature
`(hf : HasCompactSupport f) (h'f : ContDiff 𝕂 n f) (hn : n ≠ 0) : ∃ C, LipschitzWith C f`).
Apply `tendsto_of_le_add_of_le_mul` with `X_n = (ofReal √n)⁻¹ * G_n(g)`, `c = ofReal (1/(π√π)) * I`,
`E_n = ofReal (B/√n) * dA L + ofReal (√(2π)/π * e^{-(a₀M²/2) log² n}) * I`.
- `E_n → 0`: `(B:ℝ)/√n → 0` (`tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
  tendsto_natCast_atTop_atTop)`), `ENNReal.tendsto_ofReal` (`ofReal 0 = 0`),
  `ENNReal.Tendsto.mul_const` with `dA L ≠ ∞` (`(dA_lt_top hgc).ne`); second term:
  `tendsto_exp_neg_mul_log_sq (c := a₀ * M ^ 2 / 2)` (`> 0` by `hM`, `ha₀`) times the constant
  (`Tendsto.const_mul`), `ENNReal.tendsto_ofReal`, `ENNReal.Tendsto.mul_const` with `I ≠ ∞`;
  sum: `Tendsto.add` (`0 + 0 = 0`; `ℝ≥0∞` has `ContinuousAdd`).
- Lower bound, eventually (`eventually_ge_atTop 1`): `gaussEnergy_ge` with `r = r_n ≥ 0`
  (`radius_nonneg hM.le n`) and `hbd`; rewrite the exponent:
  `n * a₀ * r_n ^ 2 / 2 = a₀ * M ^ 2 / 2 * log n ^ 2` (`natCast_mul_radius_sq`; `ring`).
- Upper bound: given `u ∈ (0,1]`, `ε = u * a₀ / 2 ∈ (0, a₀/2]`; `obtain ⟨η, hη, hη'⟩ := hunif ε _`;
  eventually `n ≥ 1` and `r_n < η` (`(tendsto_radius M).eventually (gt_mem_nhds hη)`); then
  `gaussEnergy_le_cont` (with `hcont v hv w h := hη' v hv w (h.trans hrη)`) gives
  `X_n ≤ ofReal ((1 + 2ε/a₀)⁴/(π√π)) * I = ofReal ((1+u)⁴) * (ofReal (1/(π√π)) * I)`
  (`2ε/a₀ = u` by `field_simp`; `← ENNReal.ofReal_mul`, `mul_assoc`, `div_eq_mul_one_div`).

#### `tendsto_gaussEnergy_smooth` (pinned; to prove)
1. `obtain ⟨δ, hδ, a₀, a₁, ha₀, ã, hm, hbd, heq, hunif⟩ :=
   exists_cont_setup hV ha hapos hgc.isCompact hgV` (`L = tsupport g`).
2. `I(a) = I(ã)`: `lintegral_enorm_fderiv_congr` with `EqOn a ã (tsupport g)` (`heq.symm`,
   `self_subset_cthickening`).
3. Eventually `r_n ≤ δ` (`(tendsto_radius M).eventually (ge_mem_nhds hδ)`), and then
   `G_n^a(g) = G_n^{ã}(g)` (`gaussEnergy_eq_of_eqOn_cthickening hr heq subset_rfl n`).
4. `(tendsto_gaussEnergy_smooth_aux hm ha₀ hbd hunif hM hg hgc).congr'` with the eventual
   equality (`EventuallyEq`, `.symm`), and rewrite the limit with step 2.

### 2.8 Hypotheses check (pinned statements)
- `tendsto_gaussEnergy_smooth`: `hV` (thickening inside `V`), `ha` (surrogate, uniform
  continuity), `hapos` (`a₀ > 0`), `hM` (`r_n ≥ 0` and `e^{-a₀M² log²n/2} → 0`), `hg` (`C²`:
  `Dg` Lipschitz), `hgc` (compactness of `tsupport g`), `hgV`: all used.
- `gaussEnergy_smooth_le`: `hV`, `hal`, `hapos`, `hL`, `hLV` used; **`hM` unused**; the binder
  `HasCompactSupport g →` is implied by `tsupport g ⊆ L` and `hL`.

## 3. Lean statements

Verbatim from the scaffold (proofs removed; regenerate with the extraction script after any statement change).

```lean
-- CountingStatistics/Smooth/Transport.lean
/-- The Gaussian energy with a weight `ρ(z - w)`, in the variables `(w, h)`, `z = w + h`:
`∫∫_{|h|<r} |f(w+h) - f(w)| ρ(h) n² a(w)² e^{-n a(w)|h|²} dA(h) dA(w)`.  For `ρ = 1` this is
`gaussEnergy`, for `ρ(h) = |h| + n|h|³ + 1/n` it is `gaussEnergy3`. -/
noncomputable def gaussEnergyW (ρ : ℂ → ℝ≥0∞) (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r,
    ‖f (w + h) - f w‖ₑ * (ρ h * ENNReal.ofReal (modelKernel a n w (w + h))) ∂dA ∂dA

/-- `gaussEnergy` is the weighted energy with weight `1`. -/
theorem gaussEnergy_eq_gaussEnergyW (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy a n r f = gaussEnergyW (fun _ => 1) a n r f

/-- `gaussEnergy3` is the weighted energy with weight `|h| + n|h|³ + 1/n`. -/
theorem gaussEnergy3_eq_gaussEnergyW (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f =
      gaussEnergyW (fun h => ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3 + 1 / n)) a n r f

/-- A continuous positive function on a compact set `K` agrees on `K` with a measurable function
with global bounds `0 < a₀ ≤ ã ≤ a₁`. -/
theorem exists_measurable_eqOn {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (ha : ContinuousOn a K) (hpos : ∀ z ∈ K, 0 < a z) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∃ ã : ℂ → ℝ, Measurable ã ∧ (∀ z, a₀ ≤ ã z ∧ ã z ≤ a₁) ∧
      EqOn ã a K

/-- Changing the coefficient outside a `δ`-neighbourhood of `L ⊇ tsupport g` does not change the
Gaussian energy at radius `r ≤ δ`. -/
theorem gaussEnergy_eq_of_eqOn_cthickening {a ã : ℂ → ℝ} {L : Set ℂ} {δ r : ℝ} (hr : r ≤ δ)
    (hã : EqOn ã a (cthickening δ L)) {g : ℂ → ℝ} (hgL : tsupport g ⊆ L) (n : ℕ) :
    gaussEnergy a n r g = gaussEnergy ã n r g

/-- `gaussEnergy3` version of `gaussEnergy_eq_of_eqOn_cthickening`. -/
theorem gaussEnergy3_eq_of_eqOn_cthickening {a ã : ℂ → ℝ} {L : Set ℂ} {δ r : ℝ} (hr : r ≤ δ)
    (hã : EqOn ã a (cthickening δ L)) {g : ℂ → ℝ} (hgL : tsupport g ⊆ L) (n : ℕ) :
    gaussEnergy3 a n r g = gaussEnergy3 ã n r g

/-- The limit integral `∫ |∇g| √a` only depends on `a` on `tsupport g`. -/
theorem lintegral_enorm_fderiv_congr {g : ℂ → ℝ} {a a' : ℂ → ℝ} (h : EqOn a a' (tsupport g))
    (μ : Measure ℂ) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ∂μ =
      ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a' z) ∂μ

/-- The limit integral `∫ |∇g| √a dx dy` is finite for `g ∈ C¹_c` and `a` bounded above on
`tsupport g`. -/
theorem lintegral_enorm_fderiv_mul_sqrt_lt_top {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {a : ℂ → ℝ} {a₁ : ℝ} (ha : ∀ z ∈ tsupport g, a z ≤ a₁) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) < ∞

/-- Fundamental theorem of calculus along a segment:
`|g(w+h) - g(w)| ≤ ∫_0^1 |Dg(w + th) h| dt`. -/
theorem enorm_sub_le_lintegral_fderiv {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (w h : ℂ) :
    ‖g (w + h) - g w‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (w + t • h) h‖ₑ

/-- First order Taylor bound from below: `|Dg(w) h| ≤ |g(w+h) - g(w)| + B |h|²` if `Dg` is
`B`-Lipschitz. -/
theorem abs_fderiv_apply_le {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ≥0}
    (hB : LipschitzWith B (fderiv ℝ g)) (w h : ℂ) :
    |fderiv ℝ g w h| ≤ |g (w + h) - g w| + B * ‖h‖ ^ 2

/-- Tonelli for three variables: `∫∫∫ G(x,y,z) dκ dν dμ = ∫∫∫ G(x,y,z) dμ dν dκ`. -/
theorem lintegral_lintegral_lintegral_swap {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SFinite μ] [SFinite ν] [SFinite κ] {G : α → β → γ → ℝ≥0∞}
    (hG : Measurable fun p : α × β × γ => G p.1 p.2.1 p.2.2) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, G x y z ∂κ ∂ν ∂μ = ∫⁻ z, ∫⁻ y, ∫⁻ x, G x y z ∂μ ∂ν ∂κ

/-- Transport along segments (proof of Lemma 5.6, p. 25): if `Φ v h` dominates the model kernel
at the points `v - th` of the segment, then the weighted energy of `g ∈ C¹` is at most
`∫∫_{|h|<r} |Dg(v) h| ρ(h) Φ(v, h) dA(h) dA(v)`. -/
theorem gaussEnergyW_le_transport {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ}
    (ha : Measurable a) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) {Φ : ℂ → ℂ → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) (n : ℕ) (r : ℝ)
    (hcomp : ∀ v ∈ tsupport g, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ h ∈ ball (0 : ℂ) r,
      ENNReal.ofReal (modelKernel a n (v - t • h) (v - t • h + h)) ≤ Φ v h) :
    gaussEnergyW ρ a n r g ≤
      ∫⁻ v, ∫⁻ h in ball (0 : ℂ) r, ‖fderiv ℝ g v h‖ₑ * (ρ h * Φ v h) ∂dA ∂dA

/-- Transport with the majorant `majKernel`: if `|a(w) - a(v)| ≤ e(h)` whenever `v ∈ tsupport g`
and `|w - v| ≤ |h| < r`, then
`G_ρ(g) ≤ ∫∫_{|h|<r} |Dg(v) h| ρ(h) majKernel a₀ (a v) (e h) n h dA(h) dA(v)`. -/
theorem gaussEnergyW_le_majKernel {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ}
    (ha : Measurable a) {a₀ : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z)
    {e : ℂ → ℝ} (he : Measurable e) (he0 : ∀ h, 0 ≤ e h) {r : ℝ}
    (hae : ∀ v ∈ tsupport g, ∀ h ∈ ball (0 : ℂ) r, ∀ w, dist w v ≤ ‖h‖ → |a w - a v| ≤ e h)
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (n : ℕ) :
    gaussEnergyW ρ a n r g ≤
      ∫⁻ v, ∫⁻ h in ball (0 : ℂ) r,
        ‖fderiv ℝ g v h‖ₑ * (ρ h * ENNReal.ofReal (majKernel a₀ (a v) (e h) n h)) ∂dA ∂dA

-- CountingStatistics/Smooth/Majorant.lean
/-- Pointwise bound behind the Lipschitz case: for `0 ≤ s ≤ 1`,
`(1 + K's)² e^X ≤ 1 + (X + (2K' + K'²) s) e^X` (from `e^{-X} ≥ 1 - X`). -/
theorem sq_mul_exp_le {K' s X : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + K' * s) ^ 2 * Real.exp X ≤ 1 + (X + (2 * K' + K' ^ 2) * s) * Real.exp X

/-- Pointwise form of the Lipschitz majorant on `|h| < r` (with `r ≤ 1`, `K r ≤ a₀/2`):
`majKernel ≤ n²x² e^{-nx|h|²} + n²x² (nK|h|³ + (2K' + K'²)|h|) e^{-nx|h|²/2}`, `K' = K/a₀`. -/
theorem majKernel_lip_le {a₀ x K r : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hK : 0 ≤ K)
    (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) {h : ℂ} (hh : ‖h‖ < r) :
    majKernel a₀ x (K * ‖h‖) n h ≤
      (n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x * ‖h‖ ^ 2)) +
        (n : ℝ) ^ 2 * x ^ 2 * ((n : ℝ) * K * ‖h‖ ^ 3 + (2 * (K / a₀) + (K / a₀) ^ 2) * ‖h‖) *
          Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))

/-- Uniform form of the Lipschitz majorant on `|h| < r`:
`majKernel ≤ (1 + K/a₀)² n²x² e^{-nx|h|²/2}`. -/
theorem majKernel_lip_le_uniform {a₀ x K r : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hK : 0 ≤ K)
    (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) {h : ℂ} (hh : ‖h‖ < r) :
    majKernel a₀ x (K * ‖h‖) n h ≤
      (1 + K / a₀) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2)))

/-- Lipschitz case, weight `1`: for `x ≥ a₀ > 0`, `K ≥ 0`, `r ≤ 1`, `K r ≤ a₀/2`,
`∫_{|h|<r} |ℓ(h)| majKernel a₀ x (K|h|) n h dA(h) ≤ ‖ℓ‖ √(nx)/√π + ‖ℓ‖ (24 K/a₀ + 4 (K/a₀)²)`. -/
theorem lintegral_ball_majKernel_lip_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h) ∂dA ≤
      ENNReal.ofReal (‖ℓ‖ * √(n * x) / √π) +
        ENNReal.ofReal (‖ℓ‖ * (24 * (K / a₀) + 4 * (K / a₀) ^ 2))

/-- Lipschitz case, weight `|h| + n|h|³` (the relative error of (21), NOTEBOOK N-12):
`∫_{|h|<r} |ℓ(h)| (|h| + n|h|³) majKernel a₀ x (K|h|) n h dA(h) ≤
‖ℓ‖ (1 + K/a₀)² (4 + 16/a₀)`. -/
theorem lintegral_ball_majKernel_lip_weight_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) ∂dA ≤
      ENNReal.ofReal (‖ℓ‖ * ((1 + K / a₀) ^ 2 * (4 + 16 / a₀)))

/-- The real inequality behind `lintegral_majKernel_const_le`: for `x ≥ a₀ > 0`,
`0 ≤ ε ≤ a₀/2`, `n > 0`: `(1 + ε/a₀)² n²x² / (n(x - ε))^{3/2} ≤ (1 + 2ε/a₀)⁴ √(nx)`
(with `y = x/(x-ε) ∈ [1, 1 + 2ε/a₀]`, the left side is `(1 + ε/a₀)² y^{3/2} √(nx)`). -/
theorem majKernel_const_ineq {a₀ x ε : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hε : 0 ≤ ε)
    (hε' : ε ≤ a₀ / 2) {n : ℝ} (hn : 0 < n) :
    (1 + ε / a₀) ^ 2 * (n ^ 2 * x ^ 2) / (n * (x - ε)) ^ (3 / 2 : ℝ) ≤
      (1 + 2 * ε / a₀) ^ 4 * √(n * x)

/-- Continuous case: for `x ≥ a₀ > 0` and `0 ≤ ε ≤ a₀/2`,
`∫ |ℓ(h)| majKernel a₀ x ε n h dA(h) ≤ (1 + 2ε/a₀)⁴ ‖ℓ‖ √(nx)/√π`. -/
theorem lintegral_majKernel_const_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x ε : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x)
    (hε : 0 ≤ ε) (hε' : ε ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x ε n h) ∂dA ≤
      ENNReal.ofReal ((1 + 2 * ε / a₀) ^ 4 * (‖ℓ‖ * √(n * x) / √π))

/-- Per-point form of `lintegral_ball_majKernel_lip_le` (Lemma 5.6):
`∫_{|h|<r} |ℓ(h)| majKernel a₀ x (K|h|) n h dA(h) ≤ ‖ℓ‖ √x (√n/√π + C_L/√a₀)`,
`C_L = 24 K/a₀ + 4 (K/a₀)²`. -/
theorem lintegral_ball_majKernel_lip_le_sqrt (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h) ∂dA ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √x *
        ENNReal.ofReal (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀)

/-- Per-point bound for the weight `|h| + n|h|³ + 1/n` of `gaussEnergy3` (Lemma 5.6):
`≤ ‖ℓ‖ √x (A₃ + (1/n)(√n/√π + C_L/√a₀))`, `A₃ = (1 + K/a₀)² (4 + 16/a₀)/√a₀`. -/
theorem lintegral_ball_majKernel_lip_weight3_le_sqrt (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ}
    (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3 + 1 / n) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) ∂dA ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √x *
        ENNReal.ofReal ((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ +
          1 / n * (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀))

/-- Per-point form of `lintegral_majKernel_const_le` on a disc (Lemma 5.4, upper bound). -/
theorem setLIntegral_ball_majKernel_const_le_sqrt (ℓ : ℂ →L[ℝ] ℝ) {a₀ x ε : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hε : 0 ≤ ε) (hε' : ε ≤ a₀ / 2) (n : ℕ) (r : ℝ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x ε n h) ∂dA ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √x * ENNReal.ofReal ((1 + 2 * ε / a₀) ^ 4 * (√n / √π))

-- CountingStatistics/Smooth.lean
/-- `r_n ≥ 0` for `M ≥ 0` (`log n ≥ 0` for `n : ℕ`). -/
theorem radius_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ M * Real.log n / √n

/-- `n r_n² = M² log² n` for `n ≥ 1`. -/
theorem natCast_mul_radius_sq {n : ℕ} (hn : 0 < n) (M : ℝ) :
    (n : ℝ) * (M * Real.log n / √n) ^ 2 = M ^ 2 * Real.log n ^ 2

/-- `e^{-c log² n} → 0` for `c > 0` (the Gaussian tail outside `|h| < r_n`). -/
theorem tendsto_exp_neg_mul_log_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(c * Real.log n ^ 2))) atTop (𝓝 0)

/-- Setup for Lemma 5.6: near the compact `L ⊆ V`, a locally Lipschitz positive coefficient
agrees with a measurable function bounded below by `a₀ > 0` on `L`, which is `K`-Lipschitz at
scale `δ` around `L`. -/
theorem exists_lip_setup {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V) (hal : LocallyLipschitzOn V a)
    (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ ã : ℂ → ℝ, Measurable ã ∧
      (∀ z ∈ L, a₀ ≤ ã z) ∧ EqOn ã a (cthickening δ L) ∧
      ∀ v ∈ L, ∀ w, dist w v < δ → |ã w - ã v| ≤ K * dist w v

/-- Setup for Lemma 5.4: near the compact `L ⊆ V`, a continuous positive coefficient agrees with
a measurable function with bounds `a₀ ≤ ã ≤ a₁` on `L`, uniformly continuous at `L`. -/
theorem exists_cont_setup {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V) (ha : ContinuousOn a V)
    (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∃ ã : ℂ → ℝ, Measurable ã ∧
      (∀ z ∈ L, a₀ ≤ ã z ∧ ã z ≤ a₁) ∧ EqOn ã a (cthickening δ L) ∧
      ∀ ε > 0, ∃ η > 0, ∀ v ∈ L, ∀ w, dist w v < η → |ã w - ã v| ≤ ε

/-- Lemma 5.6 for fixed `n` and radius `r` (measurable Lipschitz coefficient):
`n^{-1/2} G_n(g) ≤ (1/(π√π) + C_L/(π√a₀ √n)) ∫ |∇g| √a`, `C_L = 24 K/a₀ + 4 (K/a₀)²`. -/
theorem gaussEnergy_le_lip {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ K r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hK : 0 ≤ K) (hr1 : r ≤ 1)
    (hKr : K * r ≤ a₀ / 2) (hlip : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ K * dist w v)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g ≤
      ENNReal.ofReal (1 / (π * √π) + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / (π * √a₀) / √n) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)

/-- The `gaussEnergy3` part of Lemma 5.6 for fixed `n` and radius `r`:
`n^{-1/2} G³_n(g) ≤ (C₃/√n) ∫ |∇g| √a`. -/
theorem gaussEnergy3_le_lip {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ K r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hK : 0 ≤ K) (hr1 : r ≤ 1)
    (hKr : K * r ≤ a₀ / 2) (hlip : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ K * dist w v)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy3 a n r g ≤
      ENNReal.ofReal (((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ + 1 / √π +
          (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) / π / √n) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)

/-- **Lemma 5.6** (corrected constant `1/(π√π)`, NOTEBOOK N-01), for the Gaussian model energy,
uniformly in `g ∈ C¹` supported in `L`; the second inequality bounds the relative error term
`G³_n` of (21) (with the `|z-w|` term of NOTEBOOK N-12), which is what is needed to make the
`(1 + O(1/√n))` of Lemma 5.3 rigorous. -/
theorem gaussEnergy_smooth_le {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hal : LocallyLipschitzOn V a) (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLV : L ⊆ V) (M : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ L →
        (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (1 / (π * √π) + C / √n) *
              ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ∧
          (ENNReal.ofReal √n)⁻¹ * gaussEnergy3 a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (C / √n) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)

/-- Upper bound for a coefficient which varies by at most `ε ≤ a₀/2` at scale `r` around
`tsupport g`: `n^{-1/2} G_n(g) ≤ ((1 + 2ε/a₀)⁴/(π√π)) ∫ |∇g| √a`. -/
theorem gaussEnergy_le_cont {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ ε r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hε : 0 ≤ ε)
    (hε' : ε ≤ a₀ / 2) (hcont : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ ε)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g ≤
      ENNReal.ofReal ((1 + 2 * ε / a₀) ^ 4 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)

/-- Per-point lower bound behind `gaussEnergy_ge`: for every `w`,
`|∇g(w)| √a(w) √n/√π ≤ ∫_{|h|<r} |g(w+h) - g(w)| n² a(w)² e^{-n a(w)|h|²} dA(h)
  + 𝟙_{tsupport g}(w) B + |∇g(w)| √a(w) √n √(2π) e^{-n a₀ r²/2}`. -/
theorem enorm_fderiv_mul_le_setLIntegral_add {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ≥0}
    (hB : LipschitzWith B (fderiv ℝ g)) {a : ℂ → ℝ} {a₀ r : ℝ} (ha₀ : 0 < a₀)
    (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) (w : ℂ) :
    ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal (√n / √π) ≤
      ∫⁻ h in ball (0 : ℂ) r,
          ‖g (w + h) - g w‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA +
        ((tsupport g).indicator (fun _ => ENNReal.ofReal B) w +
          ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) *
            ENNReal.ofReal (√n * √(2 * π) * Real.exp (-(n * a₀ * r ^ 2 / 2))))

/-- Lower bound (first-order Taylor expansion and Gaussian tail): if `Dg` is `B`-Lipschitz, then
`(1/(π√π)) ∫ |∇g| √a ≤ n^{-1/2} G_n(g) + (B/√n) |tsupport g|_{dA}
  + (√(2π)/π) e^{-n a₀ r²/2} ∫ |∇g| √a`. -/
theorem gaussEnergy_ge {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ≥0}
    (hB : LipschitzWith B (fderiv ℝ g)) {a : ℂ → ℝ} (ha : Measurable a) {a₀ r : ℝ}
    (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / (π * √π)) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ≤
      (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g + ENNReal.ofReal (B / √n) * dA (tsupport g) +
        ENNReal.ofReal (√(2 * π) / π * Real.exp (-(n * a₀ * r ^ 2 / 2))) *
          ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)

/-- Squeeze in `ℝ≥0∞`: a lower bound `c ≤ X n + E n` with `E n → 0` and upper bounds
`X n ≤ (1 + u)⁴ c` for every `u ∈ (0, 1]` give `X n → c`. -/
theorem tendsto_of_le_add_of_le_mul {X E : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hE : Tendsto E atTop (𝓝 0)) (hlow : ∀ᶠ n in atTop, c ≤ X n + E n)
    (hup : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ᶠ n in atTop, X n ≤ ENNReal.ofReal ((1 + u) ^ 4) * c) :
    Tendsto X atTop (𝓝 c)

/-- Lemma 5.4 for a measurable coefficient which is bounded and uniformly continuous at
`tsupport g` (all hypotheses on `tsupport g` only). -/
theorem tendsto_gaussEnergy_smooth_aux {a : ℂ → ℝ} (ha : Measurable a) {a₀ a₁ : ℝ}
    (ha₀ : 0 < a₀) {g : ℂ → ℝ} (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z ∧ a z ≤ a₁)
    (hunif : ∀ ε > 0, ∃ η > 0, ∀ v ∈ tsupport g, ∀ w, dist w v < η → |a w - a v| ≤ ε)
    {M : ℝ} (hM : 0 < M) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)))

/-- **Lemma 5.4 and Corollary 5.5** (corrected constant `1/(π√π)`, NOTEBOOK N-01) for the
Gaussian model energy: for a continuous coefficient `a > 0` on the open set `V` and `g ∈ C²_c`
with `tsupport g ⊆ V`, `n^{-1/2} G_n(g) → (1/(π√π)) ∫ |∇g| √a dx dy`. -/
theorem tendsto_gaussEnergy_smooth {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (ha : ContinuousOn a V) (hapos : ∀ z ∈ V, 0 < a z) {M : ℝ} (hM : 0 < M) {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)))
```

## 4. NOTEBOOK candidates (pp. 22–26, checked on the PDF page images)

Already in the consolidated NOTEBOOK (confirmed independently here): N-01 (constant; p. 24 last
display, p. 26 `2/π` → `4/π`; checked by `lintegral_abs_clm_mul_exp_dA`, proved in Lean), N-11,
N-12 (relative error `O(|z-w|)`; the `gaussEnergy3` bound absorbs it), N-13 (DCT majorant
depends on `n`, `c_Q` undefined, value `½√π√c_Q‖∇f‖_{L¹}` should be `√c_Q‖∇f‖_{L¹}/(2√π)`),
N-16 (`ΔQ(w - 1/√n)` → `ΔQ(w - zt/√n)`, p. 25), N-22 (Lemma 5.3).

New (proposed):
1. **(G, minor) p. 25, proof of Lemma 5.6: "Let `K′ ⊂ S̊_Q` be any compact set that contains
   `Ω`."** After the translation the `w`-integral runs over `Ω + zt/√n`, `|z| ≤ δ log n`, which is
   not contained in `Ω`; "replacing `Ω + zt/√n` by `K′`" needs `K′ ⊇ Ω + B(0, δ log n/√n)`, e.g.
   `K′ = {dist(·, Ω̄) ≤ d_K/4}` and `n ≥ n₀`. Moreover the final step, from
   `‖∇f‖_{L¹} O(1/√n)` to the stated `(C/√n)‖∇f √ΔQ‖_{L¹}`, uses `inf_{K′} ΔQ > 0`
   (`√ΔQ ≥ c > 0` on `K′ ⊃ supp ∇f`). Both hold for `K′` a compact neighbourhood of `Ω̄` in `S̊_Q`;
   the formalization uses `cthickening δ L ⊆ V`.
2. **(C, minor) p. 25: "`(1/n)𝒦_n(w − zt/√n, w − zt/√n) = ΔQ(w) + O(|z|/√n)`".** From (16) and
   the Lipschitz bound of `ΔQ` the error is `O(|z|/√n + 1/n)`; the `1/n` is not dominated by
   `|z|/√n` for `|z| < n^{-1/2}`. Harmless (it contributes `O(1/n)` relatively).
3. **(S) Lemma 5.4 needs neither dominated convergence nor the pointwise limit.** The upper bound
   follows from the proof of Lemma 5.6 with the modulus of continuity `m(ρ)` of `ΔQ` in place of
   its Lipschitz constant: `n² ΔQ(w′)² e^{-nΔQ(w′)|h|²} ≤ (1 + m/a₀)² n² ΔQ(w)² e^{-n(ΔQ(w) − m)|h|²}`
   for `|w′ − w| ≤ |h| < r_n`, and the exact Gaussian moment with `b = n(ΔQ(w) − m)` gives the
   relative factor `(1 + m/a₀)²(1 − m/a₀)^{-3/2} → 1`; the lower bound follows from
   `|f(w+h) − f(w)| ≥ |∇f(w)·h| − C|h|²` and the Gaussian tail outside `|h| < δ_n`
   (`e^{-a₀δ² log² n/2}`). Only continuity of `ΔQ` and `f ∈ C²_c` are needed (`C¹_c` would also
   do: the Taylor error is then `≤ m(δ_n) |h|`, `m` the modulus of continuity of `∇f`, which
   contributes `O(m(δ_n)√n) = o(√n)`; the formalization uses `C²_c` as pinned).
4. **(S) The directional moment without polar coordinates.** `∫ |e·h| e^{-b|h|²} dA(h) =
   1/(√π b^{3/2})` for a unit vector `e`: rotate `e` to `(1,0)` and use Fubini:
   `(1/π)∫|x|e^{-bx²}dx ∫e^{-by²}dy = (1/π)(1/b)√(π/b)`. This replaces
   `∫_0^{2π}|cos θ|dθ = 4`, `∫_0^∞ r²e^{-r²}dr = √π/4` (pp. 24, 26).
5. **(C) Lemma 5.6 with the truncation.** The paper keeps `∫_0^{δ log n}` and then integrates
   `r² e^{-ΔQ r²}` over `(0, ∞)`; for an upper bound the truncation can simply be dropped (the
   integrand is nonnegative), which is what the formalization does. The relative error
   `e^{CnK|h|³}` is controlled pointwise (`e^X ≤ 1 + X e^X`, `X ≤ nΔQ|h|²/2` on `|h| ≤ δ_n`), and
   integrates to `O(1)` against the main term `O(√n)`: the `C/√n` of Lemma 5.6 has no `log n`
   loss.

## 5. Requests
1. **`gaussEnergy_smooth_le` (pinned): `hM : 0 < M` is not needed** (`r_n → 0` for every real `M`,
   and the upper bounds only use `r_n ≤ ρ₀`; for `M ≤ 0`, `r_n ≤ 0` and the energies vanish). An
   implementation following §2.5 leaves `hM` unused and the linter will flag it. Proposal: drop
   `hM` (callers in M06 pass it; it only generalizes).
2. `gaussEnergy_smooth_le`: the `HasCompactSupport g →` binder is redundant (implied by
   `tsupport g ⊆ L`, `IsCompact L`); the implementer will `intro` it as `_`. Proposal: drop it,
   or accept the anonymous binder.
3. For M03 `gaussEnergy3_le`: see `M03_Gaussian.md` Requests (`hr` unused).
4. M06 can use `tendsto_gaussEnergy_smooth` with `a = fun _ => a₁` and `V = univ`
   (`continuousOn_const`, `isOpen_univ`): `gaussEnergy (fun _ => a₁) n r g = a₁² H_n(g)` for the
   frozen energy of README §5.4, and `gaussEnergyW_le_transport` for the comparison of Lemma 5.9.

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

- All 11 `sorry`s of `Transport.lean`, `Majorant.lean`, `Smooth.lean` are proved following §2.2–§2.7.
- New helpers: `abs_mul_majKernel_lip_le`, `abs_mul_weight_majKernel_lip_le`,
  `ofReal_norm_mul_sqrt_mul`, `le_sqrt_mul_div` (`Majorant.lean`);
  `lintegral_lintegral_ball_le`, `inv_mul_ofReal_mul_inv_mul`,
  `ofReal_le_setLIntegral_ball_modelKernel`, `lintegral_norm_sq_mul_modelKernel_dA`,
  `tendsto_error_term`, `eventually_le_one_add_pow` (`Smooth.lean`).
- `gaussEnergy3_le_lip`: the constant `C₃` is reached more simply than in §2.5, from `1/n ≤ 1`
  and `√n/n ≤ 1` (no comparison with `√n`).
- `gaussEnergy_smooth_le`: `C = max C₁ C₃`; no use of `hM` (it is not a hypothesis any more).
