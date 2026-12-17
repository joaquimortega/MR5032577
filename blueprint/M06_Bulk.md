# M06 — The bulk theorem (`Bulk.lean`, `Bulk/*.lean`) and M07b (`GinibreBulk.lean`)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** The `dA` API is in `Kernel.lean`:
> `ae_dA` (§4.1) and `setLIntegral_dA` moved there, and the instances `sFinite_dA`,
> `isAddRightInvariant_dA` are inferred from the Haar instance `CS.isAddHaarMeasure_dA`;
> `dA_lt_top` is Mathlib's `IsCompact.measure_lt_top`.
> `apply_eq_of_support_subset_of_notMem_thickening` moved from `Bulk/Energy.lean` to
> `Gaussian.lean`, and `lintegral_swap3` (`Bulk/Compare.lean`) is Tau Ceti's
> `lintegral_lintegral_lintegral_rotate`.

**Paper.** Section 5, pp. 21–29 (Proposition 5.1, Lemmas 5.2–5.9, Corollaries 5.5, 5.8, proof
of Theorem 1.1); Theorem 1.1, p. 5; Corollary 5.8, p. 27.

**Files.** `Bulk/Limits.lean` (truncation radius, normalisation, two abstract `liminf`
lemmas in `ℝ≥0∞`), `Bulk/Potential.lean` (regularity and bounds of `a = qLap Q`; comparison
of `[f]^{√a}` and `[f]^1`), `Bulk/Energy.lean` (pair energy and Gaussian energy: elementary
facts), `Bulk/Compare.lean` (Lemma 5.9: mollification vs Gaussian energy),
`Bulk/Lower.lean` (lower bound), `Bulk/Upper.lean` (upper bound), `Bulk.lean` (pinned
statements), `GinibreBulk.lean` (pinned M07b statements). Imports:
`Limits`, `Potential (→ BV)`, `Energy (→ GaussEnergy, BV)`, `Compare (→ Energy, Gaussian)`,
`Lower (→ Limits, Potential, Compare, Smooth, Reduction)`, `Upper (→ Limits, Potential,
Energy, Smooth, Reduction)`, `Bulk (→ BV, Smooth, Reduction, Determinantal, Perimeter, Lower,
Upper)`, `GinibreBulk (→ Bulk, Ginibre)`.

**Depends on** (Lean names used, all as pinned or as in the M02 scaffold):
* M00: `pairEnergy`, `gaussEnergy`, `gaussEnergy3`, `modelKernel`, `weightedVariation`,
  `qLap`, `dA`, `BulkPotential`, `IsReproducingFamily`, `KernelEstimates`, `corrKernel`,
  `kernelVariance`, `numberVariance`, `measureTheoreticBoundary`, Ginibre definitions.
* M01 `Kernel.lean`: `isReproducingFamily_corrKernel`, `pairEnergy_indicator_eq`,
  `kernelVariance_le_lintegral_diag`; helpers `lintegral_dA`, `integrable_dA_iff`,
  `sFinite_dA` (instance), `continuous_corrKernel`, `IsReproducingFamily.measurable_enorm_sq`,
  `IsReproducingFamily.lintegral_lintegral_swap`.
* M01b `Determinantal.lean`: `numberVariance_eq_kernelVariance`.
* M02 `BV*.lean`: `weightedVariation_le_lintegral` (B1), `lintegral_le_weightedVariation`
  (B2 corrected), `weightedVariation_eq_lintegral`, `weightedVariation_le_liminf` (B4),
  `tendsto_lintegral_mollify_sub` (B5), `weightedVariation_le_of_le_on`,
  `weightedVariation_const_mul` (B6), `weightedVariation_mollify_le_mul` (B3),
  `lintegral_norm_sub_comp_add_le` (B7), `weightedVariation_congr_ae`, `mollify`, `stdBump`,
  `tendsto_stdBump_rOut`, `contDiff_mollify`, `support_mollify_subset`,
  `tsupport_mollify_subset`, `hasCompactSupport_mollify`, `integrable_mollify`,
  `lintegral_mollify_le`, `mollify_sub`, `mollify_comp_add_right`.
* M02b `Perimeter.lean`: `weightedVariation_indicator_eq_lintegral` ((24), for every measurable
  `A ⊆ L`, no finite-perimeter hypothesis).
* M03 `Gaussian.lean`: `gaussEnergy3_le` (no `hr`: `G³ ≤ ofReal (r + n r³ + 1/n) G`),
  `lintegral_norm_rpow_mul_exp_dA`; helpers `tendsto_radius` (`r_n → 0`), `dA_ball`,
  `dA_lt_top`, `setLIntegral_dA`, `setLIntegral_ball_eq` (translation in a disc integral),
  `isAddRightInvariant_dA` (instance), `modelKernel_add`, `measurable_modelKernel`,
  `gaussEnergy_eq` (the `(w, h)` form), `gaussEnergy_congr` (only `a` near `f`'s non-constancy
  matters), `gaussEnergy_le_lintegral` (finiteness for bounded `a`).
* M04 `Reduction.lean`: `exists_pairEnergy_gaussEnergy`; helpers `Reduction.continuous_qLap`,
  `Reduction.exists_measurable_ae_eq`, `Reduction.pairEnergy_congr_ae`.
* M04a `Polarization.lean`: `norm_diag_sub_le`.
* M05 `Smooth.lean`: `tendsto_gaussEnergy_smooth`, `gaussEnergy_smooth_le` (explicit `M : ℝ`, no
  `hM`, no `HasCompactSupport g`); helper `radius_nonneg`.
* M07 `Ginibre.lean`: `ginibre_isOrthonormalPolys`, `qLap_ginibreQ`, `ginibre_bulkPotential`,
  `ginibre_kernelEstimates`.

**Provides.** The pinned (★) `prop51`, `prop51_printed_false`, `theorem11`,
`theorem11_hausdorff`, `cor58`, `theorem11_ginibre`, `prop51_printed_false_ginibre`. Nothing else
is used by other modules.

**Proved in the scaffold:** `inv_ofReal_sqrt_mul_ofReal`, `ofReal_sqrt_mul_inv_ofReal_sqrt_mul`,
`ae_dA`, `exists_norm_corrKernel_diag_le`, `theorem11_hausdorff`, `theorem11_ginibre` (and, in
M02, `mollify_comp_add_right`, (B5), (B7)).

**Removed as duplicates of main** (use main's): `truncRadius_nonneg` (= M05 `radius_nonneg`),
`tendsto_truncRadius` (= M03 `tendsto_radius`), `continuous_qLap` (= `Reduction.continuous_qLap`),
`pairEnergy_congr_ae` (= `Reduction.pairEnergy_congr_ae`), `exists_measurable_modification`
(replaced by `Reduction.exists_measurable_ae_eq` and `Integrable.congr`).

## 1. Overview and route

Notation: `a = qLap Q`, `ω = fun z => √(a z)`, `c = 1/(π√π)`, `r_n = M log n / √n`,
`F_n(f) = pairEnergy (K n) f`, `G_n(f) = gaussEnergy a n r_n f`, `G³_n = gaussEnergy3 a n r_n`,
`x_n(·) = (ofReal √n)⁻¹ * ·` (the normalisation), `‖f‖₁ = ∫⁻ ‖f z‖ₑ` (volume),
`[f]^ω = weightedVariation ω f`, `[f]^1 = weightedVariation (fun _ => 1) f`,
`f_k = mollify (stdBump k) f` (radius `r_k := (stdBump k).rOut = 1/(k+1) → 0`).

The route is README §5.4–5.6, with these precisions:
* **Lower bound** (`Bulk/Lower.lean`). For the Gaussian energy:
  `c [f]^ω ≤ liminf x_n(G_n(f))`. If `[f]^ω = ∞`: frozen coefficient
  (`G_n(f) ≥ (a₀/a₁)² G^{a₁}_n(f)`), mollification does not increase the constant-coefficient
  energy (Minkowski + translation invariance), M05 for constant `a₁`, (B1), (B4), (B5), and
  `[f]^ω ≤ √a₁ [f]^1` ⟹ `[f]^1 = ∞` ⟹ the `liminf` is `∞` (NOTEBOOK N-04). If `[f]^ω < ∞`:
  corrected Lemma 5.9, `G_n(f_φ) ≤ (1 + m/a₀)² (G_n(f) + m T √n [f]^1)` with `m` the oscillation
  of `a` at the scale `φ.rOut` (`gaussEnergy_mollify_le`), M05 for `f_k`, (B1), (B4), (B5) and
  the abstract lemma `le_liminf_of_approx`. Then for the pair energy via M04 (second conjunct),
  `gaussEnergy3_le`, finiteness of `G_n(f)` and the lemma `liminf_le_liminf_of_le_mul_add`.
* **Upper bound** (`Bulk/Upper.lean`). For fixed `n` and every mollification `f_φ`:
  `F_n(f) ≤ F_n(f_φ) + F_n(f - f_φ)`, `F_n(f - f_φ) ≤ 2 (n a₁ + C) ‖f - f_φ‖_{L¹(dA)}`
  (reproducing property and `norm_diag_sub_le` on `L₁`), M04 (first conjunct) and M05
  (`gaussEnergy_smooth_le`, both conjuncts) for `f_φ`, then (B2), (B3): `∫|∇f_φ| ω ≤ [f_φ]^ω ≤
  (1+η)[f]^ω`; let `φ.rOut → 0` (B5), then `η → 0`. This gives, uniformly in `f`,
  `F_n(f) ≤ (√n/(π√π) + C) [f]^ω + (C/n) ‖f‖₁` (`exists_pairEnergy_le`), hence the `limsup`
  bound and Corollary 5.8.
* `prop51`: reduce to measurable `f` (a.e.-modification), then
  `tendsto_of_le_liminf_of_limsup_le`.
* Theorem 1.1: `Var = kernelVariance` (M01b), `F_n(𝟙_A) = 2 kernelVariance` (M01), factor `½`.

**Differences from the paper** (all NOTEBOOK entries exist): constant `1/(π√π)` (N-01),
support in the bulk (N-03), `liminf` and `[f] = ∞` (N-04), Lemma 5.3's uniformity is not used
(N-22: M04 has additive errors), Lemma 5.4's dominated convergence is not used (N-13),
Corollary 5.8 with `O(1) = C([𝟙_A] + 1)` and `A ⊆ L` (N-15), `theorem11_hausdorff` for every
Borel `A` (N-20: (24) for infinite perimeter by Federer's criterion, in M02b).

**Measurability.** `prop51` assumes only `Integrable f` (a.e.-strongly measurable). All
internal lemmas take `Measurable f`; `Reduction.exists_measurable_ae_eq` (with
`Integrable.congr`), `Reduction.pairEnergy_congr_ae` and `weightedVariation_congr_ae` reduce to
that case.

**The coefficient outside `U`.** `a = qLap Q` is uncontrolled off `U` (it may be `≤ 0`). Every
comparison is first localised: for `w ∉ thickening r S` (with `support f ⊆ S`) the inner
integrand `‖f z - f w‖ₑ` vanishes on `ball w r`. Hence the bounds hold only for `r_n` small, i.e.
eventually in `n`.

**Standing setup for a compact `L ⊆ U`** (used in several proofs; `U` open, `a` continuous on
`U`, `a > 0` on `U`):
`δ₀ > 0` with `cthickening (2δ₀) L ⊆ U` (`exists_cthickening_two_mul_subset`),
`L₁ := cthickening δ₀ L`, `L₂ := cthickening (2δ₀) L` (compact: `hL.cthickening`;
`L ⊆ L₁ ⊆ L₂ ⊆ U`: `self_subset_cthickening`, `cthickening_mono`), constants
`0 < a₀ ≤ a₁` with `a₀ ≤ a ≤ a₁` on `L₂` (`exists_pos_bounds`). Eventually in `n`:
`n ≥ 1` (`eventually_ge_atTop 1`) and `r_n < δ₀`
(`(tendsto_order.1 (tendsto_radius M)).2 δ₀ hδ₀`), whence
`thickening r_n L ⊆ cthickening r_n L ⊆ L₁` (`thickening_subset_cthickening`,
`cthickening_mono`). Eventually in `k`: `r_k ≤ δ₀`, whence `support f_k ⊆ thickening r_k L ⊆ L₁`
and `tsupport f_k ⊆ cthickening r_k L ⊆ L₁` (M02 3.1).

## 2. `Bulk/Limits.lean`

### 2.3 `tendsto_gaussEnergy3_factor`
Sum of three terms (`Tendsto.add`, `add_zero`): `r_n → 0` (M03 `tendsto_radius`); `1/n → 0`
(`tendsto_one_div_atTop_nhds_zero_nat`); `n r_n³ = M³ (log n)³ / √n` for `n ≥ 1`
(`(√n)² = n`, `Real.sq_sqrt`; use `Tendsto.congr'` with `eventually_ge_atTop 1`) and
`(log x)³ / √x → 0` from `isLittleO_log_rpow_rpow_atTop 3 (s := 1/2)`
(`(fun x => log x ^ 3) =o[atTop] fun x => x ^ (1/2)`, then `.tendsto_div_nhds_zero`; the
statement has `log x ^ (3 : ℝ)`: `Real.rpow_natCast`), times `M³`.

### 2.4 `inv_ofReal_sqrt_mul_ofReal`, `ofReal_sqrt_mul_inv_ofReal_sqrt_mul`
`hn : 0 < n` gives `0 < √n` (`Real.sqrt_pos.2 (Nat.cast_pos.2 hn)`).
`(ofReal √n)⁻¹ = ofReal (√n)⁻¹` (`ENNReal.ofReal_inv_of_pos`), then
`← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))` and `div_eq_inv_mul`.
Second: `← mul_assoc`, `ENNReal.mul_inv_cancel` (`ofReal √n ≠ 0`: `ENNReal.ofReal_pos.2`;
`≠ ⊤`: `ENNReal.ofReal_ne_top`), `one_mul`.

### 2.5 `le_ofReal_inv_mul_of_le_add_mul`
`x ≤ y + ofReal d * x`, `x ≠ ⊤`, `0 ≤ d < 1`. `ofReal (1 - d) * x + ofReal d * x =
ofReal 1 * x = x` (`← add_mul`, `← ENNReal.ofReal_add`, `sub_add_cancel`, `ENNReal.ofReal_one`).
So `ofReal (1 - d) * x + ofReal d * x ≤ y + ofReal d * x`; cancel (`ENNReal.add_le_add_iff_right`,
`ofReal d * x ≠ ⊤`: `ENNReal.mul_ne_top`): `ofReal (1 - d) * x ≤ y`. Finally
`x = ofReal (1 - d)⁻¹ * (ofReal (1 - d) * x)` (`ENNReal.ofReal_inv_of_pos`, `← mul_assoc`,
`ENNReal.inv_mul_cancel` with `ofReal (1-d) ≠ 0, ≠ ⊤`) and `mul_le_mul_left'`.

### 2.6 `le_liminf_of_approx`
Hypotheses: `∀ᶠ k, Tendsto (y k) atTop (𝓝 (ℓ k))`; `V ≤ liminf ℓ`; `c j → 1`, `c j ≠ ⊤`;
`e j → 0`; `∀ j, ∀ᶠ k, ∀ᶠ n, y k n ≤ c j * (x n + e j)`. Let `X := liminf x atTop`.
1. Fix `j`; let `Fj t := c j * (t + e j)`: monotone (`mul_le_mul_left'`, `add_le_add_right`) and
   continuous (`ENNReal.continuous_const_mul (hctop j)` composed with `continuous_id.add continuous_const`).
   `Monotone.map_liminf_of_continuousAt` (`Mathlib/Topology/Order/LiminfLimsup.lean`; boundedness
   arguments are automatic in a complete lattice) gives `Fj X = liminf (Fj ∘ x)`.
2. For every `k` in `{k | Tendsto (y k) … ∧ ∀ᶠ n, y k n ≤ Fj (x n)}` (eventually):
   `ℓ k = liminf (y k)` (`Filter.Tendsto.liminf_eq`) `≤ liminf (Fj ∘ x)` (`liminf_le_liminf`)
   `= Fj X`. Hence `liminf ℓ ≤ Fj X` (`liminf_le_of_frequently_le'` applied to
   `Eventually.frequently`), so `V ≤ c j * (X + e j)` for all `j`.
3. `c j * (X + e j) → 1 * (X + 0) = X` (`ENNReal.Tendsto.mul hc (Or.inl one_ne_zero)
   (tendsto_const_nhds.add he) (Or.inr ENNReal.one_ne_top)`); `le_of_tendsto'` gives `V ≤ X`.

### 2.7 `liminf_le_liminf_of_le_mul_add`
`x n ≤ c n * (y n + e n)` eventually, `c → 1`, `e → 0`. Let `Y := liminf y`. If `Y = ⊤`,
`le_top`. Otherwise use `le_of_forall_gt_imp_ge_of_dense`: let `Z > Y`; pick `Y < Y' < Z`
(`exists_between`), so `Y' ≠ ⊤`. (i) `∃ᶠ n, y n < Y'`: otherwise `∀ᶠ n, Y' ≤ y n` and
`Y' ≤ liminf y` (`le_liminf_of_le`), contradiction. (ii) `c n * (Y' + e n) → Y' < Z`
(`ENNReal.Tendsto.mul` as in 2.6), so `∀ᶠ n, c n * (Y' + e n) < Z` (`Filter.Tendsto.eventually_lt_const`).
(iii) Combine (`Frequently.and_eventually`): frequently
`x n ≤ c n (y n + e n) ≤ c n (Y' + e n) < Z`, hence `liminf x ≤ Z`
(`liminf_le_of_frequently_le'`).

## 3. `Bulk/Potential.lean`

### 3.1 (continuity of `qLap Q`: use M04's `Reduction.continuous_qLap hQ.contDiff`)

### 3.2 `contDiffAt_qLap`
Rewrite `qLap Q` with `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane Q`
(`Δ Q = fun x => iteratedFDeriv ℝ 2 Q x ![1, 1] + iteratedFDeriv ℝ 2 Q x ![I, I]`;
`unfold qLap`, `open scoped Laplacian`). For `z ∈ U`: `(hQ z hz).contDiffAt (n := 3)` (`AnalyticAt.contDiffAt`), then
`ContDiffAt.iteratedFDeriv_right (m := 1) (i := 2) h (by norm_num)` gives
`ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 Q) z`; compose with the evaluation maps
(`(ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ v).contDiff.contDiffAt.comp z h`), add, `div_const`;
rewrite `qLap Q` as in 3.1 (`funext`).

### 3.3 `contDiffOn_sqrt_qLap`
For `z ∈ U`: `(contDiffAt_qLap hQ hz).sqrt (hpos z hz).ne'` (`ContDiffAt.sqrt`) and
`.contDiffWithinAt`; `ContDiffOn` is `∀ z ∈ U, ContDiffWithinAt …`.

### 3.4 `locallyLipschitzOn_qLap`
`intro z hz`; `obtain ⟨K, t, ht, hlip⟩ := (contDiffAt_qLap hQ hz).exists_lipschitzOnWith`
(`ContDiffAt.exists_lipschitzOnWith`, `Mathlib/Analysis/Calculus/ContDiff/RCLike.lean`);
`exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩`. (`U` is not convex, so
`ContDiffOn.locallyLipschitzOn` does not apply.)

### 3.5 `exists_pos_bounds`
If `K = ∅`: `⟨1, 1, one_pos, le_rfl, by simp⟩`. Otherwise `hK.exists_isMinOn hne ha` and
`hK.exists_isMaxOn hne ha` (`Mathlib/Topology/Order/Compact.lean`) give `z₀, z₁ ∈ K`;
`a₀ := a z₀ > 0` (`hpos`), `a₁ := a z₁`, `a₀ ≤ a₁` (`isMinOn` at `z₁`).

### 3.6 `exists_pos_forall_dist_lt`
`Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous ha) m hm`;
`Real.dist_eq`.

### 3.7 `exists_cthickening_two_mul_subset`
`obtain ⟨δ, hδ, h⟩ := hL.exists_cthickening_subset_open hU hLU`; take `δ/2`
(`mul_div_cancel₀`).

### 3.8 `weightedVariation_one_le`
`weightedVariation_le_of_le_on hK hW hKW hf (ω₁ := fun _ => 1)
(ω₂ := fun z => 1/√a₀ * √(a z))` with `h₂`: product of nonnegatives; `h`: for `z ∈ W`,
`1 = (1/√a₀) √a₀ ≤ (1/√a₀) √(a z)` (`Real.sqrt_le_sqrt (ha z hz)`, `√a₀ > 0`:
`Real.sqrt_pos.2 ha₀`, `div_mul_cancel₀`). Then `weightedVariation_const_mul` with
`c := 1/√a₀ ≥ 0`.

### 3.9 `weightedVariation_sqrt_le`
`weightedVariation_le_of_le_on hK hW hKW hf (ω₂ := fun _ => √a₁ * 1)`: `√(a z) ≤ √a₁`
(`Real.sqrt_le_sqrt`), `√a₁ * 1 ≥ 0`; then `weightedVariation_const_mul (Real.sqrt_nonneg _)
(fun _ => 1) f` (the weight `fun z => √a₁ * (fun _ => 1) z` is `fun _ => √a₁ * 1` by `rfl`).

## 4. `Bulk/Energy.lean`

### 4.1 `ae_dA` — **proved**
`Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) volume`.
(`lintegral_dA : ∫⁻ f ∂dA = (ofReal π)⁻¹ * ∫⁻ f` is M01's, in `Kernel.lean`.)

### 4.2, 4.3 (reduction to measurable `f`: use M04's `Reduction.exists_measurable_ae_eq
hf.aestronglyMeasurable hL.measurableSet hfL`, giving `g` measurable, `support g ⊆ L`,
`f =ᵐ g`; `Integrable g` is `hf.congr hfg`; `Reduction.pairEnergy_congr_ae`)

### 4.4 `pairEnergy_le_add`
(Only `g` needs to be measurable: the splitting of the integrals uses the measurability of the
first summand `‖g z - g w‖ₑ |K|²`; `f` is arbitrary.) Pointwise
`‖f z - f w‖ₑ ≤ ‖g z - g w‖ₑ + ‖(f - g) z - (f - g) w‖ₑ` (`f z - f w = (g z - g w) +
((f-g) z - (f-g) w)` by `simp; ring`, `eNorm_add_le`); multiply by `‖K z w‖ₑ ^ 2` (`add_mul`).
`lintegral_mono` twice, then split: inner `lintegral_add_left` (the first summand is
measurable in `w`: `hg`, `hK.comp (measurable_const.prodMk measurable_id)`), outer
`lintegral_add_left` (`z ↦ ∫⁻ w, A z w ∂dA` measurable by `Measurable.lintegral_prod_right'`
applied to the uncurried `A`, measurable from `hg`, `hK`; `dA` is s-finite).

### 4.5 `pairEnergy_le_diag`
`‖h z - h w‖ₑ ≤ ‖h z‖ₑ + ‖h w‖ₑ` (`eNorm_sub_le`). Split as in 4.4 (measurability from `hh` and
`hK.measurable n`):
`F(h) ≤ ∫⁻ z ‖h z‖ₑ ∫⁻ w ‖K n z w‖ₑ² + ∫⁻ z ∫⁻ w ‖h w‖ₑ ‖K n z w‖ₑ²` (`lintegral_const_mul'`).
First: `∫⁻ w, ‖K n z w‖ₑ ^ 2 ∂dA = ∫⁻ w, ‖K n w z‖ₑ ^ 2 ∂dA` (`hK.norm_symm n z w`, then
`enorm` of equal norms: `← ofReal_norm`, as in M01's `IsReproducingFamily.lintegral_lintegral_swap`) `= ‖K n z z‖ₑ`
(`hK.reproducing n z`). Second: swap (`lintegral_lintegral_swap`, `AEMeasurable` from the
measurability above; cf. M01's `IsReproducingFamily.lintegral_lintegral_swap`) and use
`hK.reproducing n w` directly. Sum: `two_mul`.

### 4.5b `pairEnergy_le_of_support_subset`
4.5, then pointwise `‖h z‖ₑ * ‖K n z z‖ₑ ≤ ofReal B * ‖h z‖ₑ`: if `h z = 0` trivial; otherwise
`z ∈ S`, `‖K n z z‖ₑ = ofReal ‖K n z z‖ ≤ ofReal B` (`ofReal_norm`, `ENNReal.ofReal_le_ofReal`);
`lintegral_mono`, `lintegral_const_mul'`, `mul_assoc`.

### 4.6 `gaussEnergy_lt_top`
(Finiteness needed to absorb `C G³_n ≤ C (r_n + n r_n³ + 1/n) G_n` into the left side of
`G_n ≤ F_n + …`, review rv1.) Hypotheses: `Integrable f`, `support f ⊆ S`, `0 < a₀`,
`a₀ ≤ a ≤ a₁` on `T := thickening r S`. Put `a' := fun w => max a₀ (min (a w) (max a₀ a₁))`:
`a₀ ≤ a' ≤ max a₀ a₁` everywhere and `a' = a` on `T` (`min_eq_left`, `max_eq_right`).
1. `gaussEnergy a n r f = gaussEnergy a' n r f`: M03's `gaussEnergy_congr (S := T)` with
   `EqOn a a' T` and, for `w ∉ T`, `z ∈ ball w r`: `f z = 0 = f w` (`w ∉ S ⊆ T` if `r > 0`; if
   `r ≤ 0` the ball is empty; `z ∈ S` would give `w ∈ T` by `mem_thickening_iff`).
2. M03's `gaussEnergy_le_lintegral ha₀ (bounds for a') (hfi.aemeasurable.smul_measure _)`
   (`AEMeasurable f dA`; `dA` is a multiple of `volume`) gives
   `≤ ofReal (n (max a₀ a₁ + (max a₀ a₁)²/a₀)) * ∫⁻ ‖f‖ₑ ∂dA`.
3. `∫⁻ ‖f‖ₑ ∂dA = (ofReal π)⁻¹ ∫⁻ ‖f‖ₑ < ⊤` (`lintegral_dA`, `hfi.hasFiniteIntegral`);
   `ENNReal.mul_lt_top`.

### 4.7 `ofReal_mul_gaussEnergy_const_le`
Push the constant inside both integrals (`← lintegral_const_mul'`, `ofReal ≠ ⊤`) and use
`lintegral_mono` twice with the pointwise bound, for `z ∈ ball w r`:
`ofReal ((a₀/a₁)²) * (‖f z - f w‖ₑ * ofReal (n² a₁² e^{-n a₁ s²})) ≤
‖f z - f w‖ₑ * ofReal (n² a(w)² e^{-n a(w) s²})` (`s = ‖z - w‖`). If `w ∈ T := thickening r S`:
`(a₀/a₁)² a₁² = a₀² ≤ a(w)²` (`a₁ ≥ a₀ > 0`, `div_pow`, `div_mul_cancel₀`, `pow_le_pow_left`)
and `e^{-n a₁ s²} ≤ e^{-n a(w) s²}` (`Real.exp_le_exp`, `a(w) ≤ a₁`, `n s² ≥ 0`); combine with
`← ENNReal.ofReal_mul`, `mul_left_comm`. If `w ∉ T`: `f z = f w = 0` as in 4.6, both sides `0`.
(No measurability needed.)

### 4.8 `gaussEnergy_const_eq`
(M03 helpers shorten this: `gaussEnergy_eq` gives the `(w, h)` form directly, with
`modelKernel_add`; then swap and pull out the constant as below.)
`modelKernel (fun _ => b) n w z = modelKernel (fun _ => b) n 0 (z - w)` (`simp [modelKernel]`).
Inner integral: `∫⁻ z in ball w r, F z ∂dA = ∫⁻ h in ball 0 r, F (w + h) ∂dA` (write as
`∫⁻ z, (ball w r).indicator F z ∂dA` with `lintegral_indicator measurableSet_ball`; then
`lintegral_add_right_eq_self` — `dA` is translation invariant: `Measure.IsAddRightInvariant`
instance for `c • volume` — and `w + h ∈ ball w r ↔ h ∈ ball 0 r`: `mem_ball`,
`dist_eq_norm`, `add_sub_cancel_left`; `add_comm`). Then swap the `w` and `h` integrals
(`lintegral_lintegral_swap` with `dA.restrict (ball 0 r)` and `dA`; measurable since `f` is)
and pull out the constant `ofReal (modelKernel …)` (`lintegral_const_mul`).

### 4.9 `gaussEnergy_const_mollify_le`
Rewrite both sides with 4.8 (for `f_φ`: measurable because continuous,
`(contDiff_mollify φ hfi.locallyIntegrable (n := 0)).continuous.measurable`). By
`lintegral_mono` (`setLIntegral_mono`) it suffices: for every `h`,
`∫⁻ w ‖f_φ (w + h) - f_φ w‖ₑ ∂dA ≤ ∫⁻ w ‖f (w + h) - f w‖ₑ ∂dA`. By `lintegral_dA` both sides
are `(ofReal π)⁻¹ *` the volume integrals. Now `f_φ (· + h) - f_φ = mollify φ (Δ_h f)` with
`Δ_h f := fun z => f (z + h) - f z` (`mollify_comp_add_right`, `mollify_sub φ
(hfi.comp_add_right h) hfi`), and `lintegral_mollify_le φ (Δ_h f).aestronglyMeasurable`.

## 5. `Bulk/Compare.lean` (Lemma 5.9, corrected)

`transCst a₀ a₁ := a₁² Γ(5/2) (2/a₀)^{5/2} / π` (implemented; `≥ 0` for `a₀ > 0`:
`Real.Gamma_pos_of_pos`, `Real.rpow_nonneg`).

### 5.1 `modelKernel_shift_le`
Real inequality. Put `A := a v ∈ [a₀, a₁]`, `A' := a v'`, `s := ‖z - v‖ = ‖z' - v'‖`, so
`modelKernel a n v' z' = n² A'² e^{-n A' s²}` (rewrite with `hzz`). From `|A' - A| ≤ m ≤ a₀/2`:
`a₀/2 ≤ A - m ≤ A' ≤ A + m` (`abs_le`).
1. `A'² ≤ (1 + m/a₀)² A²`: `0 ≤ A' ≤ A + m ≤ A (1 + m/a₀)` (`m ≤ m A / a₀` as `A/a₀ ≥ 1`;
   `le_div_iff₀`), then `pow_le_pow_left` and `mul_pow`.
2. `e^{-n A' s²} ≤ e^{-n A s²} e^{n m s²}` (`-(nA's²) ≤ -(nAs²) + nms²` since `A' ≥ A - m`,
   `n s² ≥ 0`; `Real.exp_le_exp`, `← Real.exp_add`).
3. `e^{n m s²} ≤ 1 + n m s² e^{n m s²}`: from `Real.add_one_le_exp (-x)`, i.e.
   `1 - x ≤ e^{-x}`, multiply by `e^x > 0`: `e^x - x e^x ≤ 1` (`Real.exp_neg`,
   `mul_inv_cancel₀`).
4. `n² A² e^{-nAs²} · n m s² e^{nms²} = n³ m s² A² e^{-n(A-m)s²} ≤ n³ m a₁² s² e^{-n (a₀/2) s²}`
   (`A² ≤ a₁²`, `A - m ≥ a₀/2`; all factors `≥ 0`; `Real.exp_add`, `ring_nf` for the rewriting).
Chain: LHS `≤ (1+m/a₀)² n²A² e^{-nAs²} e^{nms²} ≤ (1+m/a₀)² (n²A² e^{-nAs²} + n³ m a₁² s² e^{-n(a₀/2)s²})`
`= (1+m/a₀)² (modelKernel a n v z + …)` (`mul_le_mul_of_nonneg_left`, `nlinarith`/`gcongr`).

### 5.2 `gaussEnergy_mollify_le_lintegral`, `lintegral_gaussError_le`, `gaussEnergy_mollify_le`
`gaussEnergy_mollify_le_lintegral` is steps 1–4 below (Minkowski is M02's
`enorm_mollify_sub_mollify_le`); `lintegral_gaussError_le` is step 7 (it needs `n ≥ 1` for
`b = n a₀/2 > 0`); `gaussEnergy_mollify_le` is step 0 and steps 5, 6, 8 applied to them.

Hypotheses: `a` measurable, `f` measurable, integrable, `support f ⊆ L`,
`0 < a₀`, `0 ≤ m ≤ a₀/2`, `hbd : ∀ v ∈ T, a₀ ≤ a v ≤ a₁` and
`hmod : ∀ v ∈ T, ∀ u, ‖u‖ < φ.rOut → |a (v + u) - a v| ≤ m` with `T := thickening r L`.
Write `ρ := φ.normed volume`, `k(w, z) := modelKernel a n w z`, `λ := (1 + m/a₀)²`,
`e(h) := n³ m a₁² ‖h‖² e^{-n (a₀/2) ‖h‖²}`.
0. If `n = 0`: `modelKernel a 0 = 0`, so `G_0(f_φ) = 0` (`simp [gaussEnergy, modelKernel]`).
   Assume `n ≥ 1`.
1. *Minkowski.* For all `w, z`: `‖f_φ z - f_φ w‖ₑ ≤ ∫⁻ t, ofReal (ρ t) * ‖f (z - t) - f (w - t)‖ₑ`
   (`f_φ z - f_φ w = ∫ t, ρ t • (f (z - t) - f (w - t))` by `mollify_apply`, `integral_sub` with
   the integrability of M02 3.5, `smul_sub`; then `eNorm_integral_le_lintegral_eNorm`,
   `eNorm_smul`, `Real.eNorm_eq_ofReal (φ.nonneg_normed t)`).
2. Hence `G_n(f_φ) ≤ ∫⁻ w ∫⁻ z∈ball w r ∫⁻ t ofReal (ρ t) ‖f (z-t) - f (w-t)‖ₑ ofReal (k w z)`
   (`lintegral_mono` twice, `lintegral_mul_const'`).
3. *Tonelli.* `= ∫⁻ t ofReal (ρ t) * ∫⁻ w ∫⁻ z∈ball w r ‖f (z-t) - f (w-t)‖ₑ ofReal (k w z)`
   (write the `z`-integral with the indicator of `{p | dist p.2 p.1 < r}`; two applications of
   `lintegral_lintegral_swap`; the integrand is measurable in `(w, z, t)` because `f`, `a` are
   measurable, `ρ` is continuous; then `lintegral_const_mul`).
4. *Translation.* For fixed `t`, substituting `w = v + t`, `z = z' + t`
   (`lintegral_add_right_eq_self` for `dA`, twice, as in 4.8):
   `∫⁻ w ∫⁻ z∈ball w r … = ∫⁻ v ∫⁻ z'∈ball v r ‖f z' - f v‖ₑ ofReal (k (v + t) (z' + t))`.
5. *Kernel bound.* For `t ∈ ball 0 φ.rOut`, `z' ∈ ball v r`:
   `‖f z' - f v‖ₑ ofReal (k (v+t) (z'+t)) ≤ ofReal λ * (‖f z' - f v‖ₑ ofReal (k v z' + e (z' - v)))`.
   If `f z' = f v` both sides are `0`. Otherwise `v ∈ T` (`f v ≠ 0 ⇒ v ∈ L ⊆ T`, `r > 0` since
   the ball is nonempty; or `f z' ≠ 0 ⇒ z' ∈ L` and `dist v z' < r`), so `hbd v`, `hmod v t`
   and 5.1 (with `v' := v + t`, `z := z'`, `z' := z' + t`, `‖(z'+t) - (v+t)‖ = ‖z' - v‖`) apply;
   `ENNReal.ofReal_le_ofReal`, `← ENNReal.ofReal_mul`. For `t ∉ ball 0 φ.rOut`, `ρ t = 0`
   (`φ.support_normed_eq`), so the `t`-integrand vanishes and the bound is not needed: restrict
   the `t`-integral with `setLIntegral` or multiply the pointwise bound by `ofReal (ρ t)`.
6. Integrate: `ofReal (k + e) = ofReal k + ofReal e` (`ENNReal.ofReal_add`, both `≥ 0`), split
   (`lintegral_add_left`, measurability from `a`, `f`), so
   `G_n(f_φ) ≤ (∫⁻ ofReal ρ) * λ (G_n(f) + E) = λ (G_n(f) + E)` (`∫⁻ ofReal ρ = 1`, see M02 3.4)
   with `E := ∫⁻ v ∫⁻ z'∈ball v r ‖f z' - f v‖ₑ ofReal (e (z' - v)) ∂dA ∂dA`.
7. *The error term.* `E ≤ ∫⁻ v ∫⁻ h ‖f (v + h) - f v‖ₑ ofReal (e h) ∂dA ∂dA` (translate as in 4.8
   and drop the ball, `setLIntegral_le_lintegral`) `= ∫⁻ h ofReal (e h) ∫⁻ v ‖f (v+h) - f v‖ₑ ∂dA`
   (swap) `≤ ∫⁻ h ofReal (e h) (ofReal π)⁻¹ ‖h‖ₑ [f]^1 ∂dA` (`lintegral_dA` and (B7)
   `lintegral_norm_sub_comp_add_le hfi h`)
   `= (ofReal π)⁻¹ [f]^1 ofReal (n³ m a₁²) ∫⁻ h ofReal (‖h‖^(3:ℝ) e^{-(n a₀/2)‖h‖²}) ∂dA`
   (`‖h‖ₑ * ofReal x = ofReal (‖h‖ x)`, `Real.rpow_natCast`, `ENNReal.ofReal_mul`,
   `lintegral_const_mul'`, `lintegral_mul_const'`)
   `= (ofReal π)⁻¹ [f]^1 ofReal (n³ m a₁²) ofReal (Γ(5/2)/(n a₀/2)^{5/2})`
   (`lintegral_norm_rpow_mul_exp_dA (k := 3) (by norm_num) (b := n a₀/2) (by positivity)`,
   `3/2 + 1 = 5/2`) `= ofReal (m * transCst a₀ a₁ * √n) * [f]^1`: real arithmetic
   `n³ / (n a₀/2)^{5/2} = √n (2/a₀)^{5/2}` (`Real.mul_rpow`, `Real.div_rpow`, `Real.rpow_natCast`,
   `← Real.rpow_sub`, `3 - 5/2 = 1/2`, `Real.sqrt_eq_rpow`), and
   `(ofReal π)⁻¹ * ofReal x = ofReal (x / π)` (`ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_mul`).
8. Conclude: `λ (G_n(f) + E) ≤ λ (G_n(f) + ofReal (m T √n) [f]^1)` (`add_le_add_left`,
   `mul_le_mul_left'`).

## 6. `Bulk/Lower.lean`

### 6.1 `liminf_gaussEnergy_eq_top` (`[f]^ω = ∞`, N-04)
Setup: `δ₀ > 0` with `cthickening δ₀ L ⊆ U` (`hL.exists_cthickening_subset_open hU hLU`),
`L₁ := cthickening δ₀ L`, `0 < a₀ ≤ a₁` bounds of `a` on `L₁` (3.5 with `ha.mono`).
Let `H_n(g) := gaussEnergy (fun _ => a₁) n r_n g`.
1. `x n := (ofReal √n)⁻¹ H_n(f)`, `y k n := (ofReal √n)⁻¹ H_n(f_k)`,
   `ℓ k := ofReal c * ∫⁻ ‖Df_k‖ₑ * ofReal √a₁`, `c j := 1`, `e j := 0`,
   `V := ofReal c * ofReal √a₁ * [f]^1`.
2. `hy` (for all `k`): `tendsto_gaussEnergy_smooth (V := univ) isOpen_univ continuousOn_const
   (fun _ _ => ha₁pos) hM (contDiff_mollify _ hfi.locallyIntegrable) (hasCompactSupport_mollify _
   hL hfL) (subset_univ _)` (the limit `∫⁻ ‖Df_k‖ₑ * ofReal √((fun _ => a₁) z)` is `ℓ k` by `rfl`).
3. `hle`: `y k n ≤ 1 * (x n + 0)` from `gaussEnergy_const_mollify_le a₁ n r_n hf hfi (stdBump k)`
   (`one_mul`, `add_zero`, `mul_le_mul_left'`).
4. `hV`: `ℓ k = ofReal c * ofReal √a₁ * ∫⁻ ‖Df_k‖ₑ` (`lintegral_mul_const'`, `mul_assoc`,
   `mul_comm`) `≥ ofReal c * ofReal √a₁ * [f_k]^1` ((B1) `weightedVariation_le_lintegral
   (fun _ => 1)`, `ENNReal.ofReal_one`, `mul_one`); `[f]^1 ≤ liminf [f_k]^1` (B4 with
   `integrable_mollify` and (B5) `tendsto_lintegral_mollify_sub tendsto_stdBump_rOut hfi`);
   `ENNReal.liminf_const_mul_of_ne_top` and `liminf_le_liminf`.
5. `le_liminf_of_approx` gives `V ≤ liminf x`.
6. `[f]^1 = ⊤`: by 3.9 (`K := L`, `W := thickening δ₀ L`, `self_subset_thickening hδ₀ L`,
   bound `a ≤ a₁` on `W ⊆ L₁`), `⊤ = [f]^ω ≤ ofReal √a₁ [f]^1`, so `[f]^1 ≠ ⊤` is impossible
   (`ENNReal.mul_ne_top`). Hence `V = ⊤` (`ENNReal.mul_top`, `c > 0`, `√a₁ > 0`) and
   `liminf x = ⊤`.
7. Eventually (`r_n < δ₀`): `ofReal ((a₀/a₁)²) * H_n(f) ≤ G_n(f)` (4.7 with `S := L`; bounds on
   `thickening r_n L ⊆ L₁`); multiply by `(ofReal √n)⁻¹` (`mul_left_comm`).
8. `liminf x_n(G_n(f)) ≥ liminf (ofReal ((a₀/a₁)²) * x n) = ofReal ((a₀/a₁)²) * ⊤ = ⊤`
   (`liminf_le_liminf`, `ENNReal.liminf_const_mul_of_ne_top`, `ENNReal.mul_top`); `top_le_iff`.

### 6.2 `exists_eventually_gaussEnergy_mollify_le` (Lemma 5.9 in usable form)
Setup with `L₁ ⊆ L₂` and bounds `a₀ ≤ a ≤ a₁` on `L₂` (standing setup, `ha.continuousOn`).
`T := transCst a₀ a₁ ≥ 0`. Given `η > 0`, choose
`m := min (a₀/2) (min (a₀ * (√(1+η) - 1)) (η / (T + 1)))`; then `0 < m` (`√(1+η) > 1`:
`Real.lt_sqrt`), `m ≤ a₀/2`, `(1 + m/a₀)² ≤ 1 + η` (`1 + m/a₀ ≤ √(1+η)`, square,
`Real.sq_sqrt`), `m T ≤ η` (`m ≤ η/(T+1)`, `T/(T+1) ≤ 1`). Uniform continuity on `L₂` (3.6) for
`m` gives `ρ₀ > 0`. Put `ε₀ := min δ₀ (ρ₀/2) > 0`. Let `φ` with `φ.rOut ≤ ε₀`; eventually in `n`
(`n ≥ 1`, `r_n < δ₀`) apply 5.2 (`gaussEnergy_mollify_le ha.measurable hf hfi hfL φ n …`) with
`r := r_n`:
`hbd`: `v ∈ thickening r_n L ⊆ L₁ ⊆ L₂`; `hmod`: `v ∈ L₁`, `‖u‖ < φ.rOut ≤ δ₀`, so
`v + u ∈ cthickening δ₀ L₁ ⊆ L₂` (`Metric.mem_cthickening_of_dist_le`,
`cthickening_cthickening_subset`), `dist (v + u) v = ‖u‖ < ρ₀`, hence `|a (v+u) - a v| < m`.
Multiply the result by `(ofReal √n)⁻¹`: `mul_add`, `mul_left_comm`, and
`(ofReal √n)⁻¹ * ofReal (m T √n) = ofReal (m T)` (2.4, `mul_div_cancel_right₀`). Finally
`ofReal λ ≤ ofReal (1 + η)` and `ofReal (m T) ≤ ofReal η` (`ENNReal.ofReal_le_ofReal`,
`gcongr`).

### 6.3 `le_liminf_gaussEnergy_of_ne_top` (`[f]^ω < ∞`)
Standing setup (`ha.continuousOn`).
1. `[f]^1 ≠ ⊤`: 3.8 with `K := L`, `W := thickening δ₀ L`, bound `a ≥ a₀` on `W ⊆ L₁`:
   `[f]^1 ≤ ofReal (1/√a₀) [f]^ω < ⊤`.
2. Apply `le_liminf_of_approx` with `x n := (ofReal √n)⁻¹ G_n(f)`,
   `y k n := (ofReal √n)⁻¹ G_n(f_k)`, `ℓ k := ofReal c * ∫⁻ ‖Df_k‖ₑ * ofReal √(a z)`,
   `η_j := 1/(j+1)`, `c j := ofReal (1 + η_j)`, `e j := ofReal η_j * [f]^1`, `V := ofReal c [f]^ω`.
   * `hy`: eventually in `k` (`r_k ≤ δ₀`): `tsupport f_k ⊆ L₁ ⊆ U`, so
     `tendsto_gaussEnergy_smooth hU ha.continuousOn hapos hM (contDiff_mollify …)
     (hasCompactSupport_mollify …) htsupp`.
   * `hc`: `ENNReal.tendsto_ofReal` of `1 + 1/(j+1) → 1` (`tendsto_one_div_add_atTop_nhds_zero_nat`),
     `ENNReal.ofReal_one`; `hctop`: `ENNReal.ofReal_ne_top`.
   * `he`: `ofReal η_j → 0`, times `[f]^1 ≠ ⊤`: `ENNReal.Tendsto.mul_const h (Or.inr h1)`, `zero_mul`.
   * `hle j`: 6.2 with `η := η_j` gives `ε₀`; eventually `r_k ≤ ε₀`
     (`tendsto_stdBump_rOut`), and then the eventual inequality in `n` is exactly
     `y k n ≤ c j * (x n + e j)`.
   * `hV`: `[f]^ω ≤ liminf [f_k]^ω` (B4 + B5); `ofReal c * liminf = liminf (ofReal c * ·)`
     (`ENNReal.liminf_const_mul_of_ne_top`); `[f_k]^ω ≤ ∫⁻ ‖Df_k‖ₑ ofReal (ω z)` (B1), so
     `liminf_le_liminf`.

### 6.4 `le_liminf_gaussEnergy`
`by_cases htop : [f]^ω = ⊤`: then 6.1 (`ha.continuousOn`) gives `liminf = ⊤`, `le_top`;
otherwise 6.3.

### 6.5 `exists_eventually_gaussEnergy_le_pairEnergy`, `le_liminf_pairEnergy`
`exists_eventually_gaussEnergy_le_pairEnergy` is steps 1, 2, 4 below (with `C := C'`, the `M` of
M04; the inequality of step 4 is its conclusion); `le_liminf_pairEnergy` is steps 3 and 5.
1. `obtain ⟨M, hM, C, n₄, hred⟩ := exists_pairEnergy_gaussEnergy hQ hK hE hL hLU`;
   `C' := max C 0`.
2. Setup: `a := qLap Q`, continuous (3.1), `δ₀`, `L₁`, bounds `0 < a₀ ≤ a ≤ a₁` on `L₁`.
3. `d n := C' * (r_n + n r_n³ + 1/n) → 0` (2.3, `Tendsto.const_mul`).
   `e n := ofReal (C' / (n √n)) * ‖f‖₁ → 0` (`C'/(n√n) → 0`: `tendsto_const_nhds.div_atTop`
   with `n √n → ∞`; `ENNReal.tendsto_ofReal`; `‖f‖₁ < ⊤` by `hfi.hasFiniteIntegral`;
   `ENNReal.Tendsto.mul_const`).
   `c n := ofReal ((1 - d n)⁻¹) → 1` (`(tendsto_const_nhds.sub hd).inv₀ one_ne_zero`, `sub_zero`,
   `inv_one`, `ENNReal.tendsto_ofReal`, `ENNReal.ofReal_one`).
4. Eventually (`n ≥ max n₄ 1`, `r_n < δ₀`, `d n < 1`):
   `G ≤ F + ofReal C' * G³ + ofReal (C'/n) ‖f‖₁` (`(hred n hn f hfi hfL).2` and
   `ENNReal.ofReal_le_ofReal (le_max_left _ _)`);
   `G³ ≤ ofReal (r_n + n r_n³ + 1/n) G` (`gaussEnergy3_le (qLap Q) n r_n f`),
   so `G ≤ (F + ofReal (C'/n) ‖f‖₁) + ofReal (d n) * G` (`← ENNReal.ofReal_mul`, `add_right_comm`);
   `G ≠ ⊤` (4.6: `gaussEnergy_lt_top hfi hfL ha₀ hbd n` with the bounds `a₀ ≤ a ≤ a₁` on
   `thickening r_n L ⊆ L₁`);
   2.5 (`d n ≥ 0`): `G ≤ ofReal (1 - d n)⁻¹ * (F + ofReal (C'/n) ‖f‖₁)`. Multiply by
   `(ofReal √n)⁻¹` (`mul_left_comm`, `mul_add`, 2.4, `div_div`): `x n ≤ c n * (y n + e n)` with
   `x n = (ofReal √n)⁻¹ G`, `y n = (ofReal √n)⁻¹ F`.
5. `liminf x ≤ liminf y` (2.7) and `ofReal c [f]^ω ≤ liminf x` (6.4 with `hQ.isOpen`,
   `Reduction.continuous_qLap hQ.contDiff`, `hQ.qLap_pos`, `hM`).

## 7. `Bulk/Upper.lean`

### 7.1 `exists_weightedVariation_mollify_le`
`δ₀ > 0` with `L₁ := cthickening δ₀ L ⊆ U` (3.7 or `exists_cthickening_subset_open`); `a₀ > 0`
lower bound of `a` on `L₁` (3.5); uniform continuity on `L₁` (3.6) with `m := a₀ η` gives `ρ₀`.
`ε₀ := min (δ₀/3) ρ₀`. For `φ.rOut ≤ ε₀` apply M02 `weightedVariation_mollify_le_mul φ hL hf hfL
(fun _ => Real.sqrt_nonneg _) hη.le h` where `h x y hx hxy`: `x ∈ thickening (2r) L ⊆ L₁`
(`2r ≤ δ₀`), `y ∈ L₁` (`dist y L < 3r ≤ δ₀`: `mem_thickening_iff`, triangle inequality,
`thickening_subset_cthickening`), `dist x y < ρ₀`, so `a x ≤ a y + a₀ η ≤ a y (1 + η)`
(`a y ≥ a₀`), hence `√(a x) ≤ √(1+η) √(a y) ≤ (1+η) √(a y)` (`Real.sqrt_le_sqrt`,
`Real.sqrt_mul`, `Real.sqrt_le_left`: `1 + η ≤ (1 + η)²`).

### 7.2a `exists_pairEnergy_le_of_contDiff` (smooth case, uniform in `g`)
Constants as below (M04 at `L₁` gives `M, C₄, n₄`; M05 at `L₁` with this `M` gives `C₅, n₅`);
`C := C₅' + C₄' * C₅' + C₄'`, `n₀ := max (max n₄ n₅) 1`. For `n ≥ n₀` and `g ∈ C¹_c` with
`tsupport g ⊆ L₁` (so `g` is integrable, `support g ⊆ L₁`): steps c and d of 7.2 with `g` in
place of `f_k` give `F_n(g) ≤ ofReal (√n c + C) I(g) + ofReal (C/n) ‖g‖₁`.

### 7.2 `exists_pairEnergy_le` (the fixed-`n` bound, uniform in `f`)
Constants:
* `a := qLap Q`, `ha := Reduction.continuous_qLap hQ.contDiff`; `δ₀ > 0` with `L₁ := cthickening δ₀ L ⊆ U`;
  `a₁` an upper bound of `a` on `L₁`, `a₁ ≥ 0` (3.5).
* `obtain ⟨M, hM, C₄, n₄, hred⟩ := exists_pairEnergy_gaussEnergy hQ hK hE hL₁ hL₁U`;
  `C₄' := max C₄ 0`.
* `obtain ⟨C₅, n₅, hsm⟩ := gaussEnergy_smooth_le hQ.isOpen (locallyLipschitzOn_qLap
  hQ.analyticOnNhd) hQ.qLap_pos hL₁ hL₁U M` (explicit `M`, from M04); `C₅' := max C₅ 0`.
* `obtain ⟨C_d, n_d, hdiag⟩ := norm_diag_sub_le hQ hE hL₁ hL₁U`.
* `C := max (C₅' + C₄' * C₅') C₄'`, `n₀ := max (max n₄ n₅) (max n_d 1)`.
Fix `n ≥ n₀`, `f` integrable, `support f ⊆ L`; `V := [f]^ω`, `N₁ := ∫⁻ ‖f‖ₑ`.
0. *Measurable reduction.* `Reduction.exists_measurable_ae_eq hf.aestronglyMeasurable
   hL.measurableSet hfL` gives measurable `g` with `f =ᵐ g`, `support g ⊆ L`; `g` is integrable
   (`hf.congr`); both sides are unchanged (`Reduction.pairEnergy_congr_ae`,
   `weightedVariation_congr_ae`, `lintegral_congr_ae`). Assume `f` measurable.
1. If `V = ⊤` the right side is `⊤` (`√n c + C > 0`, `ENNReal.mul_top`, `le_top`). Assume `V < ⊤`.
2. *Claim:* for every `η > 0`, `F_n(f) ≤ ofReal ((√n c + C)(1 + η)) V + ofReal (C/n) N₁`. Then
   take `η = 1/(j+1) → 0`: the right side tends to `ofReal (√n c + C) V + ofReal (C/n) N₁`
   (`ENNReal.tendsto_ofReal`, `ENNReal.Tendsto.mul_const` with `V ≠ ⊤`, `Tendsto.add_const`);
   `ge_of_tendsto'`.
3. *Proof of the claim.* `ε₀` from 7.1 (`hQ.isOpen`, `ha.continuousOn`, `hQ.qLap_pos`, `hfi`,
   `hfL`, `η`). For `k` with `r_k ≤ min ε₀ δ₀` (eventually), `f_k := mollify (stdBump k) f`
   (integrable, `C^∞`, compact support, `support f_k ⊆ L₁`, `tsupport f_k ⊆ L₁`):
   a. `F_n(f) ≤ F_n(f_k) + F_n(f - f_k)` (4.4: `pairEnergy_le_add (hK.measurable n) f hf_k`,
      `f_k` continuous).
   b. `F_n(f - f_k) ≤ 2 ofReal (n a₁ + C_d) ∫⁻ ‖f - f_k‖ₑ ∂dA` (4.5b with `S := L₁`; for `z ∈ L₁`,
      `‖K n z z‖ ≤ n a z + C_d ≤ n a₁ + C_d` by `hdiag n hn z hz`, `abs_le`). `= B_n * D_k` with `B_n := 2 ofReal (n a₁ + C_d) (ofReal π)⁻¹`
      (`lintegral_dA`) and `D_k := ∫⁻ ‖f_k - f‖ₑ → 0` (B5; `eNorm_sub_rev`).
   c–d. (This is 7.2a applied to `g := f_k`; in the implementation use 7.2a directly, with its
      own constant, and let `C` of 7.2 be the max of that constant and `C₄'`.)
   c. `F_n(f_k) ≤ G + ofReal C₄' G³ + ofReal (C₄'/n) ‖f_k‖₁` (`(hred n hn f_k …).1`, `ofReal`
      monotone), where `G = G_n(f_k)`, `G³ = G³_n(f_k)`.
   d. `hsm n hn f_k (contDiff …) htsupp` gives
      `(ofReal √n)⁻¹ G ≤ ofReal (c + C₅/√n) I` and `(ofReal √n)⁻¹ G³ ≤ ofReal (C₅/√n) I`,
      `I := ∫⁻ ‖Df_k‖ₑ ofReal (ω z)`. Multiply by `ofReal √n` (2.4,
      `ENNReal.ofReal_mul`): `G ≤ ofReal (√n c + C₅') I`, `G³ ≤ ofReal C₅' I`
      (`√n (C₅/√n) = C₅ ≤ C₅'`). So `G + ofReal C₄' G³ ≤ ofReal (√n c + C) I`.
   e. `I ≤ [f_k]^ω` (B2 corrected, `continuous_sqrt.comp ha`, `Real.sqrt_nonneg`)
      `≤ ofReal (1 + η) V` (7.1).
   f. `‖f_k‖₁ ≤ N₁` (`lintegral_mollify_le`), `C₄' ≤ C`.
   g. So `F_n(f) ≤ ofReal ((√n c + C)(1+η)) V + ofReal (C/n) N₁ + B_n D_k` eventually in `k`
      (`ENNReal.ofReal_mul`, `mul_assoc`); let `k → ∞` (`D_k → 0`, `ENNReal.Tendsto.const_mul`
      with `B_n ≠ ⊤`) and `ge_of_tendsto` (eventual form).
Note `√n / (π √π) = √n * c` (`mul_one_div`).

### 7.3 `limsup_pairEnergy_le`
If `V = ⊤`: right side `⊤` (`ENNReal.mul_top`, `c > 0`). Otherwise from 7.2, eventually
(`n ≥ max n₀ 1`): `(ofReal √n)⁻¹ F_n(f) ≤ R_n := ofReal (c + C/√n) V + ofReal (C/(n√n)) N₁`
(`mul_le_mul_left'`, `mul_add`, `← mul_assoc`, 2.4, `add_div`, `mul_div_cancel_left₀`). `R_n →
ofReal c V` (`C/√n → 0`, `C/(n√n) → 0`, `ENNReal.tendsto_ofReal`, `Tendsto.mul_const` with
`V ≠ ⊤`, `N₁ ≠ ⊤`). `limsup_le_limsup` and `Filter.Tendsto.limsup_eq`.

## 8. `Bulk.lean`

### 8.1 `exists_norm_corrKernel_diag_le` — **proved**
`hL.exists_bound_of_continuousOn` of M01's `continuous_corrKernel hQ n p` composed with the
diagonal.

### 8.2 `prop51` ★
`g` from `Reduction.exists_measurable_ae_eq hf.aestronglyMeasurable hL.measurableSet hfL`
(`hfg : f =ᵐ g`; `Integrable g` by `hf.congr hfg`). Rewrite the sequence and the limit:
`pairEnergy (K n) f = pairEnergy (K n) g` (`Reduction.pairEnergy_congr_ae _ hfg`), `[f]^ω = [g]^ω`
(`weightedVariation_congr_ae`). Then `tendsto_of_le_liminf_of_limsup_le (le_liminf_pairEnergy
hQ hK hE hL hLU hgm hgi hgL) (limsup_pairEnergy_le hQ hK hE hL hLU hgi hgL)` (bounds automatic in
`ℝ≥0∞`).

### 8.3 `prop51_printed_false` ★
`intro h`; `h' := prop51 hQ hK hE hL hLU hf hfL`; `tendsto_nhds_unique h' h :
ofReal (1/(π√π)) * V = ofReal (1/(2π√π)) * V`. Cancel `V` (`(ENNReal.mul_left_inj h0 htop).1`), then `ENNReal.ofReal_eq_ofReal_iff` (both `≥ 0`):
`1/(π√π) = 1/(2π√π)`, impossible as `π√π > 0` (`field_simp` then `linarith [Real.pi_pos,
Real.sqrt_pos.2 Real.pi_pos]`).

### 8.4 `theorem11` ★
`hQc := hQ.contDiff.continuous`, `hKf := isReproducingFamily_corrKernel hQc hp`,
`f := A.indicator fun _ => (1 : ℝ)`. `Integrable f`: `(integrable_indicator_iff hA).2
(integrableOn_const ((measure_mono hAL).trans_lt hL.measure_lt_top).ne)` (check the exact form
of `integrableOn_const`). `support f ⊆ L`: `Set.support_indicator_subset.trans hAL`.
For all `n`: `numberVariance Q n A = kernelVariance (corrKernel Q n (p n)) A`
(`numberVariance_eq_kernelVariance (hp n) hA`) and
`pairEnergy (corrKernel Q n (p n)) f = 2 * kernelVariance … A` (`pairEnergy_indicator_eq hKf n hA`),
so `(ofReal √n)⁻¹ * Var = 2⁻¹ * ((ofReal √n)⁻¹ * pairEnergy …)` (`2⁻¹ * (2 * x) = x`: `← mul_assoc`,
`ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top`, `one_mul`; `mul_left_comm`). `prop51 hQ hKf hE hL hLU hfi hfL` and
`ENNReal.Tendsto.const_mul (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero))` give the limit
`2⁻¹ * (ofReal c * [f]^ω)`; `2⁻¹ * ofReal (1/(π√π)) = ofReal (1/(2π√π))` (`ENNReal.ofReal_inv_of_pos`
for `2⁻¹ = ofReal 2⁻¹`, `ENNReal.ofReal_ofNat`, `← ENNReal.ofReal_mul`, `field_simp`/`ring`).
Use `Tendsto.congr` to match the sequence.

### 8.5 `theorem11_hausdorff` ★ — **proved** (pinned form for every Borel `A ⋐ S̊_Q`, no `hper`)
`theorem11 hQ hp hE hL hLU hA hAL` and rewrite the limit with
`weightedVariation_indicator_eq_lintegral (ω := fun z => √(qLap Q z)) (fun _ => Real.sqrt_nonneg _)
hQ.isOpen (contDiffOn_sqrt_qLap hQ.analyticOnNhd hQ.qLap_pos)
(fun z hz => Real.sqrt_pos.2 (hQ.qLap_pos z hz)) hL hLU hA hAL` (3.3; M02b covers infinite
perimeter, both sides being `⊤`).

### 8.6a `exists_numberVariance_le_of_lt`
Step 3 of 8.6, for all `n < N` (with `hKf := isReproducingFamily_corrKernel hQ hp` and
`numberVariance_eq_kernelVariance (hp n) hA`); `C := C₂ ≥ 0` (sum of nonnegative terms).

### 8.6 `cor58` ★
`hQc`, `hKf` as in 8.4; `ω`, `V(A) := [𝟙_A]^ω`; `vL := (volume L).toReal`,
`volume L = ofReal vL` (`ENNReal.ofReal_toReal hL.measure_lt_top.ne`).
1. `obtain ⟨C₁, hC₁, n₀, hup⟩ := exists_pairEnergy_le hQ hKf hE hL hLU`; `N := max n₀ 1`.
2. `n ≥ N`, `A ⊆ L` measurable: `Var = kernelVariance (…) A = 2⁻¹ F_n(𝟙_A)` (8.4)
   `≤ 2⁻¹ (ofReal (√n c + C₁) V + ofReal (C₁/n) volume A)` (`hup`; `∫⁻ ‖𝟙_A‖ₑ = volume A`:
   `eNorm_indicator_eq_indicator_eNorm`, `lintegral_indicator_const hA`, `one_mul`)
   `≤ ofReal (√n/(2π√π)) V + ofReal (C₁/2) V + ofReal (C₁ vL/2)` (`C₁/n ≤ C₁`, `volume A ≤
   volume L`, `2⁻¹ ofReal x = ofReal (x/2)`, `ENNReal.ofReal_add`, `mul_add`).
3. `n < N`: `Var ≤ ∫⁻ z in A, ‖K n z z‖ₑ ∂dA` (`kernelVariance_le_lintegral_diag hKf n A`)
   `≤ ofReal (max (B n) 0) * dA L` (`B` chosen by `choose B hB using fun n =>
   exists_norm_corrKernel_diag_le hQc n (p n) hL`; `setLIntegral_mono`, `setLIntegral_const`,
   `measure_mono`) `= ofReal (max (B n) 0 * (dA L).toReal)` (`dA L ≠ ⊤`) `≤ ofReal C₂`,
   `C₂ := ∑ n ∈ Finset.range N, max (B n) 0 * (dA L).toReal` (`Finset.single_le_sum`).
4. `C := max (max (C₁/2) (C₁ vL/2)) C₂ ≥ 0`. For `n ≥ N`: `ofReal (C₁/2) V + ofReal (C₁ vL/2) ≤
   ofReal C * V + ofReal C = ofReal C * (V + 1)` (`mul_add`, `mul_one`). For `n < N`:
   `Var ≤ ofReal C ≤ ofReal C * (V + 1) ≤ RHS` (`le_mul_of_one_le_right`, `le_add_self`,
   `le_add_left`).

## 9. `GinibreBulk.lean` (M07b)

`ginibreBump : ContDiffBump (0 : ℂ)` with `rIn = 1/4`, `rOut = 1/2` (implemented);
`f := ⇑ginibreBump`, `hw : (fun z => √(qLap ginibreQ z)) = fun _ => 1`
(`funext`, `qLap_ginibreQ`, `Real.sqrt_one`).

### 9.1 `theorem11_ginibre` ★
`have h := theorem11 ginibre_bulkPotential ginibre_isOrthonormalPolys ginibre_kernelEstimates hL hLU
hA hAL`; `rwa [hw] at h` (or `simpa only [qLap_ginibreQ, Real.sqrt_one] using h`).

### 9.2 `weightedVariation_ginibreBump`
`[f]^1 = ∫⁻ ‖Df‖ₑ` (`weightedVariation_eq_lintegral continuous_const (fun _ => zero_le_one)
(ginibreBump.contDiff) ginibreBump.hasCompactSupport`, `ENNReal.ofReal_one`, `mul_one`).
* `≠ ⊤`: `z ↦ ‖Df z‖` is continuous (`(ginibreBump.contDiff.continuous_fderiv (by simp)).norm`)
  with compact support (`ginibreBump.hasCompactSupport.fderiv`), so it is integrable and
  `∫⁻ ‖Df‖ₑ < ⊤` (`Integrable.hasFiniteIntegral`, `HasFiniteIntegral` is `∫⁻ ‖·‖ₑ < ⊤`).
* `≠ 0`: if `∫⁻ ‖Df‖ₑ = 0` then `‖Df‖ₑ =ᵐ 0` (`lintegral_eq_zero_iff` with measurability by
  continuity), hence `Df = 0` everywhere (`Continuous.ae_eq_iff_eq volume` for the continuous
  functions `Df` and `0`; `volume` is `IsOpenPosMeasure`), so `f` is constant
  (`is_const_of_fderiv_eq_zero (ginibreBump.contDiff.differentiable (by simp)) h 0 1`), but
  `f 0 = 1` (`ContDiffBump.one_of_mem_closedBall`, `0 ∈ closedBall 0 (1/4)`) and `f 1 = 0`
  (`ContDiffBump.zero_of_le_dist`, `1/2 ≤ dist 1 0 = 1`).

### 9.3 `prop51_printed_false_ginibre` ★
Witness `f`: `Integrable` (`ginibreBump.continuous.integrable_of_hasCompactSupport
ginibreBump.hasCompactSupport`), `HasCompactSupport` (`ginibreBump.hasCompactSupport`),
`tsupport f ⊆ ball 0 1` (`ContDiffBump.tsupport_eq`, `closedBall_subset_ball (by norm_num)`).
Apply `prop51_printed_false (Q := ginibreQ) (Qc := ginibreQc) (U := ball 0 1)
(K := fun n => corrKernel ginibreQ n (ginibrePoly n)) ginibre_bulkPotential
(isReproducingFamily_corrKernel (by fun_prop / continuous_norm.pow 2) ginibre_isOrthonormalPolys)
ginibre_kernelEstimates (L := closedBall 0 (1/2)) (isCompact_closedBall _ _)
(closedBall_subset_ball (by norm_num)) hfi (subset_tsupport _ |>.trans tsupport_eq.subset)`
with `h0`, `htop` from 9.2 rewritten by `hw`; rewrite `hw` in the conclusion.

## 10. NOTEBOOK candidates (Section 5, pp. 21–29; p. 5; checked against the PDF)

Already in `NOTEBOOK.md` and confirmed: N-01, N-03, N-04, N-11, N-13, N-15 (including (c):
"(10) holds uniformly" — (10) is the limit of Theorem 1.1, the uniform statement is (29)),
N-16 (p. 25 `ΔQ(w - 1/√n)`, p. 26 `2/π`, p. 26 Lemma 5.7 support/subsequence, p. 27–28
`o(n)`, `Δ(w)`, Lemma 5.3 for non-smooth `f`, p. 29 missing `n^{-1/2}`, p. 5 "limit exists iff"),
N-20, N-22 (Lemma 5.3 uniformity; the dangling reference on p. 23 to a lemma commented out of
the TeX). New candidates:
* **(T/G) p. 28, Lemma 5.9 proof:** "`𝒦_n(u+v, u+v) = 𝒦_n(v, v) + O(j⁻¹)`". By (16),
  `𝒦_n(x, x) = nΔQ(x) + O(1)`, so the difference is `n(ΔQ(u+v) - ΔQ(v)) + O(1) = O(n/j) + O(1)`.
  Correct form: `𝒦_n(u+v, u+v) = 𝒦_n(v, v)(1 + O(j⁻¹)) + O(1)`. The relative error is what the
  proof needs (it enters as a factor `1 + O(1/j)` in front of a positive integral); the additive
  `O(1)` contributes `O(1)·∫_{|z|<δ log n}∫ I_{z/√n}[f] e^{-c|z|²} ≲ [f]_BV/√n`, negligible.
  (Formalized: `modelKernel_shift_le` uses only `ΔQ(v+u) = ΔQ(v) + O(m)`, the kernel `K_n`
  having been replaced by the model before mollifying.)
* **(G) p. 29, proof of Proposition 5.1:** "taking the limit in `j`" from
  `(1/(2π√π))[f_j]^{√ΔQ} ≤ limsup … + O(j⁻¹)` to `[f]^{√ΔQ}` requires the lower semicontinuity
  `[f] ≤ liminf_j [f_j]` under `L¹` convergence, which is not stated (true for the corrected
  definition, (B4)); with the printed definition (N-02) the first equality
  `(1/(2π√π))[f_j] = lim …` (Corollary 5.5 gives `‖∇f_j √ΔQ‖_{L¹}`) is also false.
* **(C) p. 25, Lemma 5.6 proof:** "`(1/n)𝒦_n(w - zt/√n, w - zt/√n) = ΔQ(w) + O(|z|/√n)`":
  (16) gives `O(|z|/√n) + O(1/n)`; harmless.
* **(C) p. 22, Lemma 5.2 proof:** from (17), `B_n^{(w)}(z) ≤ C n e^{-2ε√n min(d,|z-w|)}
  e^{-n(Q - Q̌)}`; the printed exponents are halved (harmless: a weaker bound that still
  suffices).
* **(S) N-04 fix, simplification:** in the formalization the case `[f] = ∞` and the
  translation-invariant comparison avoid Lemma 5.9's error term entirely; for `[f] < ∞` the
  comparison of Lemma 5.9 is done on the Gaussian model (after Lemmas 5.2–5.3), where
  `ΔQ(v + u) = ΔQ(v) + O(oscillation)` is all that is needed (no expansion of `𝒦_n`).

## 11. Requests

* **R1 (resolved, `196c535`):** the pinned (B2) `lintegral_le_weightedVariation` now has
  `∀ z, 0 ≤ ω z` and no `hpos`; used in 7.2e and (via `weightedVariation_eq_lintegral`) 9.2.
* **R2 (shared helpers, done):** duplicates of main were removed (`lintegral_dA`,
  `continuous_qLap`, `pairEnergy_congr_ae`, the measurable modification, `truncRadius_nonneg`,
  `tendsto_truncRadius`); main's versions are used. `contDiffAt_qLap`, `contDiffOn_sqrt_qLap`,
  `locallyLipschitzOn_qLap`, `exists_pos_bounds` remain here (not found on main).
* **R3 (interfaces used exactly as pinned):** `tendsto_gaussEnergy_smooth` (also with the
  constant coefficient `fun _ => a₁` and `V = univ`), `gaussEnergy_smooth_le` (both conjuncts),
  `exists_pairEnergy_gaussEnergy` (both conjuncts, at `L` and at `L₁`), `gaussEnergy3_le`
  (no `hr`),
  `lintegral_norm_rpow_mul_exp_dA` (`k = 3`), `norm_diag_sub_le` (at `L₁`),
  `numberVariance_eq_kernelVariance`, `weightedVariation_indicator_eq_lintegral`.

## 12. Lean statements (verbatim from the scaffold)

### `CountingStatistics/Bulk/Limits.lean`

```lean
/-- The factor of `gaussEnergy3_le` tends to zero: `r_n + n r_n³ + 1/n → 0`. -/
theorem tendsto_gaussEnergy3_factor (M : ℝ) :
    Tendsto (fun n : ℕ => M * Real.log n / √n + n * (M * Real.log n / √n) ^ 3 + 1 / n) atTop
      (𝓝 0)

theorem inv_ofReal_sqrt_mul_ofReal {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal x = ENNReal.ofReal (x / √n)

theorem ofReal_sqrt_mul_inv_ofReal_sqrt_mul {n : ℕ} (hn : 0 < n) (y : ℝ≥0∞) :
    ENNReal.ofReal √n * ((ENNReal.ofReal √n)⁻¹ * y) = y

/-- If `x ≤ y + d x` with `x < ∞` and `0 ≤ d < 1`, then `x ≤ (1 - d)⁻¹ y`. -/
theorem le_ofReal_inv_mul_of_le_add_mul {x y : ℝ≥0∞} {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1)
    (hx : x ≠ ⊤) (h : x ≤ y + ENNReal.ofReal d * x) :
    x ≤ ENNReal.ofReal (1 - d)⁻¹ * y

/-- Approximation from below: if the limits `ℓ k` of the sequences `y k` are, for every `j`,
eventually in `k` dominated by `c j * (liminf x + e j)` (with `c j → 1`, `e j → 0`), then
`liminf ℓ ≤ liminf x`.  Used with `y k n = n^{-1/2} G_n(f_k)` (mollified `f`). -/
theorem le_liminf_of_approx {x : ℕ → ℝ≥0∞} {y : ℕ → ℕ → ℝ≥0∞} {ℓ : ℕ → ℝ≥0∞} {V : ℝ≥0∞}
    {c e : ℕ → ℝ≥0∞} (hy : ∀ᶠ k in atTop, Tendsto (y k) atTop (𝓝 (ℓ k)))
    (hV : V ≤ liminf ℓ atTop) (hc : Tendsto c atTop (𝓝 1)) (hctop : ∀ j, c j ≠ ⊤)
    (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ j, ∀ᶠ k in atTop, ∀ᶠ n in atTop, y k n ≤ c j * (x n + e j)) :
    V ≤ liminf x atTop

/-- If `x n ≤ c n (y n + e n)` eventually, with `c n → 1` and `e n → 0`, then
`liminf x ≤ liminf y`. -/
theorem liminf_le_liminf_of_le_mul_add {x y c e : ℕ → ℝ≥0∞}
    (h : ∀ᶠ n in atTop, x n ≤ c n * (y n + e n)) (hc : Tendsto c atTop (𝓝 1))
    (he : Tendsto e atTop (𝓝 0)) : liminf x atTop ≤ liminf y atTop
```

### `CountingStatistics/Bulk/Potential.lean`

```lean
/-- `ΔQ` is `C¹` near every point where `Q` is real analytic. -/
theorem contDiffAt_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U) {z : ℂ}
    (hz : z ∈ U) : ContDiffAt ℝ 1 (qLap Q) z

/-- `√ΔQ` is `C¹` on the open set where `Q` is real analytic and `ΔQ > 0` (the hypothesis of
(24), `weightedVariation_indicator_eq_lintegral`). -/
theorem contDiffOn_sqrt_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U)
    (hpos : ∀ z ∈ U, 0 < qLap Q z) : ContDiffOn ℝ 1 (fun z => √(qLap Q z)) U

/-- `ΔQ` is locally Lipschitz where `Q` is real analytic. -/
theorem locallyLipschitzOn_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U) :
    LocallyLipschitzOn U (qLap Q)

/-- Two-sided bounds for a continuous positive function on a compact set. -/
theorem exists_pos_bounds {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (ha : ContinuousOn a K)
    (hpos : ∀ z ∈ K, 0 < a z) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ z ∈ K, a₀ ≤ a z ∧ a z ≤ a₁

/-- Uniform continuity on a compact set, in `ε`–`δ` form. -/
theorem exists_pos_forall_dist_lt {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (ha : ContinuousOn a K) {m : ℝ} (hm : 0 < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < ρ → |a x - a y| < m

/-- A compact subset of an open set has a closed `2δ`-neighbourhood inside it. -/
theorem exists_cthickening_two_mul_subset {L U : Set ℂ} (hL : IsCompact L) (hU : IsOpen U)
    (hLU : L ⊆ U) : ∃ δ : ℝ, 0 < δ ∧ cthickening (2 * δ) L ⊆ U

/-- `[f]^1 ≤ a₀^{-1/2} [f]^{√a}` if `a ≥ a₀ > 0` on a neighbourhood `W` of `K ⊇ support f`. -/
theorem weightedVariation_one_le {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {a : ℂ → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ z ∈ W, a₀ ≤ a z) :
    weightedVariation (fun _ => 1) f ≤
      ENNReal.ofReal (1 / √a₀) * weightedVariation (fun z => √(a z)) f

/-- `[f]^{√a} ≤ √a₁ [f]^1` if `a ≤ a₁` on a neighbourhood `W` of `K ⊇ support f`. -/
theorem weightedVariation_sqrt_le {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {a : ℂ → ℝ} {a₁ : ℝ}
    (ha : ∀ z ∈ W, a z ≤ a₁) :
    weightedVariation (fun z => √(a z)) f ≤
      ENNReal.ofReal √a₁ * weightedVariation (fun _ => 1) f
```

### `CountingStatistics/Bulk/Energy.lean`

```lean
theorem ae_dA : ae dA = ae (volume : Measure ℂ)

/-- Triangle inequality: `F(f) ≤ F(g) + F(f - g)`. -/
theorem pairEnergy_le_add {K : ℂ → ℂ → ℂ} (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2)
    (f : ℂ → ℝ) {g : ℂ → ℝ} (hg : Measurable g) :
    pairEnergy K f ≤ pairEnergy K g + pairEnergy K (f - g)

/-- `F_n(h) ≤ 2 ∫ |h(z)| |K_n(z,z)| dA(z)` (symmetry and reproducing property). -/
theorem pairEnergy_le_diag {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {h : ℂ → ℝ} (hh : Measurable h) :
    pairEnergy (K n) h ≤ 2 * ∫⁻ z, ‖h z‖ₑ * ‖K n z z‖ₑ ∂dA

/-- `F_n(h) ≤ 2 B ∫ |h| dA` if `h` is supported in a set where `|K_n(z,z)| ≤ B`. -/
theorem pairEnergy_le_of_support_subset {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) {h : ℂ → ℝ} (hh : Measurable h) {S : Set ℂ} (hhS : Function.support h ⊆ S) {B : ℝ}
    (hB : ∀ z ∈ S, ‖K n z z‖ ≤ B) :
    pairEnergy (K n) h ≤ 2 * ENNReal.ofReal B * ∫⁻ z, ‖h z‖ₑ ∂dA

/-- The Gaussian energy of an integrable function supported in `S` is finite if
`0 < a₀ ≤ a ≤ a₁` on `thickening r S` (from M03's `gaussEnergy_le_lintegral` and
`gaussEnergy_congr`; needed to absorb the `G³_n` term, review rv1). -/
theorem gaussEnergy_lt_top {a : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ} (hfi : Integrable f)
    (hfS : Function.support f ⊆ S) {r a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ w ∈ thickening r S, a₀ ≤ a w ∧ a w ≤ a₁) (n : ℕ) : gaussEnergy a n r f < ⊤

/-- Frozen exponent: if `a₀ ≤ a ≤ a₁` on `thickening r S`, then
`(a₀/a₁)² G^{a₁}(f) ≤ G^a(f)` for `f` supported in `S`. -/
theorem ofReal_mul_gaussEnergy_const_le {a : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ}
    (hfS : Function.support f ⊆ S) {r a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ w ∈ thickening r S, a₀ ≤ a w ∧ a w ≤ a₁) (n : ℕ) :
    ENNReal.ofReal ((a₀ / a₁) ^ 2) * gaussEnergy (fun _ => a₁) n r f ≤ gaussEnergy a n r f

/-- For a constant coefficient the Gaussian energy is an average of translation moduli. -/
theorem gaussEnergy_const_eq (b : ℝ) (n : ℕ) (r : ℝ) {f : ℂ → ℝ} (hf : Measurable f) :
    gaussEnergy (fun _ => b) n r f =
      ∫⁻ h in ball 0 r, ENNReal.ofReal (modelKernel (fun _ => b) n 0 h) *
        ∫⁻ w, ‖f (w + h) - f w‖ₑ ∂dA ∂dA

/-- Mollification does not increase the Gaussian energy with constant coefficient. -/
theorem gaussEnergy_const_mollify_le (b : ℝ) (n : ℕ) (r : ℝ) {f : ℂ → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ)) :
    gaussEnergy (fun _ => b) n r (mollify φ f) ≤ gaussEnergy (fun _ => b) n r f
```

### `CountingStatistics/Bulk/Compare.lean`

```lean
/-- The constant `T(a₀, a₁) = a₁² Γ(5/2) (2/a₀)^{5/2} / π` of the error term of Lemma 5.9. -/
noncomputable def transCst (a₀ a₁ : ℝ) : ℝ :=
  a₁ ^ 2 * Real.Gamma (5 / 2) * (2 / a₀) ^ (5 / 2 : ℝ) / π

/-- Pointwise comparison of the model kernels at `v` and at a nearby point `v'`:
`n² a(v')² e^{-n a(v') s²} ≤ (1 + m/a₀)² (n² a(v)² e^{-n a(v) s²} + n³ m a₁² s² e^{-n a₀ s²/2})`
for `s = |z - v| = |z' - v'|`, `a₀ ≤ a(v) ≤ a₁`, `|a(v') - a(v)| ≤ m ≤ a₀/2`. -/
theorem modelKernel_shift_le {a : ℂ → ℝ} {a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m)
    (hm' : m ≤ a₀ / 2) {v v' : ℂ} (hv : a₀ ≤ a v ∧ a v ≤ a₁) (hvv : |a v' - a v| ≤ m)
    (n : ℕ) {z z' : ℂ} (hzz : ‖z' - v'‖ = ‖z - v‖) :
    modelKernel a n v' z' ≤ (1 + m / a₀) ^ 2 *
      (modelKernel a n v z +
        (n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))

/-- Steps 1–4 of the proof of `gaussEnergy_mollify_le`: Minkowski's inequality, Tonelli and the
translation invariance of `dA`. -/
theorem gaussEnergy_mollify_le_lintegral {a : ℂ → ℝ} (ha : Measurable a) {f : ℂ → ℝ}
    (hf : Measurable f) (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ)) (n : ℕ) (r : ℝ) :
    gaussEnergy a n r (mollify φ f) ≤ ∫⁻ t, ENNReal.ofReal (φ.normed volume t) *
      ∫⁻ v, ∫⁻ z in ball v r,
        ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n (v + t) (z + t)) ∂dA ∂dA

/-- The error term of Lemma 5.9, bounded with the translation estimate (B7) and the Gaussian
moment of order `3`. -/
theorem lintegral_gaussError_le {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f) {n : ℕ}
    (hn : 0 < n) {r a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m) :
    ∫⁻ v, ∫⁻ z in ball v r, ‖f z - f v‖ₑ * ENNReal.ofReal
        ((n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))
          ∂dA ∂dA ≤
      ENNReal.ofReal (m * transCst a₀ a₁ * √n) * weightedVariation (fun _ => 1) f

/-- Lemma 5.9, corrected: mollification increases the Gaussian energy at most by the factor
`(1 + m/a₀)²` and the additive error `m T √n [f]^1`. -/
theorem gaussEnergy_mollify_le {a : ℂ → ℝ} (ha : Measurable a) {L : Set ℂ} {f : ℂ → ℝ}
    (hf : Measurable f) (hfi : Integrable f) (hfL : Function.support f ⊆ L)
    (φ : ContDiffBump (0 : ℂ)) (n : ℕ) {r a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m)
    (hm' : m ≤ a₀ / 2) (hbd : ∀ v ∈ thickening r L, a₀ ≤ a v ∧ a v ≤ a₁)
    (hmod : ∀ v ∈ thickening r L, ∀ u : ℂ, ‖u‖ < φ.rOut → |a (v + u) - a v| ≤ m) :
    gaussEnergy a n r (mollify φ f) ≤ ENNReal.ofReal ((1 + m / a₀) ^ 2) *
      (gaussEnergy a n r f +
        ENNReal.ofReal (m * transCst a₀ a₁ * √n) * weightedVariation (fun _ => 1) f)
```

### `CountingStatistics/Bulk/Lower.lean`

```lean
/-- Infinite variation (NOTEBOOK N-04): if `[f]^{√a} = ∞` then `n^{-1/2} G_n(f) → ∞`. -/
theorem liminf_gaussEnergy_eq_top {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) (htop : weightedVariation (fun z => √(a z)) f = ⊤) :
    liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
      atTop = ⊤

/-- Lemma 5.9 in the form used: for every `η > 0` and every mollifier of small radius,
eventually `n^{-1/2} G_n(f_φ) ≤ (1 + η) (n^{-1/2} G_n(f) + η [f]^1)`. -/
theorem exists_eventually_gaussEnergy_mollify_le {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) (M : ℝ) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ → ∀ᶠ n : ℕ in atTop,
      (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) (mollify φ f) ≤
        ENNReal.ofReal (1 + η) *
          ((ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f +
            ENNReal.ofReal η * weightedVariation (fun _ => 1) f)

/-- Finite variation: `c [f]^{√a} ≤ liminf n^{-1/2} G_n(f)` (Lemma 5.9 and the proof of
Proposition 5.1, p. 29, corrected: `liminf`, lower semicontinuity, constant `1/(π√π)`). -/
theorem le_liminf_gaussEnergy_of_ne_top {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) (htop : weightedVariation (fun z => √(a z)) f ≠ ⊤) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(a z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
        atTop

/-- The lower bound for the Gaussian energy. -/
theorem le_liminf_gaussEnergy {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(a z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
        atTop

/-- Lemmas 5.2, 5.3 in the direction `G ≤ F`, with the relative error `G³ ≤ d_n G` absorbed:
eventually `n^{-1/2} G_n(f) ≤ (1 - d_n)⁻¹ (n^{-1/2} F_n(f) + C n^{-3/2} ‖f‖₁)`,
`d_n = C (r_n + n r_n³ + 1/n)`. -/
theorem exists_eventually_gaussEnergy_le_pairEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ}
    {K : ℕ → ℂ → ℂ → ℂ} (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K)
    (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℝ, Measurable f → Integrable f →
      Function.support f ⊆ L → ∀ᶠ n : ℕ in atTop,
        (ENNReal.ofReal √n)⁻¹ * gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤
          ENNReal.ofReal
              (1 - C * (M * Real.log n / √n + n * (M * Real.log n / √n) ^ 3 + 1 / n))⁻¹ *
            ((ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f +
              ENNReal.ofReal (C / (n * √n)) * ∫⁻ z, ‖f z‖ₑ)

/-- The lower bound of Proposition 5.1 for the pair energy (measurable `f`). -/
theorem le_liminf_pairEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (hfL : Function.support f ⊆ L) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
```

### `CountingStatistics/Bulk/Upper.lean`

```lean
/-- (B3) for the weight `√a`: for every `η > 0` and every mollifier of small radius,
`[f_φ]^{√a} ≤ (1 + η) [f]^{√a}`. -/
theorem exists_weightedVariation_mollify_le {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f) (hfL : Function.support f ⊆ L) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ →
      weightedVariation (fun z => √(a z)) (mollify φ f) ≤
        ENNReal.ofReal (1 + η) * weightedVariation (fun z => √(a z)) f

/-- The smooth case of the upper bound (Lemmas 5.2, 5.3, 5.6), uniformly in `g ∈ C¹_c` supported
in a compact subset `L₁` of the bulk. -/
theorem exists_pairEnergy_le_of_contDiff {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L₁ : Set ℂ} (hL₁ : IsCompact L₁) (hL₁U : L₁ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g →
      HasCompactSupport g → tsupport g ⊆ L₁ →
        pairEnergy (K n) g ≤
          ENNReal.ofReal (√n / (π * √π) + C) *
              ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(qLap Q z) +
            ENNReal.ofReal (C / n) * ∫⁻ z, ‖g z‖ₑ

/-- The fixed-`n` upper bound (Lemma 5.7 and the proof of Corollary 5.8), uniform in `f`. -/
theorem exists_pairEnergy_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤
          ENNReal.ofReal (√n / (π * √π) + C) * weightedVariation (fun z => √(qLap Q z)) f +
            ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ

/-- The upper bound of Proposition 5.1 (Lemma 5.7, corrected constant). -/
theorem limsup_pairEnergy_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    limsup (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop ≤
      ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f
```

### `CountingStatistics/Bulk.lean`

```lean
/-- The diagonal of the correlation kernel is bounded on compact sets (for each fixed `n`). -/
theorem exists_norm_corrKernel_diag_le {Q : ℂ → ℝ} (hQ : Continuous Q) (n : ℕ)
    (p : ℕ → ℂ[X]) {L : Set ℂ} (hL : IsCompact L) :
    ∃ B : ℝ, ∀ z ∈ L, ‖corrKernel Q n p z z‖ ≤ B

/-- Corollary 5.8 for the finitely many `n < N`: `Var N_A ≤ ∫_A K_n(z,z) dA ≤ C`. -/
theorem exists_numberVariance_le_of_lt {Q : ℂ → ℝ} (hQ : Continuous Q) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) {L : Set ℂ} (hL : IsCompact L) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n < N, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤ ENNReal.ofReal C

/-- ★ Proposition 5.1 (p. 21), corrected: `n^{-1/2} ∫∫ |f(z) - f(w)| |K_n(z,w)|² dA dA →
[f]^{√ΔQ}_BV / (π√π)` for every `f ∈ L¹` supported in a compact subset of the bulk (NOTEBOOK
N-01, N-03, N-04). -/
theorem prop51 {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f))

/-- ★ The printed constant `1/(2π√π)` of Proposition 5.1 is false whenever `0 < [f] < ∞`
(NOTEBOOK N-01). -/
theorem prop51_printed_false {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f))

/-- ★ Theorem 1.1 (p. 5), weighted-perimeter form:
`Var N_A / √n → [𝟙_A]^{√ΔQ}_BV / (2π√π)` for every Borel `A` in a compact subset of the bulk. -/
theorem theorem11 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)))

/-- ★ Theorem 1.1 (p. 5), `ℋ¹` form, for every Borel `A ⋐ S̊_Q`: the limit is
`∫_{∂_* A} √ΔQ dℋ¹ / (2π√π)`, by (24) (`weightedVariation_indicator_eq_lintegral`, which covers
infinite perimeter by Federer's criterion, NOTEBOOK N-20). -/
theorem theorem11_hausdorff {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

/-- ★ Corollary 5.8 (p. 27), with the `O(1)` made explicit as `C ([𝟙_A] + 1)` and
`A ⊆ L ⋐ S̊_Q` (NOTEBOOK N-15). -/
theorem cor58 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1)
```

### `CountingStatistics/GinibreBulk.lean`

```lean
/-- The witness of `prop51_printed_false_ginibre`: a smooth bump equal to `1` on
`closedBall 0 (1/4)` and supported in `closedBall 0 (1/2)`. -/
noncomputable def ginibreBump : ContDiffBump (0 : ℂ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The total variation of the bump is finite and positive. -/
theorem weightedVariation_ginibreBump :
    weightedVariation (fun _ => 1) (ginibreBump : ℂ → ℝ) ≠ 0 ∧
      weightedVariation (fun _ => 1) (ginibreBump : ℂ → ℝ) ≠ ⊤

/-- ★ Theorem 1.1 for the Ginibre ensemble, unconditionally ([Lin], [LMOC]):
`Var N_A / √n → [𝟙_A]_BV / (2π√π)` for Borel `A` in a compact subset of the unit disc. -/
theorem theorem11_ginibre {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance ginibreQ n A)
      atTop (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun _ => 1) (A.indicator fun _ => 1)))

/-- ★ The printed constant of Proposition 5.1 fails for the Ginibre ensemble (NOTEBOOK N-01). -/
theorem prop51_printed_false_ginibre :
    ∃ f : ℂ → ℝ, Integrable f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball 0 1 ∧
      ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
          pairEnergy (corrKernel ginibreQ n (ginibrePoly n)) f) atTop
        (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun _ => 1) f))
```


## Review rv5 (applied by the coordinator)

`reviews/rv5_M06_M07b.md`: minor fixes / OK, no blocker; the route closes (see its §A). For
implementers: apply F1–F4 and F8, F11, F12 of rv5 (see the report and its Addendum). AUTHORISED
statement changes of non-pinned helpers (apply them, with their call sites): F1 drop
`HasCompactSupport g →` from `exists_pairEnergy_le_of_contDiff`; F2 drop `hm : 0 ≤ m` from
`modelKernel_shift_le`; F11 drop `Measurable f →` from `exists_eventually_gaussEnergy_le_pairEnergy`.
Also the cosmetic F7 (`GinibreBulk.lean` docstring
"§ 12" → "§ 9"; `Bulk/Lower.lean` "§§ 5–7" → "§§ 5–6"). The finiteness lemma `gaussEnergy_lt_top`
(Bulk/Energy.lean) settles rv1 F1 / rv3 F4. M02's implementer changes three helper statements
(rv4 F3, F4) and their call sites in Bulk/*.lean — merge main before starting.

## Implementation notes

All declarations of `Bulk.lean`, `Bulk/{Limits,Potential,Energy,Compare,Lower,Upper}.lean` are
proved (no `sorry`). Authorised statement changes applied: F1 (drop `HasCompactSupport g →` in
`exists_pairEnergy_le_of_contDiff`), F2 (drop `hm : 0 ≤ m` in `modelKernel_shift_le`: it follows
from `|a v' - a v| ≤ m`), F11 (drop `Measurable f →` in
`exists_eventually_gaussEnergy_le_pairEnergy`). F7 cosmetics done.

* **Idioms.** `mul_le_mul_left'` does not exist: `gcongr` is used (sometimes
  `gcongr ENNReal.ofReal _ * ?_` or `mul_le_mul_right`); `ENNReal.mul_eq_mul_right` /
  `mul_left_inj` do not exist in `ℝ≥0∞`: cancel with `ENNReal.mul_inv_cancel`
  (`prop51_printed_false`). Deprecated names: `Measurable.eNorm`, `eNorm_add_le`,
  `eNorm_ne_top`.
* **Parsing trap (important).** In the frozen statement of `exists_pairEnergy_le_of_contDiff`,
  `ofReal P * ∫⁻ z, ‖Dg z‖ₑ * ofReal √ΔQ + ofReal (C/n) * ∫⁻ ‖g‖ₑ` parses with the binder
  `∫⁻ z,` extending over the `+` term, so the right side is `⊤` unless `g = 0` a.e. The frozen
  statement is kept (modulo F1) and proved from the new helper
  `exists_pairEnergy_le_of_contDiff'` (correct parenthesisation `(∫⁻ z, …)`), through
  `mul_add_le_mul_lintegral_add`; the primed lemma is the one used downstream. The coordinator
  may wish to replace the frozen statement by the primed one.
* **Limits.** As in the doc; `le_liminf_of_approx` uses
  `Monotone.map_liminf_of_continuousAt` and `liminf_le_of_frequently_le'`.
* **Potential.** As in the doc (`contDiffAt_qLap` via `iteratedFDeriv_right (n := 3)`).
* **Energy.** New helper `apply_eq_of_support_subset_of_notMem_thickening` (the vanishing of
  `f z - f w` outside the thickening of a set containing `support f`; used in 4.6, 4.7).
* **Compare** (route change). `gaussEnergy_mollify_le_lintegral` works in the `(w, h)` form
  (`gaussEnergy_eq`), so the disc `ball 0 r` is fixed and the Tonelli swaps need only joint
  measurability; translation by `lintegral_add_right_eq_self` then `setLIntegral_ball_eq`.
  Helpers: `exp_le_one_add_mul_exp`, `lintegral_swap3`, `lintegral_translate_gauss`,
  `gauss_const_eq`, `pointwise_shift_le`. `lintegral_const_mul` (unprimed) is used since `[f]^1`
  may be `⊤`.
* **Lower.** Helpers: `exists_lower_setup`, `mem_cthickening_two_mul_add`,
  `thickening_subset_cthickening_two_mul`, `contDiff_two_mollify`,
  `weightedVariation_le_liminf_mollify`, `mul_weightedVariation_le_liminf`,
  `exists_small_oscillation`, `scaled_le_inv_mul`. `exists_eventually_gaussEnergy_le_pairEnergy`
  takes `C := max C₄ 0`; `exists_eventually_gaussEnergy_mollify_le` takes `n ≥ 1` eventually.
* **Upper.** `exists_pairEnergy_le` takes `C := C₁` (constant of the smooth lemma) and
  `n₀ := max n₁ n_d`; `C₄'`, `C₅'` are absorbed in the smooth lemma (`C := C₅' + C₄'C₅' + C₄'`).
  Helpers: `le_ofReal_sqrt_mul_of_inv_mul_le`, `gauss_le_of_smooth`, `support_sub_subset'`,
  `pairEnergy_le_mollify_add`, `pairEnergy_le_of_mollify`, `pairEnergy_le_one_add` (`k → ∞`),
  `pairEnergy_le_of_forall_eta` (`η → 0`), `pairEnergy_le_of_measurable`. In `ℝ≥0∞`, `gcongr`
  sometimes mis-splits sums: `mul_le_mul'` is used there; limits need `ENNReal.Tendsto.mul_const`.
* **Bulk.lean.** New helper `half_bound_le` (the `ℝ≥0∞` bookkeeping of the large-`n` case of
  `cor58`). `theorem11` and `prop51` as in the doc.

## Coordinator note (after merge)

`exists_pairEnergy_le_of_contDiff` (7.2a) was stated with `ofReal P * ∫⁻ z, a z + c`: the binder
of `∫⁻ z,` (body precedence 60) extends over `+ c`, so the right side was `⊤` unless `g = 0` a.e.
The statement now parenthesises the integral, `ofReal P * (∫⁻ z, a z) + c` (the implementer's
`exists_pairEnergy_le_of_contDiff'`, renamed). A scan of all statements of the project for an
unparenthesised `∫`/`∫⁻` body with a top-level `+`/`-` finds no other case.
