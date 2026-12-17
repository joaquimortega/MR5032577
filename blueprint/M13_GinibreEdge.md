# M13 `GinibreEdge.lean` — Theorem 1.2 (corrected) for the dilated Ginibre ensembles

> **Quality pass, second part (December 2026, `blueprint/QUALITY_PASS.md`).**
> `qLap_dilatedGinibre` moved from `GinibreEdge/Variance.lean` to `Ginibre/Basic.lean`, unchanged,
> because `EdgeTheorem/Disc.lean` had a copy of it.

**Paper:** Theorem 1.2 and the Ginibre result of [41] quoted before it, pp. 6–7; (11), (12);
NOTEBOOK N-08 (arc length, not the harmonic measure).
**Files:** `CountingStatistics/GinibreEdge.lean` (main),
`CountingStatistics/GinibreEdge/Poisson.lean`, `CountingStatistics/GinibreEdge/Variance.lean`,
`CountingStatistics/GinibreEdge/Asymptotics.lean`.
Import order: `Poisson ← {Variance, Asymptotics} ← GinibreEdge`.

**Depends on:**
- M00 `Defs`: `numberVariance`, `eigenvalueLaw`, `linearStatistic`, `edgeDilation`, `edgeTube`,
  `qLap`, `erfc`, `edgeProfile`, `ginibreQ`, `ginibrePoly`, `weight`, `dA`;
- M01 `Kernel`: `integral_dA`;
- M01b `Determinantal`: `gram` (`Determinantal/Law.lean`), `numberVariance_eq_kernelVariance`,
  `kernelVariance_corrKernel_eq_ofReal`, `ofReal_setIntegral_setIntegral_sq_norm_corrKernel`;
- M07 `Ginibre`: `ginibre_isOrthonormalPolys`, `ginibre_integrand_eq`, `contDiff_ginibreQ`,
  `qLap_ginibreQ`, `integral_comp_mul_left_of_norm_eq_one`,
  `integral_pow_mul_conj_pow_mul_exp_of_ne` (proof template), `truncExp`, `truncExp_zero_left`,
  `truncExp_nonneg`, `truncExp_le_exp`;
- M08 `Erfc`: `re_erfc_ofReal`, `integral_Ioi_exp_neg_sq`, `re_erfc_nonneg`, `re_erfc_le_two`,
  `re_erfc_le_exp`, `re_erfc_add_re_erfc_neg`, `re_erfc_mul_erfc_neg`,
  `re_erfc_mul_erfc_neg_nonneg`, `integrable_re_erfc_mul_erfc_neg`;
- M11 `Printed`: `eigenvalueLaw_smul`, `evariance_map_of_measurable`, `exp_sub_sum_range_le`;
- Tau Ceti: `Complex.euclideanHausdorffMeasure_sphere`
  (`TauCeti.MeasureTheory.Function.AreaFormula.Circle`),
  `MeasureTheory.Measure.euclideanHausdorffMeasure_one`
  (`TauCeti.Geometry.Euclidean.Volume.Measure`).

**Provides:** ★ `theorem12_ginibre` (pinned, verbatim), ★ `theorem12_ginibre_uniform` (proposed
for pinning, Request R2); also `numberVariance_ginibre_disc`, `numberVariance_dilate_preimage`,
`edgeDilation_dilatedGinibre`, `qLap_dilatedGinibre`, and the Poisson toolbox (`poissonCDF`,
Chernoff bounds, Stirling–Robbins, local normal approximation).

**Status of the scaffold** (builds with only `sorry` warnings; `check_binders.py` clean).
*Proved:* the whole main file — `lintegral_sphere_sqrt_qLap_dilatedGinibre`,
**`theorem12_ginibre`**, **`theorem12_ginibre_uniform`** (from the helpers); in `Variance.lean`:
`qLap_dilatedGinibre`, `mem_edgeTube_dilatedGinibre`, `edgeDilation_dilatedGinibre`,
`numberVariance_dilate_preimage`, `preimage_smul_ball`, `preimage_smul_closedBall`,
`numberVariance_ginibre_disc` (from the Gram lemmas),
`numberVariance_edgeDilation_dilatedGinibre`; in `Poisson.lean`: `poissonCDF_nonneg`,
`poissonCDF_le_one`, `poissonCDF_zero_left`, `poissonWeight_nonneg`, `poissonCDF_mul_one_sub_le`,
`poissonCDF_eq_add_sum_Ico`, `pow_three_mul_exp_neg_le`, `mul_exp_neg_le`; in `Asymptotics.lean`:
`edgeProfile_eq_integral_edgePsi` (`rfl`), `edgePsi_eq`, `gaussTail_nonneg`, `gaussTail_le_one`,
`gaussTail_le_exp`, `edgePsi_nonneg`, `integrable_edgePsi`, `edgeSum_nonneg`,
`eventually_one_add_div_sqrt_pos`, `edgeProfile_div_sqrt_pi`. *Left as `sorry`:* the helpers of
§3.3, §4, §5 (each with its proof below; none should exceed ~60 lines).

## 0. Overview

**Statement.** For `Q_R(z) = |z|²/R²` (`R > 0`), `S_Q = D̄(0, R)`, `ν(z) = z/R`:
`n^{-1/2} Var N_{A_n(δ)} → f(δ)/(2π√π) ∫_{|z|=R} √ΔQ_R dℋ¹ = f(δ)/√π`, uniformly for `δ` in
compact sets.

**The pinned statement is true as written** (checked, and the glue is proved): (a) `n = 0`:
`(ofReal √0)⁻¹ = ⊤`, `Var = 0` (the law lives on `Fin 0 → ℂ`), `⊤ * 0 = 0` — irrelevant under
`atTop`; (b) at `n = 0`, `√(2·0·qLap) = 0`, `t/0 = 0` and the tube is the circle — irrelevant, and
the set identities assume `n ≠ 0`; (c) `δ = 0`: `|t| < 0` is impossible, the tube is empty,
`A_n(0) = D̄(0, R)`; (d) ℝ≥0∞: the right side is `ofReal (f(δ)/(2π√π)) * ofReal (2π) =
ofReal (f(δ)/√π)` (`ENNReal.ofReal_mul'`, needs only `0 ≤ 2π`); for `n ≥ 1` and
`1 + δ/√(2n) > 0` the left side is `ofReal (n^{-1/2} Σ_j G_j(1-G_j))`.

**Route (differs from the paper; NOTEBOOK candidate C1).** The paper proves Theorem 1.2 in
Section 6 from Lemmas 1.3, 1.4 (both false as printed, N-05, N-07) and tubular coordinates. For the
rotation invariant family `Q_R` we use an exact formula:
1. *Sets* (§3.1). On `|z| = R`, `h_n(z, t) = z(1 + t/√(2n))`; `A_n(δ) = D(0, Rρ_n)` (open) for
   `δ > 0` and `D̄(0, Rρ_n)` for `δ ≤ 0`, with `ρ_n = 1 + δ/√(2n)`.
2. *Dilation* (§3.2). The law of `Q_R` is the image of the Ginibre law under `z ↦ Rz`
   (`eigenvalueLaw_smul`, M11), so `Var_{Q_R} N_A = Var_{Gin} N_{R⁻¹A}`.
3. *Exact variance* (§3.3). For `D(0,r) ⊆ D ⊆ D̄(0,r)` the Gram matrix `G_D` of the Ginibre
   polynomials is diagonal, `(G_D)_{jj} = 1 - G_j(nr²)`, `G_j(x) = e^{-x} Σ_{k≤j} x^k/k!`
   (rotation invariance; incomplete Gamma integral). By the trace form of (9) (M01b),
   `Var N_D = tr G_D - tr G_D² = Σ_{j<n} G_j(1 - G_j) = edgeSum n (nr²)`.
4. *Asymptotics* (§4, §5). With `h = 1/√(2x)`, `σ_j = (x - j)h`, `E(σ) = erfc(σ)/2`,
   `ψ = E(1-E) = erfc(t) erfc(-t)/4`, `F(c) = ∫_c^∞ ψ`, and the window half-width
   `L = √(4x log x)`: Chernoff bounds make `|j - x| > L` negligible; in the window the
   Stirling–Robbins local estimate `|p_k - e^{-(k-x)²/(2x)}/√(2πx)| ≤ 8/x` and a Gaussian Riemann
   sum give `|G_j - E(σ_j)| ≤ edgeCDFErr x L`; a Riemann sum of `ψ` then gives
   `|h·edgeSum n x - F(σ_n)| ≤ edgeBound x L = O(log x/√x)`.
5. *Scaling* (§5.6). `x_n = nρ_n²`: `√(2x_n) = √(2n)ρ_n`, `σ_n - δ = -δ²/(2√(2n)ρ_n)`,
   `n^{-1/2} edgeSum = √2 ρ_n · (h·edgeSum)`, and `f(δ)/√π = √2 F(δ)`.

I chose the window `L = √(4x log x)` with Chernoff tails (crude term counting) over `L = M√x`
with Chebyshev tails (needs the second moment of the Poisson law and `Σ 1/d²` over a shifted
lattice, plus a double limit `M → ∞`): one explicit error function, no summation lemma, and the
uniformity in `δ` comes for free.

**Numerical checks** (scratch scripts; all passed): the limit `f(δ)/√π` for
`δ ∈ {-2, -1, 0, ½, 1, 2}` (e.g. `δ = 1`: `0.03412` at `n = 10⁵` against `0.03403`); both
Chernoff bounds on `x ∈ [0.3, 1000]`, `j ≤ 3x + 5`; the local bound (the actual maximum of
`x|p_k - φ_k|` is `0.095`, against `8`); every composite helper (`abs_poissonCDF_sub_gaussTail_le`,
`sum_lowerTail_le`, `sum_upperTail_le`, `abs_riemann_window_le`, `integral_window_ends_le`,
`abs_edgeSum_sub_integral_le`) **exactly as stated**, with the `⌈·⌉₊`, `⌊·⌋₊` windows, on
`x ∈ {1, 1.7, 3.3, 10, 57.5, 200, 1000.3, 5000}`, `L ∈ {0, ½, 1, 2, √x/4, √x, 3√x, x/2}` and
several `n`, including the boundary cases of the hypotheses; `edgeBound x L(x) ≤ 108.2·log x/√x`
on `[e², e²·10¹⁶]`; the hypotheses of the master estimate hold for `L(x)` for all `x ≥ 3.2·10⁶`.

**Notation** (`x : ℝ`; `n, j, k : ℕ`). `G_j(x) = poissonCDF x j = e^{-x} truncExp (j+1) x`;
`p_k(x) = poissonWeight x k = e^{-x}x^k/k!`; `edgeSum n x = Σ_{j<n} G_j(1-G_j)`; `s = √(2x)`,
`h = 1/√(2x)`, `σ_k = (x - k)/√(2x)` (so `σ_{k+1} = σ_k - h`); `E = gaussTail`, `ψ = edgePsi`,
`F(c) = ∫ t in Ioi c, edgePsi t`; `a = edgeLo x L = ⌈x - L⌉₊`,
`b = edgeHi n x L = min n (⌊x + L⌋₊ + 1)`; `η(d) = 4|d|³/x² + |d|/x + 1/(6x)`;
`φ_k = e^{-(k-x)²/(2x)}/√(2πx) = (h/√π) e^{-σ_k²}`.

## 1. The main file `GinibreEdge.lean` (proved)

### 1.1 `lintegral_sphere_sqrt_qLap_dilatedGinibre`
`simp_rw [qLap_dilatedGinibre, one_div, Real.sqrt_inv, Real.sqrt_sq hR.le]`, `setLIntegral_const`,
`← Measure.euclideanHausdorffMeasure_one`, `Complex.euclideanHausdorffMeasure_sphere`
(`μHE[1] (sphere c r) = ofReal (2πr)`), `← ENNReal.ofReal_mul`, `field_simp`.

### 1.2 `theorem12_ginibre`
Rewrite the target as `ofReal (f(δ)/√π)` (1.1, `ENNReal.ofReal_mul'`, `field_simp`); take
`(tendstoUniformlyOn_edgeSum |δ|).tendsto_at` at `δ ∈ Icc (-|δ|) |δ|`, then
`ENNReal.tendsto_ofReal` and `Tendsto.congr'`: eventually (`eventually_one_add_div_sqrt_pos |δ|`)
`n ≠ 0`, `ρ_n > 0`, `numberVariance … = ofReal (edgeSum n x_n)`
(`numberVariance_edgeDilation_dilatedGinibre`) and `(ofReal √n)⁻¹ * ofReal S = ofReal (S/√n)`
(`ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_mul`, `inv_mul_eq_div`).

### 1.3 `theorem12_ginibre_uniform`
`K ⊆ closedBall 0 D = Icc (-D) D` (`hK.isBounded.subset_closedBall 0`, `Real.closedBall_eq_Icc`);
`((tendstoUniformlyOn_edgeSum D).mono hD).congr`, with eventually, for all `δ ∈ K`,
`(numberVariance …).toReal = edgeSum n x_n` (`ENNReal.toReal_ofReal (edgeSum_nonneg _ n)`).
The uniform version is stated with `.toReal / √n` (uniform convergence in `ℝ≥0∞` is awkward);
for `n ≥ 1`, `ρ_n ≥ 0` the variance is finite.

## 2. Conventions to watch
- **Binder precedence.** The body of `∫ x in s, …` extends over `+`, `-`, `*`: always write
  `(∫ t in Ioi a, edgePsi t) - ∫ t in Ioi b, edgePsi t` (all statements are parenthesised).
- `erfc` is `ℂ → ℂ`; for `t : ℝ`, `erfc (-t)` elaborates as `erfc (-(t : ℂ))` both in `Defs`
  (`edgeProfile`) and in M08; `gaussTail (-t)` is `(erfc ((-t : ℝ) : ℂ)).re / 2`: convert with
  `Complex.ofReal_neg` (`push_cast`).
- `truncExp (j+1) x = Σ_{k ∈ range (j+1)} x^k/(k ! : ℝ)` is `rfl` (unfold `truncExp`);
  `exp_sub_sum_range_le` (M11) is stated with `Σ_{range n}`.
- `Asymptotics.lean` opens `Set`: write `Finset.Ico`, `Finset.range` qualified.
- `edgeProfile δ = √(2π) * ∫ t in Ioi δ, edgePsi t` is `rfl` (`edgeProfile_eq_integral_edgePsi`).
- This Mathlib deprecates `Set.mem_setOf_eq`, `Set.mem_diff`, `if_pos`, `if_neg`
  (use `Set.mem_ofPred_eq`, `Set.mem_sdiff`, `ite_eq_left`, `ite_eq_right`).

## 3. `GinibreEdge/Variance.lean`

### 3.1 Sets (all proved)
- `qLap_dilatedGinibre` (no hypothesis; for `R = 0` both sides are `0`): `‖z‖²/R² =
  (R²)⁻¹ • ginibreQ`, `InnerProductSpace.laplacian_smul` with `contDiff_ginibreQ.contDiffAt`,
  `qLap_ginibreQ`.
- `mem_edgeTube_dilatedGinibre` (`R > 0`, `n ≠ 0`): `frontier_closedBall`;
  `√(2n·(1/R²)) = √(2n)/R` (`Real.sqrt_div'`, `Real.sqrt_sq`);
  `z + (z/R)(t/(√(2n)/R)) = z(1 + t/√(2n))`. (⇒) `‖w‖ = R|1+s|` with `|s| < c := |δ|/√(2n)` and
  `1 - |s| ≤ |1+s| ≤ 1 + |s|`. (⇐) `z = R` if `w = 0`, else `(R/‖w‖)w`; `t = √(2n)(‖w‖/R - 1)`.
  (For `|δ| > √(2n)` the point `0` is in the tube, `t = -√(2n)`; the characterization holds for
  every `δ`.)
- `edgeDilation_dilatedGinibre` (`R > 0`, `n ≠ 0`, any `δ`): trichotomy; `δ < 0`:
  `D̄(0,R) \ tube = {‖w‖ ≤ R(1 - c)}` (empty if `1 - c < 0`); `δ = 0`: the tube is empty;
  `δ > 0`: `D̄(0,R) ∪ tube = D(0, R(1+c))`.
- `preimage_smul_ball`, `preimage_smul_closedBall` (`R > 0`).

### 3.2 `numberVariance_dilate_preimage` (proved)
`R ≠ 0`, `A` measurable. `unfold numberVariance`; `eigenvalueLaw_smul hR`,
`evariance_map_of_measurable (measurable_const_smul R) hX`; `congr 1` closes by `rfl` (membership
in a preimage is definitional).

### 3.3 The Gram matrix of a centred disc
`gram Q n p h j k = ∫ x, p_j(x) conj(p_k(x)) e^{-nQ(x)} h(x) ∂dA`; `ginibre_integrand_eq n j k z`:
`p_j conj p_k w = c_{jk} (z^j conj z^k e^{-n|z|²})`, `c_{jk} = √(n^{j+1}/j!) √(n^{k+1}/k!)`.

**`integral_pow_mul_conj_pow_mul_radial_of_ne`** (`j ≠ k`, any `g : ℝ → ℂ`). Copy the proof of
`integral_pow_mul_conj_pow_mul_exp_of_ne` (`Ginibre/Basic.lean`, l. 104–130) replacing
`(Real.exp (-(b * ‖z‖ ^ 2)) : ℂ)` by `g ‖z‖`: `θ = π/(j - k)`, `a = e^{iθ}`, `|a| = 1`,
`a^j conj(a)^k = e^{iπ} = -1`; the pointwise identity
`(az)^j conj(az)^k g(‖az‖) = (a^j conj a^k)(z^j conj z^k g(‖z‖))` (`norm_mul, ha, one_mul,
map_mul`); `integral_comp_mul_left_of_norm_eq_one` gives `I = -I`; `linear_combination
(-1/2 : ℂ) * key`. No integrability is needed. (~25 lines.)

**`integral_radial`** (any `g`). `MeasureTheory.integral_fun_norm_addHaar volume g`:
`∫ g ‖x‖ = finrank ℝ ℂ • volume.real (ball 0 1) • ∫ y in Ioi 0, y ^ (finrank ℝ ℂ - 1) • g y`;
`Complex.finrank_real_complex`; `volume.real (ball (0:ℂ) 1) = π` (`measureReal_def`,
`Complex.volume_ball`, `simp`); `pow_one`, `smul_eq_mul`, `nsmul_eq_mul`. (~10 lines.)

**`integral_gamma_eq_one_sub_poissonCDF`** (all `n j r`). `F y := -poissonCDF (n * y^2) j`;
`hasDerivAt_poissonCDF j (n*y^2)` composed (`HasDerivAt.comp`) with
`(hasDerivAt_pow 2 y).const_mul (n:ℝ)` gives `F' y = poissonWeight (ny²) j · (n·(2y))`
`= (2n^{j+1}/j!)(y^{2j+1} e^{-ny²})` (`mul_pow`, `← pow_mul`, `pow_succ`; `ring`).
`intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)` (continuous integrand:
`Continuous.intervalIntegrable`); `F r - F 0 = 1 - G_j(nr²)` (`poissonCDF_zero_left`).
(~20 lines.)

**`integral_norm_pow_mul_exp_closedBall`** (`r ≥ 0`). The integrand is `G ‖z‖`,
`G y = y^{2j} e^{-ny²} · (Iic r).indicator 1 y` (`mem_closedBall, dist_zero_right, mem_Iic`).
`integral_radial`: `2π ∫_{Ioi 0} y G y`; `y · y^{2j} = y^{2j+1}`; write `y G y` as the indicator
of `Iic r` of `y^{2j+1}e^{-ny²}` (`Set.indicator_mul_right`), `setIntegral_indicator
measurableSet_Iic`, `Set.Ioi_inter_Iic` (`= Ioc 0 r`), `intervalIntegral.integral_of_le hr`.
(~20 lines.)

**`gram_congr_ae`.** `ext j k`; `simp only [gram, Matrix.of_apply]`; `integral_congr_ae`; transfer
the `volume`-a.e. equality to `dA = (ofReal π)⁻¹ • volume` with `Measure.ae_smul_measure h _`;
`filter_upwards [this] with z hz; rw [hz]`. (~8 lines.)

**`gram_ginibre_closedBall`** (`r ≥ 0`). `ext j k`; `simp only [gram, Matrix.of_apply]`; rewrite
with `ginibre_integrand_eq`, `integral_dA`, `integral_const_mul`.
- `j ≠ k` (`Fin.val_ne_of_ne`): the integral is `∫ z^j conj z^k · g ‖z‖`,
  `g y = ((e^{-ny²} (Iic r).indicator 1 y : ℝ) : ℂ)`, zero by the radial lemma;
  `Matrix.diagonal_apply_ne`.
- `j = k`: `z^j conj z^j = ((‖z‖^{2j} : ℝ) : ℂ)` (`← mul_pow`, `Complex.mul_conj'`, `← pow_mul`,
  `push_cast`); `integral_complex_ofReal` and `integral_norm_pow_mul_exp_closedBall`;
  `√(n^{j+1}/j!)² = n^{j+1}/j!` (`Real.mul_self_sqrt`), `π⁻¹ · 2π = 2`; then
  `(2n^{j+1}/j!)∫_0^r y^{2j+1}e^{-ny²} = 1 - G_j(nr²)` (`intervalIntegral.integral_const_mul`,
  `integral_gamma_eq_one_sub_poissonCDF`); `Matrix.diagonal_apply_eq`. (~45 lines.)

**`gram_ginibre_disc`** (`r ≥ 0`, `D(0,r) ⊆ D ⊆ D̄(0,r)`). `D =ᵐ[volume] D̄(0,r)`
(`ae_eq_set`): `D \ D̄ = ∅`, `D̄ \ D ⊆ D̄ \ D(0,r) = sphere 0 r`
(`Metric.closedBall_sdiff_ball`), null by
`Measure.addHaar_sphere volume 0 r` (`measure_mono_null`). Then `indicator_ae_eq_of_ae_eq_set`,
`EventuallyEq.fun_comp` (cast to `ℂ`), `gram_congr_ae`, `gram_ginibre_closedBall`. (~15 lines.)

`numberVariance_ginibre_disc` and `numberVariance_edgeDilation_dilatedGinibre` are proved.

## 4. `GinibreEdge/Poisson.lean`

### 4.1 Derivatives
**`hasDerivAt_truncExp_succ`** (induction on `j`). `j = 0`: `truncExp 1 = fun _ => 1`
(`funext; simp [truncExp]`), `hasDerivAt_const`, `truncExp_zero_left`. Step:
`truncExp (j+2) u = truncExp (j+1) u + u^(j+1)/(j+1)!` (`Finset.sum_range_succ`); the derivative
`truncExp j u + (j+1)u^j/(j+1)!` (`IH.add ((hasDerivAt_pow _ u).div_const _)`) equals
`truncExp (j+1) u = truncExp j u + u^j/j!` (`Nat.factorial_succ`, `push_cast`, `field_simp`);
`HasDerivAt.congr_deriv`. (~20 lines.)

**`hasDerivAt_poissonCDF`.** `((Real.hasDerivAt_exp _).comp x (hasDerivAt_neg x)).mul
(hasDerivAt_truncExp_succ j x)`; `-e^{-x}e_j(x) + e^{-x}e_{j-1}(x) = -e^{-x}x^j/j!`
(`Finset.sum_range_succ`) `= -poissonWeight x j`. (~12 lines.)

### 4.2 Two logarithmic inequalities
**`add_sq_div_two_le_neg_log_one_sub`** (`0 ≤ v < 1`). `Real.hasSum_pow_div_log_of_abs_lt_one`:
`HasSum (fun i => v^(i+1)/(i+1)) (-log (1 - v))`; `sum_le_hasSum (Finset.range 2)` (terms
`≥ 0`); `Σ_{i<2} = v + v²/2` (`Finset.sum_range_succ`, `norm_num`). (~8 lines.)

**`sq_div_two_le_one_sub_mul_log_add`** (`0 ≤ v ≤ 1`). `k(v) = (1-v)log(1-v) + v - v²/2` is
continuous on `ℝ` (`Real.continuous_mul_log` composed with `1 - v`), differentiable on
`Ioo 0 1` with `k'(v) = -log(1-v) - v ≥ 0` (`Real.log_le_sub_one_of_pos` at `1 - v`:
`log(1-v) ≤ -v`). `monotoneOn_of_deriv_nonneg (convex_Icc 0 1)` (`interior_Icc`):
`0 = k 0 ≤ k v`. (At `v = 1`, `log 0 = 0` and the claim reads `1/2 ≤ 1`; continuity covers it.)
(~25 lines.)

### 4.3 Chernoff bounds
**`poissonCDF_le_pow_mul_exp`** (`j ≤ x`). `j = 0`: both sides are `e^{-x}`. `j ≥ 1`: `q = x/j ≥ 1`,
`x = qj`; for `k ≤ j`, `x^k = q^k j^k ≤ q^j j^k` (`mul_pow`, `pow_le_pow_right₀`), so
`e_j(x) ≤ q^j Σ_{k≤j} j^k/k! ≤ q^j e^j` (`Finset.mul_sum`, `Real.sum_le_exp_of_nonneg`); multiply
by `e^{-x}`. (~20 lines.)

**`poissonCDF_le_exp`** (`0 < x`, `j ≤ x`). `j = 0`: `e^{-x} ≤ e^{-x/2}`. `j ≥ 1`:
`(x/j)^j e^{j-x} = exp(j log(x/j) + j - x)` (`Real.exp_log`, `Real.log_pow`). With
`v = 1 - j/x ∈ [0,1)`: `j = x(1-v)`, `log(x/j) = -log(1-v)`, and
`j log(x/j) + j - x = -x[(1-v)log(1-v) + v] ≤ -xv²/2 = -(x-j)²/(2x)` (4.2; `field_simp`, `ring`).
(~25 lines.)

**`one_sub_poissonCDF_le_exp`** (`0 < x ≤ j + 1`). `m = (j:ℝ) + 1`.
`1 - G_j = e^{-x}(e^x - e_j(x))`; `exp_sub_sum_range_le hx.le hj (by positivity) (j+1)`:
`e^x - Σ_{k<j+1} x^k/k! ≤ (x/m)^{j+1} e^m`, so `1 - G_j ≤ exp((j+1)log(x/m) + m - x)`. With
`v = 1 - x/m ∈ [0,1)`: `log(x/m) = log(1-v)`, `m - x = mv`; the exponent is
`m[log(1-v) + v] ≤ -mv²/2 = -(m-x)²/(2m)` (`add_sq_div_two_le_neg_log_one_sub`). (~25 lines.)

### 4.4 Stirling with Robbins' remainder
`Stirling.stirlingSeq k = k!/(√(2k)(k/e)^k)`.

**`log_stirlingSeq_le`** (`k ≠ 0`). `u m = log (stirlingSeq (m+1)) - 1/(12(m+1))` is monotone
(`monotone_nat_of_le_succ`): `u m ≤ u (m+1)` ⇔ `log s(m+1) - log s(m+2) ≤ 1/(12(m+1)(m+2))`,
which is `Stirling.log_stirlingSeq_sdiff_le (m+1)` (casts; `field_simp; ring`). `u → log √π`:
`Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)`, then
`(Real.continuousAt_log (by positivity)).tendsto`, and `1/(12(m+1)) → 0`.
`Monotone.ge_of_tendsto` at `m = k - 1`. (~25 lines.)

**`log_factorial_eq_stirling`** (`k ≠ 0`). `σ = log (stirlingSeq k) - log √π`: `0 ≤ σ` by
`Stirling.sqrt_pi_le_stirlingSeq hk` and `Real.log_le_log`; `σ ≤ 1/(12k)` by `log_stirlingSeq_le`.
Identity: `log k! = log (stirlingSeq k) + log √(2k) + k(log k - 1)` (`Real.log_div`,
`Real.log_mul`, `Real.log_pow`, `Real.log_exp`; positivity), and `log √π + log √(2k) =
log(2πk)/2` (`Real.log_sqrt`, `Real.log_mul`). (~25 lines.)

### 4.5 Local normal approximation
**`abs_log_one_add_le`** (`|t| ≤ 1/2`). `Real.abs_log_sub_add_sum_range_le (x := -t) _ 0`:
`|log(1+t)| ≤ |t|/(1-|t|) ≤ 2|t|`. (~8 lines.)

**`abs_one_add_mul_log_one_add_sub_le`** (`|t| ≤ 1/2`). Same lemma with `n = 2`:
`|-t + t²/2 + log(1+t)| ≤ |t|³/(1-|t|) ≤ 2|t|³`; `ρ = log(1+t) - t + t²/2`;
`(1+t)log(1+t) - t - t²/2 = -t³/2 + (1+t)ρ` (`ring`), so `|·| ≤ |t|³/2 + (3/2)(2|t|³) ≤ 4|t|³`.
(~20 lines.)

**`abs_log_poissonWeight_add_le`** (`0 < x`, `|k - x| ≤ x/2`). `k ≥ x/2 > 0`.
`log p_k = -x + k log x - log k!`; with `log_factorial_eq_stirling` and `t = (k-x)/x`
(`|t| ≤ 1/2`, `k = x(1+t)`, `log k - log x = log(1+t) = log(2πk) - log(2πx)`):
`log p_k + log(2πx)/2 + (k-x)²/(2x) = x[t - (1+t)log(1+t) + t²/2] - log(1+t)/2 - σ`.
Bounds: `x·4|t|³ = 4|k-x|³/x²`, `|log(1+t)|/2 ≤ |t| = |k-x|/x`, `σ ≤ 1/(12k) ≤ 1/(6x)`.
(~40 lines; the identity may be a `have`.)

**`pow_three_mul_exp_neg_le`, `mul_exp_neg_le`** — proved, no sign hypothesis needed
(`Real.quadratic_le_exp_of_nonneg` and `2 + u² + u⁴/4 - u³ = 2 + (u²/2 - u)²`;
`Real.add_one_le_exp`).

**`abs_poissonWeight_sub_le`** (`1 ≤ x`, `|k-x| ≤ x/2`, `η(k-x) ≤ 1`). `d = k - x`,
`ε = log p_k + log(2πx)/2 + d²/(2x)`, `|ε| ≤ η(d) ≤ 1`. `p_k = exp(log p_k) = e^ε φ_k`
(`Real.exp_log`, `Real.exp_add`, `Real.exp_neg`, `√y = exp(log y/2)` via `Real.sqrt_eq_rpow`,
`Real.rpow_def_of_pos`), so `|p_k - φ_k| = φ_k|e^ε - 1| ≤ 2ηφ_k` (`Real.abs_exp_sub_one_le`).
With `u = |d|/√x`: `4|d|³/x² e^{-d²/(2x)} = 4u³e^{-u²/2}/√x ≤ 8/√x`,
`|d|/x e^{-d²/(2x)} = ue^{-u²/2}/√x ≤ 1/√x`, `1/(6x) e^{-d²/(2x)} ≤ 1/(6√x)`; hence
`2ηφ_k ≤ 20/(√x√(2πx)) = 20/(√(2π) x) ≤ 8/x` (`√(2π) ≥ 5/2` from `Real.pi_gt_d2`). (~45 lines.)

## 5. `GinibreEdge/Asymptotics.lean`

### 5.1 The Gaussian tail and `ψ`
`E(σ) = (√π)⁻¹ ∫_σ^∞ e^{-t²}` (`re_erfc_ofReal`); `E(σ) + E(-σ) = 1` (`re_erfc_add_re_erfc_neg`).

**`edgePsi_le_exp`.** `ψ(t) = E(t)E(-t)`; `t ≥ 0`: `ψ ≤ E(t) ≤ e^{-t²}/2`; `t < 0`:
`ψ ≤ E(-t) ≤ e^{-t²}/2` (`gaussTail_le_one`, `gaussTail_le_exp`). (~12 lines.)

**`gaussTail_sub_gaussTail`** (all `σ h`). `intervalIntegral.integral_Ioi_sub_Ioi'` with
`IntegrableOn` from `integrable_exp_neg_mul_sq one_pos` (`-1 * t^2 = -t^2`). (~10 lines.)

**`abs_gaussTail_sub_le`.** `gaussTail_sub_gaussTail b (a - b)` and
`intervalIntegral.norm_integral_le_of_norm_le_const` (`|e^{-t²}| ≤ 1`).
**`abs_edgePsi_sub_le`.** `E(a)(1-E(a)) - E(b)(1-E(b)) = (E(a)-E(b))(1-E(a)-E(b))`,
`|1 - E(a) - E(b)| ≤ 1`.

**`abs_exp_neg_sq_sub_le`.** `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `univ`,
`f' t = -2t e^{-t²}`, `|f' t| ≤ 1` since `2|t| ≤ 1 + t² ≤ e^{t²}` (`two_mul_le_add_sq`,
`Real.add_one_le_exp`). (~12 lines.)

**`abs_gauss_cell_le`** (`h ≥ 0`). `h/√π · e^{-σ²} = (√π)⁻¹ ∫_σ^{σ+h} e^{-σ²}`
(`intervalIntegral.integral_const`); difference `(√π)⁻¹ ∫_σ^{σ+h} (e^{-σ²} - e^{-t²})`, integrand
`≤ |σ - t| ≤ h` on `Ι σ (σ+h)`; `norm_integral_le_of_norm_le_const`. (~15 lines.)

**`abs_edgePsi_cell_le`** (`h ≥ 0`). `F(σ-h) - F(σ) = ∫_{σ-h}^σ ψ`
(`intervalIntegral.integral_Ioi_sub_Ioi integrable_edgePsi.integrableOn`), `hψ(σ) =
∫_{σ-h}^σ ψ(σ)`, `|ψ(σ) - ψ(t)| ≤ h/√π`. (~15 lines.)

**`integral_Ioi_edgePsi_le`** (`c ≥ 0`). `setIntegral_mono_on` with `edgePsi_le_exp`:
`F(c) ≤ ½ ∫_{Ioi c} e^{-t²} = (√π/4) Re erfc c ≤ (√π/4)e^{-c²}` (`integral_Ioi_exp_neg_sq`,
`re_erfc_le_exp`). (~12 lines.)

**`integral_Ioi_edgePsi_mem`.** `setIntegral_nonneg`; `F(c) ≤ ∫_ℝ ψ ≤ ½∫ e^{-t²} = √π/2`
(`setIntegral_le_integral`, `integral_mono`, `integral_gaussian 1`). (In fact
`∫_ℝ ψ = 1/√(2π)`.) (~12 lines.)

**`abs_integral_Ioi_edgePsi_sub_le`.** `intervalIntegral.integral_Ioi_sub_Ioi'`,
`0 ≤ ψ ≤ 1/4` (`nlinarith [sq_nonneg (E - 1/2)]`), `norm_integral_le_of_norm_le_const`.

### 5.2 The window
**`edgeWindow_facts`** (`0 ≤ L`, `0 ≤ x + L`). `x - L ≤ ⌈x-L⌉₊ ≤ j` (`Nat.le_ceil`); `j < b ≤
⌊x+L⌋₊ + 1`, so `j ≤ ⌊x+L⌋₊ ≤ x + L` (`Nat.floor_le`). Card: `Nat.card_Ico`; `b ≤ a` gives `0`;
else `(b - a : ℕ) ≤ (x + L + 1) - (x - L)` (`Nat.cast_sub`). (~20 lines.)

**`poissonCDF_sub_gaussTail_eq`** (`a ≤ j + 1`, any `x`). `poissonCDF_eq_add_sum_Ico x h`;
`Finset.sum_Ico_sub h` for `f k = E(σ_k + h)`, using `(x - (k+1))/s + 1/s = (x - k)/s`
(`push_cast`, `← add_div`, `ring_nf`; valid for `s = 0` too):
`Σ_{k ∈ Ico a (j+1)} (E(σ_k) - E(σ_k + h)) = E(σ_j) - E(σ_a + h)`; `Finset.sum_sub_distrib`; `ring`.
(~20 lines.)

**`abs_poissonCDF_sub_gaussTail_le`** (`1 ≤ x`, `L ≤ x/2`, `η(L) ≤ 1`, `x-L ≤ j ≤ x+L`;
`0 ≤ L` follows from `hj1`, `hj2`). `a = ⌈x - L⌉₊`: `x - L ≥ x/2 > 0`, so `1 ≤ a`
(`Nat.lt_ceil`), `a ≤ j` (`Nat.ceil_le.2 hj1`),
`(a:ℝ) < x - L + 1` (`Nat.ceil_lt_add_one`). From `poissonCDF_sub_gaussTail_eq`:
- (i) `e^{-x}e_{a-1}(x) = poissonCDF x (a-1)` (`Nat.sub_add_cancel`), `(a-1:ℝ) < x - L`, so
  `0 ≤ (i) ≤ e^{-(x-(a-1))²/(2x)} ≤ e^{-L²/(2x)}` (`poissonCDF_le_exp`, `pow_le_pow_left₀`,
  `Real.exp_le_exp`);
- (ii) `σ_a + h = (x - a + 1)/√(2x) ≥ L/√(2x) ≥ 0`, so `0 ≤ E(σ_a + h) ≤ e^{-L²/(2x)}/2`
  (`gaussTail_le_exp`, `div_pow`, `Real.sq_sqrt`);
- (iii) for `k ∈ Ico a (j+1)`: `|k - x| ≤ L ≤ x/2`, `η(k-x) ≤ η(L) ≤ 1`;
  `|p_k - (E(σ_k) - E(σ_k+h))| ≤ 8/x + h²/√π` (`abs_poissonWeight_sub_le`,
  `abs_gauss_cell_le σ_k`), where `h/√π · e^{-σ_k²} = φ_k` (`σ_k² = (k-x)²/(2x)`,
  `1/(√(2x)√π) = 1/√(2πx)`) and `h² = 1/(2x)`; the number of terms is `j + 1 - a ≤ 2L + 1`;
  `Finset.sum_le_card_nsmul`.
Total `(3/2)e^{-L²/(2x)} + (2L+1)(8/x + 1/(2√πx)) = edgeCDFErr x L`. (~55 lines.)

### 5.3 Tails and window sums
**`edgeSum_eq_add`** (`a ≤ b`). `Finset.sum_range_add_sum_Ico _ (a ≤ n)`,
`Finset.sum_Ico_consecutive _ hab (min_le_left _ _)`. (~6 lines.)

**`sum_lowerTail_le`** (`0 < x`, `1 ≤ L`). `j < a` ⇒ `(j:ℝ) < x - L` (`Nat.lt_ceil`), so
`G_j(1-G_j) ≤ G_j ≤ e^{-(x-j)²/(2x)} ≤ e^{-L²/(2x)}`. Terms: `a ≤ x` (if `x - L ≤ 0`, `a = 0` by
`Nat.ceil_eq_zero`; else `a < x - L + 1 ≤ x`). (~20 lines.)

**`sum_upperTail_le`** (`0 ≤ L`, `n ≤ 2x`). If the sum has a term `j`, then `0 ≤ j < n ≤ 2x`
gives `x > 0` (otherwise the sum is empty and the bound is `0 ≤ 2x e^{…}` with `x ≥ 0`).
`j ∈ Ico b n` ⇒ `⌊x+L⌋₊ + 1 ≤ j` (else
`b = n > j`), so `j > x + L` (`Nat.lt_floor_add_one`), `x ≤ j+1`, `(j+1-x)² ≥ L²`,
`2(j+1) ≤ 2n ≤ 4x`; `G_j(1-G_j) ≤ 1 - G_j ≤ e^{-(j+1-x)²/(2(j+1))} ≤ e^{-L²/(4x)}`
(`one_sub_poissonCDF_le_exp`); `≤ n ≤ 2x` terms. (~25 lines.)

**`abs_sum_window_sub_le`** (`1 ≤ x`, `0 ≤ L ≤ x/2`, `η(L) ≤ 1`). For `j ∈ Ico a b`
(`edgeWindow_facts`): `ψ(σ_j) = E(1-E)`, `|G(1-G) - E(1-E)| = |G - E||1 - G - E| ≤ |G - E| ≤
edgeCDFErr`; `Finset.abs_sum_le_sum_abs`, card `≤ 2L+1`, `edgeCDFErr ≥ 0`. (~20 lines.)

**`abs_riemann_window_le`** (`0 < x`, `0 ≤ L`, `a ≤ b`). `σ_{j+1} = σ_j - h`; telescoping
`Finset.sum_Ico_sub hab` for `f j = F(σ_j)`; `Finset.sum_div`; each cell `≤ h²/√π = 1/(2√πx)`
(`abs_edgePsi_cell_le`); card `≤ 2L + 1`. (~25 lines.)

**`integral_window_ends_le`** (`1 ≤ L ≤ x`, `n ≤ 2x`; `x ≥ 1 > 0` follows).
- `σ_a > (L-1)/√(2x) =: c ≥ 0` (`(a:ℝ) < x - L + 1`); `F` antitone
  (`intervalIntegral.integral_nonneg`), `F(σ_a) ≤ F(c) ≤ (√π/4)e^{-c²}` (`integral_Ioi_edgePsi_le`).
- If `n ≤ ⌊x+L⌋₊ + 1`, `b = n` and the difference is `0`. Else `b = ⌊x+L⌋₊ + 1 < n`,
  `σ_n < σ_b < -L/√(2x)`, `F(σ_n) - F(σ_b) = ∫_{σ_n}^{σ_b} ψ` with `0 ≤ ψ ≤ e^{-L²/(2x)}/2` there
  (`edgePsi_le_exp`; `t² ≥ L²/(2x)`), and `σ_b - σ_n = (n-b)/√(2x) ≤ 2x/√(2x)`. (~35 lines.)

### 5.4 `abs_edgeSum_sub_integral_le` (the master estimate)
Hypotheses `1 ≤ L ≤ x/2` (so `x ≥ 2`), `η(L) ≤ 1`, `x - L ≤ n ≤ 2x`. `a ≤ b` (`Nat.ceil_le.2 hn1`;
`x - L ≤ x + L < ⌊x+L⌋₊ + 1`; `le_min`). With `edgeSum_eq_add` and `Ψ = Σ_{Ico a b} ψ(σ_j)`:
`S/s - F(σ_n) = S_lo/s + (S_win - Ψ)/s + (Ψ/s - (F(σ_b) - F(σ_a))) + (F(σ_b) - F(σ_n)) - F(σ_a)
+ S_hi/s` (`ring`). Bounds: `sum_lowerTail_le` (and `S_lo ≥ 0`), `abs_sum_window_sub_le`
(`Finset.sum_sub_distrib`), `abs_riemann_window_le`, `integral_window_ends_le` (`L ≤ x`),
`integral_Ioi_edgePsi_mem` (`F(σ_a) ≥ 0`), `sum_upperTail_le` (`S_hi ≥ 0`); divide by `s > 0`.
The triangle inequality gives exactly `edgeBound x L` (the two `x e^{-L²/(2x)}/s` add up).
(~45 lines.)

### 5.5 The limit in `x`
`L(x) = edgeWidth x = √(4x log x)`; for `x > 1`, `L² = 4x log x`, `e^{-L²/(2x)} = x^{-2}`,
`e^{-L²/(4x)} = x^{-1}`.

**`eventually_edgeWidth`.** `Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero`
(`(log x)^k/x → 0`) for `k = 1, 3`; compare squares (`L ≥ 0`): `1 ≤ L` ⇐ `x ≥ e`;
`L ≤ x/2` ⇔ `log x/x ≤ 1/16`; `4L³/x² ≤ 1/3` ⇐ `(log x)³/x ≤ 1/9216` (`L⁶ = 64x³(log x)³`);
`L/x ≤ 1/3` ⇔ `log x/x ≤ 1/36`; `1/(6x) ≤ 1/3`. (~35 lines.)

**`edgeBound_edgeWidth_le`** (`e² ≤ x`). `u = log x ≥ 2`, `x ≥ 5`
(`Real.quadratic_le_exp_of_nonneg`), `L² = 4xu ≥ 40`, so `L ≥ 5`, `2L + 1 ≤ 2.2L`,
`(L-1)² ≥ L²/2`. Term by term (`s = √(2x)`, `√x ≤ x`): `2x e^{-2u}/s = √2 x^{-3/2} ≤ √2/√x`;
`(2L+1)edgeCDFErr/s ≤ 2.2L(1.5x^{-2} + 2.2L·8.29/x)/s ≤ 4.7u/x² + 113.5u/√x ≤ 115u/√x`
(`8 + 1/(2√π) ≤ 8.29`, `L²/(xs) = 4u/(√2√x)`); `2x e^{-u}/s = √2/√x`;
`(2L+1)/(2√πx) ≤ 1.25u/√x`; `(√π/4)e^{-(L-1)²/(2x)} ≤ (√π/4)/x ≤ 0.45/√x`. Sum
`≤ (3.3 + 116.25u)/√x ≤ 118u/√x ≤ 220 u/√x`. (Numerically the ratio is `≤ 108.2`.) (~55 lines.
Alternative if awkward: prove `tendsto_edgeBound` term by term and ask the coordinator to drop
this lemma.)

**`tendsto_edgeBound`.** `squeeze_zero'`: `0 ≤ edgeBound x L(x)` for `x ≥ 1`; `≤ 220 log x/√x`
for `x ≥ e²`; `log x/√x → 0` (`(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero`,
`Real.sqrt_eq_rpow`; the lemma is in the root namespace). (~12 lines.)

**`edgeSum_approx`** (`K`, `ε > 0`). Eventually: `eventually_edgeWidth`; `edgeBound x L(x) ≤ ε`;
`K√x ≤ L(x)` (trivial for `K ≤ 0`; else ⇐ `log x ≥ K²/4`); `K√x ≤ x` (⇐ `x ≥ K²`). Then
`|n - x| ≤ K√x` gives `x - L ≤ n ≤ 2x`; apply `abs_edgeSum_sub_integral_le`. (~30 lines.)

### 5.6 The edge scaling and the uniform limit
**`edgeScaling`** (`n ≠ 0`, `ρ > 0`). `t = √(2n)`, `t² = 2n`. (i) `√(2nρ²) = tρ`
(`Real.sqrt_mul`, `Real.sqrt_sq`); (ii) `nρ² - n = 2nδ/t + nδ²/t² = tδ + δ²/2`; (iii)
`(tδ + δ²/2)/(tρ) - δ = -δ²/(2tρ)` (`tρ = t + δ`; `field_simp; ring`). (~20 lines.)

**`abs_div_sqrt_sub_edgeProfile_le`** (`0 < ρ ≤ 3/2`, `√(2x) = √(2n)ρ`; any `S, σ, δ, n`).
`A = S/√(2x)`; `S/√n = √2ρA` (`√(2n) = √2√n`; for `n = 0` both sides are `0`);
`f(δ)/√π = √2F(δ)` (`edgeProfile_div_sqrt_pi`); `|√2ρA - √2F(δ)| ≤ √2ρ|A - F(σ)| +
√2(|ρ-1|F(σ) + |F(σ) - F(δ)|) ≤ (3/√2)|A - F(σ)| + √2(|ρ-1|√π/2 + |σ-δ|/4)`
(`integral_Ioi_edgePsi_mem`, `abs_integral_Ioi_edgePsi_sub_le`). (~25 lines.)

**`tendstoUniformlyOn_edgeSum`** (any `D`). `D < 0`: `Set.Icc_eq_empty`,
`tendstoUniformlyOn_empty`. `D ≥ 0`: `Metric.tendstoUniformlyOn_iff`. Given `ε > 0`, put
`K = 2√2D + D²`, `ε' = ε/6`; `edgeSum_approx K` gives `X` (`Filter.eventually_atTop`).
Eventually in `n`: `n ≥ 2D² + 1` (so `n ≠ 0`, `√(2n) ≥ 2D`, `ρ ∈ [1/2, 3/2]`), `n ≥ 4X`, and
`√2(D/√(2n)·√π/2 + D²/(4√(2n))) < ε/2`. For `δ ∈ [-D, D]`: `x = nρ² ≥ n/4 ≥ X`; by
`edgeScaling`, `√(2x) = √(2n)ρ`, `|n - x| ≤ √(2n)D + D²/2 ≤ K√x` (`√x = √nρ ≥ √n/2`, `√n ≥ 1`),
`|σ - δ| ≤ D²/√(2n)`, `|ρ - 1| ≤ D/√(2n)`; `abs_div_sqrt_sub_edgeProfile_le` gives
`< (3/√2)(ε/6) + ε/2 < ε`. (~55 lines.)

## 6. Lean statements (verbatim from the scaffold)

All 86 declarations of the four files, in file order (`sorry` = left to the implementers, 47;
`-- (proved)` = proved in the scaffold, 29; the 10 definitions are complete).

### `CountingStatistics/GinibreEdge/Poisson.lean`

```lean
/-- The Poisson distribution function `G_j(x) = P(N_x ≤ j) = e^{-x} Σ_{k ≤ j} x^k/k!`. -/
noncomputable def poissonCDF (x : ℝ) (j : ℕ) : ℝ := Real.exp (-x) * truncExp (j + 1) x

/-- The Poisson weights `p_k(x) = e^{-x} x^k/k!`. -/
noncomputable def poissonWeight (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * x ^ k / k.factorial

/-- The number variance of a centred disc for the Ginibre ensemble, as a function of
`x = n r²`: `Σ_{j<n} G_j(x) (1 - G_j(x))` (`CS.numberVariance_ginibre_disc`). -/
noncomputable def edgeSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range n, poissonCDF x j * (1 - poissonCDF x j)

theorem poissonCDF_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ poissonCDF x j :=
  -- (proved)

theorem poissonCDF_le_one {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : poissonCDF x j ≤ 1 := by
  -- (proved)

theorem poissonCDF_zero_left (j : ℕ) : poissonCDF 0 j = 1 := by
  -- (proved)

theorem poissonWeight_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ poissonWeight x k := by
  -- (proved)

/-- `G_j(1 - G_j) ≤ G_j` and `≤ 1 - G_j` (for `x ≥ 0`). -/
theorem poissonCDF_mul_one_sub_le {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    poissonCDF x j * (1 - poissonCDF x j) ≤ poissonCDF x j ∧
      poissonCDF x j * (1 - poissonCDF x j) ≤ 1 - poissonCDF x j := by
  -- (proved)

/-- Splitting the sum of `G_j` at `a ≤ j + 1`:
`G_j = e^{-x} Σ_{k<a} x^k/k! + Σ_{a ≤ k ≤ j} p_k`. -/
theorem poissonCDF_eq_add_sum_Ico (x : ℝ) {a j : ℕ} (h : a ≤ j + 1) :
    poissonCDF x j = Real.exp (-x) * truncExp a x + ∑ k ∈ Ico a (j + 1), poissonWeight x k := by
  -- (proved)

/-- `d/du e_j(u) = e_{j-1}(u)`: the derivative of `truncExp (j+1)` is `truncExp j`. -/
theorem hasDerivAt_truncExp_succ (j : ℕ) (u : ℝ) :
    HasDerivAt (truncExp (j + 1)) (truncExp j u) u := by
  sorry

/-- `dG_j/dx = -p_j(x)`. -/
theorem hasDerivAt_poissonCDF (j : ℕ) (x : ℝ) :
    HasDerivAt (fun s => poissonCDF s j) (-poissonWeight x j) x := by
  sorry

/-- `v²/2 ≤ (1 - v) log (1 - v) + v` for `0 ≤ v ≤ 1`. -/
theorem sq_div_two_le_one_sub_mul_log_add {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    v ^ 2 / 2 ≤ (1 - v) * Real.log (1 - v) + v := by
  sorry

/-- `v + v²/2 ≤ -log (1 - v)` for `0 ≤ v < 1` (the first two terms of the series). -/
theorem add_sq_div_two_le_neg_log_one_sub {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    v + v ^ 2 / 2 ≤ -Real.log (1 - v) := by
  sorry

/-- `G_j(x) ≤ (x/j)^j e^{j-x}` for `j ≤ x` (Chernoff; `(x/0)^0 = 1`). -/
theorem poissonCDF_le_pow_mul_exp {x : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ x) :
    poissonCDF x j ≤ (x / j) ^ j * Real.exp (j - x) := by
  sorry

/-- **Lower tail**: `P(N_x ≤ j) ≤ e^{-(x-j)²/(2x)}` for `j ≤ x`. -/
theorem poissonCDF_le_exp {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : (j : ℝ) ≤ x) :
    poissonCDF x j ≤ Real.exp (-((x - j) ^ 2 / (2 * x))) := by
  sorry

/-- **Upper tail**: `P(N_x > j) ≤ e^{-(j+1-x)²/(2(j+1))}` for `x ≤ j + 1`. -/
theorem one_sub_poissonCDF_le_exp {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : x ≤ j + 1) :
    1 - poissonCDF x j ≤ Real.exp (-(((j : ℝ) + 1 - x) ^ 2 / (2 * (j + 1)))) := by
  sorry

/-- **Robbins' upper bound**: `log (stirlingSeq k) ≤ log √π + 1/(12k)` for `k ≠ 0`. -/
theorem log_stirlingSeq_le {k : ℕ} (hk : k ≠ 0) :
    Real.log (Stirling.stirlingSeq k) ≤ Real.log √π + 1 / (12 * k) := by
  sorry

/-- Stirling's formula with remainder: `log k! = ½ log (2πk) + k log k - k + σ`,
`0 ≤ σ ≤ 1/(12k)`, for `k ≠ 0`. -/
theorem log_factorial_eq_stirling {k : ℕ} (hk : k ≠ 0) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 / (12 * k) ∧
      Real.log k.factorial = Real.log (2 * π * k) / 2 + k * Real.log k - k + σ := by
  sorry

/-- `|log (1 + t)| ≤ 2|t|` for `|t| ≤ 1/2`. -/
theorem abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  sorry

/-- `|(1 + t) log (1 + t) - t - t²/2| ≤ 4|t|³` for `|t| ≤ 1/2`. -/
theorem abs_one_add_mul_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(1 + t) * Real.log (1 + t) - t - t ^ 2 / 2| ≤ 4 * |t| ^ 3 := by
  sorry

/-- The logarithm of the Poisson weight near the mean:
`|log p_k + ½ log (2πx) + (k-x)²/(2x)| ≤ 4|k-x|³/x² + |k-x|/x + 1/(6x)` for `|k - x| ≤ x/2`. -/
theorem abs_log_poissonWeight_add_le {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : |(k : ℝ) - x| ≤ x / 2) :
    |Real.log (poissonWeight x k) + Real.log (2 * π * x) / 2 + ((k : ℝ) - x) ^ 2 / (2 * x)| ≤
      4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) := by
  sorry

/-- `u³ e^{-u²/2} ≤ 2` (the maximum is `3^{3/2} e^{-3/2} ≈ 1.16`, at `u = √3`). -/
theorem pow_three_mul_exp_neg_le (u : ℝ) : u ^ 3 * Real.exp (-(u ^ 2 / 2)) ≤ 2 := by
  -- (proved)

/-- `u e^{-u²/2} ≤ 1` (the maximum is `e^{-1/2}`, at `u = 1`). -/
theorem mul_exp_neg_le (u : ℝ) : u * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
  -- (proved)

/-- **Local normal approximation** of the Poisson weights:
`|p_k(x) - e^{-(k-x)²/(2x)}/√(2πx)| ≤ 8/x` for `x ≥ 1`, `|k - x| ≤ x/2` and
`4|k-x|³/x² + |k-x|/x + 1/(6x) ≤ 1`. -/
theorem abs_poissonWeight_sub_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : |(k : ℝ) - x| ≤ x / 2)
    (hη : 4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) ≤ 1) :
    |poissonWeight x k - Real.exp (-(((k : ℝ) - x) ^ 2 / (2 * x))) / √(2 * π * x)| ≤ 8 / x := by
  sorry

```

### `CountingStatistics/GinibreEdge/Variance.lean`

```lean
/-- `ΔQ_R = 1/R²` for `Q_R(z) = |z|²/R²` (quarter Laplacian; true also for `R = 0`, where both
sides vanish). -/
theorem qLap_dilatedGinibre (R : ℝ) (z : ℂ) : qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z = 1 / R ^ 2 := by
  -- (proved)

/-- Membership in the tube `S^δ_{Q_R,n}` (p. 6): `R(1 - |δ|/√(2n)) < |w| < R(1 + |δ|/√(2n))`.
Here `h_n(z, t) = z (1 + t/√(2n))` on `|z| = R`; the point `w = 0` is in the tube iff
`|δ| > √(2n)` (take `t = -√(2n)`). -/
theorem mem_edgeTube_dilatedGinibre {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) (δ : ℝ) (w : ℂ) :
    w ∈ edgeTube (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ ↔
      R * (1 - |δ| / √(2 * n)) < ‖w‖ ∧ ‖w‖ < R * (1 + |δ| / √(2 * n)) := by
  -- (proved)

/-- **The microscopic dilations of the dilated Ginibre droplet** (12): for `n ≥ 1`,
`A_n(δ) = D(0, R(1 + δ/√(2n)))` for `δ > 0` and `D̄(0, R(1 + δ/√(2n)))` for `δ ≤ 0` (for
`δ ≤ -√(2n)` the closed disc of negative radius is empty, and for `δ = -√(2n)` it is `{0}`). -/
theorem edgeDilation_dilatedGinibre {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) (δ : ℝ) :
    edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ =
      if 0 < δ then ball 0 (R * (1 + δ / √(2 * n)))
      else closedBall 0 (R * (1 + δ / √(2 * n))) := by
  -- (proved)

/-- **Dilation invariance** of the number variance (general form of `CS.numberVariance_dilate`):
the law (3) of `Q_R(z) = |z|²/R²` is the image of the Ginibre law under `z ↦ R z`, so
`Var_{Q_R} N_A = Var_{Ginibre} N_{R⁻¹ A}` for measurable `A`. -/
theorem numberVariance_dilate_preimage {R : ℝ} (hR : R ≠ 0) (n : ℕ) {A : Set ℂ}
    (hA : MeasurableSet A) :
    numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n A =
      numberVariance ginibreQ n ((fun z : ℂ => R • z) ⁻¹' A) := by
  -- (proved)

/-- `{z : R z ∈ D(0, R ρ)} = D(0, ρ)` for `R > 0`. -/
theorem preimage_smul_ball {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    (fun z : ℂ => R • z) ⁻¹' ball 0 (R * ρ) = ball 0 ρ := by
  -- (proved)

/-- `{z : R z ∈ D̄(0, R ρ)} = D̄(0, ρ)` for `R > 0`. -/
theorem preimage_smul_closedBall {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    (fun z : ℂ => R • z) ⁻¹' closedBall 0 (R * ρ) = closedBall 0 ρ := by
  -- (proved)

/-- **Angular orthogonality** for radial weights: `∫ z^j conj(z)^k g(|z|) dx dy = 0` for `j ≠ k`
(rotation by `e^{iπ/(j-k)}` multiplies the integral by `-1`; no integrability needed). -/
theorem integral_pow_mul_conj_pow_mul_radial_of_ne {j k : ℕ} (hjk : j ≠ k) (g : ℝ → ℂ) :
    ∫ z : ℂ, z ^ j * conj z ^ k * g ‖z‖ = 0 := by
  sorry

/-- **Radial integrals** on `ℂ`: `∫ g(|z|) dx dy = 2π ∫_0^∞ y g(y) dy`. -/
theorem integral_radial (g : ℝ → ℝ) :
    ∫ z : ℂ, g ‖z‖ = 2 * π * ∫ y in Ioi (0 : ℝ), y * g y := by
  sorry

/-- **The incomplete Gamma integral**:
`(2 n^{j+1}/j!) ∫_0^r y^{2j+1} e^{-n y²} dy = 1 - G_j(n r²)`. -/
theorem integral_gamma_eq_one_sub_poissonCDF (n j : ℕ) (r : ℝ) :
    ∫ y in (0 : ℝ)..r, 2 * (n : ℝ) ^ (j + 1) / j.factorial * (y ^ (2 * j + 1) *
      Real.exp (-(n * y ^ 2))) = 1 - poissonCDF (n * r ^ 2) j := by
  sorry

/-- The radial integral of the diagonal Gram entries:
`∫_{|z| ≤ r} |z|^{2j} e^{-n|z|²} dx dy = 2π ∫_0^r y^{2j+1} e^{-n y²} dy` for `r ≥ 0`. -/
theorem integral_norm_pow_mul_exp_closedBall (n j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z : ℂ, ‖z‖ ^ (2 * j) * Real.exp (-(n * ‖z‖ ^ 2)) *
        (closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z =
      2 * π * ∫ y in (0 : ℝ)..r, y ^ (2 * j + 1) * Real.exp (-(n * y ^ 2)) := by
  sorry

/-- The Gram matrix only depends on the test function up to a Lebesgue null set. -/
theorem gram_congr_ae {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]} {h₁ h₂ : ℂ → ℂ}
    (h : h₁ =ᵐ[volume] h₂) : gram Q n p h₁ = gram Q n p h₂ := by
  sorry

/-- **The Gram matrix of a closed centred disc** for the Ginibre ensemble is diagonal:
`G_{jk} = δ_{jk} (1 - G_j(n r²))`. -/
theorem gram_ginibre_closedBall (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    gram ginibreQ n (ginibrePoly n)
        (fun z => (((closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ)) =
      Matrix.diagonal fun j : Fin n => ((1 - poissonCDF (n * r ^ 2) j : ℝ) : ℂ) := by
  sorry

/-- The Gram matrix of any set between the open and the closed centred disc of radius `r`
(the circle is a null set). -/
theorem gram_ginibre_disc (n : ℕ) {r : ℝ} (hr : 0 ≤ r) {D : Set ℂ} (h1 : ball 0 r ⊆ D)
    (h2 : D ⊆ closedBall 0 r) :
    gram ginibreQ n (ginibrePoly n) (fun z => ((D.indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ)) =
      Matrix.diagonal fun j : Fin n => ((1 - poissonCDF (n * r ^ 2) j : ℝ) : ℂ) := by
  sorry

/-- **The number variance of a centred disc** for the Ginibre ensemble:
`Var N_D = Σ_{j<n} G_j(n r²) (1 - G_j(n r²))` for measurable `D(0, r) ⊆ D ⊆ D̄(0, r)`. -/
theorem numberVariance_ginibre_disc (n : ℕ) {r : ℝ} (hr : 0 ≤ r) {D : Set ℂ}
    (hD : MeasurableSet D) (h1 : ball 0 r ⊆ D) (h2 : D ⊆ closedBall 0 r) :
    numberVariance ginibreQ n D = ENNReal.ofReal (edgeSum n (n * r ^ 2)) := by
  -- (proved)

/-- **The number variance of `A_n(δ)`** for `Q_R(z) = |z|²/R²`: for `n ≥ 1` and
`1 + δ/√(2n) ≥ 0`, `Var N_{A_n(δ)} = Σ_{j<n} G_j(x_n)(1 - G_j(x_n))`, `x_n = n(1 + δ/√(2n))²`. -/
theorem numberVariance_edgeDilation_dilatedGinibre {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ 1 + δ / √(2 * n)) :
    numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
        (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ) =
      ENNReal.ofReal (edgeSum n (n * (1 + δ / √(2 * n)) ^ 2)) := by
  -- (proved)

```

### `CountingStatistics/GinibreEdge/Asymptotics.lean`

```lean
/-- The Gaussian tail `E(σ) = erfc(σ)/2 = π^{-1/2} ∫_σ^∞ e^{-t²} dt`. -/
noncomputable def gaussTail (σ : ℝ) : ℝ := (erfc σ).re / 2

/-- The integrand `ψ(t) = erfc(t) erfc(-t)/4` of `f(δ) = √(2π) ∫_δ^∞ ψ` (Theorem 1.2). -/
noncomputable def edgePsi (t : ℝ) : ℝ := (erfc t * erfc (-t)).re / 4

theorem edgeProfile_eq_integral_edgePsi (δ : ℝ) :
    edgeProfile δ = √(2 * π) * ∫ t in Ioi δ, edgePsi t :=
  -- (proved)

/-- `ψ = E (1 - E)`. -/
theorem edgePsi_eq (t : ℝ) : edgePsi t = gaussTail t * (1 - gaussTail t) := by
  -- (proved)

theorem gaussTail_nonneg (σ : ℝ) : 0 ≤ gaussTail σ :=
  -- (proved)

theorem gaussTail_le_one (σ : ℝ) : gaussTail σ ≤ 1 := by
  -- (proved)

/-- `E(σ) ≤ e^{-σ²}/2` for `σ ≥ 0`. -/
theorem gaussTail_le_exp {σ : ℝ} (hσ : 0 ≤ σ) : gaussTail σ ≤ Real.exp (-σ ^ 2) / 2 := by
  -- (proved)

theorem edgePsi_nonneg (t : ℝ) : 0 ≤ edgePsi t :=
  -- (proved)

/-- `ψ(t) ≤ e^{-t²}/2` (`ψ(t) ≤ E(|t|)`). -/
theorem edgePsi_le_exp (t : ℝ) : edgePsi t ≤ Real.exp (-t ^ 2) / 2 := by
  sorry

theorem integrable_edgePsi : Integrable edgePsi :=
  -- (proved)

/-- `E(σ) - E(σ + h) = π^{-1/2} ∫_σ^{σ+h} e^{-t²} dt`. -/
theorem gaussTail_sub_gaussTail (σ h : ℝ) :
    gaussTail σ - gaussTail (σ + h) = (√π)⁻¹ * ∫ t in σ..σ + h, Real.exp (-t ^ 2) := by
  sorry

/-- `E` is `π^{-1/2}`-Lipschitz. -/
theorem abs_gaussTail_sub_le (a b : ℝ) : |gaussTail a - gaussTail b| ≤ |a - b| / √π := by
  sorry

/-- `ψ` is `π^{-1/2}`-Lipschitz (`y ↦ y(1 - y)` is `1`-Lipschitz on `[0, 1]`). -/
theorem abs_edgePsi_sub_le (a b : ℝ) : |edgePsi a - edgePsi b| ≤ |a - b| / √π := by
  sorry

/-- `t ↦ e^{-t²}` is `1`-Lipschitz (`|2t e^{-t²}| ≤ 1`). -/
theorem abs_exp_neg_sq_sub_le (a b : ℝ) :
    |Real.exp (-a ^ 2) - Real.exp (-b ^ 2)| ≤ |a - b| := by
  sorry

/-- **Gaussian cell**: `|(h/√π) e^{-σ²} - (E(σ) - E(σ + h))| ≤ h²/√π` for `h ≥ 0`. -/
theorem abs_gauss_cell_le (σ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |h / √π * Real.exp (-σ ^ 2) - (gaussTail σ - gaussTail (σ + h))| ≤ h ^ 2 / √π := by
  sorry

/-- **`ψ` cell**: `|h ψ(σ) - ∫_{σ-h}^σ ψ| ≤ h²/√π` for `h ≥ 0`. -/
theorem abs_edgePsi_cell_le (σ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |h * edgePsi σ - ((∫ t in Ioi (σ - h), edgePsi t) - ∫ t in Ioi σ, edgePsi t)| ≤
      h ^ 2 / √π := by
  sorry

/-- Gaussian tail of `ψ`: `∫_c^∞ ψ ≤ (√π/4) e^{-c²}` for `c ≥ 0`. -/
theorem integral_Ioi_edgePsi_le {c : ℝ} (hc : 0 ≤ c) :
    (∫ t in Ioi c, edgePsi t) ≤ √π / 4 * Real.exp (-c ^ 2) := by
  sorry

/-- `0 ≤ ∫_c^∞ ψ ≤ √π/2`. -/
theorem integral_Ioi_edgePsi_mem (c : ℝ) :
    0 ≤ (∫ t in Ioi c, edgePsi t) ∧ (∫ t in Ioi c, edgePsi t) ≤ √π / 2 := by
  sorry

/-- `c ↦ ∫_c^∞ ψ` is `1/4`-Lipschitz (`0 ≤ ψ ≤ 1/4`). -/
theorem abs_integral_Ioi_edgePsi_sub_le (a b : ℝ) :
    |(∫ t in Ioi a, edgePsi t) - (∫ t in Ioi b, edgePsi t)| ≤ |a - b| / 4 := by
  sorry

/-- The first index of the window `|j - x| ≤ L`. -/
noncomputable def edgeLo (x L : ℝ) : ℕ := ⌈x - L⌉₊

/-- One past the last index of the window `|j - x| ≤ L`, truncated at `n`. -/
noncomputable def edgeHi (n : ℕ) (x L : ℝ) : ℕ := min n (⌊x + L⌋₊ + 1)

/-- The indices of `[edgeLo, edgeHi)` lie in the window, and there are at most `2L + 1` of
them. -/
theorem edgeWindow_facts {x L : ℝ} (hL : 0 ≤ L) (hxL : 0 ≤ x + L) (n : ℕ) :
    (∀ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L), x - L ≤ j ∧ (j : ℝ) ≤ x + L) ∧
      ((Finset.Ico (edgeLo x L) (edgeHi n x L)).card : ℝ) ≤ 2 * L + 1 := by
  sorry

/-- The telescoped form of `G_j - E(σ_j)`, `σ_k = (x - k)/√(2x)`, `h = 1/√(2x)`, for
`a ≤ j + 1`: `G_j - E(σ_j) = (e^{-x} e_{a-1}(x) - E(σ_a + h)) +
Σ_{a ≤ k ≤ j} (p_k - (E(σ_k) - E(σ_k + h)))`. -/
theorem poissonCDF_sub_gaussTail_eq (x : ℝ) {a j : ℕ} (h : a ≤ j + 1) :
    poissonCDF x j - gaussTail ((x - j) / √(2 * x)) =
      (Real.exp (-x) * truncExp a x - gaussTail ((x - a) / √(2 * x) + 1 / √(2 * x))) +
        ∑ k ∈ Finset.Ico a (j + 1), (poissonWeight x k -
          (gaussTail ((x - k) / √(2 * x)) - gaussTail ((x - k) / √(2 * x) + 1 / √(2 * x)))) := by
  sorry

/-- The error of the normal approximation of `G_j` in the window. -/
noncomputable def edgeCDFErr (x L : ℝ) : ℝ :=
  3 / 2 * Real.exp (-(L ^ 2 / (2 * x))) + (2 * L + 1) * (8 / x + 1 / (2 * √π * x))

/-- **Normal approximation of the Poisson distribution function** in the window:
`|G_j(x) - E((x - j)/√(2x))| ≤ edgeCDFErr x L` for `x - L ≤ j ≤ x + L`. -/
theorem abs_poissonCDF_sub_gaussTail_le {x L : ℝ} (hx : 1 ≤ x) (hLx : L ≤ x / 2)
    (hη : 4 * L ^ 3 / x ^ 2 + L / x + 1 / (6 * x) ≤ 1) {j : ℕ} (hj1 : x - L ≤ j)
    (hj2 : (j : ℝ) ≤ x + L) :
    |poissonCDF x j - gaussTail ((x - j) / √(2 * x))| ≤ edgeCDFErr x L := by
  sorry

/-- The error bound of `CS.abs_edgeSum_sub_integral_le`. -/
noncomputable def edgeBound (x L : ℝ) : ℝ :=
  (2 * x * Real.exp (-(L ^ 2 / (2 * x))) + (2 * L + 1) * edgeCDFErr x L +
      2 * x * Real.exp (-(L ^ 2 / (4 * x)))) / √(2 * x) +
    (2 * L + 1) / (2 * √π * x) + √π / 4 * Real.exp (-((L - 1) ^ 2 / (2 * x)))

/-- Splitting `Σ_{j<n}` into the lower tail, the window and the upper tail. -/
theorem edgeSum_eq_add {x L : ℝ} {n : ℕ} (hab : edgeLo x L ≤ edgeHi n x L) :
    edgeSum n x =
      ∑ j ∈ Finset.range (edgeLo x L), poissonCDF x j * (1 - poissonCDF x j) +
        ∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L), poissonCDF x j * (1 - poissonCDF x j) +
          ∑ j ∈ Finset.Ico (edgeHi n x L) n, poissonCDF x j * (1 - poissonCDF x j) := by
  sorry

/-- Lower tail of the sum: `Σ_{j < edgeLo} G_j(1 - G_j) ≤ x e^{-L²/(2x)}`. -/
theorem sum_lowerTail_le {x L : ℝ} (hx : 0 < x) (hL : 1 ≤ L) :
    ∑ j ∈ Finset.range (edgeLo x L), poissonCDF x j * (1 - poissonCDF x j) ≤
      x * Real.exp (-(L ^ 2 / (2 * x))) := by
  sorry

/-- Upper tail of the sum: `Σ_{edgeHi ≤ j < n} G_j(1 - G_j) ≤ 2x e^{-L²/(4x)}` for `n ≤ 2x`. -/
theorem sum_upperTail_le {x L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : (n : ℝ) ≤ 2 * x) :
    ∑ j ∈ Finset.Ico (edgeHi n x L) n, poissonCDF x j * (1 - poissonCDF x j) ≤
      2 * x * Real.exp (-(L ^ 2 / (4 * x))) := by
  sorry

/-- The window part: `|Σ_{window} (G_j(1 - G_j) - ψ(σ_j))| ≤ (2L + 1) edgeCDFErr x L`. -/
theorem abs_sum_window_sub_le {x L : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hLx : L ≤ x / 2)
    (hη : 4 * L ^ 3 / x ^ 2 + L / x + 1 / (6 * x) ≤ 1) (n : ℕ) :
    |∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L),
        (poissonCDF x j * (1 - poissonCDF x j) - edgePsi ((x - j) / √(2 * x)))| ≤
      (2 * L + 1) * edgeCDFErr x L := by
  sorry

/-- The Riemann sum of `ψ` over the window, with `F(c) = ∫_c^∞ ψ`:
`|h Σ_{a ≤ j < b} ψ(σ_j) - (F(σ_b) - F(σ_a))| ≤ (2L + 1)/(2√π x)`. -/
theorem abs_riemann_window_le {x L : ℝ} (hx : 0 < x) (hL : 0 ≤ L) (n : ℕ)
    (hab : edgeLo x L ≤ edgeHi n x L) :
    |(∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L), edgePsi ((x - j) / √(2 * x))) / √(2 * x) -
        ((∫ t in Ioi ((x - edgeHi n x L) / √(2 * x)), edgePsi t) -
          ∫ t in Ioi ((x - edgeLo x L) / √(2 * x)), edgePsi t)| ≤
      (2 * L + 1) / (2 * √π * x) := by
  sorry

/-- The two boundary pieces of the integral:
`F(σ_a) ≤ (√π/4) e^{-(L-1)²/(2x)}` and `|F(σ_b) - F(σ_n)| ≤ x e^{-L²/(2x)}/√(2x)`. -/
theorem integral_window_ends_le {x L : ℝ} (hL : 1 ≤ L) (hLx : L ≤ x) {n : ℕ}
    (hn : (n : ℝ) ≤ 2 * x) :
    (∫ t in Ioi ((x - edgeLo x L) / √(2 * x)), edgePsi t) ≤
        √π / 4 * Real.exp (-((L - 1) ^ 2 / (2 * x))) ∧
      |(∫ t in Ioi ((x - edgeHi n x L) / √(2 * x)), edgePsi t) -
          ∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t| ≤
        x * Real.exp (-(L ^ 2 / (2 * x))) / √(2 * x) := by
  sorry

/-- **The master estimate**: for `1 ≤ L ≤ x/2` with `4L³/x² + L/x + 1/(6x) ≤ 1` and
`x - L ≤ n ≤ 2x`,
`|Σ_{j<n} G_j(x)(1 - G_j(x))/√(2x) - ∫_{(x-n)/√(2x)}^∞ ψ| ≤ edgeBound x L`. -/
theorem abs_edgeSum_sub_integral_le {x L : ℝ} (hL : 1 ≤ L) (hLx : L ≤ x / 2)
    (hη : 4 * L ^ 3 / x ^ 2 + L / x + 1 / (6 * x) ≤ 1) {n : ℕ} (hn1 : x - L ≤ n)
    (hn2 : (n : ℝ) ≤ 2 * x) :
    |edgeSum n x / √(2 * x) - (∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t)| ≤
      edgeBound x L := by
  sorry

theorem edgeSum_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ edgeSum n x :=
  -- (proved)

/-- Eventually `n ≠ 0` and `1 + δ/√(2n) > 0` for all `δ ∈ [-D, D]` (namely for `2n > D²`). -/
theorem eventually_one_add_div_sqrt_pos (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, n ≠ 0 ∧ ∀ δ ∈ Icc (-D) D, 0 < 1 + δ / √(2 * n) := by
  -- (proved)

/-- The half-width `L(x) = √(4 x log x)` of the window. -/
noncomputable def edgeWidth (x : ℝ) : ℝ := √(4 * x * Real.log x)

/-- For large `x` the window `L(x) = √(4 x log x)` satisfies the hypotheses of the master
estimate. -/
theorem eventually_edgeWidth :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ edgeWidth x ∧ edgeWidth x ≤ x / 2 ∧
      4 * edgeWidth x ^ 3 / x ^ 2 + edgeWidth x / x + 1 / (6 * x) ≤ 1 := by
  sorry

/-- An explicit rate: `edgeBound x L(x) ≤ 220 log x/√x` for `x ≥ e²` (numerically the ratio
is at most `109`). -/
theorem edgeBound_edgeWidth_le {x : ℝ} (hx : Real.exp 2 ≤ x) :
    edgeBound x (edgeWidth x) ≤ 220 * Real.log x / √x := by
  sorry

/-- `edgeBound x L(x) → 0` (it is `O(log x/√x)`). -/
theorem tendsto_edgeBound : Tendsto (fun x => edgeBound x (edgeWidth x)) atTop (𝓝 0) := by
  sorry

/-- **The edge sum is a Riemann sum of `ψ`**: for every `K`, uniformly in `n` with
`|n - x| ≤ K√x`, `Σ_{j<n} G_j(x)(1 - G_j(x))/√(2x) - ∫_{(x-n)/√(2x)}^∞ ψ → 0` as `x → ∞`. -/
theorem edgeSum_approx (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, |(n : ℝ) - x| ≤ K * √x →
      |edgeSum n x / √(2 * x) - (∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t)| ≤ ε := by
  sorry

/-- The edge scaling `x = n ρ²`, `ρ = 1 + δ/√(2n)`: `√(2x) = √(2n) ρ`,
`x - n = √(2n) δ + δ²/2` and `(x - n)/√(2x) - δ = -δ²/(2√(2n) ρ)`. -/
theorem edgeScaling {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hρ : 0 < 1 + δ / √(2 * n)) :
    √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) = √(2 * n) * (1 + δ / √(2 * n)) ∧
      n * (1 + δ / √(2 * n)) ^ 2 - n = √(2 * n) * δ + δ ^ 2 / 2 ∧
      (n * (1 + δ / √(2 * n)) ^ 2 - n) / √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) - δ =
        -(δ ^ 2 / (2 * √(2 * n) * (1 + δ / √(2 * n)))) := by
  sorry

/-- `f(δ)/√π = √2 ∫_δ^∞ ψ`. -/
theorem edgeProfile_div_sqrt_pi (δ : ℝ) :
    edgeProfile δ / √π = √2 * ∫ t in Ioi δ, edgePsi t := by
  -- (proved)

/-- The final comparison: if `√(2x) = √(2n) ρ` with `0 < ρ ≤ 3/2`, then for every `σ`
`|S/√n - f(δ)/√π| ≤ (3/√2) |S/√(2x) - ∫_σ^∞ ψ| + √2 (|ρ - 1| √π/2 + |σ - δ|/4)`. -/
theorem abs_div_sqrt_sub_edgeProfile_le {S x ρ σ δ : ℝ} {n : ℕ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 3 / 2)
    (hx : √(2 * x) = √(2 * n) * ρ) :
    |S / √n - edgeProfile δ / √π| ≤
      3 / √2 * |S / √(2 * x) - (∫ t in Ioi σ, edgePsi t)| +
        √2 * (|ρ - 1| * (√π / 2) + |σ - δ| / 4) := by
  sorry

/-- **Theorem 1.2 for the Ginibre ensemble, analytic part**:
`n^{-1/2} Σ_{j<n} G_j(x_n)(1 - G_j(x_n)) → f(δ)/√π` for `x_n = n(1 + δ/√(2n))²`, uniformly for
`δ ∈ [-D, D]`. -/
theorem tendstoUniformlyOn_edgeSum (D : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => edgeSum n (n * (1 + δ / √(2 * n)) ^ 2) / √n)
      (fun δ => edgeProfile δ / √π) atTop (Icc (-D) D) := by
  sorry

```

### `CountingStatistics/GinibreEdge.lean`

```lean
/-- The right side of Theorem 1.2 for `Q_R`: `∫_{|z|=R} √ΔQ_R dℋ¹ = R⁻¹ ℋ¹(∂D(0,R)) = 2π`. -/
theorem lintegral_sphere_sqrt_qLap_dilatedGinibre {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1] =
      ENNReal.ofReal (2 * π) := by
  -- (proved)

/-- **Theorem 1.2, corrected** (p. 7; NOTEBOOK N-08), for the dilated Ginibre ensemble
`Q_R(z) = |z|²/R²`: `n^{-1/2} Var N_{A_n(δ)} → f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`. -/
theorem theorem12_ginibre {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
          (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1])) := by
  -- (proved)

/-- **Theorem 1.2, corrected, uniformly for `δ` in compact sets** (as claimed on p. 7), for the
dilated Ginibre ensemble: `n^{-1/2} Var N_{A_n(δ)} → f(δ)/√π` uniformly on compact `K ⊆ ℝ`. -/
theorem theorem12_ginibre_uniform {R : ℝ} (hR : 0 < R) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => (numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
        (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ)).toReal /
          √n)
      (fun δ => edgeProfile δ / √π) atTop K := by
  -- (proved)

```

## 7. NOTEBOOK candidates (checked against the PDF, pp. 6–7)

- **C1 (S; route, pp. 6–7 and Section 6).** For the rotation invariant family `Q_R = |z|²/R²` the
  corrected Theorem 1.2 (N-08) follows from the exact identity
  `Var N_D = Σ_{j<n} P(N ≤ j) P(N > j)`, `N ~ Poisson(nr²)`, valid for every set
  `D(0,r) ⊆ D ⊆ D̄(0,r)` (the Gram matrix `[∫_D p_j p̄_k e^{-n|z|²} dA]` is diagonal with entries
  `P(Γ(j+1) ≤ nr²)`), plus a normal approximation of the Poisson distribution function
  (Chernoff tails, Stirling–Robbins) — without Lemmas 1.3, 1.4 or Section 6. It gives the limit
  `f(δ)/√π` for every `R` (so the arc-length form of N-08 is a *theorem* for this family, not
  only numerical evidence) and the uniformity in `δ` on compact sets claimed on p. 7, with error
  `O(log n/√n)`. (Equivalently `Var N_D = E[(min(N,n) - N')₊]` for independent
  `N, N' ~ Poisson(nr²)`.) Formalized: `theorem12_ginibre`, `theorem12_ginibre_uniform`.
- **C2 (C; p. 6, (11)–(12)).** With the strict `|t| < |δ|` in `S^δ_{Q,n}`, (12) gives for Ginibre
  the *open* disc `{|z| < 1 + δ/√(2n)}` when `δ > 0` and the closed disc when `δ ≤ 0`, while the
  description of [41] on p. 6 uses `{|z| ≤ 1 + δ/√(2nΔQ(1))}` for every `δ`. Harmless (the circle is
  null; `numberVariance_ginibre_disc` covers every set between the two discs). Also, for
  `|δ| > √(2n)` the tube contains `0` (`t = -√(2n)`) and `A_n(δ) = ∅` for `δ < -√(2n)`: `h_n` is a
  diffeomorphism only "for large enough `n`", as the paper says.
- **C3 (C; p. 7).** For `Q_R` the corrected right side `f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹ = f(δ)/√π` is
  independent of `R`, consistent with the dilation invariance of (3) (N-08 (a)) and with [41] as
  quoted on p. 6; the printed `dω` version gives `f(δ)/(R√π)`.

## 8. Requests

- **R1 (README §1, §3).** §1: replace the row "Theorem 1.2 (corrected) … not formalized" by
  "Theorem 1.2 (corrected) for `Q_R = |z|²/R²` | proved (exact variance + Poisson normal
  approximation; NOTEBOOK C1) | `theorem12_ginibre`, `theorem12_ginibre_uniform`" (general
  potentials: `EdgeTheorem`). §3: add "M13 | `GinibreEdge.lean` (+ `GinibreEdge/*.lean`) |
  Theorem 1.2 for `Q_R` | M01, M01b, M07, M08, M09, M11, Tau Ceti (`AreaFormula.Circle`) | G11".
- **R2 (README §4).** Pin the uniform version (★) next to `theorem12_ginibre` (which is verbatim):
  ```lean
  theorem theorem12_ginibre_uniform {R : ℝ} (hR : 0 < R) {K : Set ℝ} (hK : IsCompact K) :
      TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => (numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
          (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ)).toReal /
            √n)
        (fun δ => edgeProfile δ / √π) atTop K
  ```
  (`.toReal / √n`, and the closed form `f(δ)/√π` of the right side; the identification with
  `f(δ)/(2π√π) ∫ √ΔQ dℋ¹` is `lintegral_sphere_sqrt_qLap_dilatedGinibre`.)
- **R3 (`Main.lean`).** `import CountingStatistics.GinibreEdge` (already imported by
  `CountingStatistics.lean`).
- **R4 (NOTEBOOK N-08, "Formalization").** "Theorem 1.2 (corrected) is proved for the family `Q_R`
  (`theorem12_ginibre`; uniformly in `δ` on compacts, `theorem12_ginibre_uniform`)."
- **R5 (infrastructure, informational).** `TauCeti.MeasureTheory.Function.AreaFormula.Circle` was
  not in the prebuilt Tau Ceti cache; the first `scripts/lbuild` built its closure in the shared
  package directory (about 2 minutes, success). No other module's files were changed.

## 9. Notes for implementers
- Order: `Poisson.lean` (4.1–4.5), then `Variance.lean` (§3) and `Asymptotics.lean` (§5).
- Statements with explicit numerals (`8/x`, `4|t|³`, `2|t|`, `1/(6x)`, `edgeCDFErr`, `edgeBound`,
  `220`) were tested numerically on grids covering their hypotheses, including the boundary
  cases (§0; the local estimate `abs_log_poissonWeight_add_le` on all `k` with `|k - x| ≤ x/2`,
  `x ∈ [0.05, 10⁵]`: `|ε|/η ≤ 0.5`); do not change constants.
- Build each file with `scripts/lbuild CountingStatistics.GinibreEdge.Poisson` etc.

## Implementation notes

All 47 `sorry`s are proved; no `sorry`, axiom or `set_option` remains. Deviations from the doc:

- **F1.** `edgeBound_edgeWidth_le` now has the constant `1000` (proof: private
  `edgeBound_le_aux`, with crude bounds `2L+1 ≤ 3L`, `1/(2√π) ≤ 1`, `L ≤ 2u√x`, `L ≤ 4xu/5`, giving
  about `335 u/√x`). `tendsto_edgeBound` needed no change in the constant (it only uses the lemma).
- **F2.** New helper `abs_poissonWeight_sub_gaussCell_le` (Asymptotics.lean), used in
  `abs_poissonCDF_sub_gaussTail_le`; the head (i)+(ii) of that proof is the private `head_le`.
- **F3.** New helper `edgeScaling_bounds` (Asymptotics.lean), used in
  `tendstoUniformlyOn_edgeSum`.
- **F9.** `log_factorial_eq_stirling` is proved from Tau Ceti's Binet remainder
  (`TauCeti.stirlingRemainder_ofReal`, `_re_pos`, `_re_lt`, `Real.Gamma_nat_eq_factorial`); the
  import `TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder` was added to `Poisson.lean`
  and `log_stirlingSeq_le` was deleted (unused).
- **F6.** New theorem `theorem12_ginibre_uniform_arcLength` (target written as in Theorem 1.2),
  proved from `theorem12_ginibre_uniform` and `lintegral_sphere_sqrt_qLap_dilatedGinibre`.
- **F7, F8.** Docstrings of `theorem12_ginibre` and `edgeDilation_dilatedGinibre`; the redundant
  import `CountingStatistics.EdgeIntegrals` was removed from `GinibreEdge.lean`.
- Other private helpers: `eta_mul_exp_le` (Poisson), `integral_Ioi_edgePsi_le_aux`,
  `abs_integral_window_end_le`, `edgeBound_le_aux`, `head_le` (Asymptotics).
- `eventually_edgeWidth` uses `(log x)^3/x → 0` once (not for `k = 1, 3`): for `x ≥ e` one has
  `log x ≤ (log x)^3`.
- `sq_div_two_le_one_sub_mul_log_add`: as in the doc (`monotoneOn_of_deriv_nonneg`).
- Doc §0 numerical remark (F5): the hypotheses of the master estimate for `L(x)` hold for
  `x ≥ 3.55·10⁶`, not `3.2·10⁶` (only used through `∀ᶠ`).
