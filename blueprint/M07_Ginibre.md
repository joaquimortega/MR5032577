# M07 — The Ginibre ensemble (`CountingStatistics/Ginibre.lean`, `Ginibre/*.lean`)

**Paper pages:** p. 3 (orthogonal polynomials, (5), the limit of `𝒦_n(z,z)/n`), p. 4 (the
Ginibre ensemble `Q = |z|²`), pp. 10–11 ((14), (15), polarization, (17), the obstacle function
`Q̌`), p. 12 ((18), (21)).

**Status:** fully proved (no `sorry`), builds without warnings.

**Files**
- `CountingStatistics/Ginibre/TruncExp.lean` — truncated exponential `e_{n-1}` and decay factor.
- `CountingStatistics/Ginibre/Basic.lean` — orthonormality, kernel formula, `|𝒦_n| ≤ n`,
  `qLap ginibreQ = 1`, `BulkPotential`.
- `CountingStatistics/Ginibre/Estimates.lean` — polarization, (14)–(15), (17),
  `ginibre_kernelEstimates`, diagonal estimate.
- `CountingStatistics/Ginibre.lean` — imports the three files (module docstring only).

**Depends on**
- M00 `Defs.lean`: `ginibreQ`, `ginibreQc`, `ginibrePoly`, `weight`, `IsOrthonormalPolys`,
  `corrKernel`, `dA`, `qLap`, `BulkPotential`, `KernelEstimates`, `polB0`, `polB1`,
  `firstOrderKernel`.
- M01 `Kernel.lean`: `integral_dA`, `integrable_dA_iff`.

**Provides**
- Pinned: `ginibre_isOrthonormalPolys` ★, `corrKernel_ginibre`, `norm_corrKernel_ginibre_le`,
  `qLap_ginibreQ`, `ginibre_bulkPotential` ★ (in `Ginibre/Basic.lean`),
  `ginibre_kernelEstimates` ★ (in `Ginibre/Estimates.lean`).
- For M07b (`GinibreBulk.lean`): the above and `continuous_ginibreQ`.
- For M11 (`Printed.lean`): `norm_corrKernel_ginibre`, `corrKernel_ginibre_self`,
  `norm_corrKernel_ginibre_self`, `abs_norm_corrKernel_ginibre_self_div_sub_one_le`,
  `norm_corrKernel_ginibre_le_add`, `norm_corrKernel_ginibre_le_of_one_le`,
  `norm_firstOrderKernel_ginibre`, `norm_corrKernel_ginibre_sub_firstOrder_le`, and the
  `truncExp` / `decayFactor` lemmas.

## 1. Overview

For `Q(z) = |z|²` and `n ≥ 1`, `p_j(z) = √(n^{j+1}/j!) z^j` (`j < n`) are orthonormal for
`e^{-n|z|²} dA`, so

  `𝒦_n(z,w) = n e^{-n(|z|²+|w|²)/2} e_{n-1}(n z w̄)`, `e_{n-1}(u) = ∑_{j<n} u^j/j!`.

Everything follows from two Chernoff-type bounds on `e_{n-1}` and the *decay factor*
`h(x) = x e^{(1-x²)/2}` (`decayFactor`):

- (T) `e^{-n(a²+b²)/2} (e^{nab} - e_{n-1}(nab)) ≤ (h(a)h(b))ⁿ` for `a, b ≥ 0`, `ab ≤ 1`;
- (H) `e^{-n(a²+b²)/2} e_{n-1}(nab) ≤ (h(a)h(b))ⁿ` for `ab ≥ 1`;

with `0 ≤ h ≤ 1` on `[0,∞)`, `h` increasing on `[0,1]`, `h(r) < 1` for `0 ≤ r < 1`, and
`h(|z|)ⁿ = e^{-n(Q - Q̌)(z)/2}` for `|z| > 1` (`Q̌ = ginibreQc`). The identity behind (T), (H)
is `e^{-n(a²+b²)/2} eⁿ (ab)ⁿ = (h(a)h(b))ⁿ` (`exp_mul_exp_mul_pow_eq`).

- (14)–(15): the polarization is `Q₂(z,w) = z w` (entire), so `B₀ ≡ 1`, `B₁ ≡ 0` and
  `𝒦¹_n(z,w) = n e^{-n(|z|²+|w|²)/2} e^{n z w̄}`, `|𝒦¹_n(z,w)| = n e^{-n|z-w|²/2}`. Hence
  `|𝒦_n - 𝒦¹_n| = n e^{-n(|z|²+|w|²)/2} |e^u - e_{n-1}(u)| ≤ n (h(|z|)h(|w|))ⁿ` (by (T) and
  `|e^u - e_{n-1}(u)| ≤ e^{|u|} - e_{n-1}(|u|)`), which is `≤ n h(r)ⁿ ≤ C/n` when `|w| < r < 1`
  and `|z - w| < 1 - r`. The error is exponentially small, much better than `O(1/n)`.
- (17): with `|w| ≤ r < 1`, `d = 1 - r`, `q = max(h(r), e^{-(1-r)²/2}) < 1`, `qⁿ ≤ e^{-εn}`:
  * `|z| ≤ 1`: `|𝒦_n| ≤ |𝒦¹_n| + |𝒦_n - 𝒦¹_n| ≤ n e^{-n|z-w|²/2} + n h(r)ⁿ`, and
    `e^{-nt²/2} ≤ e^{ε²/2} e^{-ε√n t}`, `h(r)ⁿ ≤ e^{-εn} ≤ e^{-ε√n d}`; `Q = Q̌` there.
  * `|z| > 1` (so `|z - w| > d`) and `|z||w| ≤ 1`: `|𝒦_n| ≤ n e^{-n(|z|-|w|)²/2}` and
    `(|z|-|w|)² ≥ (Q - Q̌)(z) + (1 - |w|)²` (`sq_sub_one_sub_log_add_sq_le`), so
    `|𝒦_n| ≤ n e^{-n(Q-Q̌)(z)/2} e^{-n(1-r)²/2}`.
  * `|z||w| ≥ 1`: by (H), `|𝒦_n| ≤ n h(|z|)ⁿ h(|w|)ⁿ ≤ n e^{-n(Q-Q̌)(z)/2} h(r)ⁿ`.
  Constants: `C = e^{ε²/2} + 1`, `ε = -log q`, `d = 1 - r`, `n₀ = 0`.
- `BulkPotential`: `|z|²` is `C^∞`, real analytic (`(Re z)² + (Im z)²`), `qLap = 1`
  (`Δ|z|² = 4`), growth (2) with `η = 1` (`2 log t ≤ t`), `Q̌ ≤ Q` (`1 + log t ≤ t`),
  `Q̌ ≤ log|z|² + 1` for `|z| ≥ 1`.

Route differences with the paper: none (the paper does not prove the Ginibre estimates; it
quotes the general results). The suggested Cauchy–Schwarz route for `|𝒦_n| ≤ n` was replaced by
the triangle inequality `|e_{n-1}(u)| ≤ e^{|u|}`, which gives the sharper
`|𝒦_n(z,w)| ≤ n e^{-n(|z|-|w|)²/2}`. The off-diagonal orthogonality uses rotation invariance
instead of polar coordinates.

## 2. `Ginibre/TruncExp.lean`

`truncExp n u = ∑_{j<n} u^j / j!` over any field (so it applies to `ℝ` and `ℂ`; for `ℂ` it is
definitionally the sum in the pinned `corrKernel_ginibre`).

- `truncExp_zero_left`: `simp`. `ofReal_truncExp`: `simp [truncExp]` (push casts).
- `truncExp_nonneg`: `sum_nonneg` + `positivity`.
- `one_le_truncExp` (`n ≥ 1`, `x ≥ 0`): the term `j = 0` equals `1`;
  `Finset.single_le_sum` with nonnegative terms.
- `truncExp_le_exp`: `Real.sum_le_exp_of_nonneg`.
- `norm_truncExp_le`: `norm_sum_le` and `‖u^j/j!‖ = ‖u‖^j/j!` (`simp [norm_pow]`).
- `norm_exp_sub_truncExp_le`: exactly `Complex.norm_exp_sub_sum_le_exp_norm_sub_sum u n`.
- `exp_sub_truncExp_le` (`0 ≤ s ≤ 1`): `e^{ns} - e_{n-1}(ns) ≤ eⁿ sⁿ`. Let
  `f_x(j) = x^j/j!`; `HasSum f_x (e^x)` (`Real.exp_eq_exp_ℝ`,
  `NormedSpace.expSeries_div_hasSum_exp`), so by `hasSum_nat_add_iff'` the tails
  `j ↦ f_x(j + n)` have sums `e^x - ∑_{i<n} f_x(i)`. Termwise
  `(ns)^{j+n}/(j+n)! ≤ sⁿ · n^{j+n}/(j+n)!` (since `s^{j+n} = s^j sⁿ ≤ sⁿ`), so `hasSum_le`
  gives `e^{ns} - e_{n-1}(ns) ≤ sⁿ (eⁿ - e_{n-1}(n)) ≤ sⁿ eⁿ` (`e_{n-1}(n) ≥ 0`).
- `truncExp_le_of_one_le` (`s ≥ 1`): `(ns)^j = n^j s^j ≤ n^j s^{n-1}` for `j ≤ n - 1`
  (`gcongr`), so `e_{n-1}(ns) ≤ s^{n-1} e_{n-1}(n) ≤ s^{n-1} eⁿ`.
- `decayFactor x = x e^{(1-x²)/2}`; `decayFactor_nonneg`.
- `decayFactor_le_one`: for `x < 0` it is negative; for `x ≥ 0`,
  `h(x)² = x² e^{1-x²} ≤ e^{x²-1} e^{1-x²} = 1` (`Real.add_one_le_exp (x² - 1)`), then
  `pow_le_one_iff_of_nonneg`.
- `decayFactor_lt_one` (`0 ≤ x < 1`): same with `Real.add_one_lt_exp` (`x² - 1 ≠ 0`) and
  `pow_lt_one_iff_of_nonneg`.
- `decayFactor_le_decayFactor` (`0 ≤ x ≤ y ≤ 1`): it suffices `x ≤ y e^{(x²-y²)/2}` (then
  multiply by `e^{(1-x²)/2}`). By `e^t ≥ 1 + t`, `y e^{(x²-y²)/2} ≥ y(1 + (x²-y²)/2)`, and
  `y(1 + (x² - y²)/2) - x = (y - x)(1 - y(y+x)/2) ≥ 0` since `y(y + x)/2 ≤ y² ≤ 1`.
- `exp_mul_exp_mul_pow_eq`: `h(a)h(b) = ab e^{1-(a²+b²)/2}`, `mul_pow`,
  `(e^t)ⁿ = e^{nt}` (`Real.exp_natCast_mul`), `Real.exp_add`, `ring` in the exponent.
- `exp_mul_exp_sub_truncExp_le` (T): rewrite the right side with `exp_mul_exp_mul_pow_eq` and
  apply `exp_sub_truncExp_le` with `s = ab`.
- `exp_mul_truncExp_le_of_one_le` (H): `e_{n-1}(nab) ≤ eⁿ (ab)^{n-1} ≤ eⁿ (ab)ⁿ`
  (`ab ≥ 1`, `n - 1 ≤ n`). No sign hypotheses on `a, b` are needed.
- `exists_natCast_pow_mul_pow_le`: `tendsto_pow_const_mul_const_pow_of_abs_lt_one k`, then
  `Filter.Tendsto.bddAbove_range`.
- `exists_pow_le_exp_neg`: if `q = 0` take `ε = 1` (`0ⁿ ≤ e^{-n}`, case `n = 0` is `1 ≤ 1`);
  if `q > 0` take `ε = -log q > 0` (`Real.log_neg`), and `qⁿ = e^{n log q}`.
- `exp_neg_sq_le`: `-(nt²)/2 ≤ ε²/2 - ε√n t` is `(ε - √n t)² ≥ 0` with `(√n)² = n`
  (`Real.sq_sqrt`), `nlinarith`.

## 3. `Ginibre/Basic.lean`

- `eval_ginibrePoly`: `simp [ginibrePoly]`.
- `sqrt_ginibreCoeff_pos` (`n ≥ 1`): `Real.sqrt_pos`, `div_pos`, `pow_pos`, `Nat.factorial_pos`.
- `natDegree_ginibrePoly` (`n ≥ 1`): `natDegree_C_mul_X_pow` with the nonzero coefficient.
  `leadingCoeff_ginibrePoly`: `leadingCoeff_C_mul_X_pow`.
- `integral_comp_mul_left_of_norm_eq_one`: for `b : Circle`, `rotation b` is a linear isometry
  equivalence of `ℂ`, hence measure preserving (`LinearIsometryEquiv.measurePreserving`), and
  `MeasurePreserving.integral_comp` with the measurable embedding of its homeomorphism;
  `rotation_apply`. Apply to `b = ⟨a, ha⟩`.
- `integrable_pow_mul_conj_pow_mul_exp` (`b > 0`): `g(z) = ‖z‖^{(j+k : ℝ)} e^{-b‖z‖^{(2:ℝ)}}` is
  integrable because its integral is `(2π/2) b^{-(j+k+2)/2} Γ((j+k+2)/2) ≠ 0`
  (`Complex.integral_rpow_mul_exp_neg_mul_rpow` with `p = 2`, `q = j + k > -2`;
  `Real.Gamma_pos_of_pos`) and `Integrable.of_integral_ne_zero`. The integrand has norm `g`
  (`norm_mul`, `norm_pow`, `Complex.norm_conj`, `Complex.norm_real`, `Real.rpow_natCast`,
  `Real.rpow_two`); `Integrable.mono'` (measurability by `fun_prop`).
- `integral_pow_mul_conj_pow_mul_exp_self` (`b > 0`): `z^j conj(z)^j = (‖z‖²)^j`
  (`← mul_pow`, `Complex.mul_conj'`), so the integrand is the real function
  `‖z‖^{2j} e^{-b‖z‖²}` (as `ℂ`); `integral_complex_ofReal`;
  `Complex.integral_rpow_mul_exp_neg_mul_rpow` (`p = 2`, `q = 2j`) gives
  `π b^{-(j+1)} Γ(j+1) = π j!/b^{j+1}` (`Real.Gamma_nat_eq_factorial`, `Real.rpow_neg`,
  `Real.rpow_natCast`, `field_simp`).
- `integral_pow_mul_conj_pow_mul_exp_of_ne` (`j ≠ k`, any `b`): with `θ = π/(j - k)` and
  `a = e^{iθ}`: `|a| = 1` (`Complex.norm_exp_ofReal_mul_I`), `conj a = e^{-iθ}`
  (`← Complex.exp_conj`), and `a^j conj(a)^k = e^{i(j-k)θ} = e^{iπ} = -1`
  (`Complex.exp_natCast_mul`, `Complex.exp_add`, `Complex.exp_pi_mul_I`). Since
  `|az| = |z|`, the integrand `F` satisfies `F(az) = a^j conj(a)^k F(z)`, so rotation invariance
  gives `I = -I`, i.e. `I = 0` (`linear_combination (-1/2) * key`). No integrability is needed
  (`integral_const_mul` holds unconditionally).
- `ginibre_integrand_eq`: `simp [eval_ginibrePoly, weight, ginibreQ, conj_ofReal]`, `push_cast`,
  `ring`.
- `ginibre_isOrthonormalPolys` ★: for `j < n` we have `n ≥ 1` (`Nat.one_le_of_lt`).
  `natDegree_eq`; `leadingCoeff_pos` (`Complex.zero_lt_real`; the order on `ℂ` is
  `ComplexOrder`). `integrable`: `integrable_dA_iff`, `ginibre_integrand_eq`,
  `Integrable.const_mul`. `orthonormal`: `integral_dA`, `ginibre_integrand_eq`,
  `integral_const_mul`; if `j = k`, `π⁻¹ · (n^{j+1}/j!) · (π j!/n^{j+1}) = 1`
  (`Real.mul_self_sqrt`, `field_simp`); if `j ≠ k`, the integral vanishes.
- `corrKernel_ginibre`: termwise `c_j z^j · c_j conj(w)^j = (n^{j+1}/j!)(z w̄)^j
  = n (n z w̄)^j/j!` (`Real.mul_self_sqrt`), then `Finset.mul_sum` and `ring`.
- `norm_corrKernel_ginibre`: `norm_mul`, `Complex.norm_natCast`, `Complex.norm_real`.
- `corrKernel_ginibre_self`: `n z z̄ = n‖z‖²` (`Complex.mul_conj'`),
  `e^{-n(2‖z‖²)/2} = e^{-n‖z‖²}`, `ofReal_truncExp`. `norm_corrKernel_ginibre_self`:
  the real value is `≥ 0`.
- `norm_corrKernel_ginibre_le_exp`: `‖e_{n-1}(u)‖ ≤ e_{n-1}(|u|) ≤ e^{|u|}`,
  `|u| = n|z||w|`, and `-(n(|z|²+|w|²))/2 + n|z||w| = -(n(|z|-|w|)²)/2`.
- `norm_corrKernel_ginibre_le`: `e^{-(nonneg)} ≤ 1` (`Real.exp_le_one_iff`).
- `continuous_ginibreQ` (`fun_prop`), `contDiff_ginibreQ` (`contDiff_norm_sq ℝ`).
- `analyticOnNhd_ginibreQ`: `ginibreQ = fun z => re z * re z + im z * im z`
  (`Complex.sq_norm`, `Complex.normSq_apply`); `reCLM.analyticAt`, `imCLM.analyticAt`,
  `AnalyticAt.mul`, `AnalyticAt.add`.
- `qLap_ginibreQ`: `fderiv ℝ ginibreQ = fun x => 2 • innerSL ℝ x`
  (`hasStrictFDerivAt_norm_sq`), whose derivative is the constant `2 • innerSL ℝ`
  (`ContinuousLinearMap.fderiv`); so `iteratedFDeriv ℝ 2 ginibreQ z ![v, v] = 2‖v‖²`
  (`iteratedFDeriv_two_apply`, `innerSL_apply_apply`, `real_inner_self_eq_norm_sq`). Then
  `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`: `Δ = 2 + 2 = 4`, `qLap = 1`.
- `two_mul_log_le_self` (`x ≥ 0`): `x = 0` trivial (`log 0 = 0`); else
  `log(x/2) ≤ x/2 - 1` (`Real.log_le_sub_one_of_pos`), `log(x/2) = log x - log 2`
  (`Real.log_div`), `log 2 < 0.6931471808` (`Real.log_two_lt_d9`).
- `ginibreQc_le`: for `|z| > 1`, `1 + log|z|² ≤ |z|²` (`Real.log_le_sub_one_of_pos`).
- `ginibreQc_le_log_add_one` (`|z| ≥ 1`): if `|z| ≤ 1` then `|z| = 1` and both sides are `1`.
- `ginibre_bulkPotential` ★: fields `contDiff`, `growth` (`η = 1`, `R = 0`, from
  `two_mul_log_le_self (sq_nonneg ‖z‖)`), `isOpen` (`isOpen_ball`), `analyticOnNhd`
  (`analyticOnNhd_ginibreQ.mono`), `qLap_pos`, `obstacle_le`, `obstacle_growth` (`C = 1`).

## 4. `Ginibre/Estimates.lean`

- `ginibreQ₂ p = p.1 * p.2`; `analyticOnNhd_ginibreQ₂` (product of the continuous linear maps
  `fst`, `snd`); `ginibreQ₂_conj` (`Complex.mul_conj'`).
- `polB0_ginibreQ₂`: `deriv (fun z' => z' * w') z = w'`, `deriv id = 1` (`simp [polB0]`).
  `polB1_ginibreQ₂`: `log 1 = 0`, derivatives of constants vanish (`simp [polB1]`).
- `firstOrderKernel_ginibre`: `(n·1 + 0) e^{n(z w̄ - |z|²/2 - |w|²/2)}`; split the exponential
  (`Complex.ofReal_exp`, `Complex.exp_add`), `push_cast`, `ring`.
- `norm_firstOrderKernel_ginibre`: `|e^{n z w̄}| = e^{n Re(z w̄)}` (`Complex.norm_exp`,
  `Complex.re_ofReal_mul`), and `|z - w|² = |z|² + |w|² - 2 Re(z w̄)` (`Complex.normSq_sub`).
- `norm_corrKernel_ginibre_sub_firstOrder_le` (`|z||w| ≤ 1`):
  `𝒦_n - 𝒦¹_n = n e^{-n(|z|²+|w|²)/2} (e_{n-1}(u) - e^u)`, then
  `norm_exp_sub_truncExp_le` (with `|u| = n(|z||w|)`) and (T).
- `norm_corrKernel_ginibre_le_add` (`|z||w| ≤ 1`): triangle inequality with
  `𝒦_n = 𝒦¹_n + (𝒦_n - 𝒦¹_n)`.
- `norm_corrKernel_ginibre_le_of_one_le` (`|z||w| ≥ 1`): `norm_truncExp_le` and (H).
- `ginibreQ_sub_ginibreQc_of_norm_le_one`: `simp`.
- `decayFactor_pow_of_one_lt` (`|z| > 1`): `Q - Q̌ = |z|² - 1 - 2 log|z|`; `xⁿ = e^{n log x}`
  (`Real.rpow_natCast`, `Real.rpow_def_of_pos`), `Real.exp_add`, `ring`.
- `sq_sub_one_sub_log_add_sq_le` (`x ≥ 1`, `xy ≤ 1`): the difference of the two sides is
  `2(log x - y(x - 1))`, and `y(x-1) ≤ x⁻¹(x - 1) = 1 - x⁻¹ ≤ log x`
  (`y ≤ x⁻¹` from `xy ≤ 1`; `Real.one_sub_inv_le_log_of_pos`); `Real.log_pow`, `nlinarith`.
- `exists_radius_of_isCompact`: `exists_pos_lt_subset_ball one_pos hL.isClosed hLU`
  (covers `L = ∅`).
- `sqrt_natCast_le`: `Real.sqrt_le_self_iff` (`n = 0` or `1 ≤ n`).
  `exp_neg_mul_le_exp_neg_sqrt_mul` (`ε ≥ 0`, `m ≤ 1`): `√n m ≤ √n ≤ n`.
- `decayFactor_mul_nonneg`; `decayFactor_mul_le` (`|w| ≤ r ≤ 1`):
  `h(|z|)h(|w|) ≤ 1 · h(r)` by `decayFactor_le_one` and monotonicity.
- `norm_corrKernel_ginibre_le_offdiag_of_norm_le_one`: case `|z| ≤ 1` of §1 (here
  `|z||w| ≤ r ≤ 1`; `min(1-r, |z-w|) ≤ 1 - r ≤ 1`; `e^{-n(Q-Q̌)/2} = 1`).
- `norm_corrKernel_ginibre_le_offdiag_of_one_lt`: `|z - w| ≥ |z| - |w| > 1 - r`, so
  `min = 1 - r`; it suffices to bound by `n X e^{-n(Q-Q̌)/2}` with
  `X = e^{-ε√n min(1-r,|z-w|)}` (the coefficient `e^{ε²/2} + 1 ≥ 1`). Sub-case `|z||w| ≤ 1`:
  `norm_corrKernel_ginibre_le_exp`, then in the exponent
  `n(|z|-|w|)² ≥ n(Q-Q̌)(z) + n(1-r)²` (`sq_sub_one_sub_log_add_sq_le`,
  `(1-r)² ≤ (1-|w|)²`), and `(e^{-(1-r)²/2})ⁿ ≤ qⁿ ≤ X`. Sub-case `|z||w| ≥ 1`:
  `norm_corrKernel_ginibre_le_of_one_le`, `decayFactor_pow_of_one_lt`,
  `h(|w|)ⁿ ≤ h(r)ⁿ ≤ qⁿ ≤ X`.
- `ginibre_firstOrder`: `r` from `exists_radius_of_isCompact`, `ε = 1 - r`, `V = univ`,
  `Q₂ = ginibreQ₂`, `C` with `n² h(r)ⁿ ≤ C` (`exists_natCast_pow_mul_pow_le 2`), `n₀ = 1`. For
  `w ∈ L`, `|z - w| < 1 - r`: `|z| ≤ 1`, so `|z||w| ≤ 1`, and
  `|𝒦_n - 𝒦¹_n| · n ≤ n² h(r)ⁿ ≤ C` (`le_div_iff₀`).
- `ginibre_offdiag_le`: `q = max(h(r), e^{-(1-r)²/2}) < 1` (`Real.exp_lt_one_iff`),
  `ε` from `exists_pow_le_exp_neg`, `C = e^{ε²/2} + 1`, `d = 1 - r`, `n₀ = 0`; split on
  `|z| ≤ 1`.
- `ginibre_kernelEstimates` ★: `⟨ginibre_firstOrder, ginibre_offdiag_le⟩`.
- `abs_norm_corrKernel_ginibre_self_div_sub_one_le` (`|z| ≤ 1`): `n = 0`: both sides `1`
  (`x/0 = 0`). `n ≥ 1`: `|𝒦_n(z,z)|/n = g := e^{-n|z|²} e_{n-1}(n|z|²) ∈ [0, 1]`
  (`mul_div_cancel_left₀`, `truncExp_le_exp`), and
  `1 - g = e^{-n|z|²}(e^{n|z|²} - e_{n-1}(n|z|²)) ≤ (h(|z|)²)ⁿ = h(|z|)^{2n}` by (T) with
  `a = b = |z|`. (This is (16) for Ginibre with an exponentially small error, and gives
  `𝒦_n(z,z) ≥ n/2` when `n(1-|z|²)²` is large — used for the counterexample to Lemma 1.4.)

## 5. Lean statements (verbatim from the files)

```lean

-- ===== CountingStatistics/Ginibre/TruncExp.lean
/-- The truncated exponential `e_{n-1}(u) = ∑_{j<n} u^j / j!`. -/
def truncExp {𝕜 : Type*} [Field 𝕜] (n : ℕ) (u : 𝕜) : 𝕜 :=
  ∑ j ∈ range n, u ^ j / (j.factorial : 𝕜)

/-- `e_{-1} = 0` (empty sum). -/
lemma truncExp_zero_left {𝕜 : Type*} [Field 𝕜] (u : 𝕜) : truncExp 0 u = 0

/-- `e_{n-1}` commutes with the inclusion `ℝ → ℂ`. -/
lemma ofReal_truncExp (n : ℕ) (x : ℝ) : ((truncExp n x : ℝ) : ℂ) = truncExp n (x : ℂ)

/-- `e_{n-1}(x) ≥ 0` for `x ≥ 0`. -/
lemma truncExp_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ truncExp n x

/-- `e_{n-1}(x) ≥ 1` for `x ≥ 0` and `n ≥ 1` (the term `j = 0`). -/
lemma one_le_truncExp {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ truncExp n x

/-- `e_{n-1}(x) ≤ e^x` for `x ≥ 0`. -/
lemma truncExp_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : truncExp n x ≤ Real.exp x

/-- `|e_{n-1}(u)| ≤ e_{n-1}(|u|)`. -/
lemma norm_truncExp_le (n : ℕ) (u : ℂ) : ‖truncExp n u‖ ≤ truncExp n ‖u‖

/-- `|e^u - e_{n-1}(u)| ≤ e^{|u|} - e_{n-1}(|u|)`. -/
lemma norm_exp_sub_truncExp_le (n : ℕ) (u : ℂ) :
    ‖Complex.exp u - truncExp n u‖ ≤ Real.exp ‖u‖ - truncExp n ‖u‖

/-- Tail bound: `e^{ns} - e_{n-1}(ns) ≤ eⁿ sⁿ` for `0 ≤ s ≤ 1`. -/
lemma exp_sub_truncExp_le (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (n * s) - truncExp n ((n : ℝ) * s) ≤ Real.exp n * s ^ n

/-- Head bound: `e_{n-1}(ns) ≤ eⁿ s^{n-1}` for `s ≥ 1`. -/
lemma truncExp_le_of_one_le (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    truncExp n ((n : ℝ) * s) ≤ Real.exp n * s ^ (n - 1)

/-- The decay factor `h(x) = x e^{(1-x²)/2}`.  For `|z| > 1`,
`h(|z|)ⁿ = e^{-n(|z|² - 1 - log |z|²)/2} = e^{-n(Q - Q̌)(z)/2}` for the Ginibre potential. -/
noncomputable def decayFactor (x : ℝ) : ℝ := x * Real.exp ((1 - x ^ 2) / 2)

/-- `h(x) ≥ 0` for `x ≥ 0`. -/
lemma decayFactor_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ decayFactor x

/-- `h(x) ≤ 1` (from `x² ≤ e^{x² - 1}`). -/
lemma decayFactor_le_one (x : ℝ) : decayFactor x ≤ 1

/-- `h(x) < 1` for `0 ≤ x < 1`. -/
lemma decayFactor_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : decayFactor x < 1

/-- `h` is increasing on `[0, 1]`. -/
lemma decayFactor_le_decayFactor {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    decayFactor x ≤ decayFactor y

/-- `e^{-n(a²+b²)/2} eⁿ (ab)ⁿ = (h(a) h(b))ⁿ`. -/
lemma exp_mul_exp_mul_pow_eq (n : ℕ) (a b : ℝ) :
    Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) * (Real.exp n * (a * b) ^ n) =
      (decayFactor a * decayFactor b) ^ n

/-- `e^{-n(a²+b²)/2} (e^{nab} - e_{n-1}(nab)) ≤ (h(a)h(b))ⁿ` for `a, b ≥ 0`, `ab ≤ 1`. -/
lemma exp_mul_exp_sub_truncExp_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b ≤ 1) :
    Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) *
        (Real.exp (n * (a * b)) - truncExp n ((n : ℝ) * (a * b))) ≤
      (decayFactor a * decayFactor b) ^ n

/-- `e^{-n(a²+b²)/2} e_{n-1}(nab) ≤ (h(a)h(b))ⁿ` for `ab ≥ 1`. -/
lemma exp_mul_truncExp_le_of_one_le (n : ℕ) {a b : ℝ} (hab : 1 ≤ a * b) :
    Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) * truncExp n ((n : ℝ) * (a * b)) ≤
      (decayFactor a * decayFactor b) ^ n

/-- `n^k qⁿ` is bounded for `0 ≤ q < 1`. -/
lemma exists_natCast_pow_mul_pow_le (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) ^ k * q ^ n ≤ C

/-- `qⁿ ≤ e^{-εn}` for some `ε > 0`, if `0 ≤ q < 1`. -/
lemma exists_pow_le_exp_neg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, q ^ n ≤ Real.exp (-(ε * n))

/-- `e^{-nt²/2} ≤ e^{ε²/2} e^{-ε√n t}` (complete the square). -/
lemma exp_neg_sq_le (n : ℕ) (ε t : ℝ) :
    Real.exp (-(n * t ^ 2) / 2) ≤ Real.exp (ε ^ 2 / 2) * Real.exp (-(ε * √n * t))


-- ===== CountingStatistics/Ginibre/Basic.lean
/-- `p_j(z) = √(n^{j+1}/j!) z^j`. -/
lemma eval_ginibrePoly (n j : ℕ) (z : ℂ) :
    (ginibrePoly n j).eval z = ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) * z ^ j

/-- The normalising constants are positive for `n ≥ 1`. -/
lemma sqrt_ginibreCoeff_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    0 < √((n : ℝ) ^ (j + 1) / j.factorial)

/-- `p_j` has degree `j` (for `n ≥ 1`). -/
lemma natDegree_ginibrePoly {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : (ginibrePoly n j).natDegree = j

/-- The leading coefficient of `p_j` is `√(n^{j+1}/j!)`. -/
lemma leadingCoeff_ginibrePoly (n j : ℕ) :
    (ginibrePoly n j).leadingCoeff = ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ)

/-- Rotation invariance of Lebesgue measure: `∫ f(az) dx dy = ∫ f(z) dx dy` for `|a| = 1`. -/
lemma integral_comp_mul_left_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) {a : ℂ} (ha : ‖a‖ = 1) :
    ∫ z, f (a * z) = ∫ z, f z

/-- The Gaussian moments `z^j conj(z)^k e^{-b|z|²}` are integrable for `b > 0`. -/
lemma integrable_pow_mul_conj_pow_mul_exp (j k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun z : ℂ => z ^ j * conj z ^ k * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ)

/-- `∫ |z|^{2j} e^{-b|z|²} dx dy = π j! / b^{j+1}`. -/
lemma integral_pow_mul_conj_pow_mul_exp_self (j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, z ^ j * conj z ^ j * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) =
      ((π * j.factorial / b ^ (j + 1) : ℝ) : ℂ)

/-- Angular orthogonality: `∫ z^j conj(z)^k e^{-b|z|²} dx dy = 0` for `j ≠ k` (rotation by
`a = e^{iπ/(j-k)}` multiplies the integral by `a^j conj(a)^k = -1`). -/
lemma integral_pow_mul_conj_pow_mul_exp_of_ne {j k : ℕ} (hjk : j ≠ k) (b : ℝ) :
    ∫ z : ℂ, z ^ j * conj z ^ k * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) = 0

/-- The integrand of the orthonormality relations of the Ginibre polynomials. -/
lemma ginibre_integrand_eq (n j k : ℕ) (z : ℂ) :
    (ginibrePoly n j).eval z * conj ((ginibrePoly n k).eval z) * (weight ginibreQ n z : ℂ) =
      ((√((n : ℝ) ^ (j + 1) / j.factorial) * √((n : ℝ) ^ (k + 1) / k.factorial) : ℝ) : ℂ) *
        (z ^ j * conj z ^ k * (Real.exp (-((n : ℝ) * ‖z‖ ^ 2)) : ℂ))

/-- The Ginibre polynomials `p_j(z) = √(n^{j+1}/j!) z^j`, `j < n`, are orthonormal for
`e^{-n|z|²} dA(z)` (p. 3; for the Ginibre ensemble, p. 4). -/
theorem ginibre_isOrthonormalPolys (n : ℕ) : IsOrthonormalPolys ginibreQ n (ginibrePoly n)

/-- The Ginibre correlation kernel: `𝒦_n(z,w) = n e^{-n(|z|²+|w|²)/2} ∑_{j<n} (n z w̄)^j / j!`. -/
theorem corrKernel_ginibre (n : ℕ) (z w : ℂ) :
    corrKernel ginibreQ n (ginibrePoly n) z w =
      (n : ℂ) * (Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) : ℂ) *
        ∑ j ∈ Finset.range n, ((n : ℂ) * z * conj w) ^ j / (j.factorial : ℂ)

/-- `|𝒦_n(z,w)| = n e^{-n(|z|²+|w|²)/2} |e_{n-1}(n z w̄)|`. -/
lemma norm_corrKernel_ginibre (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ =
      n * Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) * ‖truncExp n ((n : ℂ) * z * conj w)‖

/-- The diagonal: `𝒦_n(z,z) = n e^{-n|z|²} e_{n-1}(n|z|²)`. -/
lemma corrKernel_ginibre_self (n : ℕ) (z : ℂ) :
    corrKernel ginibreQ n (ginibrePoly n) z z =
      ((n * Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2) : ℝ) : ℂ)

/-- `|𝒦_n(z,z)| = n e^{-n|z|²} e_{n-1}(n|z|²)`. -/
lemma norm_corrKernel_ginibre_self (n : ℕ) (z : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z z‖ =
      n * Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2)

/-- `|𝒦_n(z,w)| ≤ n e^{-n(|z|-|w|)²/2}`. -/
lemma norm_corrKernel_ginibre_le_exp (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      n * Real.exp (-(n * (‖z‖ - ‖w‖) ^ 2) / 2)

/-- `|𝒦_n(z,w)| ≤ n` for the Ginibre kernel (in particular (18) holds with `C = 1`). -/
theorem norm_corrKernel_ginibre_le (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤ n

/-- `|z|²` is continuous. -/
lemma continuous_ginibreQ : Continuous ginibreQ

/-- `|z|²` is smooth. -/
lemma contDiff_ginibreQ {k : WithTop ℕ∞} : ContDiff ℝ k ginibreQ

/-- `|z|² = (Re z)² + (Im z)²` is real analytic on `ℂ`. -/
lemma analyticOnNhd_ginibreQ : AnalyticOnNhd ℝ ginibreQ univ

/-- The quarter Laplacian of `|z|²` is `1` (`Δ|z|² = 4` for Mathlib's Laplacian). -/
theorem qLap_ginibreQ (z : ℂ) : qLap ginibreQ z = 1

/-- `2 log x ≤ x` for `x ≥ 0` (`log x ≤ x/2 - 1 + log 2` and `log 2 < 1`). -/
lemma two_mul_log_le_self {x : ℝ} (hx : 0 ≤ x) : 2 * Real.log x ≤ x

/-- `Q̌ ≤ Q` for the Ginibre potential (`1 + log t ≤ t`). -/
lemma ginibreQc_le (z : ℂ) : ginibreQc z ≤ ginibreQ z

/-- `Q̌(z) ≤ log |z|² + 1` for `|z| ≥ 1`. -/
lemma ginibreQc_le_log_add_one {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ginibreQc z ≤ Real.log (‖z‖ ^ 2) + 1

/-- The Ginibre potential satisfies the hypotheses of Theorem 1.1 with `U = 𝔻` and
`Q̌ = CS.ginibreQc` (growth (2) with `η = 1`, `R = 0`). -/
theorem ginibre_bulkPotential : BulkPotential ginibreQ ginibreQc (ball 0 1)


-- ===== CountingStatistics/Ginibre/Estimates.lean
/-- The polarization `Q(z, w) = z w` of the Ginibre potential: `Q(z, z̄) = |z|²`. -/
def ginibreQ₂ (p : ℂ × ℂ) : ℂ := p.1 * p.2

/-- `(z, w) ↦ z w` is complex analytic on `ℂ²`. -/
lemma analyticOnNhd_ginibreQ₂ : AnalyticOnNhd ℂ ginibreQ₂ univ

/-- `Q(z, z̄) = |z|²`. -/
lemma ginibreQ₂_conj (z : ℂ) : ginibreQ₂ (z, conj z) = ginibreQ z

/-- `B₀ = ∂_z ∂_w (z w) = 1`. -/
lemma polB0_ginibreQ₂ : polB0 ginibreQ₂ = fun _ _ => 1

/-- `B₁ = ½ ∂_z ∂_w log 1 = 0`. -/
lemma polB1_ginibreQ₂ : polB1 ginibreQ₂ = fun _ _ => 0

/-- `𝒦¹_n(z,w) = n e^{-n(|z|²+|w|²)/2} e^{n z w̄}` for the Ginibre potential. -/
lemma firstOrderKernel_ginibre (n : ℕ) (z w : ℂ) :
    firstOrderKernel ginibreQ ginibreQ₂ n z w =
      (n : ℂ) * (Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) : ℂ) * cexp ((n : ℂ) * z * conj w)

/-- `|𝒦¹_n(z,w)| = n e^{-n|z-w|²/2}`. -/
lemma norm_firstOrderKernel_ginibre (n : ℕ) (z w : ℂ) :
    ‖firstOrderKernel ginibreQ ginibreQ₂ n z w‖ = n * Real.exp (-(n * ‖z - w‖ ^ 2) / 2)

/-- (14) for Ginibre, pointwise: `|𝒦_n(z,w) - 𝒦¹_n(z,w)| ≤ n (h(|z|) h(|w|))ⁿ` if
`|z||w| ≤ 1`. -/
lemma norm_corrKernel_ginibre_sub_firstOrder_le (n : ℕ) {z w : ℂ} (hzw : ‖z‖ * ‖w‖ ≤ 1) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w - firstOrderKernel ginibreQ ginibreQ₂ n z w‖ ≤
      n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n

/-- `|𝒦_n(z,w)| ≤ n e^{-n|z-w|²/2} + n (h(|z|)h(|w|))ⁿ` if `|z||w| ≤ 1`. -/
lemma norm_corrKernel_ginibre_le_add (n : ℕ) {z w : ℂ} (hzw : ‖z‖ * ‖w‖ ≤ 1) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      n * Real.exp (-(n * ‖z - w‖ ^ 2) / 2) + n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n

/-- `|𝒦_n(z,w)| ≤ n (h(|z|)h(|w|))ⁿ` if `|z||w| ≥ 1`. -/
lemma norm_corrKernel_ginibre_le_of_one_le (n : ℕ) {z w : ℂ} (hzw : 1 ≤ ‖z‖ * ‖w‖) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤ n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n

/-- `Q = Q̌` on the closed unit disc. -/
lemma ginibreQ_sub_ginibreQc_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ginibreQ z - ginibreQc z = 0

/-- `h(|z|)ⁿ = e^{-n(Q - Q̌)(z)/2}` for `|z| > 1`. -/
lemma decayFactor_pow_of_one_lt (n : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    decayFactor ‖z‖ ^ n = Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2)

/-- `(x² - 1 - log x²) + (1 - y)² ≤ (x - y)²` for `x ≥ 1`, `xy ≤ 1`
(equivalently `y (x - 1) ≤ log x`, from `log x ≥ 1 - 1/x`). -/
lemma sq_sub_one_sub_log_add_sq_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x * y ≤ 1) :
    x ^ 2 - 1 - Real.log (x ^ 2) + (1 - y) ^ 2 ≤ (x - y) ^ 2

/-- A compact subset of the open unit disc lies in a smaller disc. -/
lemma exists_radius_of_isCompact {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w ∈ L, ‖w‖ < r

/-- `√n ≤ n` for natural numbers. -/
lemma sqrt_natCast_le (n : ℕ) : √(n : ℝ) ≤ n

/-- `e^{-εn} ≤ e^{-ε√n m}` for `ε ≥ 0` and `m ≤ 1`. -/
lemma exp_neg_mul_le_exp_neg_sqrt_mul (n : ℕ) {ε m : ℝ} (hε : 0 ≤ ε) (hm : m ≤ 1) :
    Real.exp (-(ε * n)) ≤ Real.exp (-(ε * √n * m))

/-- `0 ≤ h(|z|) h(|w|)`. -/
lemma decayFactor_mul_nonneg (z w : ℂ) : 0 ≤ decayFactor ‖z‖ * decayFactor ‖w‖

/-- `h(|z|) h(|w|) ≤ h(r)` if `|w| ≤ r ≤ 1`. -/
lemma decayFactor_mul_le {r : ℝ} (hr : r ≤ 1) (z : ℂ) {w : ℂ} (hw : ‖w‖ ≤ r) :
    decayFactor ‖z‖ * decayFactor ‖w‖ ≤ decayFactor r

/-- (17) for Ginibre, `|z| ≤ 1`: with `‖w‖ ≤ r ≤ 1`, `d = 1 - r` and `h(r)ⁿ ≤ e^{-εn}`. -/
lemma norm_corrKernel_ginibre_le_offdiag_of_norm_le_one {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hε : 0 ≤ ε) (hq : ∀ n : ℕ, decayFactor r ^ n ≤ Real.exp (-(ε * n))) (n : ℕ) {z w : ℂ}
    (hw : ‖w‖ ≤ r) (hz : ‖z‖ ≤ 1) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      (Real.exp (ε ^ 2 / 2) + 1) * n * Real.exp (-(ε * √n * min (1 - r) ‖z - w‖)) *
        Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2)

/-- (17) for Ginibre, `|z| > 1`: with `‖w‖ ≤ r < 1`, `d = 1 - r`, and
`max(h(r), e^{-(1-r)²/2})ⁿ ≤ e^{-εn}`. -/
lemma norm_corrKernel_ginibre_le_offdiag_of_one_lt {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hε : 0 ≤ ε)
    (hq : ∀ n : ℕ, max (decayFactor r) (Real.exp (-((1 - r) ^ 2 / 2))) ^ n ≤
      Real.exp (-(ε * n))) (n : ℕ) {z w : ℂ} (hw : ‖w‖ ≤ r) (hz : 1 < ‖z‖) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      (Real.exp (ε ^ 2 / 2) + 1) * n * Real.exp (-(ε * √n * min (1 - r) ‖z - w‖)) *
        Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2)

/-- (14)–(15) for the Ginibre ensemble, with `Q₂(z,w) = z w`, `V = ℂ²`, `ε = 1 - r`. -/
lemma ginibre_firstOrder {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ V : Set (ℂ × ℂ), IsOpen V ∧ ∃ Q₂ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ Q₂ V ∧
        (∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε →
          (z, conj w) ∈ V ∧ (z, conj z) ∈ V ∧ Q₂ (z, conj z) = ginibreQ z) ∧
        ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε →
          ‖corrKernel ginibreQ n (ginibrePoly n) z w - firstOrderKernel ginibreQ Q₂ n z w‖ ≤
            C / n

/-- (17) for the Ginibre ensemble, with `d = 1 - r` and `ε` from `exists_pow_le_exp_neg`. -/
lemma ginibre_offdiag_le {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) :
    ∃ C ε d : ℝ, 0 < ε ∧ 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ,
      ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
        C * n * Real.exp (-(ε * √n * min d ‖z - w‖)) *
          Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2)

/-- The Ginibre kernels satisfy the kernel estimates (14)–(15) and (17) on `U = 𝔻`, with
`Q̌ = CS.ginibreQc`: the hypotheses of Theorem 1.1 are not vacuous. -/
theorem ginibre_kernelEstimates :
    KernelEstimates ginibreQ ginibreQc (ball 0 1)
      (fun n => corrKernel ginibreQ n (ginibrePoly n))

/-- `|𝒦_n(z,z)/n - 1| ≤ h(|z|)^{2n}` for `|z| ≤ 1` (for `n = 0` both sides are `1`). -/
lemma abs_norm_corrKernel_ginibre_self_div_sub_one_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |‖corrKernel ginibreQ n (ginibrePoly n) z z‖ / n - 1| ≤ decayFactor ‖z‖ ^ (2 * n)
```

## 6. NOTEBOOK candidates (pp. 3–4, 10–12)

Numbers refer to the consolidated `NOTEBOOK.md` (N-01..N-25).

- **C1 = N-12 (p. 12, (21); confirms it, with an explicit polynomial example).** The second line of (21) replaces
  `n²|B₀(w, z̄)|²` by `n² ΔQ(w)²`, dropping a relative error of order `|z - w|`, which is not
  `O(n|z-w|³) + O(1/n)` when `1/n ≪ |z - w| ≪ n^{-1/2}`. Explicit example:
  `Q(z) = |z|² + |z|⁴/2`, polarization `Q(z,w) = zw + z²w²/2`, `B₀(z,w) = 1 + 2zw`,
  `ΔQ(w) = 1 + 2|w|²`; for `z = w + h`,
  `|B₀(z, w̄)|² = ΔQ(w)² + 4 ΔQ(w) Re(h w̄) + 4|h|²|w|²`, a relative error
  `4 Re(h w̄)/ΔQ(w)` of exact order `|h|` (for `w ≠ 0`, `h ∥ w`). For Ginibre (`B₀ ≡ 1`, `Q`
  exactly quadratic) there is no such term and (21) holds with an exponentially small error.
- **C2 = N-19 (pp. 11–12, (18)).** "One immediate consequence of (17) is that `𝒦_n(z,z) ≤ Cn`
  uniformly for `z ∈ ℂ`." (17) is stated for `w ∈ K` (a compact subset of `S̊_Q`) and
  `z ∈ ℂ`; putting `z = w` gives (18) only for `z ∈ K`. The global bound is true (e.g. from the
  standard estimate `𝒦_n(z,z) ≤ Cn e^{-n(Q - Q̌)(z)}` of [AHM]) but is not a consequence of
  (17) as stated. Correction: "uniformly for `z` in compact subsets of `S̊_Q`" (all that
  Section 5 uses), or cite the global estimate. For Ginibre, (18) holds on `ℂ` with `C = 1`
  (`norm_corrKernel_ginibre_le`).
- **C3 (new, C; p. 10, (14), clarification).** "uniformly for `|z - w| < ε`" should read "uniformly
  for `w ∈ K` and `|z - w| < ε`" (as formalized in `KernelEstimates.firstOrder`). For
  Ginibre the error in (14) is `O(n e^{-cn})`, not only `O(1/n)`.
- **C4 (new, remark; p. 11, (17); no change).** The `min(d_K, |z - w|)` in (17) is essential: for
  Ginibre, fixed `n ≥ 1`, `w` fixed and `|z| → ∞`, `|𝒦_n(z,w)| / (n e^{-n(Q-Q̌)(z)/2})` decays
  only polynomially in `|z|` (like `|z|^{-1}` if `w ≠ 0`, since
  `e_{n-1}(n z w̄) ~ (n z w̄)^{n-1}/(n-1)!`, and like `|z|^{-n}` if `w = 0`), because
  `e^{-n(Q-Q̌)(z)/2} = e^{n/2} |z|ⁿ e^{-n|z|²/2}`; so the bound with `e^{-ε√n|z-w|}` in place
  of `e^{-ε√n min(d_K,|z-w|)}` fails.
- **C5 (p. 11, obstacle function; verified, no change).** For Ginibre `Q̌ = |z|²` on `D̄` and
  `1 + log|z|²` outside, `σ_Q = 𝟙_D dA` (mass `1` for `dA = dx dy/π`),
  `U_Q = (1 - |z|²)/2` on `D̄` and `-log|z|` outside; `Q̌ + 2U_Q = c_Q` holds with `c_Q = 1`.
  The paper's "`Q̌(z) = log|z|² + O(1)`" in the definition of the obstacle problem is usually
  stated with `≤` (the class of competitors); the maximal element then satisfies `=`. The Lean
  hypothesis (`obstacle_growth`) uses the weaker `≤`.
- **C6 (p. 3, limit of `𝒦_n(z,z)/n`; verified).** For Ginibre
  `𝒦_n(z,z)/n = P(Poisson(n|z|²) < n)` tends to `1`, `1/2`, `0` for `|z| < 1`, `= 1`, `> 1`,
  as printed.
- **C7 = N-24 (p. 3, orthogonality "`j, k = 0, 1, …`").** See M01, NOTEBOOK candidate C1: only
  `j, k < n` make sense in general (moments may diverge) and are used.

## 7. Requests

- **R1 (coordinator, README §4; still open after 784a14e).** Commit 93b0cce dropped `ginibre_kernelEstimates` from the
  M07 block of README §4, although `Ginibre.lean` keeps it, the README table (§1) lists it, and
  it is ★ (used by M07b). Please restore it. README §4 also contains stray `:= sorry` after
  `prop51_printed_false` and `ginibre_isOrthonormalPolys`.
- **R2 (coordinator, file split).** The pinned M07 statements live in `Ginibre/Basic.lean`
  (`ginibre_isOrthonormalPolys`, `corrKernel_ginibre`, `norm_corrKernel_ginibre_le`,
  `qLap_ginibreQ`, `ginibre_bulkPotential`) and `Ginibre/Estimates.lean`
  (`ginibre_kernelEstimates`); `Ginibre.lean` only imports them
  (`scripts/check_statements.py` accepts moved declarations).
- **R3 (M07b `GinibreBulk.lean`).** To apply `theorem11`: `ginibre_bulkPotential`,
  `ginibre_isOrthonormalPolys`, `ginibre_kernelEstimates`; the weight
  `fun z => √(qLap ginibreQ z)` equals `fun _ => 1` by `funext` + `qLap_ginibreQ` +
  `Real.sqrt_one`; `continuous_ginibreQ` for `numberVariance_eq_kernelVariance`.
- **R4 (M11 `Printed.lean`).** For the counterexamples: `|𝒦_n(z,z)|/n ≥ 1 - h(|z|)^{2n}` for
  `|z| ≤ 1` (`abs_norm_corrKernel_ginibre_self_div_sub_one_le`; with `|z|² = 1 - t`,
  `h(|z|)^{2n} = ((1-t) e^{t})ⁿ ≤ e^{-nt²/2}`); `norm_corrKernel_ginibre` and the `truncExp`
  bounds for `|z| = 1`.
