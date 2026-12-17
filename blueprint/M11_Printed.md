# M11 `Printed.lean` — printed statements that are false; the integral of Lemma 6.3

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** The instance `isAddHaarMeasure_dA`
> moved from `Printed.lean` to `Kernel.lean`, with the rest of the `dA` API (F5 done), and
> `tendsto_log_pow_div_sqrt` from `RiemannSum.lean` to `Asymptotics.lean`.

**Paper:** Lemma 1.3, (13), p. 8; Lemma 1.4, p. 9 (proof p. 20–21); Theorem 1.2, p. 7; proof of
Lemma 6.3, p. 32–33. NOTEBOOK: N-05, N-17 (Lemma 1.3), N-07, N-18 (Lemma 1.4), N-08 (Theorem 1.2),
N-10 (Lemma 6.3).
**Depends on:**
- M00 `Defs`: `corrKernel`, `ginibreQ`, `ginibrePoly`, `erfc`, `edgeProfile`, `dA`, `weight`,
  `jointDensity`, `eigenvalueLaw`, `linearStatistic`, `numberVariance`;
- M07 `Ginibre`: `corrKernel_ginibre`, `norm_corrKernel_ginibre_le`;
- M08 `Erfc`: `re_erfc_mul_I`;
- M09 `EdgeIntegrals`: `edgeProfile_zero`;
- M10 `RiemannSum`: `tendsto_log_pow_div_sqrt`.
**Provides:** ★ `lemma13_printed_false`, ★ `lemma14_printed_false`, ★ `lemma63_integral`,
★ `theorem12_printed_false`; also `instance isAddHaarMeasure_dA`, `evariance_map_of_measurable`,
`numberVariance_dilate` (possibly useful elsewhere).

**Status of the scaffold.** Already proved (modulo the pinned results of M07, M08, M09, M10 that
they use): `log_conj_exp_neg_mul_I`, `one_le_norm_erfc_mul_I`, `lemma13_X_ge`,
**`lemma13_printed_false`**, **`lemma14_printed_false`** (from `lemma14_lhs_ge`,
`lemma14_rhs_le`), `lemma63_integrand_eq`, `lemma63G_periodic`, `integral_lemma63G_sub`,
**`lemma63_integral`** (from `integral_lemma63G`), and the whole Theorem 1.2 section
(`isAddHaarMeasure_dA`, `jointDensity_smul`, `map_smul_withDensity_jointDensity`,
`eigenvalueLaw_smul`, `evariance_map_of_measurable`, `linearStatistic_closedBall_smul`,
`numberVariance_dilate`, **`theorem12_printed_false`**). Left as `sorry` (proofs below):
`corrKernel_ginibre_ofReal`, `exp_sub_sum_range_le`, `one_sub_exp_le_poisson`, `lemma14_lhs_ge`,
`lemma14_rhs_le`, `abs_arg_exp_mul_I`, `norm_exp_mul_I_sub_one_sq`, `lemma63G_of_le`,
`lemma63G_of_lt`, `hasDerivAt_neg_half_cot_half`, `integral_inv_four_sin_sq`, `integral_lemma63G`.

**Coercion warning (important for implementers).** Inside `ℂ`, write real quantities as
`((x : ℝ) : ℂ)`. A hypothesis stated with a bare `↑(-τ)` (target type left to unification)
elaborated to a different term and made the application `H n hn₀ 1 (cexp (↑(-τ) * I)) … hw …`
time out (`whnf`, 200000 heartbeats). With `((-τ : ℝ) : ℂ)` it is instantaneous.

## 1. Lemma 1.3 (N-05, N-17)

**Ginibre data.** `Q = |z|²`, `S_Q = D̄`, `ΔQ = 1` (quarter Laplacian), `φ = id`, `|φ'| = 1`,
`n⃗(z₀) = z₀`. The printed (13) becomes, for `|z₀| = |w₀| = 1`:
`|𝒦_n(z₀ + z₀ξ/√n, w₀ + w₀η/√n)|/n = (½ + O(log³n/√n)) · X`,
`X = |exp(-½|ξ-η|² - n L²/2)| · |erfc((ξ+η̄)/√2 + √n L/√2)|`, `L = log(z₀ w̄₀)` (principal branch).
The pinned statement fixes the constants of the `O`'s: `|z₀ - w₀| ≤ √(log n/n)`,
`|ξ|, |η| ≤ √(log n)`.

**Counterexample.** `z₀ = 1`, `w₀ = e^{-iτ}`, `τ = √(log n/n)`, `ξ = η = 0`. Then `L = iτ`,
`-nL²/2 = nτ²/2 = (log n)/2`, the `erfc` argument is `i√(log n/2)`, and
`X = e^{(log n)/2} |erfc(i√(log n/2))| ≥ e^{(log n)/2} · Re erfc(i y) = √n ≥ 1 + (log n)/2`,
while `|𝒦_n|/n ≤ 1`. So `|k - X/2| ≥ X/2 - 1`, which exceeds `(C log³n/√n) X` once
`C log³n/√n ≤ 1/4` and `X > 4`.

### 1.1 `log_conj_exp_neg_mul_I` (proved)
`log(conj(e^{-iτ})) = iτ` for `τ ∈ (-π, π]`: `← Complex.exp_conj`, `conj(↑(-τ) * I) = ↑τ * I`
(`Complex.conj_ofReal`, `Complex.conj_I`), `Complex.log_exp` (`im = τ`).

### 1.2 `one_le_norm_erfc_mul_I` (proved)
`1 ≤ |erfc(y i)|`: `Complex.abs_re_le_norm` and `re_erfc_mul_I` (M08).

### 1.3 `lemma13_X_ge` (proved)
Stated in the exact shape produced by specializing the pinned statement at `ξ = η = 0`. Proof:
`τ ≤ 1 < π` (`log n/n ≤ 1` by `Real.log_le_sub_one_of_pos`), rewrite `L = iτ`; `n τ² = log n`
(`Real.sq_sqrt`, `field_simp`); the exponent is `↑(nτ²/2)` (`simp only [sub_self, norm_zero,
Complex.ofReal_zero, mul_pow, Complex.I_sq, …]; ring`); `Complex.norm_exp_ofReal`;
`Real.add_one_le_exp`.

### 1.4 `lemma13_printed_false` (proved)
Filter choice of `n`: `n₀ ≤ n`, `6 < log n`, `|C| · (log³n/√n) < 1/4`
(`tendsto_log_pow_div_sqrt 3`). Check the hypotheses of the pinned statement at `z₀ = 1`,
`w₀ = cexp(((-τ : ℝ) : ℂ) * I)`: `‖w₀‖ = 1` (`Complex.norm_exp_ofReal_mul_I`),
`‖1 - w₀‖ ≤ τ` (`norm_sub_rev`, `mul_comm`, `Real.norm_exp_I_mul_ofReal_sub_one_le`),
`‖0‖ ≤ √(log n)`. Then `generalize` the kernel term (`k ∈ [0,1]` by
`norm_corrKernel_ginibre_le`) and `X` (`≥ 1 + log n/2 > 4`), and `nlinarith`.

## 2. Lemma 1.4 (N-07)

**Ginibre data.** `𝒮(z, w) = (1/2π) √φ'(z) √φ'(w)‾ /(φ(z)φ(w)‾ - 1) = 1/(2π(z w̄ - 1))` (continued
inside the disc). The pinned statement fixes `|ξ|, |η| ≤ 2√(log n)`.

**Counterexample.** `z₀ = w₀ = 1`, `ξ = η = -2√(log n)` (real), so
`z = w = s := 1 - 2√(log n)/√n ∈ [0, 1)`. Left side: `𝒦_n(s,s)/√n ≥ √n/2` (Poisson). Right side:
`C · (1/(2π))/(1 - s²) · e^{-8 log n} ≤ |C| √n/n`. Contradiction for `n > 2|C|`.

### 2.1 `corrKernel_ginibre_ofReal`
`𝒦_n(s, s) = ↑(n e^{-ns²} Σ_{j<n} (ns²)^j/j!)` for real `s`.
`rw [corrKernel_ginibre]`; `‖(s : ℂ)‖^2 = s^2` (`Complex.norm_real`, `Real.norm_eq_abs`,
`sq_abs`); `conj (s : ℂ) = s` (`Complex.conj_ofReal`); `-(n(s² + s²))/2 = -(n s²)`;
`(n s s)^j = ((n s² : ℝ) : ℂ)^j`; then `push_cast` (it distributes `↑` over `Σ`, `*`, `/`, `^`,
`Nat.factorial` casts) and `ring_nf`/`congr 1`. If `push_cast` normal forms differ, prove the
equality of the real and complex sums termwise with `Finset.sum_congr rfl` and
`Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast`.

### 2.2 `exp_sub_sum_range_le` (Chernoff bound)
For `0 ≤ x ≤ y`, `0 < y`: `e^x - Σ_{j<n} x^j/j! ≤ (x/y)^n e^y`.
1. `hs : HasSum (fun j => x ^ j / j.factorial) (Real.exp x)`:
   `rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x`.
2. For `N ≥ n`: `Σ_{j<N} x^j/j! = Σ_{j<n} + Σ_{j ∈ Ico n N}` (`Finset.sum_range_add_sum_Ico _ hN`).
   For `j ≥ n` write `j = n + k` (`Nat.exists_eq_add_of_le`):
   `x^{n+k} = x^n x^k ≤ x^n y^k = (x/y)^n y^{n+k}` (`pow_le_pow_left₀ hx hxy`, `div_pow`,
   `pow_add`, `field_simp`), so `x^j/j! ≤ (x/y)^n (y^j/j!)` (`div_le_div_of_nonneg_right`).
   Hence `Σ_{Ico n N} x^j/j! ≤ (x/y)^n Σ_{Ico n N} y^j/j! ≤ (x/y)^n Σ_{j<N} y^j/j! ≤ (x/y)^n e^y`
   (`Finset.sum_le_sum`, `Finset.mul_sum`, `Finset.sum_le_sum_of_subset_of_nonneg` with
   `Ico n N ⊆ range N` — e.g. `Finset.range_eq_Ico ▸ Finset.Ico_subset_Ico_left (Nat.zero_le n)` —
   and `Real.sum_le_exp_of_nonneg hy.le N`).
3. `le_of_tendsto' hs.tendsto_sum_nat`-style: `e^x ≤ Σ_{j<n} x^j/j! + (x/y)^n e^y` from
   `le_of_tendsto hs.tendsto_sum_nat (eventually_atTop.2 ⟨n, fun N hN => step2⟩)`; `linarith`.

### 2.3 `one_sub_exp_le_poisson`
For `0 ≤ s ≤ 1`: `1 - e^{-n(1-s)²} ≤ e^{-ns²} Σ_{j<n} (ns²)^j/j!`.
- `n = 0`: both sides are `0` (`simp`).
- `n ≥ 1`: `N = (n : ℝ) > 0`, `x = N s²`, `y = N`; `0 ≤ x ≤ y` (`s² ≤ 1`: `pow_le_one₀`).
  By 2.2: `e^x - P ≤ (s²)^n e^N` (`x/y = s²`, `mul_div_cancel_left₀`). Multiply by
  `e^{-x} > 0`: `1 - e^{-x}P ≤ e^{-x} (s²)^n e^N` (`Real.exp_neg`, `inv_mul_cancel₀`). Next
  `s ≤ e^{s-1}` (`Real.add_one_le_exp (s - 1)`), so `(s²)^n = (s^n)^2 ≤ (e^{s-1})^{2n} = e^{2N(s-1)}`
  (`pow_le_pow_left₀ hs0`, `← Real.exp_natCast_mul` / `Real.exp_nat_mul` (deprecated alias),
  `ring_nf`). Finally `e^{-Ns²} e^{2N(s-1)} e^N = e^{-N(1-s)²}` (`← Real.exp_add`, `ring_nf` in
  the exponent: `-Ns² + 2Ns - 2N + N = -N(1-s)²`). `linarith`.

### 2.4 `lemma14_lhs_ge`
Hypotheses `1 ≤ ℓ := log n`, `4ℓ ≤ N := n`. Then `N ≥ 4 > 0`, `√N > 0`.
1. `s := 1 - 2√ℓ/√N`. `0 ≤ s`: `2√ℓ ≤ √N` since `√(4ℓ) ≤ √N` (`Real.sqrt_le_sqrt`) and
   `√(4ℓ) = 2√ℓ` (`Real.sqrt_mul'`, `√4 = 2`); `s ≤ 1`.
2. The argument: `1 + 1 * ((-2√ℓ : ℝ) : ℂ)/√N = ((s : ℝ) : ℂ)` (`push_cast; ring`); `rw` it and
   `corrKernel_ginibre_ofReal`, `Complex.norm_real`, `Real.norm_eq_abs`, `abs_of_nonneg`
   (the real expression is `≥ 0`: `positivity`/`Finset.sum_nonneg`).
3. `N(1-s)² = N (2√ℓ/√N)² = 4ℓ` (`div_pow`, `Real.sq_sqrt`, `field_simp`); by 2.3,
   `e^{-Ns²} Σ ≥ 1 - e^{-4ℓ} ≥ 1 - e^{-4} ≥ 1/2` (`Real.exp_le_exp`, `ℓ ≥ 1`;
   `e^{-4} ≤ 1/2` from `5 ≤ 1 + 4 ≤ e^4`, `Real.add_one_le_exp`, `Real.exp_neg`).
   So `𝒦_n(s,s) ≥ N/2`.
4. `(N/2)/√N = √N/2` (`Real.mul_self_sqrt`, `field_simp`); `div_le_div_of_nonneg_right`.

### 2.5 `lemma14_rhs_le`
Same hypotheses, `s` as above, `0 ≤ s < 1` (`ℓ > 0`).
1. `(↑s) · conj(↑s) - 1 = ↑(s² - 1)` (`Complex.conj_ofReal`, `push_cast`, `ring`); rewrite the
   argument as in 2.4.
2. `‖(1/(2π) : ℂ) / ↑(s² - 1)‖ = (1/(2π))/(1 - s²)` (`norm_div`, `norm_one`, `norm_mul`,
   `Complex.norm_real`, `RCLike.norm_ofNat`, `abs_of_pos Real.pi_pos`, `abs_of_neg`/`abs_sub_comm`).
3. `1 - s² = (1 - s)(1 + s) ≥ 1 - s = 2√ℓ/√N ≥ 2/√N` (`√ℓ ≥ 1` from `ℓ ≥ 1`), hence
   `(1/(2π))/(1 - s²) ≤ (1/(2π)) · √N/2 ≤ √N` (`1/(2π) ≤ 1` as `π > 3`).
4. `((-2√ℓ : ℝ) : ℂ).re = -2√ℓ` (`Complex.ofReal_re`); squares `= 4ℓ` (`Real.sq_sqrt`);
   `exp(-4ℓ - 4ℓ) ≤ exp(-ℓ) = 1/N` (`Real.exp_le_exp`, `Real.exp_neg`, `Real.exp_log`).
5. `C · A · B ≤ |C| · (A · B) ≤ |C| · (√N · (1/N))` (`mul_assoc`, `le_abs_self`,
   `mul_le_mul_of_nonneg_right`, `mul_le_mul`), `= |C| √N / N` (`ring`).

### 2.6 `lemma14_printed_false` (proved from 2.4, 2.5)
Filter choice: `n₀ ≤ n`, `1 ≤ log n`, `log n/√n < 1/4` (`tendsto_log_pow_div_sqrt 1`),
`2|C| < n`. Then `4 log n ≤ √n ≤ n`, `‖ξ‖ = 2√(log n)` (`Complex.norm_real`, `abs_mul`, …),
`HH := H n hn₀ 1 1 norm_one norm_one _ _ hξ hξ`, chain `√N/2 ≤ LHS ≤ RHS ≤ |C|√N/N`, and
`nlinarith`.

## 3. The integral of Lemma 6.3 (N-10)

The paper (p. 33) bounds `∫_{-π}^{π} ∫_{-π, |θ₁-θ₂| ≥ √(log n/n)}^{π} dθ₂dθ₁/|e^{i(θ₁-θ₂)} - 1|²` by
`∫ O(cot(½√(log n/n))) dθ₁`. With the linear difference `|θ₁ - θ₂|` the integral diverges (near
`θ₁ = π - x`, `θ₂ = -π + y`: `|θ₁ - θ₂| ≈ 2π ≥ r` but `|e^{i(θ₁-θ₂)} - 1|² ≈ (x+y)²` and
`∫_0^ε∫_0^ε dx dy/(x+y)² = ∞`). With the circular distance `|arg e^{i(θ₁-θ₂)}|` (= `d(z₀,w₀)` on
the unit circle) the value is exactly `2π cot(r/2)`.

Notation: `G(u) = lemma63G r u = 𝟙_{r ≤ |arg e^{iu}|} / |e^{iu} - 1|²`; `h₀(u) = 1/(4 sin²(u/2))`.

### 3.1 Proved glue
`lemma63_integrand_eq` (the pinned integrand at `(θ₁, θ₂)` is `G(θ₁ - θ₂)`; `Complex.ofReal_sub`),
`lemma63G_periodic` (`Complex.exp_mul_I_periodic`), `integral_lemma63G_sub`
(`intervalIntegral.integral_comp_sub_left`, `Function.Periodic.intervalIntegral_add_eq`), and
`lemma63_integral` (`intervalIntegral.integral_const`).

### 3.2 `abs_arg_exp_mul_I`
`|arg e^{iu}| = |u|` for `u ∈ [-π, π]`.
- `u = -π`: `cexp (↑(-π) * I) = -1` (`Complex.ofReal_neg`, `neg_mul`, `Complex.exp_neg`,
  `Complex.exp_pi_mul_I`, `inv_neg`, `inv_one`), `Complex.arg_neg_one`, `|π| = |-π| = π`.
- `u ∈ (-π, π]`: `Complex.arg_exp_mul_I u : arg (cexp (↑u * I)) = toIocMod Real.two_pi_pos (-π) u`
  and `(toIocMod_eq_self _).2 ⟨h₁, by linarith⟩` (`u ∈ Ioc (-π) (-π + 2π)`).

### 3.3 `norm_exp_mul_I_sub_one_sq`
`rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]` (`‖exp (I * x) - 1‖ = ‖2 * Real.sin (x/2)‖`),
then `Real.norm_eq_abs`, `sq_abs`, `mul_pow`, `norm_num`.

### 3.4 `hasDerivAt_neg_half_cot_half`
`funext` with `Real.cot_eq_cos_div_sin` (there is no `Real.hasDerivAt_cot` in Mathlib); with
`hc := (Real.hasDerivAt_cos (u/2)).comp u ((hasDerivAt_id u).div_const 2)` and `hs` likewise for
`sin`: `((hc.div hs hu).const_mul (-(1/2)))`. Derivative value
`-½ · ((-sin(u/2)/2) sin(u/2) - cos(u/2)(cos(u/2)/2))/sin²(u/2) = (sin² + cos²)/(4 sin²) = 1/(4 sin²(u/2))`:
`convert … using 1; field_simp; nlinarith [Real.sin_sq_add_cos_sq (u/2)]` (or
`rw [div_eq_div_iff]; ring_nf; rw [Real.sin_sq_add_cos_sq]`).

### 3.5 `integral_inv_four_sin_sq`
`intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hasDerivAt_neg_half_cot_half
(hsin u (by rwa [uIcc_of_le hab] at hu)))` and integrability:
`ContinuousOn.intervalIntegrable` of `u ↦ 1/(4 sin²(u/2))` on `uIcc a b = Icc a b`
(`continuousOn_const.div (by fun_prop) (fun u hu => by have := hsin u hu; positivity)`).

### 3.5a `lemma63G_of_le`, `lemma63G_of_lt` (pointwise values)
- `lemma63G_of_le (hu : r ≤ |u|) (huπ : |u| ≤ π)`: `u ∈ Icc (-π) π` (`abs_le.1 huπ`); by 3.2
  `r ≤ |arg e^{iu}|`, so `Set.indicator_of_mem` (`Set.mem_ofPred_eq`), and by 3.3
  `1/‖e^{iu} - 1‖² = 1/(4 sin²(u/2))`.
- `lemma63G_of_lt (hrπ : r ≤ π) (hu : |u| < r)`: `|u| ≤ π`, so `|arg e^{iu}| = |u| < r`;
  `Set.indicator_of_notMem`.

### 3.6 `integral_lemma63G` (`0 < r ≤ π`): `∫_{-π}^{π} G = cot(r/2)`
1. Values (helpers 3.5a). For `u ∈ [-π, -r] ∪ [r, π]`: `|u| ≥ r`, `u ∈ [-π, π]`, so by 3.2 the indicator is on and
   by 3.3 `G(u) = 1/(4 sin²(u/2)) = h₀(u)` (`Set.indicator_of_mem`, `Set.mem_ofPred_eq`). For
   `u ∈ (-r, r)`: `|u| < r ≤ π` so `|arg e^{iu}| = |u| < r` and `G(u) = 0`
   (`Set.indicator_of_notMem`).
2. Integrability on each piece: `IntervalIntegrable.congr_uIoo` from `h₀` (continuous on the
   closed piece, see 3.5) resp. from `0`, using the equalities of step 1 on `uIoo` (open interval:
   no endpoint issue).
3. Split: `intervalIntegral.integral_add_adjacent_intervals` twice:
   `∫_{-π}^{π} = ∫_{-π}^{-r} + ∫_{-r}^{r} + ∫_{r}^{π}`.
4. `∫_{-r}^{r} G = 0`: `intervalIntegral.integral_congr_Ioo_of_le (by linarith)` with `0`, then
   `intervalIntegral.integral_zero`.
5. `∫_{-π}^{-r} G = ∫_{-π}^{-r} h₀` (`intervalIntegral.integral_congr` on `uIcc`, step 1)
   `= -(1/2)cot(-r/2) + (1/2)cot(-π/2) = ½ cot(r/2)` by 3.5 with
   `sin(u/2) < 0` on `[-π, -r]` (`u/2 ∈ [-π/2, -r/2] ⊂ (-π, 0)`, `Real.sin_neg_of_neg_of_neg_pi_lt`);
   `cot(-x) = -cot x` (`Real.cot_eq_cos_div_sin`, `Real.cos_neg`, `Real.sin_neg`, `neg_div`),
   `cot(π/2) = 0` (`Real.cos_pi_div_two`, `zero_div`).
6. `∫_{r}^{π} G = ∫_r^π h₀ = -(1/2)cot(π/2) + (1/2)cot(r/2) = ½ cot(r/2)`; `sin(u/2) > 0` on
   `[r, π]` (`u/2 ∈ (0, π)`, `Real.sin_pos_of_pos_of_lt_pi`).
7. Sum `= cot(r/2)` (`ring`). The case `r = π` is covered (degenerate outer pieces, `hab` is
   `-π ≤ -π`).

## 4. Theorem 1.2 is false as printed (N-08) — fully proved in the scaffold

Pinned statement (coordinator): for `Q_R(z) = |z|²/R²`, `¬ ∀ R > 0, n^{-1/2} Var N_{D̄(0,R)} →
f(0)/(R√π)`. The printed limit (p. 7) with `dω = |φ'| dℋ¹` (p. 7: "`dω(z) = dℋ¹(z)` for
`φ(z) = z`" and the pull-back formula `∫ √ΔQ(φ⁻¹(ζ)) dℋ¹(ζ)`) is `f(0)/(2π√π) · (1/R)(1/R)(2πR) =
f(0)/(R√π)`; with the probability harmonic measure `(2π)⁻¹|φ'|dℋ¹` it would be `f(0)/(2πR√π)`,
also `R`-dependent, so the conclusion does not depend on that reading. `A_n(0) = S_Q = D̄(0,R)`.

Proof (as in the scaffold):
1. `isAddHaarMeasure_dA`: `dA = (ofReal π)⁻¹ • volume`, `Measure.IsAddHaarMeasure.smul`. Then
   `Measure.pi (fun _ : Fin n => dA)` is an additive Haar measure (instance `pi.isAddHaarMeasure`).
2. `jointDensity_smul`: `jointDensity Q_R n (R • z) = (∏_i ∏_{j > i} R²) · jointDensity ginibreQ n z`
   (`norm_smul`, `mul_div_cancel_left₀`, `Finset.prod_mul_distrib`).
3. `map_smul_withDensity_jointDensity`: `map (R • ·) (μ.withDensity ρ_G) = c • μ.withDensity ρ_R`
   with `c = ofReal k⁻¹ · ofReal |R^{2n}|⁻¹ ∈ (0, ∞)`, via `Measure.map_addHaar_smul`,
   `lintegral_map_equiv` (the measurable equivalence `Homeomorph.smulOfNeZero`),
   `lintegral_indicator`, `lintegral_const_mul'`, `lintegral_smul_measure`.
4. `eigenvalueLaw_smul`: the normalisers satisfy `Z_G = c Z_R` (evaluate 3 at `univ`), so
   `map (R • ·) (Z_G⁻¹ • ν_G) = (c Z_R)⁻¹ c • ν_R = Z_R⁻¹ • ν_R` (`ENNReal.mul_inv`,
   `ENNReal.mul_inv_cancel`); no positivity or finiteness of `Z` is needed.
5. `evariance_map_of_measurable` (`integral_map`, `lintegral_map`),
   `linearStatistic_closedBall_smul` (`‖R z‖ ≤ R ↔ ‖z‖ ≤ 1`), hence `numberVariance_dilate`.
6. `theorem12_printed_false`: at `R = 1` and `R = 2` the sequences coincide (both equal the
   Ginibre sequence), so `tendsto_nhds_unique` gives `ofReal(f(0)/√π) = ofReal(f(0)/(2√π))`;
   `edgeProfile_zero` (`f(0) = 1/2`), `ENNReal.ofReal_eq_ofReal_iff`, `field_simp`, `norm_num`.

## 5. Lean statements (verbatim from `CountingStatistics/Printed.lean`)

```lean
/-- `log(conj(e^{-iτ})) = iτ` on the principal branch, for `τ ∈ (-π, π]`. -/
theorem log_conj_exp_neg_mul_I {τ : ℝ} (h1 : -π < τ) (h2 : τ ≤ π) :
    Complex.log (conj (cexp (((-τ : ℝ) : ℂ) * I))) = τ * I

/-- `|erfc(iy)| ≥ Re erfc(iy) = 1`. -/
theorem one_le_norm_erfc_mul_I (y : ℝ) : 1 ≤ ‖erfc (y * I)‖

/-- The printed right side of (13) at `z₀ = 1`, `w₀ = e^{-iτ}`, `τ = √(log n / n)`, `ξ = η = 0`
(Ginibre: `ΔQ = 1`, `φ = id`, `n⃗(z₀) = z₀`) is `e^{(log n)/2} |erfc(i √(log n / 2))| ≥
1 + log n / 2`; the printed exponent `- n L²/2` with `L = iτ` is `+ (log n)/2`. -/
theorem lemma13_X_ge {n : ℕ} (hn : 1 ≤ n) :
    1 + Real.log n / 2 ≤
      ‖cexp (-‖(0 : ℂ) - 0‖ ^ 2 / 2 -
          n * Complex.log (1 * conj (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I))) ^ 2 / 2)‖ *
        ‖erfc (((0 : ℂ) + conj 0) / √2 +
          √n * Complex.log (1 * conj (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I))) / √2)‖

/-- **Lemma 1.3 as printed is false** (p. 8, (13); NOTEBOOK N-05).  Ginibre ensemble
(`S_Q` the closed unit disc, `φ = id`, `n⃗(z₀) = z₀`, `ΔQ = 1`), `z₀ = 1`, `w₀ = e^{-iτ}`,
`τ = √(log n / n)`, `ξ = η = 0`: the printed right side `X` satisfies `X ≥ 1 + (log n)/2`
(the sign of the `n ΔQ L²` term is wrong: `L² = -τ² < 0`), while `|𝒦_n(z,w)|/n ≤ 1`.  The
multiplicative form of the error is moreover untenable near the zeros of `erfc` (N-17). -/
theorem lemma13_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ‖z₀ - w₀‖ ≤ √(Real.log n / n) → ∀ ξ η : ℂ, ‖ξ‖ ≤ √(Real.log n) → ‖η‖ ≤ √(Real.log n) →
        |‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / n
            - 1 / 2 * (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖)| ≤
          C * Real.log n ^ 3 / √n *
            (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖)

/-- The Ginibre kernel on the real diagonal: `𝒦_n(s,s) = n e^{-ns²} ∑_{j<n} (ns²)^j/j!`. -/
theorem corrKernel_ginibre_ofReal (n : ℕ) (s : ℝ) :
    corrKernel ginibreQ n (ginibrePoly n) s s =
      ((n * Real.exp (-(n * s ^ 2)) *
        ∑ j ∈ Finset.range n, ((n : ℝ) * s ^ 2) ^ j / j.factorial : ℝ) : ℂ)

/-- Chernoff bound for the tail of the exponential series: for `0 ≤ x ≤ y`, `0 < y`,
`e^x - ∑_{j<n} x^j/j! ≤ (x/y)^n e^y`. -/
theorem exp_sub_sum_range_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (n : ℕ) :
    Real.exp x - ∑ j ∈ Finset.range n, x ^ j / j.factorial ≤ (x / y) ^ n * Real.exp y

/-- Poisson lower bound: `P(Poisson(ns²) < n) ≥ 1 - e^{-n(1-s)²}` for `0 ≤ s ≤ 1`. -/
theorem one_sub_exp_le_poisson (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - Real.exp (-(n * (1 - s) ^ 2)) ≤
      Real.exp (-(n * s ^ 2)) * ∑ j ∈ Finset.range n, ((n : ℝ) * s ^ 2) ^ j / j.factorial

/-- The left side of Lemma 1.4 at `z₀ = w₀ = 1`, `ξ = η = -2√(log n)`:
`𝒦_n(s,s)/√n ≥ √n/2`, `s = 1 - 2√(log n)/√n`. -/
theorem lemma14_lhs_ge {n : ℕ} (hlog : 1 ≤ Real.log n) (hn : 4 * Real.log n ≤ n) :
    √n / 2 ≤ ‖corrKernel ginibreQ n (ginibrePoly n)
        (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n)
        (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n)‖ / √n

/-- The printed right side of Lemma 1.4 at `z₀ = w₀ = 1`, `ξ = η = -2√(log n)` is
`≤ |C| √n / n`: `|S(z,z)| = 1/(2π(1-s²)) ≤ √n/2` and `e^{-8 log n} ≤ 1/n`. -/
theorem lemma14_rhs_le {n : ℕ} (hlog : 1 ≤ Real.log n) (hn : 4 * Real.log n ≤ n) (C : ℝ) :
    C * ‖(1 / (2 * π) : ℂ) / ((1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n) *
        conj (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n) - 1)‖ *
      Real.exp (-((-2 * √(Real.log n) : ℝ) : ℂ).re ^ 2 -
        ((-2 * √(Real.log n) : ℝ) : ℂ).re ^ 2) ≤ |C| * √n / n

/-- **Lemma 1.4 as printed is false** (p. 9; NOTEBOOK N-07).  Ginibre ensemble
(`S(z,w) = 1/(2π(z w̄ - 1))`), `z₀ = w₀ = 1`, `ξ = η = -2√(log n)` (inside the droplet): the left
side is `≥ √n/2`, the printed right side is `≤ |C| √n/n`.  The proof fails at
`∫_0^∞ t e^{-2(x+t)²} dt = O(e^{-2x²})`, false for `x → -∞` (`lemma14_integral_not_isBigO`). -/
theorem lemma14_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ∀ ξ η : ℂ, ‖ξ‖ ≤ 2 * √(Real.log n) → ‖η‖ ≤ 2 * √(Real.log n) →
        ‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / √n ≤
          C * ‖(1 / (2 * π) : ℂ) /
              ((z₀ + z₀ * ξ / √n) * conj (w₀ + w₀ * η / √n) - 1)‖ *
            Real.exp (-ξ.re ^ 2 - η.re ^ 2)

/-- The integrand of the proof of Lemma 6.3 as a function of `u = θ₁ - θ₂`:
`𝟙_{|arg e^{iu}| ≥ r} / |e^{iu} - 1|²` (`|arg e^{iu}|` is the circular distance). -/
noncomputable def lemma63G (r u : ℝ) : ℝ :=

theorem lemma63_integrand_eq (r θ₁ θ₂ : ℝ) :
    {u : ℝ × ℝ | r ≤ |Complex.arg (cexp ((u.1 - u.2) * I))|}.indicator
        (fun u => 1 / ‖cexp ((u.1 - u.2) * I) - 1‖ ^ 2) (θ₁, θ₂) = lemma63G r (θ₁ - θ₂)

theorem lemma63G_periodic (r : ℝ) : Function.Periodic (lemma63G r) (2 * π)

/-- `|arg e^{iu}| = |u|` for `u ∈ [-π, π]` (at `u = -π`, `arg(-1) = π`). -/
theorem abs_arg_exp_mul_I {u : ℝ} (hu : u ∈ Icc (-π) π) : |Complex.arg (cexp (u * I))| = |u|

/-- `|e^{iu} - 1|² = 4 sin²(u/2)`. -/
theorem norm_exp_mul_I_sub_one_sq (u : ℝ) : ‖cexp (u * I) - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2

/-- `G(u) = 1/(4 sin²(u/2))` for `r ≤ |u| ≤ π`. -/
theorem lemma63G_of_le {r u : ℝ} (hu : r ≤ |u|) (huπ : |u| ≤ π) :
    lemma63G r u = 1 / (4 * Real.sin (u / 2) ^ 2)

/-- `G(u) = 0` for `|u| < r ≤ π`. -/
theorem lemma63G_of_lt {r u : ℝ} (hrπ : r ≤ π) (hu : |u| < r) : lemma63G r u = 0

/-- `(-½ cot(u/2))' = 1/(4 sin²(u/2))` where `sin(u/2) ≠ 0`. -/
theorem hasDerivAt_neg_half_cot_half {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) :
    HasDerivAt (fun v => -(1 / 2) * Real.cot (v / 2)) (1 / (4 * Real.sin (u / 2) ^ 2)) u

/-- `∫_a^b du/(4 sin²(u/2)) = ½cot(a/2) - ½cot(b/2)` if `sin(u/2) ≠ 0` on `[a, b]`. -/
theorem integral_inv_four_sin_sq {a b : ℝ} (hab : a ≤ b)
    (hsin : ∀ u ∈ Icc a b, Real.sin (u / 2) ≠ 0) :
    ∫ u in a..b, 1 / (4 * Real.sin (u / 2) ^ 2) =
      -(1 / 2) * Real.cot (b / 2) - -(1 / 2) * Real.cot (a / 2)

/-- `∫_{-π}^{π} 𝟙_{|u| ≥ r} du / |e^{iu} - 1|² = cot(r/2)` for `0 < r ≤ π`. -/
theorem integral_lemma63G {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    ∫ u in -π..π, lemma63G r u = Real.cot (r / 2)

/-- For each `θ₁`, the inner integral is `cot(r/2)` (substitution `u = θ₁ - θ₂`, periodicity). -/
theorem integral_lemma63G_sub {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) (θ₁ : ℝ) :
    ∫ θ₂ in -π..π, lemma63G r (θ₁ - θ₂) = Real.cot (r / 2)

/-- **The integral in the proof of Lemma 6.3** (p. 33; NOTEBOOK N-10), with the circular distance
`|arg e^{i(θ₁-θ₂)}| = d(z₀, w₀)` in place of the printed `|θ₁ - θ₂|` (with which the integral
diverges at the corners `θ₁ = -θ₂ = ±π`):
`∫_{-π}^{π} ∫_{-π}^{π} 𝟙_{d ≥ r} dθ₂ dθ₁ / |e^{i(θ₁-θ₂)} - 1|² = 2π cot(r/2)`, which is
`O(√(n / log n))` for `r = √(log n / n)`. -/
theorem lemma63_integral {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    ∫ θ₁ in -π..π, ∫ θ₂ in -π..π,
        {u : ℝ × ℝ | r ≤ |Complex.arg (cexp ((u.1 - u.2) * I))|}.indicator
          (fun u => 1 / ‖cexp ((u.1 - u.2) * I) - 1‖ ^ 2) (θ₁, θ₂) =
      2 * π * Real.cot (r / 2)

/-- `dA = π⁻¹ dx dy` is an additive Haar measure on `ℂ`. -/
instance isAddHaarMeasure_dA : Measure.IsAddHaarMeasure dA

/-- The joint density (3) of `Q_R(z) = |z|²/R²` at `R z` is a constant multiple of the Ginibre
joint density at `z`: each `|z_j - z_i|²` scales by `R²`, and `Q_R(R z_j) = |z_j|²`. -/
theorem jointDensity_smul {R : ℝ} (hR : R ≠ 0) (n : ℕ) (z : Fin n → ℂ) :
    jointDensity (fun w => ‖w‖ ^ 2 / R ^ 2) n (R • z) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, R ^ 2) * jointDensity ginibreQ n z

/-- The push-forward under `z ↦ R z` of the unnormalised Ginibre law is a positive finite
multiple of the unnormalised law of `Q_R`. -/
theorem map_smul_withDensity_jointDensity {R : ℝ} (hR : R ≠ 0) (n : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      Measure.map (R • ·) ((Measure.pi fun _ : Fin n => dA).withDensity
          fun z => ENNReal.ofReal (jointDensity ginibreQ n z)) =
        c • (Measure.pi fun _ : Fin n => dA).withDensity
          fun z => ENNReal.ofReal (jointDensity (fun w => ‖w‖ ^ 2 / R ^ 2) n z)

/-- The eigenvalue law (3) of `Q_R(z) = |z|²/R²` is the image of the Ginibre law under
`z ↦ R z` (the normalising constants cancel). -/
theorem eigenvalueLaw_smul {R : ℝ} (hR : R ≠ 0) (n : ℕ) :
    eigenvalueLaw (fun w => ‖w‖ ^ 2 / R ^ 2) n =
      Measure.map (R • ·) (eigenvalueLaw ginibreQ n)

/-- The extended variance is invariant under push-forward of the measure. -/
theorem evariance_map_of_measurable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω'} {S : Ω' → Ω} (hS : Measurable S) {X : Ω → ℝ} (hX : Measurable X) :
    ProbabilityTheory.evariance X (μ.map S) = ProbabilityTheory.evariance (X ∘ S) μ

/-- `N_{D̄(0,R)}(R z) = N_{D̄(0,1)}(z)`. -/
theorem linearStatistic_closedBall_smul {R : ℝ} (hR : 0 < R) {n : ℕ} (z : Fin n → ℂ) :
    linearStatistic ((closedBall (0 : ℂ) R).indicator fun _ => 1) (R • z) =
      linearStatistic ((closedBall (0 : ℂ) 1).indicator fun _ => 1) z

/-- **Dilation invariance**: the number variance of `D̄(0, R)` for `Q_R(z) = |z|²/R²` equals the
number variance of the unit disc for the Ginibre ensemble. -/
theorem numberVariance_dilate {R : ℝ} (hR : 0 < R) (n : ℕ) :
    numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n (closedBall 0 R) =
      numberVariance ginibreQ n (closedBall 0 1)

/-- **Theorem 1.2 is false as printed** (NOTEBOOK N-08). For `Q_R(z) = |z|²/R²` (the Ginibre
ensemble dilated by `R`) the droplet is the closed disc `S_Q = D̄(0, R)`, `ΔQ = 1/R²`,
`φ(z) = z/R`, so `dω = |φ'| dℋ¹ = R⁻¹ dℋ¹` on `∂S_Q`, and `A_n(0) = S_Q`; the printed right side
is `f(0)/(2π√π) ∫_{∂S_Q} √ΔQ dω = f(0)/(R√π)`. It depends on `R`, while the number variance does
not (the law (3) is invariant under the dilation `z ↦ R z`), so the printed formula cannot hold
for two radii. (With arc length `dℋ¹` in place of `dω` the right side is `f(0)/√π` for all `R`.) -/
theorem theorem12_printed_false :
    ¬ ∀ R : ℝ, 0 < R →
      Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
          numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n (closedBall 0 R)) atTop
        (𝓝 (ENNReal.ofReal (edgeProfile 0 / (R * √π))))
```

## 6. NOTEBOOK candidates (checked against the PDF)

1. **N-05 (Lemma 1.3, p. 8): confirmed; exact size of the counterexample.** For Ginibre,
   `z₀ = 1`, `w₀ = e^{-iτ}`, `τ = √(log n/n)`, `ξ = η = 0`, the printed right side is
   `½ √n |erfc(i√(log n/2))| ≥ √n/2` (indeed `~ n/√(2π log n)`), the left side is `≤ 1`.
   Formal: `lemma13_printed_false`. N-05's Formalization line is accurate.
2. **N-07 (Lemma 1.4, p. 9): confirmed.** Formal proof uses only a Chernoff bound for the Poisson
   tail: `1 - e^{-ns²} Σ_{j<n} (ns²)^j/j! ≤ e^{n - ns²} s^{2n} ≤ e^{-n(1-s)²}` (via `s ≤ e^{s-1}`),
   no Stirling; at `s = 1 - 2√(log n/n)` this is `n^{-4}`. N-07 says the right side is
   `≤ C√n n^{-8}/√(log n)`: correct (we use the cruder `≤ |C|√n/n`). Also (rv0 A5): `𝒮(z,w)` for
   `z` inside `S_Q` needs the analytic continuation of `φ` across `∂S_Q` (exists when `∂S_Q` is
   real-analytic, not stated).
3. **N-10 (Lemma 6.3, p. 33): confirmed, with the exact value.** With the circular distance the
   integral is exactly `2π cot(r/2)` (`≤ 4π/r`), so `O(√(n/log n))` for `r = √(log n/n)`; with
   the printed `|θ₁ - θ₂|` it diverges at the corners `(±π, ∓π)` (computation in §3). Also p. 33
   writes `d(z, w)` for `d(z₀, w₀)` (first display) — already in N-10 ("write-up has `d(z,w)`",
   rv0 F3).
4. **N-08 (Theorem 1.2): the formal counterexample needs no asymptotics.** Dilation invariance
   (§4) plus `f(0) = 1/2 > 0` suffices; the argument works for either reading of the harmonic
   measure (`|φ'|dℋ¹` or `(2π)⁻¹|φ'|dℋ¹`), since both make the printed limit `R`-dependent.
5. **N-18 (Lemma 6.3 uses the false part of Lemma 1.4): confirmed** on p. 32–33: `Ĩ_n` integrates
   `η ∈ (-ε_n, δ)` (inside the droplet), exactly the regime of the counterexample of item 2.

## 7. Requests

1. **Imports.** `Printed.lean` imports `CountingStatistics.Ginibre`, `CountingStatistics.EdgeIntegrals`
   (for `edgeProfile_zero`, needed by `theorem12_printed_false`; it re-exports `Erfc`) and
   `CountingStatistics.RiemannSum` (for `tendsto_log_pow_div_sqrt`). README §3: M11 depends on
   M07, M08, M09, M10.
2. **`instance isAddHaarMeasure_dA`** lives in `Printed.lean`; if another module (e.g. M01b
   `Determinantal`, M07 `Ginibre`) needs it, move it to a shared low-level file to avoid a
   duplicate instance.
3. The main theorems of this module are proved modulo pinned results of other modules:
   `corrKernel_ginibre`, `norm_corrKernel_ginibre_le` (M07), `re_erfc_mul_I` (M08),
   `edgeProfile_zero` (M09), `tendsto_log_pow_div_sqrt` (M10, proved).

## Review rv2 (applied by the coordinator)

`reviews/rv2_M10_M11.md`: M11 major fix F1 applied — `lemma14_printed_false` now has the hypothesis
`(z₀ + z₀ * ξ / √n) * conj (w₀ + w₀ * η / √n) ≠ 1 →` (without it the statement was provable from
Lean's `x / 0 = 0` at the singular points of `𝒮`), and its proof (already complete) passes the
extra argument `hne` (see the file). For implementers:
- F3: do not duplicate M07: use `norm_corrKernel_ginibre_self` and `exp_sub_truncExp_le` (M07,
  `Ginibre/*.lean`) instead of new copies `corrKernel_ginibre_ofReal`, `exp_sub_sum_range_le`.
- F4: the body of `lemma63G` is in the Lean file (the §5 block is truncated).
- F5: keep `isAddHaarMeasure_dA` where it is for now (the quality pass moves it next to `sFinite_dA`).

## Implementation notes

All 12 `sorry`s of `Printed.lean` are replaced.
- `corrKernel_ginibre_ofReal` is `corrKernel_ginibre_self` plus `Complex.norm_real` (rv2 F3).
- `exp_sub_sum_range_le` is proved directly (tail of `HasSum`, as in §2.2) because the M07 lemma
  `exp_sub_truncExp_le` only covers `y = n`.
- `one_sub_exp_le_poisson` uses `exp_sub_truncExp_le n (s²)` (M07), not `exp_sub_sum_range_le`.
- New helper: `intervalIntegrable_inv_four_sin_sq` (integrability of `1/(4 sin²(u/2))`).
- `hasDerivAt_neg_half_cot_half`: `Real.cot` is not definitionally `cos/sin`, so the function is
  rewritten with `Real.cot_eq_cos_div_sin` before `HasDerivAt.div`.
- `integral_lemma63G`: the three pieces use `IntervalIntegrable.congr_uIoo` and
  `integral_congr_Ioo_of_le` (open intervals, no endpoint issues).
