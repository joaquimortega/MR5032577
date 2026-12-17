# Review rv8 — M13 `GinibreEdge.lean`, `GinibreEdge/{Poisson,Variance,Asymptotics}.lean`

I did not write this module. Scope: `blueprint/M13_GinibreEdge.md`, `CountingStatistics/GinibreEdge.lean`,
`CountingStatistics/GinibreEdge/{Poisson,Variance,Asymptotics}.lean`, at `rv/rv8-ginibre-edge` `8facd13`.
I checked the interfaces against M01 (`integral_dA`), M01b (`gram`, `numberVariance_eq_kernelVariance`,
`kernelVariance_corrKernel_eq_ofReal`, `ofReal_setIntegral_setIntegral_sq_norm_corrKernel`), M07
(`Ginibre/Basic.lean`, `Ginibre/TruncExp.lean`), M08 (`Erfc.lean`), M11 (`Printed.lean`) and Tau Ceti.
Paper: PDF pp. 6–7, read from the page images.

## Summary verdict

| Module | Verdict |
|---|---|
| M13 (`GinibreEdge.lean`, `GinibreEdge/*.lean`, doc) | **minor fixes** |

**There are no blockers and no majors.** All 47 `sorry` helpers are true as written. I tried
counterexamples at every boundary: `n = 0`, `x ≤ 1`, `x ≤ 0`, `√` of negatives, `x/0`, `log 0`, empty
windows, `x ± L` integral, and `L` at its maximum. No helper statement has a junk-value problem.

I also re-derived every doc proof on paper; each closes with the constants stated. The two pinned
theorems are proved from the helpers and are faithful to the corrected Theorem 1.2 (N-08) for `Q_R`,
including the uniformity in `δ` claimed on p. 7.

The findings are about:
- one over-tight explicit constant (F1);
- three proofs likely to exceed ~60 lines, each with a proposed split (F2–F4);
- one wrong number in the doc (F5);
- optional readability changes to the ★ statements (F6, F7);
- bookkeeping (F8);
- a shortcut for Stirling with Robbins' remainder via Tau Ceti (F9).

### What was checked mechanically
- **Build.** `scripts/lbuild CountingStatistics.GinibreEdge` succeeds. The only warnings are the 47
  `declaration uses 'sorry'`.
- **Proved declarations.** `#print axioms` was run on 20 of the 29 declarations the doc lists as
  proved; the other nine are one-line `positivity`/`nlinarith`/`rfl` proofs, visible in the files.
  The 20 are `lintegral_sphere_sqrt_qLap_dilatedGinibre`, the set and dilation lemmas,
  `poissonCDF_eq_add_sum_Ico`, `pow_three_mul_exp_neg_le`, `mul_exp_neg_le`, `edgePsi_eq`,
  `gaussTail_le_exp`, `integrable_edgePsi`, `eventually_one_add_div_sqrt_pos`,
  `edgeProfile_div_sqrt_pi`, `edgeSum_nonneg`, etc.
  - They are `sorryAx`-free, except `numberVariance_ginibre_disc`,
    `numberVariance_edgeDilation_dilatedGinibre`, `theorem12_ginibre` and
    `theorem12_ginibre_uniform`. Those four inherit `sorryAx` from the helpers, as the doc says.
- **Doc §6 against the scaffold.** All 86 declarations match verbatim (script, whitespace
  normalised). The sorry count is 47.
- **Pinned statements.** `python3 scripts/check_statements.py scaffold-reviewed` reports
  "OK: no statement changed".
  - `scripts/pinned_block.py` regenerates README §4 with no diff, so the three M13 pins are verbatim.
- **Binder precedence.** `python3 scripts/check_binders.py CountingStatistics` reports 0 binders to
  review.
  - I also read every integral and interval integral of the M13 statements with
    `set_option pp.parens true`. All are correctly delimited, e.g.
    `(∫ t in Ioi a, edgePsi t) - ∫ t in Ioi b, edgePsi t`, and
    `∫ t in σ..(σ + h), rexp (-(t ^ 2))` for `gaussTail_sub_gaussTail`.
  - In `edgeProfile` (Defs) the body is `(erfc t * erfc (-t)).re / 4`; `/` binds tighter than 60,
    so it equals `∫ edgePsi` and `edgeProfile_eq_integral_edgePsi` is `rfl`.
- **Lemma names.** About 150 Mathlib, Tau Ceti and project names that the doc cites were checked
  with `#check` under `lake env lean`, in four batches. This includes the elementary ones
  (`pow_le_pow_left₀`, `interior_Icc`, `HasDerivAt.congr_deriv`, `Finset.sum_div`, `Nat.cast_sub`,
  `Real.log_div/mul/pow`, `Continuous.intervalIntegrable`, `measure_mono_null`, …). All exist with
  the signatures the doc assumes. The delicate
  ones:
  - `MeasureTheory.integral_fun_norm_addHaar`: **no integrability hypothesis**, so
    `integral_radial` is true for every `g`.
  - `integral_comp_mul_left_of_norm_eq_one` (M07): also unconditional, so
    `integral_pow_mul_conj_pow_mul_radial_of_ne` is true for every `g`.
  - `Stirling.log_stirlingSeq_sdiff_le n : log s n - log s (n+1) ≤ 1/(12 n (n+1))`: the doc applies
    it at `n = m+1`, which is correct.
  - `Real.abs_log_sub_add_sum_range_le`, `Real.abs_exp_sub_one_le` (`|x| ≤ 1 → |eˣ-1| ≤ 2|x|`),
    `Real.hasSum_pow_div_log_of_abs_lt_one`, `Real.sum_le_exp_of_nonneg`,
    `monotoneOn_of_deriv_nonneg`, `Monotone.ge_of_tendsto`.
  - `intervalIntegral.integral_Ioi_sub_Ioi` (needs `a ≤ b`) and its primed form (two
    `IntegrableOn`s).
  - `Finset.sum_Ico_sub` (`∑ (f (i+1) - f i) = f n - f m`), `Nat.ceil_lt_add_one` (needs `0 ≤ a`),
    `Nat.lt_floor_add_one`, `Nat.lt_ceil`.
  - `exp_sub_sum_range_le` (M11): `(hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (n)`.
  - `indicator_ae_eq_of_ae_eq_set` (root namespace), `isLittleO_log_rpow_atTop` (root),
    `Real.tendsto_pow_log_div_mul_add_atTop`, `Complex.volume_ball`,
    `Measure.euclideanHausdorffMeasure_one`, `Complex.euclideanHausdorffMeasure_sphere`.
- **Proposed changes.** The proposed statements of F1–F3 and F6 elaborate. F6 is proved from
  `theorem12_ginibre_uniform` in 7 lines.

## A. Truth of the helpers: independent numerical tests

I re-implemented every definition from the Lean text: `poissonCDF`, `poissonWeight`, `edgeSum`,
`gaussTail`, `edgePsi`, `F(c) = ∫_c^∞ ψ`, `edgeLo/Hi`, `edgeCDFErr`, `edgeBound`, `edgeWidth`.
- Lean junk conventions are encoded: `⌈·⌉₊`, `⌊·⌋₊` clamp at `0`, `√(neg) = 0`, `x/0 = 0`,
  `log 0 = 0`.
- Arithmetic is mpmath at 50 digits. `1 - G_j` is computed as a tail sum, not by subtraction.
- `F` uses the closed form
  `4F(c) = 2(e^{-c²}/√π - c erfc c) + c erfc² c - (2/√π)e^{-c²}erfc c + √(2/π) erfc(√2 c)`.
  It agrees with quadrature to 10⁻⁵⁰, and `F(-∞) = 1/√(2π)`, `f(0) = 1/2`.
- `x` and `L` are exact `Fraction`s, so `⌈x - L⌉₊` and `⌊x + L⌋₊` are exact at integer boundaries.

Scripts: `/tmp/claude-1000/s/569030443773/scratchpad/rv8/{common,test_poisson,test_asym,test_large,test_limit,test_rest,test_proposed}.py`.

**Grids**
- *Poisson helpers.* `x ∈ {0.001, 0.1, ½, ⅔, 1, 1.7, 2, 3, 3.3, 5, 7, 10, 11.5, 20, 57.5, 100, 200,
  500, 1000.3, 2000}`, every `j`/`k` allowed by the hypotheses, and `k ≤ 2x + 60√x`.
- *Asymptotics helpers.*
  - `x ∈ {0.01, ½, 0.9, 1, 1.001, 1.7, 2, 2.5, 3, 3.3, 4, 5, 7, 10, 11.5, 20, 32, 57.5, 100, 150,
    200, 500, 1000.3}`.
  - `L ∈ {0, ¼, ½, 1, 3/2, 2, 3, 5, c√x (c = ¼…5), x/4, x/3, x/2, x}`, plus the offsets that make
    `x ± L` an integer, the exact maximal `L` with `η(L) ≤ 1` (Fraction bisection), and `L(x)`.
  - `n ∈ {0, 1, 2, a, a+1, ⌊x⌋, ⌈x⌉, ⌊x+L⌋, ⌊x+L⌋+1, ⌊x+L⌋+2, ⌊2x⌋-1, ⌊2x⌋}`, each lemma
    restricted to its own hypotheses.
- *Large `x`* (float64/scipy): `x ∈ {10³, 3.7·10³, 10⁴, 10⁵, 10⁶, 3.2·10⁶, 10⁷, 10⁸}`.
- *Elementary `E`/`ψ`/`F` lemmas* (`test_rest.py`, mpmath at 40 digits): 313 points in `[-8, 8]`
  (incl. `0`, `±0.1`) for each argument. `h ∈ {0, 10⁻⁶, 0.01, 0.1, ½, 1, 2, 5}`, plus `h < 0` for
  the identity `gaussTail_sub_gaussTail`. The identities are checked by quadrature.
  - `integral_gamma_eq_one_sub_poissonCDF`: `n ∈ {0,1,2,5,13}`, `j ≤ 7`, `r ∈ {-2, -0.7, 0, 0.3, 1, 1.9}`.
  - `edgeScaling`: 3000 random `(n, δ)`.
  - `abs_div_sqrt_sub_edgeProfile_le`: 3000 random `(n, ρ, δ, σ, S)`, incl. `n = 0` and `ρ ∈ {½, 1, 3/2}`.

**There were no violations.** The table gives the worst ratio LHS/RHS found:

| helper | worst LHS/RHS | where / remark |
|---|---|---|
| `poissonCDF_le_pow_mul_exp` | 1 | equality at `j = 0` |
| `poissonCDF_le_exp` | 0.9995 | `x = 0.001, j = 0` (`e^{-x} ≤ e^{-x/2}`) |
| `one_sub_poissonCDF_le_exp` | 0.632 | `x = 1, j = 0` |
| `log_factorial_eq_stirling` / `log_stirlingSeq_le` | σ ∈ [0, 1/(12k)], ratio → 1 | `k ≤ 2000, 5000, 10⁴, 10⁶` (Robbins is sharp) |
| `abs_log_one_add_le` | 0.693 | `t = -½` |
| `abs_one_add_mul_log_one_add_sub_le` | 0.057 | `t = -½` |
| `sq_div_two_le_…`, `add_sq_div_two_le_…` | hold | `v ∈ [0,1]` grid, `v = 1` with `log 0 = 0` |
| `abs_log_poissonWeight_add_le` | 0.5 | `k = x` (`1/(12k)` against `1/(6x)`); also `k = 1, x = ⅔` |
| `abs_poissonWeight_sub_le` | 0.0126 | `x\|p_k - φ_k\| ≤ 0.10` against 8 |
| `abs_poissonCDF_sub_gaussTail_le` | 0.037 (mpmath), 0.0067 (`x ≤ 10⁸`) | |
| `edgeWindow_facts` (card) | 1 | equality at `x = 1, L = 0, n = 2`; membership holds |
| `sum_lowerTail_le` / `sum_upperTail_le` | 0.383 / 0.057 | includes `x = 0.01`; `x = 0, n = 0` (both sides `0`) and `x = ½, n = 1` |
| `abs_sum_window_sub_le` | 0.0057 | |
| `abs_riemann_window_le` | 0.118 | `x = 0.9` |
| `integral_window_ends_le` (1) / (2) | 0.45 / 0.054 | includes `L = x` |
| `abs_edgeSum_sub_integral_le` | 1.2·10⁻³ (`x ≤ 1000`), 3.1·10⁻⁵ (`x ≤ 10⁸`) | true error `≤ 0.004·log x/√x` |
| `edgeBound_edgeWidth_le` | **108.13/220** | worst at `x = e²` exactly; log-grid on `[e², e²·10⁴⁰]` |
| `edgeScaling` (three identities) | `\|diff\| ≤ 3·10⁻³⁵` | checked by hand too |
| `abs_div_sqrt_sub_edgeProfile_le` | 0.84 | incl. `n = 0`, where both sides reduce to `F` terms and `3/√2 ≥ √2` |
| `edgePsi_le_exp` | 0.5 | `t = 0` |
| `abs_gaussTail_sub_le` / `abs_edgePsi_sub_le` / `abs_exp_neg_sq_sub_le` | 0.9999 / 0.42 / 0.85 | Lipschitz constants are sharp at `0` / not sharp / `√2e^{-½}` |
| `abs_gauss_cell_le` / `abs_edgePsi_cell_le` | 0.43 / 0.21 | incl. `h = 0` |
| `integral_Ioi_edgePsi_le` / `integral_Ioi_edgePsi_mem` | 0.45 / 0.45 | `c = 0`; `F ≥ 0` everywhere, `F(-∞) = 1/√(2π) ≤ √π/2` |
| `abs_integral_Ioi_edgePsi_sub_le` | 0.9998 | `ψ(0) = 1/4` is the max of `ψ` |
| `gaussTail_sub_gaussTail`, `integral_gamma_eq_one_sub_poissonCDF` | identities, `\|diff\| ≤ 10⁻⁴⁰` | incl. `h < 0`, `r < 0`, `n = 0` |

**The limit itself.** `n^{-1/2} edgeSum n (nρ_n²)` at `n = 10⁶`, against the target `f(δ)/√π`:

| δ | value | target |
|---|---|---|
| −3 | 0.562990 | 0.564187 |
| −1 | 0.529785 | 0.530157 |
| 0 | 0.282068 | 0.282095 |
| ½ | 0.122376 | 0.122345 |
| 1 | 0.034061 | 0.034033 |
| 2 | 0.000693 | 0.000691 |

The values converge monotonically from `n = 10³`.

**Hand checks of the exact identities** (independent of the doc):
- `poissonCDF_sub_gaussTail_eq`. Put `f i = E((x-i)/s + 1/s)` in `Finset.sum_Ico_sub`; the identity
  also holds for `x ≤ 0`, where `s = 0`.
- `gram_ginibre_closedBall`. The diagonal entry is `(n^{j+1}/j!)·π⁻¹·2π∫_0^r y^{2j+1}e^{-ny²} =
  P(Γ(j+1) ≤ nr²) = 1 - G_j(nr²)`. The `gram` of M01b is `∫ p_j p̄_k w h dA`, so
  `tr G - tr G² = Σ G_j(1-G_j)`.
- `integral_gamma_eq_one_sub_poissonCDF`. `d/dy[-G_j(ny²)] = 2n^{j+1}y^{2j+1}e^{-ny²}/j!`; the
  identity holds for `r < 0` and `n = 0`.
- `abs_log_poissonWeight_add_le`. The identity
  `log p_k + ½log(2πx) + d²/(2x) = x[t + t²/2 - (1+t)log(1+t)] - ½log(1+t) - σ` holds, and
  `k ≥ x/2 > 0` gives `k ≥ 1` and `σ ≤ 1/(6x)`.
- `abs_poissonWeight_sub_le`. `2ηφ ≤ 2(8 + 1 + 1/6)/(√(2π)·x) = 7.3/x ≤ 8/x`.
- `edgeBound_edgeWidth_le`. The doc's chain gives `≤ 118 u/√x`.
- The doc's assembly of `edgeBound`, of the master estimate, and of the `ε/6`, `ε/2` budget of
  `tendstoUniformlyOn_edgeSum` all close.

**Hypotheses.** No hypothesis is unused by the written proofs, and none is missing.
- `edgeWindow_facts` needs both `0 ≤ L` and `0 ≤ x + L`. Counterexamples:
  - Drop `0 ≤ L`: `x = 1, L = -0.6` gives card `0 > 2L + 1`.
  - Drop `0 ≤ x + L`: `x = -1, L = ½` puts `j = 0` in the window but `0 > x + L`.
- `edgeScaling` needs `n ≠ 0`: at `n = 0` the second conjunct reads `0 = δ²/2`.
- `gram_ginibre_closedBall` and `integral_norm_pow_mul_exp_closedBall` need `0 ≤ r`.
- `abs_div_sqrt_sub_edgeProfile_le` is true without `0 < ρ`: `ρ < 0` forces `n = 0`. But the
  written proof uses `|ρ| = ρ`, so the hypothesis is used and there is no linter risk.

## B. Faithfulness of the two ★ statements

`theorem12_ginibre` against Theorem 1.2 (p. 7, corrected by N-08) for `Q_R = |z|²/R²` is
**faithful**. Each ingredient matches the paper:
- **Droplet and boundary.** The droplet is `S_Q = D̄(0, R)`: the equilibrium measure is
  `ΔQ_R dA = R⁻² dA` with mass 1 on it. Then `∂S_Q = frontier (closedBall 0 R) = sphere 0 R` (the
  proof uses `frontier_closedBall`).
- **Normal.** On `∂S_Q`, `ν(z) = z/R` is the outward unit normal; `edgeTube` evaluates `ν` only on
  `frontier S`.
- **The set `A_n(δ)`.** `edgeTube`/`edgeDilation` are (11)–(12) verbatim. The scaling
  `√(2nΔQ(z))` uses `qLap = ∂∂̄ = Δ/4`, the paper's `Δ`, and `qLap Q_R = 1/R²`.
- **The profile.** `edgeProfile` is the printed `f` (p. 7).
- **Constant and measure.** The RHS has `1/(2π√π)` and `∫_{∂S_Q} √ΔQ dℋ¹`. `μH[1]` is the
  unnormalised Hausdorff measure, which for `d = 1` is arc length (`μHE[1] = μH[1]`).
- **Normalisation.** `(ofReal √n)⁻¹ * Var` matches `theorem11`; `n = 0` gives `⊤ * 0 = 0`, which is
  irrelevant under `atTop`.
- **Independent check of the limit.** By Kostlan, `|z_j|²` are independent `Γ(j+1)/n`, so
  `x = n(1 + δ/√(2n))²` and `Σ_j Φ(1-Φ)` gives `√2 ∫_δ^∞ ψ = f(δ)/√π`. This agrees with [41] as
  quoted on p. 6 and with the numerics in §A.

`theorem12_ginibre_uniform` is **faithful** to "uniformly for δ ∈ ℝ in compact sets" (p. 7): it is
`TendstoUniformlyOn` on every compact `K`. The `.toReal / √n` form is **junk-free**:
- `toReal ⊤ = 0` could only make the statement *harder*. The limit `f(δ)/√π` is `> 0` for every
  real `δ`, since `ψ > 0`. So infinitely many `⊤` values would falsify it rather than trivialise it.
- In fact `Var < ⊤` for `n ≥ 1`, and `x / √0 = 0` is irrelevant under `atTop`.

The only weakness is readability: the target is written in the closed form `f(δ)/√π` (F6).

## C. Findings

**F1 (minor, explicit constant).** `GinibreEdge/Asymptotics.lean:265` `edgeBound_edgeWidth_le`.
- *Problem.* The statement is true: the worst ratio is 108.13 at `x = e²`. But the constant `220`
  forces the doc's fine decimal chain: `2L+1 ≤ 2.2L`, `8 + 1/(2√π) ≤ 8.29`, then `113.5`, `4.7`,
  `1.25`, `0.45`.
  - A cheap implementer will naturally use crude bounds: `2L+1 ≤ 3L`, `1/(2√π) ≤ 1`, `√π ≤ 2`,
    `(L-1)² ≥ L²/2`. These give
    `(2L+1)·edgeCDFErr/s ≤ 3L(1.5x⁻² + 27L/x)/s ≤ 81·4u/√(2x) + 7u/x² ≈ 229 u/√x + …`, about
    `236 u/√x` in total, which does **not** fit under 220.
- *Why the constant can change.* It is used only by `tendsto_edgeBound`.
- *Fix.* Replace `220` by `1000`:
  `theorem edgeBound_edgeWidth_le {x : ℝ} (hx : Real.exp 2 ≤ x) : edgeBound x (edgeWidth x) ≤ 1000 * Real.log x / √x`.
  Update the docstring ("numerically ≤ 109"), and add the crude chain above to doc §5.5. In
  `tendsto_edgeBound` only `220` changes to `1000`.

**F2 (minor, proof length).** `GinibreEdge/Asymptotics.lean:154` `abs_poissonCDF_sub_gaussTail_le`.
- *Problem.* The doc estimates ~55 lines. The proof has three parts:
  - (i) a Chernoff head, with the `a - 1` cast;
  - (ii) a Gaussian head;
  - (iii) a per-index bound that combines Stirling with a Gaussian cell, under `Finset.sum_le_card_nsmul`.
  Realistically that is 80–100 lines.
- *Fix.* Add, before the freeze, the per-index lemma used in (iii). It is true (worst ratio 0.026
  on the grid of §A) and its proof is exactly the doc's step (iii): `abs_poissonWeight_sub_le`,
  `abs_gauss_cell_le` with `h = 1/√(2x)`, `(h/√π)e^{-σ²} = φ_k`, `h² = 1/(2x)`, about 25 lines.
  ```lean
  theorem abs_poissonWeight_sub_gaussCell_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ}
      (hk : |(k : ℝ) - x| ≤ x / 2)
      (hη : 4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) ≤ 1) :
      |poissonWeight x k - (gaussTail ((x - k) / √(2 * x)) -
          gaussTail ((x - k) / √(2 * x) + 1 / √(2 * x)))| ≤ 8 / x + 1 / (2 * √π * x)
  ```
  `abs_poissonCDF_sub_gaussTail_le` then drops to about 45 lines: (i), (ii) and a card bound.

**F3 (minor, proof length).** `GinibreEdge/Asymptotics.lean:308` `tendstoUniformlyOn_edgeSum`.
- *Problem.* The doc estimates ~55 lines, but the proof does three separate jobs: it extracts `X`
  from `edgeSum_approx`, does the scaling inequalities for `δ ∈ [-D, D]`, and handles the `ε`
  budget. The middle part alone is about 30 lines of `nlinarith` with square roots.
- *Fix.* Add the scaling lemma below; it elaborates, and 200 000 random triples `(D, n, δ)`
  (including `δ = ±D` and `n = ⌈2D²+1⌉`) found no failure. Its proof is the doc's §5.6 middle
  paragraph together with `edgeScaling`.
  ```lean
  theorem edgeScaling_bounds {D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : 2 * D ^ 2 + 1 ≤ n) {δ : ℝ}
      (hδ : δ ∈ Icc (-D) D) :
      1 / 2 ≤ 1 + δ / √(2 * n) ∧ 1 + δ / √(2 * n) ≤ 3 / 2 ∧
        (n : ℝ) / 4 ≤ n * (1 + δ / √(2 * n)) ^ 2 ∧
        |(n : ℝ) - n * (1 + δ / √(2 * n)) ^ 2| ≤
          (2 * √2 * D + D ^ 2) * √(n * (1 + δ / √(2 * n)) ^ 2) ∧
        |(n * (1 + δ / √(2 * n)) ^ 2 - n) / √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) - δ| ≤
          D ^ 2 / √(2 * n) ∧
        |1 + δ / √(2 * n) - 1| ≤ D / √(2 * n)
  ```

**F4 (minor, proof length; no action required).** These estimates are tight but plausible. The
implementers should be told they may add private `have`-lemmas.
- `gram_ginibre_closedBall` (Variance.lean:216), doc ~45 lines, realistic ~60.
  - Optional split into `…_apply_ne` and `…_apply_self`.
  - For `j ≠ k` the doc should spell out the `funext` identity
    `z^j conj z^k e^{-n|z|²} 𝟙_{D̄}(z) = z^j conj z^k · g ‖z‖`, with
    `g y = ((e^{-ny²} (Iic r).indicator 1 y : ℝ) : ℂ)`, via `mem_closedBall`, `dist_zero_right`,
    `mem_Iic` and `push_cast`.
- `abs_poissonWeight_sub_le` (Poisson.lean:168), ~45–60 lines.
- `abs_log_poissonWeight_add_le` (Poisson.lean:147), ~40–50 lines.
- `abs_edgeSum_sub_integral_le` (Asymptotics.lean:220), ~45–55 lines.

All other proofs are well within budget. Every step names its lemma, and I checked each name exists
with the form used.

**F5 (minor, doc §0 "Numerical checks").**
- *Problem.* The doc says "the hypotheses of the master estimate hold for `L(x)` for all
  `x ≥ 3.2·10⁶`". This is false at `3.2·10⁶`: there `η(L(x)) = 1.0413 > 1`. The condition
  `η(L(x)) ≤ 1` first holds at `x* ≈ 3.5406·10⁶` (root of `η(L(x)) = 1`). The other three
  conditions hold much earlier.
- *Impact.* No statement is affected: `eventually_edgeWidth` is an `∀ᶠ`.
- *Fix.* Change the doc text to "for all `x ≥ 3.55·10⁶`".

**F6 (minor, readability of the ★ uniform statement; optional, coordinator decision).**
`GinibreEdge.lean:79` `theorem12_ginibre_uniform`.
- *Problem.* The target `fun δ => edgeProfile δ / √π` is the [41] form of p. 6, not visibly the
  right side of Theorem 1.2. The identification lives in `lintegral_sphere_sqrt_qLap_dilatedGinibre`,
  which is pinned but not ★. A reader of the comparator statement must take `f(δ)/√π` on trust.
- *Fix.* This form elaborates and is proved from the current theorem by `funext`,
  `lintegral_sphere_sqrt_qLap_dilatedGinibre`, `ENNReal.toReal_ofReal`, `field_simp` and `exact` (7 lines).
  ```lean
  theorem theorem12_ginibre_uniform {R : ℝ} (hR : 0 < R) {K : Set ℝ} (hK : IsCompact K) :
      TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => (numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
          (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ)).toReal /
            √n)
        (fun δ => edgeProfile δ / (2 * π * √π) *
          (∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z)
            ∂μH[1]).toReal) atTop K
  ```
  The `toReal` of the lintegral is junk-free: the lintegral is `ofReal (2π) < ⊤`. If the current
  form is kept, the docstring should say "`f(δ)/√π = f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`
  (`lintegral_sphere_sqrt_qLap_dilatedGinibre`)".

**F7 (minor, faithfulness caveat; docstring only).** `GinibreEdge.lean:56` and `:79`.
- *Problem.* That `closedBall 0 R` is the droplet `S_{Q_R}` and `z/R` its outward normal are inputs
  of the statement, not consequences. This is the standard convention of the project: compare
  `ginibre_bulkPotential` with `U = ball 0 1`, and `theorem12_printed_false`. Also, the right side
  integrates over `sphere 0 R` rather than `frontier (closedBall 0 R)`; they are equal for `R > 0`.
- *Fix.* Add to the docstring of `theorem12_ginibre`: "`S_Q = D̄(0, R)` (equilibrium measure
  `ΔQ_R dA = R⁻² dA`, of mass 1 on it), `∂S_Q = sphere 0 R = frontier (closedBall 0 R)`,
  `ν(z) = z/R`." No statement change.

**F8 (minor, bookkeeping).**
- (a) **README §3, M13 row.** It reads "Depends on M01b, M07, M09, M11", but the module uses:
  - M01: `integral_dA`;
  - M08: `re_erfc_ofReal`, `integral_Ioi_exp_neg_sq`, `re_erfc_le_exp`, `re_erfc_add_re_erfc_neg`,
    `re_erfc_mul_erfc_neg`, `integrable_re_erfc_mul_erfc_neg`, …;
  - Tau Ceti: `AreaFormula.Circle`, `Volume.Measure`.

  It uses **nothing** from M09; `edgeProfile` is in `Defs`. The doc's own R1 had the right list:
  "M01, M01b, M07, M08, M11, Tau Ceti; M09 only via `Printed`".
- (b) **Redundant import.** `GinibreEdge.lean` imports `CountingStatistics.EdgeIntegrals`, which
  `Printed` already imports. It can be dropped.
- (c) **Docstring of `edgeDilation_dilatedGinibre`** (Variance.lean:101–103). "for `δ ≤ -√(2n)` the
  closed disc of negative radius is empty, and for `δ = -√(2n)` it is `{0}`" is self-contradictory.
  Read "`δ < -√(2n)`".
- (d) **Duplication.** `numberVariance_dilate_preimage` generalises M11's `numberVariance_dilate`.
  The overlap is acceptable and the doc says so.
- (e) **Stale doc items after `8facd13`.**
  - Doc l. 29–30 still calls `theorem12_ginibre_uniform` "proposed for pinning, Request R2"; it is
    now pinned.
  - Requests R1/R2/R4 (§8) are done, except the README §3 dependency list of (a).
  - Mark them done, so implementers do not re-propose README edits.

**F9 (minor, simplification).** `GinibreEdge/Poisson.lean:123, :129` `log_stirlingSeq_le`,
`log_factorial_eq_stirling`.
- *Problem.* Tau Ceti already has Binet's bounds, in real form:
  - `TauCeti.stirlingRemainder_ofReal (hx : 0 < x) : stirlingRemainder x =
    ((log (Real.Gamma x) - ((x - 1/2) log x - x + log (2π)/2) : ℝ) : ℂ)` (`Gamma/Stirling/Basic.lean:181`);
  - `stirlingRemainder_ofReal_re_pos` (`0 <`) and `stirlingRemainder_ofReal_re_lt` (`< 1/(12x)`)
    (`Gamma/Stirling/Remainder.lean:131, 137`).

  So `log_factorial_eq_stirling` follows at `x = k`, using `Γ(k) = (k-1)!` and `log k! = log k + log (k-1)!`.
  Take `σ := (stirlingRemainder k).re`; then `log_stirlingSeq_le` (~25 lines) becomes unnecessary.
- *Evidence.* I elaborated the algebra under `lake env lean`, with the two bounds as hypotheses,
  because the `Remainder` olean is not prebuilt. The proof is:
  `refine ⟨_, hpos.le, hlt.le, ?_⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk;`
  `rw [Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul, Real.log_mul …, Real.log_mul …];`
  `simp only [Nat.succ_eq_add_one]; push_cast; ring`. That is about 15 lines in all, against ~50 for
  the Mathlib route.
- *Cost.* One extra import, `TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder`, which is
  not in the prebuilt Tau Ceti cache. Its closure would be built once in the shared package
  directory, as for `AreaFormula.Circle` (R5).
- *Fix (optional, coordinator).* Either keep the Mathlib route, or drop `log_stirlingSeq_le` from the
  frozen list and give the Tau Ceti proof in doc §4.4. The statement of `log_factorial_eq_stirling`
  is unchanged.
  - If the Mathlib route is kept, add a pointer: the proof of `Stirling.log_stirlingSeq_bounded_aux`
    (telescoping `log_stirlingSeq_sdiff_le` against `1/(12(k+1))`) is a ready template for
    `log_stirlingSeq_le`.

Other simplifications considered (no change):
- **Poisson library.** Mathlib's `Probability/Distributions/Poisson` has only the measure and PMF
  (no CDF tails). Tau Ceti has no Poisson tail bounds.
- **CLT.** Mathlib's CLT `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub` gives
  neither a rate nor uniformity in `j`. A CLT route would need Pólya's theorem, Poisson
  convolution and non-integer means, so it is not simpler than Chernoff plus Robbins.
- The chosen window `√(4x log x)`, with crude term counting, is a reasonable design.

## D. NOTEBOOK candidates

I re-checked each against PDF pp. 6–7.
- **C1 = N-29 (S): confirmed.** The exact formula (diagonal Gram matrix, entries `P(Γ(j+1) ≤ nr²)`)
  is right. So is the identity `Var N_D = Σ_{j<n} P(N ≤ j)P(N > j)`. I also verified the
  reformulation `E[(min(N,n) - N')₊]`: `Σ_{j<n} P(N' ≤ j < N)`, with `N, N'` independent and
  identically distributed. The limit and uniformity are confirmed numerically (§A).
- **C2 = N-30 (C): confirmed.**
  - (12) with the strict `|t| < |δ|` gives the open disc for `δ > 0`, while [41] on p. 6 uses the
    closed one.
  - The tube contains `0` iff `|δ| > √(2n)`.
  - `A_n(δ) = ∅` for `δ < -√(2n)`, and `{0}` at `δ = -√(2n)`.
  - The paper's "for large enough `n`" (p. 6) covers this.
- **C3: confirmed, already in N-08 (a).** With `φ(z) = z/R`, `|φ′| = 1/R`, the printed `dω` right
  side is `f(δ)/(R√π)` and the corrected one is `f(δ)/√π`.
- **New: none.** I also checked the `√2δ` in M09's `edge_constant`. It is the paper's Section-6
  variable `ξ` (scaled by `√(nΔQ)`, not `√(2nΔQ)`), and agrees with `f(δ)` in the `(11)`
  parametrisation. There is no inconsistency with M13.

## E. Requests

1. F1: change `220 → 1000` in `edgeBound_edgeWidth_le`, its docstring and doc §5.5.
2. F2, F3: add `abs_poissonWeight_sub_gaussCell_le` and `edgeScaling_bounds` (statements above,
   both elaborate) to the frozen helper list, and shorten the two proofs in the doc accordingly.
3. F9 (optional): Tau Ceti route for `log_factorial_eq_stirling`; drop `log_stirlingSeq_le`.
4. F5, F7, F8: doc, docstring and README fixes (coordinator).
5. F6: coordinator's choice; either form is correct.
