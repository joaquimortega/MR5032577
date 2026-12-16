/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.GinibreEdge.Poisson

/-!
# Asymptotics of `Σ_{j<n} G_j (1 - G_j)` at the edge (module M13)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 6–7.

With `G_j(x) = P(N_x ≤ j)` (`CS.poissonCDF`), `h = 1/√(2x)` and `σ_j = (x - j) h`, the Poisson
distribution function is close to the Gaussian tail `E(σ) = erfc(σ)/2` (`CS.gaussTail`) in the
window `|j - x| ≤ L`, `L = √(4 x log x)` (`CS.edgeWidth`), and negligible outside it (Chernoff).
Since `E(σ)(1 - E(σ)) = ψ(σ) = erfc(σ) erfc(-σ)/4` (`CS.edgePsi`, the integrand of `f(δ)`), the
sum `h Σ_{j<n} G_j(1 - G_j)` is a Riemann sum of `ψ` with step `h`:

  `|h Σ_{j<n} G_j(x)(1 - G_j(x)) - ∫_{(x-n)h}^∞ ψ| ≤ edgeBound x L → 0`

(`CS.abs_edgeSum_sub_integral_le`, `CS.edgeSum_approx`). For `x_n = n(1 + δ/√(2n))²`,
`(x_n - n) h → δ` and `1/(h √n) → √2`, so `n^{-1/2} Σ_{j<n} G_j(x_n)(1 - G_j(x_n)) →
√2 ∫_δ^∞ ψ = f(δ)/√π`, uniformly for `δ` in compact sets (`CS.tendstoUniformlyOn_edgeSum`).

See `blueprint/M13_GinibreEdge.md`.
-/

open MeasureTheory Set Filter
open scoped Topology Real Nat

namespace CS

/-! ## The Gaussian tail and the integrand of `f(δ)` -/

/-- The Gaussian tail `E(σ) = erfc(σ)/2 = π^{-1/2} ∫_σ^∞ e^{-t²} dt`. -/
noncomputable def gaussTail (σ : ℝ) : ℝ := (erfc σ).re / 2

/-- The integrand `ψ(t) = erfc(t) erfc(-t)/4` of `f(δ) = √(2π) ∫_δ^∞ ψ` (Theorem 1.2). -/
noncomputable def edgePsi (t : ℝ) : ℝ := (erfc t * erfc (-t)).re / 4

theorem edgeProfile_eq_integral_edgePsi (δ : ℝ) :
    edgeProfile δ = √(2 * π) * ∫ t in Ioi δ, edgePsi t :=
  rfl

/-- `ψ = E (1 - E)`. -/
theorem edgePsi_eq (t : ℝ) : edgePsi t = gaussTail t * (1 - gaussTail t) := by
  have h := re_erfc_add_re_erfc_neg t
  unfold edgePsi gaussTail
  rw [re_erfc_mul_erfc_neg]
  have h' : (erfc (-t)).re = 2 - (erfc t).re := by linarith
  rw [h']
  ring

theorem gaussTail_nonneg (σ : ℝ) : 0 ≤ gaussTail σ :=
  div_nonneg (re_erfc_nonneg σ) zero_le_two

theorem gaussTail_le_one (σ : ℝ) : gaussTail σ ≤ 1 := by
  have := re_erfc_le_two σ
  unfold gaussTail
  linarith

/-- `E(σ) ≤ e^{-σ²}/2` for `σ ≥ 0`. -/
theorem gaussTail_le_exp {σ : ℝ} (hσ : 0 ≤ σ) : gaussTail σ ≤ Real.exp (-σ ^ 2) / 2 := by
  have := re_erfc_le_exp hσ
  unfold gaussTail
  linarith

theorem edgePsi_nonneg (t : ℝ) : 0 ≤ edgePsi t :=
  div_nonneg (re_erfc_mul_erfc_neg_nonneg t) (by norm_num)

/-- `ψ(t) ≤ e^{-t²}/2` (`ψ(t) ≤ E(|t|)`). -/
theorem edgePsi_le_exp (t : ℝ) : edgePsi t ≤ Real.exp (-t ^ 2) / 2 := by
  sorry

theorem integrable_edgePsi : Integrable edgePsi :=
  integrable_re_erfc_mul_erfc_neg.div_const 4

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

/-! ## The window -/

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

/-! ## The master estimate -/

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

/-! ## The limit -/

theorem edgeSum_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ edgeSum n x :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (poissonCDF_nonneg hx j) (sub_nonneg.2 (poissonCDF_le_one hx j))

/-- Eventually `n ≠ 0` and `1 + δ/√(2n) > 0` for all `δ ∈ [-D, D]` (namely for `2n > D²`). -/
theorem eventually_one_add_div_sqrt_pos (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, n ≠ 0 ∧ ∀ δ ∈ Icc (-D) D, 0 < 1 + δ / √(2 * n) := by
  filter_upwards [eventually_ge_atTop (⌈D ^ 2⌉₊ + 1)] with n hn
  have hn' : (D ^ 2 : ℝ) < n := by
    have h1 : D ^ 2 ≤ (⌈D ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈D ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  refine ⟨by rintro rfl; simp at hn, fun δ hδ => ?_⟩
  have hs : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg D])
  have hδD : |δ| ≤ |D| := (abs_le.2 ⟨hδ.1, hδ.2⟩).trans (le_abs_self D)
  have hD : |D| < √(2 * (n : ℝ)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg D) (by nlinarith [sq_nonneg D])
  have h3 : -1 < δ / √(2 * n) := by
    rw [lt_div_iff₀ hs]
    linarith [neg_abs_le δ]
  linarith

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
  rw [edgeProfile_eq_integral_edgePsi, Real.sqrt_mul zero_le_two]
  have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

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

end CS
