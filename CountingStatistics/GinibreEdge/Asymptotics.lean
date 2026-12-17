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
  rw [edgePsi_eq]
  have h0 := gaussTail_nonneg t
  have h1 := gaussTail_le_one t
  rcases le_or_gt 0 t with ht | ht
  · have := gaussTail_le_exp ht
    nlinarith
  · have h2 := gaussTail_le_exp (σ := -t) (by linarith)
    have h3 : gaussTail (-t) = 1 - gaussTail t := by
      have h := re_erfc_add_re_erfc_neg t
      unfold gaussTail
      rw [Complex.ofReal_neg]
      linarith
    rw [h3, neg_sq] at h2
    nlinarith

theorem integrable_edgePsi : Integrable edgePsi :=
  integrable_re_erfc_mul_erfc_neg.div_const 4

/-- `E(σ) - E(σ + h) = π^{-1/2} ∫_σ^{σ+h} e^{-t²} dt`. -/
theorem gaussTail_sub_gaussTail (σ h : ℝ) :
    gaussTail σ - gaussTail (σ + h) = (√π)⁻¹ * ∫ t in σ..σ + h, Real.exp (-t ^ 2) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have h1 : ∀ s, gaussTail s = (√π)⁻¹ * ∫ t in Ioi s, Real.exp (-t ^ 2) := by
    intro s
    unfold gaussTail
    rw [re_erfc_ofReal]
    ring
  rw [h1, h1, ← mul_sub, intervalIntegral.integral_Ioi_sub_Ioi' hint.integrableOn
    hint.integrableOn]

/-- `E` is `π^{-1/2}`-Lipschitz. -/
theorem abs_gaussTail_sub_le (a b : ℝ) : |gaussTail a - gaussTail b| ≤ |a - b| / √π := by
  have h := gaussTail_sub_gaussTail b (a - b)
  rw [add_sub_cancel] at h
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hb : ‖∫ t in b..a, Real.exp (-t ^ 2)‖ ≤ 1 * |a - b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  rw [abs_sub_comm, h, abs_mul, abs_of_pos (inv_pos.2 hπ), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hb) (inv_pos.2 hπ).le

/-- `ψ` is `π^{-1/2}`-Lipschitz (`y ↦ y(1 - y)` is `1`-Lipschitz on `[0, 1]`). -/
theorem abs_edgePsi_sub_le (a b : ℝ) : |edgePsi a - edgePsi b| ≤ |a - b| / √π := by
  rw [edgePsi_eq, edgePsi_eq]
  have e : gaussTail a * (1 - gaussTail a) - gaussTail b * (1 - gaussTail b) =
      (gaussTail a - gaussTail b) * (1 - gaussTail a - gaussTail b) := by ring
  rw [e, abs_mul]
  have h : |1 - gaussTail a - gaussTail b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [gaussTail_nonneg a, gaussTail_nonneg b, gaussTail_le_one a,
      gaussTail_le_one b]
  calc _ ≤ |gaussTail a - gaussTail b| * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact abs_gaussTail_sub_le a b

/-- `t ↦ e^{-t²}` is `1`-Lipschitz (`|2t e^{-t²}| ≤ 1`). -/
theorem abs_exp_neg_sq_sub_le (a b : ℝ) :
    |Real.exp (-a ^ 2) - Real.exp (-b ^ 2)| ≤ |a - b| := by
  have hd : ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun t : ℝ => Real.exp (-t ^ 2)) (-(2 * t) * Real.exp (-t ^ 2)) univ t := by
    intro t _
    have h := (Real.hasDerivAt_exp (-t ^ 2)).comp t ((hasDerivAt_pow 2 t).neg)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [Nat.cast_ofNat]
    ring
  have hb : ∀ t ∈ (univ : Set ℝ), ‖-(2 * t) * Real.exp (-t ^ 2)‖ ≤ 1 := by
    intro t _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_two, abs_of_pos (Real.exp_pos _),
      Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (t ^ 2)
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ
    (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- **Gaussian cell**: `|(h/√π) e^{-σ²} - (E(σ) - E(σ + h))| ≤ h²/√π` for `h ≥ 0`. -/
theorem abs_gauss_cell_le (σ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |h / √π * Real.exp (-σ ^ 2) - (gaussTail σ - gaussTail (σ + h))| ≤ h ^ 2 / √π := by
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hI : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume σ (σ + h) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable _ _
  have e1 : h / √π * Real.exp (-σ ^ 2) - (gaussTail σ - gaussTail (σ + h)) =
      (√π)⁻¹ * ∫ t in σ..σ + h, (Real.exp (-σ ^ 2) - Real.exp (-t ^ 2)) := by
    rw [gaussTail_sub_gaussTail, intervalIntegral.integral_sub intervalIntegrable_const hI,
      intervalIntegral.integral_const]
    simp only [add_sub_cancel_left, smul_eq_mul]
    ring
  have hb : ‖∫ t in σ..σ + h, (Real.exp (-σ ^ 2) - Real.exp (-t ^ 2))‖ ≤ h * |σ + h - σ| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs]
      refine (abs_exp_neg_sq_sub_le σ t).trans ?_
      rw [abs_sub_comm, abs_of_pos (by linarith [ht.1])]
      linarith [ht.2]
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hπ), Real.norm_eq_abs] at *
  rw [add_sub_cancel_left, abs_of_nonneg hh] at hb
  calc _ ≤ (√π)⁻¹ * (h * h) := by gcongr
    _ = _ := by field_simp

/-- **`ψ` cell**: `|h ψ(σ) - ∫_{σ-h}^σ ψ| ≤ h²/√π` for `h ≥ 0`. -/
theorem abs_edgePsi_cell_le (σ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |h * edgePsi σ - ((∫ t in Ioi (σ - h), edgePsi t) - ∫ t in Ioi σ, edgePsi t)| ≤
      h ^ 2 / √π := by
  have hI : IntervalIntegrable edgePsi volume (σ - h) σ :=
    integrable_edgePsi.intervalIntegrable
  have e1 : h * edgePsi σ - ((∫ t in Ioi (σ - h), edgePsi t) - ∫ t in Ioi σ, edgePsi t) =
      ∫ t in σ - h..σ, (edgePsi σ - edgePsi t) := by
    rw [intervalIntegral.integral_Ioi_sub_Ioi' integrable_edgePsi.integrableOn
      integrable_edgePsi.integrableOn, intervalIntegral.integral_sub intervalIntegrable_const hI,
      intervalIntegral.integral_const]
    simp only [sub_sub_cancel, smul_eq_mul]
  have hb : ‖∫ t in σ - h..σ, (edgePsi σ - edgePsi t)‖ ≤ h / √π * |σ - (σ - h)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs]
      refine (abs_edgePsi_sub_le σ t).trans ?_
      rw [abs_of_nonneg (by linarith [ht.2])]
      gcongr
      linarith [ht.1]
  rw [e1]
  rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_nonneg hh] at hb
  refine hb.trans (le_of_eq ?_)
  ring

/-- `∫_c^∞ ψ ≤ (√π/4) erfc c`, the comparison `ψ ≤ e^{-t²}/2`. -/
private theorem integral_Ioi_edgePsi_le_aux (c : ℝ) :
    (∫ t in Ioi c, edgePsi t) ≤ √π / 4 * (erfc c).re := by
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2) / 2) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).div_const 2
  calc (∫ t in Ioi c, edgePsi t) ≤ ∫ t in Ioi c, Real.exp (-t ^ 2) / 2 :=
        setIntegral_mono_on integrable_edgePsi.integrableOn hint.integrableOn measurableSet_Ioi
          fun t _ => edgePsi_le_exp t
    _ = √π / 4 * (erfc c).re := by
        rw [integral_div, integral_Ioi_exp_neg_sq]
        ring

/-- Gaussian tail of `ψ`: `∫_c^∞ ψ ≤ (√π/4) e^{-c²}` for `c ≥ 0`. -/
theorem integral_Ioi_edgePsi_le {c : ℝ} (hc : 0 ≤ c) :
    (∫ t in Ioi c, edgePsi t) ≤ √π / 4 * Real.exp (-c ^ 2) := by
  have h1 := integral_Ioi_edgePsi_le_aux c
  have h2 := re_erfc_le_exp hc
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  nlinarith

/-- `0 ≤ ∫_c^∞ ψ ≤ √π/2`. -/
theorem integral_Ioi_edgePsi_mem (c : ℝ) :
    0 ≤ (∫ t in Ioi c, edgePsi t) ∧ (∫ t in Ioi c, edgePsi t) ≤ √π / 2 := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun t _ => edgePsi_nonneg t, ?_⟩
  have h1 := integral_Ioi_edgePsi_le_aux c
  have h2 := re_erfc_le_two c
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  nlinarith

/-- `c ↦ ∫_c^∞ ψ` is `1/4`-Lipschitz (`0 ≤ ψ ≤ 1/4`). -/
theorem abs_integral_Ioi_edgePsi_sub_le (a b : ℝ) :
    |(∫ t in Ioi a, edgePsi t) - (∫ t in Ioi b, edgePsi t)| ≤ |a - b| / 4 := by
  rw [intervalIntegral.integral_Ioi_sub_Ioi' integrable_edgePsi.integrableOn
    integrable_edgePsi.integrableOn]
  have hb : ‖∫ t in a..b, edgePsi t‖ ≤ 1 / 4 * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (edgePsi_nonneg t), edgePsi_eq]
      nlinarith [sq_nonneg (gaussTail t - 1 / 2)]
  rw [Real.norm_eq_abs, abs_sub_comm b a] at hb
  linarith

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
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [Finset.mem_Ico] at hj
    refine ⟨(Nat.le_ceil (x - L)).trans (Nat.cast_le.2 hj.1), ?_⟩
    have h1 : j ≤ ⌊x + L⌋₊ := by
      have := hj.2
      unfold edgeHi at this
      omega
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le hxL)
  · rw [Nat.card_Ico]
    by_cases hab : edgeHi n x L ≤ edgeLo x L
    · rw [Nat.sub_eq_zero_of_le hab]
      simp only [Nat.cast_zero]
      linarith
    · rw [not_le] at hab
      rw [Nat.cast_sub hab.le]
      have h1 : (edgeHi n x L : ℝ) ≤ x + L + 1 := by
        have : edgeHi n x L ≤ ⌊x + L⌋₊ + 1 := min_le_right _ _
        calc _ ≤ ((⌊x + L⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.2 this
          _ ≤ _ := by push_cast; linarith [Nat.floor_le hxL]
      have h2 : x - L ≤ (edgeLo x L : ℝ) := Nat.le_ceil _
      linarith

/-- The telescoped form of `G_j - E(σ_j)`, `σ_k = (x - k)/√(2x)`, `h = 1/√(2x)`, for
`a ≤ j + 1`: `G_j - E(σ_j) = (e^{-x} e_{a-1}(x) - E(σ_a + h)) +
Σ_{a ≤ k ≤ j} (p_k - (E(σ_k) - E(σ_k + h)))`. -/
theorem poissonCDF_sub_gaussTail_eq (x : ℝ) {a j : ℕ} (h : a ≤ j + 1) :
    poissonCDF x j - gaussTail ((x - j) / √(2 * x)) =
      (Real.exp (-x) * truncExp a x - gaussTail ((x - a) / √(2 * x) + 1 / √(2 * x))) +
        ∑ k ∈ Finset.Ico a (j + 1), (poissonWeight x k -
          (gaussTail ((x - k) / √(2 * x)) - gaussTail ((x - k) / √(2 * x) + 1 / √(2 * x)))) := by
  have key := Finset.sum_Ico_sub
    (fun k : ℕ => gaussTail ((x - (k : ℝ)) / √(2 * x) + 1 / √(2 * x))) h
  have hk : ∀ k : ℕ, (x - ((k + 1 : ℕ) : ℝ)) / √(2 * x) + 1 / √(2 * x) = (x - k) / √(2 * x) := by
    intro k
    push_cast
    ring
  simp only [hk] at key
  rw [Finset.sum_sub_distrib, key, poissonCDF_eq_add_sum_Ico x h]
  ring

/-- **Local normal approximation, cell form**: `p_k` against the Gaussian cell
`E(σ_k) - E(σ_k + h)`, `σ_k = (x - k)/√(2x)`, `h = 1/√(2x)`. -/
theorem abs_poissonWeight_sub_gaussCell_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ}
    (hk : |(k : ℝ) - x| ≤ x / 2)
    (hη : 4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) ≤ 1) :
    |poissonWeight x k - (gaussTail ((x - k) / √(2 * x)) -
        gaussTail ((x - k) / √(2 * x) + 1 / √(2 * x)))| ≤ 8 / x + 1 / (2 * √π * x) := by
  set σ : ℝ := (x - k) / √(2 * x) with hσ
  set h : ℝ := 1 / √(2 * x) with hh
  have hφ : h / √π * Real.exp (-σ ^ 2) =
      Real.exp (-(((k : ℝ) - x) ^ 2 / (2 * x))) / √(2 * π * x) := by
    have h1 : σ ^ 2 = ((k : ℝ) - x) ^ 2 / (2 * x) := by
      rw [hσ, div_pow, Real.sq_sqrt (by positivity)]
      ring
    have h2 : √(2 * π * x) = √(2 * x) * √π := by
      rw [show 2 * π * x = (2 * x) * π by ring, Real.sqrt_mul (by positivity)]
    rw [h1, h2, hh]
    field_simp
  have h2 : h ^ 2 / √π = 1 / (2 * √π * x) := by
    rw [hh, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have h3 := abs_gauss_cell_le σ (show 0 ≤ h by positivity)
  have h4 := abs_poissonWeight_sub_le hx hk hη
  rw [hφ, h2] at h3
  calc _ = |(poissonWeight x k - Real.exp (-(((k : ℝ) - x) ^ 2 / (2 * x))) / √(2 * π * x)) +
        (Real.exp (-(((k : ℝ) - x) ^ 2 / (2 * x))) / √(2 * π * x) -
          (gaussTail σ - gaussTail (σ + h)))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h4 h3)

/-- The error of the normal approximation of `G_j` in the window. -/
noncomputable def edgeCDFErr (x L : ℝ) : ℝ :=
  3 / 2 * Real.exp (-(L ^ 2 / (2 * x))) + (2 * L + 1) * (8 / x + 1 / (2 * √π * x))

/-- The head of the telescoped difference: `|e^{-x} e_{a-1}(x) - E(σ_a + h)| ≤ (3/2) e^{-L²/(2x)}`
for `1 ≤ a < x - L + 1`. -/
private theorem head_le {x L : ℝ} (hx : 0 < x) (hL : 0 ≤ L) {a : ℕ} (ha1 : 1 ≤ a)
    (ha : (a : ℝ) < x - L + 1) :
    |Real.exp (-x) * truncExp a x - gaussTail ((x - a) / √(2 * x) + 1 / √(2 * x))| ≤
      3 / 2 * Real.exp (-(L ^ 2 / (2 * x))) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hs : 0 < √(2 * x) := Real.sqrt_pos.2 (by positivity)
  have hb : (b : ℝ) < x - L := by push_cast at ha; linarith
  have h1 : 0 ≤ Real.exp (-x) * truncExp (b + 1) x := poissonCDF_nonneg hx.le b
  have h2 : Real.exp (-x) * truncExp (b + 1) x ≤ Real.exp (-(L ^ 2 / (2 * x))) := by
    refine (poissonCDF_le_exp hx (by linarith : (b : ℝ) ≤ x)).trans (Real.exp_le_exp.2 ?_)
    rw [neg_le_neg_iff]
    have : L ^ 2 ≤ (x - b) ^ 2 := pow_le_pow_left₀ hL (by linarith) 2
    gcongr
  set c : ℝ := (x - ((b + 1 : ℕ) : ℝ)) / √(2 * x) + 1 / √(2 * x) with hc
  have hc' : L / √(2 * x) ≤ c := by
    rw [hc]
    push_cast
    rw [← add_div, div_le_div_iff_of_pos_right hs]
    linarith
  have hc0 : 0 ≤ c := (div_nonneg hL hs.le).trans hc'
  have h3 : gaussTail c ≤ Real.exp (-(L ^ 2 / (2 * x))) / 2 := by
    refine (gaussTail_le_exp hc0).trans ?_
    gcongr
    have : (L / √(2 * x)) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (div_nonneg hL hs.le) hc' 2
    rwa [div_pow, Real.sq_sqrt (by positivity)] at this
  have h4 := gaussTail_nonneg c
  rw [abs_le]
  constructor <;> linarith

/-- **Normal approximation of the Poisson distribution function** in the window:
`|G_j(x) - E((x - j)/√(2x))| ≤ edgeCDFErr x L` for `x - L ≤ j ≤ x + L`. -/
theorem abs_poissonCDF_sub_gaussTail_le {x L : ℝ} (hx : 1 ≤ x) (hLx : L ≤ x / 2)
    (hη : 4 * L ^ 3 / x ^ 2 + L / x + 1 / (6 * x) ≤ 1) {j : ℕ} (hj1 : x - L ≤ j)
    (hj2 : (j : ℝ) ≤ x + L) :
    |poissonCDF x j - gaussTail ((x - j) / √(2 * x))| ≤ edgeCDFErr x L := by
  have hL : 0 ≤ L := by linarith
  have hx0 : 0 < x := by linarith
  have hxL : 0 < x - L := by linarith
  have ha1 : 1 ≤ ⌈x - L⌉₊ := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [Nat.ceil_eq_zero] at h
    linarith
  have haj : ⌈x - L⌉₊ ≤ j := Nat.ceil_le.2 hj1
  have hax : (⌈x - L⌉₊ : ℝ) < x - L + 1 := Nat.ceil_lt_add_one hxL.le
  have hax' : x - L ≤ (⌈x - L⌉₊ : ℝ) := Nat.le_ceil _
  rw [poissonCDF_sub_gaussTail_eq x (haj.trans (Nat.le_succ j))]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add (head_le hx0 hL ha1 hax) ?_
  have hterm : ∀ k ∈ Finset.Ico ⌈x - L⌉₊ (j + 1),
      |poissonWeight x k - (gaussTail ((x - k) / √(2 * x)) -
        gaussTail ((x - k) / √(2 * x) + 1 / √(2 * x)))| ≤ 8 / x + 1 / (2 * √π * x) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : (⌈x - L⌉₊ : ℝ) ≤ k := Nat.cast_le.2 hk.1
    have hk2 : (k : ℝ) ≤ j := Nat.cast_le.2 (Nat.lt_succ_iff.1 hk.2)
    have hd : |(k : ℝ) - x| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
    refine abs_poissonWeight_sub_gaussCell_le hx (hd.trans hLx) (le_trans ?_ hη)
    have := abs_nonneg ((k : ℝ) - x)
    gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul, Nat.card_Ico]
  have : ((j + 1 - ⌈x - L⌉₊ : ℕ) : ℝ) ≤ 2 * L + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hc : 0 ≤ 8 / x + 1 / (2 * √π * x) := by positivity
  exact mul_le_mul_of_nonneg_right this hc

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
  have hbn : edgeHi n x L ≤ n := min_le_left _ _
  unfold edgeSum
  rw [← Finset.sum_range_add_sum_Ico _ (hab.trans hbn),
    ← Finset.sum_Ico_consecutive _ hab hbn, add_assoc]

/-- Lower tail of the sum: `Σ_{j < edgeLo} G_j(1 - G_j) ≤ x e^{-L²/(2x)}`. -/
theorem sum_lowerTail_le {x L : ℝ} (hx : 0 < x) (hL : 1 ≤ L) :
    ∑ j ∈ Finset.range (edgeLo x L), poissonCDF x j * (1 - poissonCDF x j) ≤
      x * Real.exp (-(L ^ 2 / (2 * x))) := by
  have ha : (⌈x - L⌉₊ : ℝ) ≤ x := by
    rcases le_or_gt (x - L) 0 with h | h
    · rw [Nat.ceil_eq_zero.2 h, Nat.cast_zero]
      exact hx.le
    · have := Nat.ceil_lt_add_one h.le
      linarith
  have hterm : ∀ j ∈ Finset.range (edgeLo x L),
      poissonCDF x j * (1 - poissonCDF x j) ≤ Real.exp (-(L ^ 2 / (2 * x))) := by
    intro j hj
    have hj' : (j : ℝ) < x - L := Nat.lt_ceil.1 (Finset.mem_range.1 hj)
    refine (poissonCDF_mul_one_sub_le hx.le j).1.trans ((poissonCDF_le_exp hx (by linarith)).trans
      (Real.exp_le_exp.2 ?_))
    rw [neg_le_neg_iff]
    have : L ^ 2 ≤ (x - j) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    gcongr
  have := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at this
  refine this.trans ?_
  exact mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le

/-- Upper tail of the sum: `Σ_{edgeHi ≤ j < n} G_j(1 - G_j) ≤ 2x e^{-L²/(4x)}` for `n ≤ 2x`. -/
theorem sum_upperTail_le {x L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : (n : ℝ) ≤ 2 * x) :
    ∑ j ∈ Finset.Ico (edgeHi n x L) n, poissonCDF x j * (1 - poissonCDF x j) ≤
      2 * x * Real.exp (-(L ^ 2 / (4 * x))) := by
  have hterm : ∀ j ∈ Finset.Ico (edgeHi n x L) n,
      poissonCDF x j * (1 - poissonCDF x j) ≤ Real.exp (-(L ^ 2 / (4 * x))) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjn : (j : ℝ) < n := Nat.cast_lt.2 hj.2
    have hx : 0 < x := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hj1 : ⌊x + L⌋₊ + 1 ≤ j := by
      have := hj.1
      unfold edgeHi at this
      omega
    have hj2 : x + L < j := by
      have := Nat.lt_floor_add_one (x + L)
      have h2 : ((⌊x + L⌋₊ + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.2 hj1
      push_cast at h2
      linarith
    refine (poissonCDF_mul_one_sub_le hx.le j).2.trans
      ((one_sub_poissonCDF_le_exp hx (by linarith)).trans (Real.exp_le_exp.2 ?_))
    rw [neg_le_neg_iff]
    have h1 : L ^ 2 ≤ ((j : ℝ) + 1 - x) ^ 2 := pow_le_pow_left₀ hL (by linarith) 2
    have h3 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj.2
    exact div_le_div₀ (sq_nonneg _) h1 (by positivity) (by linarith)
  have := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul, Nat.card_Ico] at this
  refine this.trans ?_
  have hc : ((n - edgeHi n x L : ℕ) : ℝ) ≤ 2 * x := by
    refine le_trans ?_ hn
    exact_mod_cast Nat.sub_le _ _
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

/-- The window part: `|Σ_{window} (G_j(1 - G_j) - ψ(σ_j))| ≤ (2L + 1) edgeCDFErr x L`. -/
theorem abs_sum_window_sub_le {x L : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hLx : L ≤ x / 2)
    (hη : 4 * L ^ 3 / x ^ 2 + L / x + 1 / (6 * x) ≤ 1) (n : ℕ) :
    |∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L),
        (poissonCDF x j * (1 - poissonCDF x j) - edgePsi ((x - j) / √(2 * x)))| ≤
      (2 * L + 1) * edgeCDFErr x L := by
  obtain ⟨hmem, hcard⟩ := edgeWindow_facts (x := x) hL (by linarith) n
  have herr : 0 ≤ edgeCDFErr x L := by unfold edgeCDFErr; positivity
  have hterm : ∀ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L),
      |poissonCDF x j * (1 - poissonCDF x j) - edgePsi ((x - j) / √(2 * x))| ≤ edgeCDFErr x L := by
    intro j hj
    obtain ⟨h1, h2⟩ := hmem j hj
    have hx0 : 0 ≤ x := by linarith
    have h3 := abs_poissonCDF_sub_gaussTail_le hx hLx hη h1 h2
    rw [edgePsi_eq]
    have e : poissonCDF x j * (1 - poissonCDF x j) -
        gaussTail ((x - j) / √(2 * x)) * (1 - gaussTail ((x - j) / √(2 * x))) =
        (poissonCDF x j - gaussTail ((x - j) / √(2 * x))) *
          (1 - poissonCDF x j - gaussTail ((x - j) / √(2 * x))) := by ring
    rw [e, abs_mul]
    have h4 : |1 - poissonCDF x j - gaussTail ((x - j) / √(2 * x))| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [poissonCDF_nonneg hx0 j, poissonCDF_le_one hx0 j,
        gaussTail_nonneg ((x - j) / √(2 * x)), gaussTail_le_one ((x - j) / √(2 * x))]
    calc _ ≤ |poissonCDF x j - gaussTail ((x - j) / √(2 * x))| * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact h3
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard herr

/-- The Riemann sum of `ψ` over the window, with `F(c) = ∫_c^∞ ψ`:
`|h Σ_{a ≤ j < b} ψ(σ_j) - (F(σ_b) - F(σ_a))| ≤ (2L + 1)/(2√π x)`. -/
theorem abs_riemann_window_le {x L : ℝ} (hx : 0 < x) (hL : 0 ≤ L) (n : ℕ)
    (hab : edgeLo x L ≤ edgeHi n x L) :
    |(∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L), edgePsi ((x - j) / √(2 * x))) / √(2 * x) -
        ((∫ t in Ioi ((x - edgeHi n x L) / √(2 * x)), edgePsi t) -
          ∫ t in Ioi ((x - edgeLo x L) / √(2 * x)), edgePsi t)| ≤
      (2 * L + 1) / (2 * √π * x) := by
  obtain ⟨-, hcard⟩ := edgeWindow_facts (x := x) hL (by linarith) n
  set h : ℝ := 1 / √(2 * x) with hh
  have hσ : ∀ j : ℕ, (x - ((j + 1 : ℕ) : ℝ)) / √(2 * x) = (x - j) / √(2 * x) - h := by
    intro j
    rw [hh]
    push_cast
    ring
  have tele := Finset.sum_Ico_sub
    (fun j : ℕ => ∫ t in Ioi ((x - (j : ℝ)) / √(2 * x)), edgePsi t) hab
  simp only [hσ] at tele
  have e : (∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L), edgePsi ((x - j) / √(2 * x))) /
        √(2 * x) -
      ((∫ t in Ioi ((x - edgeHi n x L) / √(2 * x)), edgePsi t) -
        ∫ t in Ioi ((x - edgeLo x L) / √(2 * x)), edgePsi t) =
      ∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L),
        (h * edgePsi ((x - j) / √(2 * x)) -
          ((∫ t in Ioi ((x - j) / √(2 * x) - h), edgePsi t) -
            ∫ t in Ioi ((x - j) / √(2 * x)), edgePsi t)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, tele, hh, div_eq_inv_mul, one_div]
  rw [e]
  have hterm : ∀ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L),
      |h * edgePsi ((x - j) / √(2 * x)) - ((∫ t in Ioi ((x - j) / √(2 * x) - h), edgePsi t) -
        ∫ t in Ioi ((x - j) / √(2 * x)), edgePsi t)| ≤ 1 / (2 * √π * x) := by
    intro j _
    refine (abs_edgePsi_cell_le _ (by positivity)).trans (le_of_eq ?_)
    rw [hh, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul, div_eq_mul_one_div (2 * L + 1)]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The second boundary piece of `integral_window_ends_le`. -/
private theorem abs_integral_window_end_le {x L : ℝ} (hL : 1 ≤ L) (hx : 0 < x)
    (hs : 0 < √(2 * x)) {n : ℕ} (hn : (n : ℝ) ≤ 2 * x) :
    |(∫ t in Ioi ((x - edgeHi n x L) / √(2 * x)), edgePsi t) -
        ∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t| ≤
      x * Real.exp (-(L ^ 2 / (2 * x))) / √(2 * x) := by
  rcases le_or_gt n (⌊x + L⌋₊ + 1) with h | h
  · have hb : edgeHi n x L = n := min_eq_left h
    rw [hb, sub_self, abs_zero]
    positivity
  · have hb : edgeHi n x L = ⌊x + L⌋₊ + 1 := min_eq_right h.le
    have hbn : ((⌊x + L⌋₊ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h.le
    have hxb : x + L < ((⌊x + L⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (x + L)
    rw [hb]
    set σb : ℝ := (x - ((⌊x + L⌋₊ + 1 : ℕ) : ℝ)) / √(2 * x) with hσb
    set σn : ℝ := (x - n) / √(2 * x) with hσn
    have hle : σn ≤ σb := div_le_div_of_nonneg_right (by linarith) hs.le
    have hσb' : σb < -(L / √(2 * x)) := by
      rw [hσb, ← neg_div]
      exact div_lt_div_of_pos_right (by linarith) hs
    have hint := intervalIntegral.integral_Ioi_sub_Ioi' (f := edgePsi) (a := σb) (b := σn)
      integrable_edgePsi.integrableOn integrable_edgePsi.integrableOn
    have hb2 : ‖∫ t in σb..σn, edgePsi t‖ ≤ Real.exp (-(L ^ 2 / (2 * x))) / 2 * |σn - σb| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_ge hle] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (edgePsi_nonneg t)]
      refine (edgePsi_le_exp t).trans ?_
      gcongr
      have h1 : L / √(2 * x) ≤ -t := by linarith [ht.2]
      have h2 : (L / √(2 * x)) ^ 2 ≤ (-t) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by linarith) hs.le) h1 2
      rwa [neg_sq, div_pow, Real.sq_sqrt (by positivity)] at h2
    rw [hint, ← Real.norm_eq_abs]
    refine hb2.trans ?_
    rw [abs_of_nonpos (by linarith)]
    have h3 : σb - σn = (n - ((⌊x + L⌋₊ + 1 : ℕ) : ℝ)) / √(2 * x) := by
      rw [hσb, hσn, ← sub_div]; congr 1; ring
    have h4 : -(σn - σb) ≤ 2 * x / √(2 * x) := by
      rw [neg_sub, h3]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    calc _ ≤ Real.exp (-(L ^ 2 / (2 * x))) / 2 * (2 * x / √(2 * x)) := by gcongr
      _ = _ := by ring

/-- The two boundary pieces of the integral:
`F(σ_a) ≤ (√π/4) e^{-(L-1)²/(2x)}` and `|F(σ_b) - F(σ_n)| ≤ x e^{-L²/(2x)}/√(2x)`. -/
theorem integral_window_ends_le {x L : ℝ} (hL : 1 ≤ L) (hLx : L ≤ x) {n : ℕ}
    (hn : (n : ℝ) ≤ 2 * x) :
    (∫ t in Ioi ((x - edgeLo x L) / √(2 * x)), edgePsi t) ≤
        √π / 4 * Real.exp (-((L - 1) ^ 2 / (2 * x))) ∧
      |(∫ t in Ioi ((x - edgeHi n x L) / √(2 * x)), edgePsi t) -
          ∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t| ≤
        x * Real.exp (-(L ^ 2 / (2 * x))) / √(2 * x) := by
  have hx : 0 < x := by linarith
  have hs : 0 < √(2 * x) := Real.sqrt_pos.2 (by positivity)
  constructor
  · -- the first boundary piece
    have hax : (⌈x - L⌉₊ : ℝ) < x - L + 1 := Nat.ceil_lt_add_one (by linarith)
    set c : ℝ := (L - 1) / √(2 * x) with hc
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hs.le
    have hca : c ≤ (x - edgeLo x L) / √(2 * x) := by
      rw [hc]
      exact div_le_div_of_nonneg_right (by unfold edgeLo; linarith) hs.le
    have h1 : (∫ t in Ioi ((x - edgeLo x L) / √(2 * x)), edgePsi t) ≤ ∫ t in Ioi c, edgePsi t := by
      have := intervalIntegral.integral_Ioi_sub_Ioi' (f := edgePsi) (a := c)
        (b := (x - edgeLo x L) / √(2 * x)) integrable_edgePsi.integrableOn
        integrable_edgePsi.integrableOn
      have h2 : 0 ≤ ∫ t in c..(x - edgeLo x L) / √(2 * x), edgePsi t :=
        intervalIntegral.integral_nonneg hca fun t _ => edgePsi_nonneg t
      linarith
    refine h1.trans ((integral_Ioi_edgePsi_le hc0).trans (le_of_eq ?_))
    rw [hc, div_pow, Real.sq_sqrt (by positivity)]
  · exact abs_integral_window_end_le hL hx hs hn

/-- **The master estimate**: for `1 ≤ L ≤ x/2` with `4L³/x² + L/x + 1/(6x) ≤ 1` and
`x - L ≤ n ≤ 2x`,
`|Σ_{j<n} G_j(x)(1 - G_j(x))/√(2x) - ∫_{(x-n)/√(2x)}^∞ ψ| ≤ edgeBound x L`. -/
theorem abs_edgeSum_sub_integral_le {x L : ℝ} (hL : 1 ≤ L) (hLx : L ≤ x / 2)
    (hη : 4 * L ^ 3 / x ^ 2 + L / x + 1 / (6 * x) ≤ 1) {n : ℕ} (hn1 : x - L ≤ n)
    (hn2 : (n : ℝ) ≤ 2 * x) :
    |edgeSum n x / √(2 * x) - (∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t)| ≤
      edgeBound x L := by
  have hL0 : 0 ≤ L := by linarith
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hs : 0 < √(2 * x) := Real.sqrt_pos.2 (by positivity)
  have hab : edgeLo x L ≤ edgeHi n x L :=
    le_min (Nat.ceil_le.2 hn1) ((Nat.ceil_mono (by linarith)).trans (Nat.ceil_le_floor_add_one _))
  rw [edgeSum_eq_add hab]
  have hlo := sum_lowerTail_le hx0 hL
  have hlo0 : 0 ≤ ∑ j ∈ Finset.range (edgeLo x L), poissonCDF x j * (1 - poissonCDF x j) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (poissonCDF_nonneg hx0.le j) (sub_nonneg.2 (poissonCDF_le_one hx0.le j))
  have hhi := sum_upperTail_le hL0 hn2
  have hhi0 : 0 ≤ ∑ j ∈ Finset.Ico (edgeHi n x L) n, poissonCDF x j * (1 - poissonCDF x j) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (poissonCDF_nonneg hx0.le j) (sub_nonneg.2 (poissonCDF_le_one hx0.le j))
  have hwin := abs_sum_window_sub_le hx hL0 hLx hη n
  have hrie := abs_riemann_window_le hx0 hL0 n hab
  obtain ⟨hend1, hend2⟩ := integral_window_ends_le hL (by linarith : L ≤ x) hn2
  have hF0 := (integral_Ioi_edgePsi_mem ((x - edgeLo x L) / √(2 * x))).1
  rw [Finset.sum_sub_distrib] at hwin
  set A := ∑ j ∈ Finset.range (edgeLo x L), poissonCDF x j * (1 - poissonCDF x j)
  set W := ∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L), poissonCDF x j * (1 - poissonCDF x j)
  set H := ∑ j ∈ Finset.Ico (edgeHi n x L) n, poissonCDF x j * (1 - poissonCDF x j)
  set P := ∑ j ∈ Finset.Ico (edgeLo x L) (edgeHi n x L), edgePsi ((x - j) / √(2 * x))
  set Fa := ∫ t in Ioi ((x - edgeLo x L) / √(2 * x)), edgePsi t
  set Fb := ∫ t in Ioi ((x - edgeHi n x L) / √(2 * x)), edgePsi t
  set Fn := ∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t
  have e : (A + W + H) / √(2 * x) - Fn = A / √(2 * x) + (W - P) / √(2 * x) +
      (P / √(2 * x) - (Fb - Fa)) + (Fb - Fn) - Fa + H / √(2 * x) := by ring
  have h1 : A / √(2 * x) ≤ x * Real.exp (-(L ^ 2 / (2 * x))) / √(2 * x) :=
    div_le_div_of_nonneg_right hlo hs.le
  have h2 : |(W - P) / √(2 * x)| ≤ (2 * L + 1) * edgeCDFErr x L / √(2 * x) := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hwin hs.le
  have h3 : H / √(2 * x) ≤ 2 * x * Real.exp (-(L ^ 2 / (4 * x))) / √(2 * x) :=
    div_le_div_of_nonneg_right hhi hs.le
  have h0 : 0 ≤ A / √(2 * x) := div_nonneg hlo0 hs.le
  have h0' : 0 ≤ H / √(2 * x) := div_nonneg hhi0 hs.le
  have hb := abs_le.1 h2
  have hb2 := abs_le.1 hrie
  have hb3 := abs_le.1 hend2
  unfold edgeBound
  rw [e, abs_le]
  have hsplit : ∀ y z w : ℝ, (y + z + w) / √(2 * x) = y / √(2 * x) + z / √(2 * x) +
      w / √(2 * x) := fun y z w => by ring
  rw [hsplit]
  have c1 : 2 * x * Real.exp (-(L ^ 2 / (2 * x))) / √(2 * x) =
      x * Real.exp (-(L ^ 2 / (2 * x))) / √(2 * x) + x * Real.exp (-(L ^ 2 / (2 * x))) / √(2 * x) :=
    by ring
  constructor <;> linarith [hb.1, hb.2, hb2.1, hb2.2, hb3.1, hb3.2]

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
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 3 / (1 * x + 0) < 1 / 9216 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hu1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe
  set u : ℝ := Real.log x with hu
  rw [one_mul, add_zero, div_lt_iff₀ hx0] at hx
  have hu3 : u ≤ x / 9216 := by nlinarith [sq_nonneg u]
  have hL2 : edgeWidth x ^ 2 = 4 * x * u := Real.sq_sqrt (by positivity)
  have hL0 : 0 ≤ edgeWidth x := Real.sqrt_nonneg _
  have hL3 : edgeWidth x ≤ x / 3 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith
  have hL6 : edgeWidth x ^ 3 ≤ x ^ 2 / 12 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
    have : (edgeWidth x ^ 3) ^ 2 = (4 * x * u) ^ 3 := by rw [← hL2]; ring
    rw [this]
    have : (4 * x * u) ^ 3 = 64 * x ^ 3 * u ^ 3 := by ring
    rw [this]
    nlinarith [pow_pos hx0 3]
  have hL1 : 1 ≤ edgeWidth x := by
    refine Real.one_le_sqrt.2 ?_
    nlinarith
  refine ⟨by linarith, hL1, by linarith, ?_⟩
  have e1 : 4 * edgeWidth x ^ 3 / x ^ 2 ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e2 : edgeWidth x / x ≤ 1 / 3 := by
    rw [div_le_iff₀ hx0]
    linarith
  have e3 : 1 / (6 * x) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- The explicit estimate behind `edgeBound_edgeWidth_le`, for `u = log x`, `L² = 4xu`. -/
private theorem edgeBound_le_aux {x L : ℝ} (hx : 5 ≤ x) (hu : 2 ≤ Real.log x) (hL0 : 0 ≤ L)
    (hL2 : L ^ 2 = 4 * x * Real.log x) : edgeBound x L ≤ 1000 * Real.log x / √x := by
  set u : ℝ := Real.log x with hudef
  have hx0 : 0 < x := by linarith
  have hw : 0 < √x := Real.sqrt_pos.2 hx0
  have hw2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hs : √x ≤ √(2 * x) := Real.sqrt_le_sqrt (by linarith)
  have hL5 : 5 ≤ L := by nlinarith
  have hLw : L ≤ 2 * u * √x := by
    refine (pow_le_pow_iff_left₀ hL0 (by positivity) two_ne_zero).1 ?_
    rw [hL2, mul_pow, mul_pow, hw2]
    nlinarith
  have hLu : L ≤ 4 * x * u / 5 := by nlinarith
  have hexpu : Real.exp (-u) = x⁻¹ := by rw [hudef, Real.exp_neg, Real.exp_log hx0]
  have he1 : Real.exp (-(L ^ 2 / (2 * x))) = (x⁻¹) ^ 2 := by
    rw [hL2, show 4 * x * u / (2 * x) = u + u by field_simp; ring, neg_add, Real.exp_add, hexpu,
      sq]
  have he2 : Real.exp (-(L ^ 2 / (4 * x))) = x⁻¹ := by
    rw [hL2, show 4 * x * u / (4 * x) = u by field_simp, hexpu]
  have he3 : Real.exp (-((L - 1) ^ 2 / (2 * x))) ≤ x⁻¹ := by
    rw [← hexpu]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold edgeBound edgeCDFErr
  rw [he1, he2]
  set y : ℝ := x⁻¹ with hy
  have hxy : x * y = 1 := mul_inv_cancel₀ hx0.ne'
  have hy0 : 0 < y := inv_pos.2 hx0
  have hy5 : y ≤ 1 / 5 := by nlinarith
  have hπ1 : 1 ≤ √π := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have hπ2 : √π ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hc : 8 / x + 1 / (2 * √π * x) ≤ 9 * y := by
    have h1 : 1 / (2 * √π * x) ≤ y := by
      rw [hy, inv_eq_one_div]
      exact one_div_le_one_div_of_le hx0 (by nlinarith)
    have h2 : 8 / x = 8 * y := by rw [hy]; field_simp
    linarith
  have h1 : 2 * L + 1 ≤ 3 * L := by linarith
  have herr : (2 * L + 1) * (3 / 2 * y ^ 2 + (2 * L + 1) * (8 / x + 1 / (2 * √π * x))) ≤
      325 * u := by
    have h2 : 3 / 2 * y ^ 2 + (2 * L + 1) * (8 / x + 1 / (2 * √π * x)) ≤
        3 / 2 * y ^ 2 + 27 * L * y := by
      have : (2 * L + 1) * (8 / x + 1 / (2 * √π * x)) ≤ 3 * L * (9 * y) :=
        mul_le_mul h1 hc (by positivity) (by linarith)
      linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
    have h4 : L * y ^ 2 ≤ 4 / 25 * u := by
      have : L * y ^ 2 ≤ 4 * x * u / 5 * y ^ 2 := by gcongr
      have e : 4 * x * u / 5 * y ^ 2 = 4 * u / 5 * y * (x * y) := by ring
      rw [e, hxy] at this
      nlinarith
    have h5 : L ^ 2 * y = 4 * u := by rw [hL2]; nlinarith
    nlinarith
  have hN : 2 * x * y ^ 2 + (2 * L + 1) * (3 / 2 * y ^ 2 +
      (2 * L + 1) * (8 / x + 1 / (2 * √π * x))) + 2 * x * y ≤ 327 * u := by
    have e1 : 2 * x * y ^ 2 = 2 * y := by linear_combination (2 * y) * hxy
    linarith
  have hN0 : 0 ≤ 2 * x * y ^ 2 + (2 * L + 1) * (3 / 2 * y ^ 2 +
      (2 * L + 1) * (8 / x + 1 / (2 * √π * x))) + 2 * x * y := by positivity
  have T1 : (2 * x * y ^ 2 + (2 * L + 1) * (3 / 2 * y ^ 2 +
      (2 * L + 1) * (8 / x + 1 / (2 * √π * x))) + 2 * x * y) / √(2 * x) ≤ 327 * (u / √x) := by
    calc _ ≤ (2 * x * y ^ 2 + (2 * L + 1) * (3 / 2 * y ^ 2 +
          (2 * L + 1) * (8 / x + 1 / (2 * √π * x))) + 2 * x * y) / √x :=
          div_le_div_of_nonneg_left hN0 hw hs
      _ ≤ 327 * u / √x := div_le_div_of_nonneg_right hN hw.le
      _ = _ := by ring
  have T4 : (2 * L + 1) / (2 * √π * x) ≤ 3 * (u / √x) := by
    calc (2 * L + 1) / (2 * √π * x) ≤ 3 * L / (2 * x) :=
          div_le_div₀ (by positivity) h1 (by positivity) (by nlinarith)
      _ ≤ 3 * u / √x := by
          rw [div_le_div_iff₀ (by positivity) hw]
          nlinarith
      _ = _ := by ring
  have T5 : √π / 4 * Real.exp (-((L - 1) ^ 2 / (2 * x))) ≤ u / √x := by
    have h1 : √π / 4 * Real.exp (-((L - 1) ^ 2 / (2 * x))) ≤ y := by
      calc _ ≤ 1 * y := by gcongr; linarith
        _ = y := one_mul y
    have h2 : y ≤ 1 / √x := by
      rw [hy, inv_eq_one_div]
      refine one_div_le_one_div_of_le hw ?_
      nlinarith
    have h3 : 1 / √x ≤ u / √x := div_le_div_of_nonneg_right (by linarith) hw.le
    linarith
  have : 1000 * u / √x = 1000 * (u / √x) := by ring
  rw [this]
  have hq : 0 ≤ u / √x := by positivity
  linarith

/-- An explicit rate: `edgeBound x L(x) ≤ 1000 log x/√x` for `x ≥ e²` (numerically the ratio
is at most `109`). -/
theorem edgeBound_edgeWidth_le {x : ℝ} (hx : Real.exp 2 ≤ x) :
    edgeBound x (edgeWidth x) ≤ 1000 * Real.log x / √x := by
  have hx5 : 5 ≤ x := by linarith [Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)]
  have hx0 : 0 < x := by linarith
  refine edgeBound_le_aux hx5 ((Real.le_log_iff_exp_le hx0).2 hx) (Real.sqrt_nonneg _) ?_
  exact Real.sq_sqrt (by have := (Real.le_log_iff_exp_le hx0).2 hx; positivity)

/-- `edgeBound x L(x) → 0` (it is `O(log x/√x)`). -/
theorem tendsto_edgeBound : Tendsto (fun x => edgeBound x (edgeWidth x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1000 * Real.log x / √x) atTop (𝓝 0) := by
    have := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      ).const_mul 1000
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    rw [Real.sqrt_eq_rpow, mul_div_assoc]
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hL : 0 ≤ edgeWidth x := Real.sqrt_nonneg _
    unfold edgeBound edgeCDFErr
    positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
    exact edgeBound_edgeWidth_le hx

/-- **The edge sum is a Riemann sum of `ψ`**: for every `K`, uniformly in `n` with
`|n - x| ≤ K√x`, `Σ_{j<n} G_j(x)(1 - G_j(x))/√(2x) - ∫_{(x-n)/√(2x)}^∞ ψ → 0` as `x → ∞`. -/
theorem edgeSum_approx (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, |(n : ℝ) - x| ≤ K * √x →
      |edgeSum n x / √(2 * x) - (∫ t in Ioi ((x - n) / √(2 * x)), edgePsi t)| ≤ ε := by
  have hb : ∀ᶠ x : ℝ in atTop, edgeBound x (edgeWidth x) ≤ ε :=
    tendsto_edgeBound.eventually (ge_mem_nhds hε)
  have hlog : ∀ᶠ x : ℝ in atTop, K ^ 2 / 4 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [eventually_edgeWidth, hb, hlog, eventually_ge_atTop (K ^ 2)]
    with x ⟨hx1, hL1, hLx, hη⟩ hbx hlx hKx
  intro n hn
  have hx0 : 0 < x := by linarith
  have hw : 0 < √x := Real.sqrt_pos.2 hx0
  have hw2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hKL : K * √x ≤ edgeWidth x := by
    rcases le_or_gt K 0 with hK | hK
    · exact (mul_nonpos_of_nonpos_of_nonneg hK hw.le).trans (Real.sqrt_nonneg _)
    · refine (Real.le_sqrt' (by positivity)).2 ?_
      rw [mul_pow, hw2]
      nlinarith
  have hKx' : K * √x ≤ x := by
    have : |K| ≤ √x := Real.abs_le_sqrt hKx
    calc K * √x ≤ |K| * √x := mul_le_mul_of_nonneg_right (le_abs_self K) hw.le
      _ ≤ √x * √x := mul_le_mul_of_nonneg_right this hw.le
      _ = x := by rw [← sq, hw2]
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  exact (abs_edgeSum_sub_integral_le hL1 hLx hη (by linarith) (by linarith [hKx'])).trans hbx

/-- The edge scaling `x = n ρ²`, `ρ = 1 + δ/√(2n)`: `√(2x) = √(2n) ρ`,
`x - n = √(2n) δ + δ²/2` and `(x - n)/√(2x) - δ = -δ²/(2√(2n) ρ)`. -/
theorem edgeScaling {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hρ : 0 < 1 + δ / √(2 * n)) :
    √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) = √(2 * n) * (1 + δ / √(2 * n)) ∧
      n * (1 + δ / √(2 * n)) ^ 2 - n = √(2 * n) * δ + δ ^ 2 / 2 ∧
      (n * (1 + δ / √(2 * n)) ^ 2 - n) / √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) - δ =
        -(δ ^ 2 / (2 * √(2 * n) * (1 + δ / √(2 * n)))) := by
  set t : ℝ := √(2 * n)
  have ht2 : t ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have htpos : 0 < t := Real.sqrt_pos.2 (by positivity)
  set ρ : ℝ := 1 + δ / t with hρdef
  have h1 : √(2 * (n * ρ ^ 2)) = t * ρ := by
    rw [show 2 * ((n : ℝ) * ρ ^ 2) = 2 * n * ρ ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hρ.le]
  have h2 : (n : ℝ) * ρ ^ 2 - n = t * δ + δ ^ 2 / 2 := by
    have hn' : (n : ℝ) = t ^ 2 / 2 := by linarith
    rw [hρdef, hn']
    field_simp
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hρ' : t * ρ = t + δ := by rw [hρdef]; field_simp
  field_simp
  linear_combination (-2 * δ) * hρ'

/-- Scaling bounds for `x = nρ²`, `ρ = 1 + δ/√(2n)`, uniformly for `|δ| ≤ D`, `n ≥ 2D² + 1`:
`1/2 ≤ ρ ≤ 3/2`, `x ≥ n/4`, `|n - x| ≤ (2√2 D + D²) √x`, `|(x - n)/√(2x) - δ| ≤ D²/√(2n)` and
`|ρ - 1| ≤ D/√(2n)`. -/
theorem edgeScaling_bounds {D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : 2 * D ^ 2 + 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Icc (-D) D) :
    1 / 2 ≤ 1 + δ / √(2 * n) ∧ 1 + δ / √(2 * n) ≤ 3 / 2 ∧
      (n : ℝ) / 4 ≤ n * (1 + δ / √(2 * n)) ^ 2 ∧
        |(n : ℝ) - n * (1 + δ / √(2 * n)) ^ 2| ≤
          (2 * √2 * D + D ^ 2) * √(n * (1 + δ / √(2 * n)) ^ 2) ∧
        |(n * (1 + δ / √(2 * n)) ^ 2 - n) / √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) - δ| ≤
          D ^ 2 / √(2 * n) ∧
        |1 + δ / √(2 * n) - 1| ≤ D / √(2 * n) := by
  have hn0 : (1 : ℝ) ≤ n := by nlinarith [sq_nonneg D]
  have hn' : n ≠ 0 := by rintro rfl; norm_num at hn0
  set t : ℝ := √(2 * n) with ht
  have ht2 : t ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have htpos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have h2D : 2 * D ≤ t := by nlinarith [sq_nonneg (t - 2 * D)]
  have hδD : |δ| ≤ D := abs_le.2 ⟨hδ.1, hδ.2⟩
  have hδt : |δ / t| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
    linarith
  obtain ⟨hl, hu⟩ := abs_le.1 hδt
  set ρ : ℝ := 1 + δ / t with hρdef
  have hρ1 : 1 / 2 ≤ ρ := by rw [hρdef]; linarith
  have hρ2 : ρ ≤ 3 / 2 := by rw [hρdef]; linarith
  obtain ⟨h1, h2, h3⟩ := edgeScaling hn' (by linarith : 0 < ρ)
  simp only [← ht, ← hρdef] at h1 h2 h3
  have hρsq : 1 / 4 ≤ ρ ^ 2 := by nlinarith
  have hnρ := mul_le_mul_of_nonneg_left hρsq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine ⟨hρ1, hρ2, by nlinarith, ?_, ?_, ?_⟩
  · have hsq : √((n : ℝ) * ρ ^ 2) = √n * ρ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn0
    have h2' : t = √2 * √n := by rw [ht, Real.sqrt_mul (by norm_num)]
    rw [hsq, abs_sub_comm, h2, h2']
    have hδ2 : δ ^ 2 ≤ D ^ 2 := by nlinarith [abs_nonneg δ, sq_abs δ]
    have h5 : |√2 * √n * δ + δ ^ 2 / 2| ≤ √2 * √n * D + D ^ 2 / 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hδD (by positivity)
      · rw [abs_of_nonneg (by positivity)]
        linarith
    refine h5.trans ?_
    have hs2 : 0 ≤ √2 := Real.sqrt_nonneg 2
    nlinarith [mul_nonneg hs2 (Real.sqrt_nonneg (n : ℝ)), mul_nonneg hD (Real.sqrt_nonneg (n : ℝ)),
      mul_nonneg (mul_nonneg hs2 hD) (Real.sqrt_nonneg (n : ℝ)),
      mul_nonneg (sq_nonneg D) (sub_nonneg.2 hsn)]
  · rw [h3, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) htpos]
    have hδ2 : δ ^ 2 ≤ D ^ 2 := by nlinarith [abs_nonneg δ, sq_abs δ]
    nlinarith [mul_nonneg (sq_nonneg D) htpos.le, mul_nonneg htpos.le (sub_nonneg.2 hδ2)]
  · rw [add_sub_cancel_left, abs_div, abs_of_pos htpos]
    exact div_le_div_of_nonneg_right hδD htpos.le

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
  have hs2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  set A : ℝ := S / √(2 * x) with hA
  have h1 : S / √n = √2 * ρ * A := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : √(2 * x) = 0 := by simpa using hx
      rw [hA, this]
      simp
    · have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
      rw [hx, Real.sqrt_mul (by norm_num)] at hA
      rw [hA]
      field_simp
  rw [h1, edgeProfile_div_sqrt_pi]
  have hF := integral_Ioi_edgePsi_mem σ
  have e : √2 * ρ * A - √2 * ∫ t in Ioi δ, edgePsi t = √2 * (ρ * (A - ∫ t in Ioi σ, edgePsi t) +
      (ρ - 1) * (∫ t in Ioi σ, edgePsi t) +
        ((∫ t in Ioi σ, edgePsi t) - ∫ t in Ioi δ, edgePsi t)) := by ring
  rw [e, abs_mul, abs_of_pos hs2]
  have h2 : |ρ * (A - ∫ t in Ioi σ, edgePsi t) + (ρ - 1) * (∫ t in Ioi σ, edgePsi t) +
      ((∫ t in Ioi σ, edgePsi t) - ∫ t in Ioi δ, edgePsi t)| ≤
      (3 / 2 * |A - ∫ t in Ioi σ, edgePsi t| + |ρ - 1| * (√π / 2)) + |σ - δ| / 4 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_right hρ2 (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg hF.1]
      exact mul_le_mul_of_nonneg_left hF.2 (abs_nonneg _)
    · exact (abs_integral_Ioi_edgePsi_sub_le σ δ)
  have h3 : 3 / √2 = √2 * (3 / 2) := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp
    nlinarith
  calc _ ≤ √2 * ((3 / 2 * |A - ∫ t in Ioi σ, edgePsi t| + |ρ - 1| * (√π / 2)) +
        |σ - δ| / 4) := mul_le_mul_of_nonneg_left h2 hs2.le
    _ = _ := by rw [h3]; ring

/-- **Theorem 1.2 for the Ginibre ensemble, analytic part**:
`n^{-1/2} Σ_{j<n} G_j(x_n)(1 - G_j(x_n)) → f(δ)/√π` for `x_n = n(1 + δ/√(2n))²`, uniformly for
`δ ∈ [-D, D]`. -/
theorem tendstoUniformlyOn_edgeSum (D : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => edgeSum n (n * (1 + δ / √(2 * n)) ^ 2) / √n)
      (fun δ => edgeProfile δ / √π) atTop (Icc (-D) D) := by
  rcases lt_or_ge D 0 with hD | hD
  · rw [Set.Icc_eq_empty (by linarith)]
    exact tendstoUniformlyOn_empty
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K : ℝ := 2 * √2 * D + D ^ 2
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (edgeSum_approx K (by positivity : 0 < ε / 6))
  set B : ℝ := √2 * (D * (√π / 2) + D ^ 2 / 4) with hB
  have h3 : ∀ᶠ n : ℕ in atTop, 2 * B / ε < √(2 * (n : ℝ)) :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop ⌈2 * D ^ 2 + 1⌉₊,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * X), h3] with n hn hnX hnB δ hδ
  have hn' : 2 * D ^ 2 + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  obtain ⟨hρ1, hρ2, hx4, hdiff, hσ, hρ⟩ := edgeScaling_bounds hD hn' hδ
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hn'
    nlinarith [sq_nonneg D]
  have hρpos : 0 < 1 + δ / √(2 * (n : ℝ)) := by linarith
  have hs := (edgeScaling hn0 hρpos).1
  have happrox := hX (n * (1 + δ / √(2 * n)) ^ 2) (by linarith) n hdiff
  have key := abs_div_sqrt_sub_edgeProfile_le (S := edgeSum n (n * (1 + δ / √(2 * n)) ^ 2))
    (n := n) hρpos hρ2 hs (σ := (n * (1 + δ / √(2 * n)) ^ 2 - n) /
      √(2 * (n * (1 + δ / √(2 * n)) ^ 2))) (δ := δ)
  have ht : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hπ : 0 ≤ √π / 2 := by positivity
  have h4 : √2 * (|1 + δ / √(2 * n) - 1| * (√π / 2) +
      |(n * (1 + δ / √(2 * n)) ^ 2 - n) / √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) - δ| / 4) ≤
      B / √(2 * n) := by
    calc _ ≤ √2 * (D / √(2 * n) * (√π / 2) + D ^ 2 / √(2 * n) / 4) := by gcongr
      _ = B / √(2 * n) := by rw [hB]; ring
  have h5 : B / √(2 * (n : ℝ)) < ε / 2 := by
    rw [div_lt_iff₀ ht]
    rw [div_lt_iff₀ hε] at hnB
    linarith
  have h6 : 3 / √2 * (ε / 6) ≤ ε / 2 := by
    have : 3 / √2 ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    nlinarith
  rw [Real.dist_eq, abs_sub_comm]
  have h7 : 3 / √2 * |edgeSum n (n * (1 + δ / √(2 * n)) ^ 2) /
      √(2 * (n * (1 + δ / √(2 * n)) ^ 2)) - ∫ t in Ioi ((n * (1 + δ / √(2 * n)) ^ 2 - n) /
        √(2 * (n * (1 + δ / √(2 * n)) ^ 2))), edgePsi t| ≤ 3 / √2 * (ε / 6) :=
    mul_le_mul_of_nonneg_left happrox (by positivity)
  linarith

end CS
