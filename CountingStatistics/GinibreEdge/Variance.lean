/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Determinantal
import CountingStatistics.GinibreEdge.Poisson

/-!
# The number variance of the microscopic dilations of the Ginibre droplet (module M13)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 6–7.

For `Q_R(z) = |z|²/R²` the droplet is `S = D̄(0, R)`, `ΔQ_R = 1/R²` (`CS.qLap_dilatedGinibre`),
the outward normal is `ν(z) = z/R`, `h_n(z, t) = z (1 + t/√(2n))` on `|z| = R`, and the microscopic
dilation (12) is a concentric disc (`CS.edgeDilation_dilatedGinibre`):
`A_n(δ) = D(0, R(1 + δ/√(2n)))` (open) for `δ > 0`, the closed disc for `δ ≤ 0`.
By dilation invariance (`CS.numberVariance_dilate_preimage`) and rotation invariance of the
Ginibre ensemble, the Gram matrix `G_D = [∫_D p_j conj(p_k) e^{-n|z|²} dA]` of a centred disc is
diagonal with entries `1 - G_j(n r²)`, `G_j` the Poisson distribution function
(`CS.gram_ginibre_disc`), so that (`CS.numberVariance_edgeDilation_dilatedGinibre`)

  `Var N_{A_n(δ)} = Σ_{j<n} G_j(x_n) (1 - G_j(x_n))`,   `x_n = n (1 + δ/√(2n))²`.

See `blueprint/M13_GinibreEdge.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## The potential `Q_R` and the sets `A_n(δ)` -/

/-- `ΔQ_R = 1/R²` for `Q_R(z) = |z|²/R²` (quarter Laplacian; true also for `R = 0`, where both
sides vanish). -/
theorem qLap_dilatedGinibre (R : ℝ) (z : ℂ) : qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z = 1 / R ^ 2 := by
  have hf : (fun z : ℂ => ‖z‖ ^ 2 / R ^ 2) = (R ^ 2)⁻¹ • ginibreQ := by
    funext w
    simp [ginibreQ, div_eq_inv_mul]
  have h1 := qLap_ginibreQ z
  rw [qLap] at h1 ⊢
  rw [hf, InnerProductSpace.laplacian_smul _ (contDiff_ginibreQ (k := 2)).contDiffAt, smul_eq_mul,
    mul_div_assoc, h1, mul_one, one_div]

/-- Membership in the tube `S^δ_{Q_R,n}` (p. 6): `R(1 - |δ|/√(2n)) < |w| < R(1 + |δ|/√(2n))`.
Here `h_n(z, t) = z (1 + t/√(2n))` on `|z| = R`; the point `w = 0` is in the tube iff
`|δ| > √(2n)` (take `t = -√(2n)`). -/
theorem mem_edgeTube_dilatedGinibre {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) (δ : ℝ) (w : ℂ) :
    w ∈ edgeTube (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ ↔
      R * (1 - |δ| / √(2 * n)) < ‖w‖ ∧ ‖w‖ < R * (1 + |δ| / √(2 * n)) := by
  have hs : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hq : ∀ z : ℂ, √(2 * n * qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) = √(2 * n) / R := fun z => by
    rw [qLap_dilatedGinibre, mul_one_div, Real.sqrt_div' _ (sq_nonneg R), Real.sqrt_sq hR.le]
  have key : ∀ (z : ℂ) (t : ℝ),
      z + z / R * ((t / (√(2 * n) / R) : ℝ) : ℂ) = z * ((1 + t / √(2 * n) : ℝ) : ℂ) := by
    intro z t
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    have hs' : ((√(2 * n) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    push_cast
    field_simp
  simp only [edgeTube, frontier_closedBall (0 : ℂ) hR.ne', hq, Set.mem_ofPred_eq,
    mem_sphere_iff_norm, sub_zero, key]
  constructor
  · rintro ⟨z, hz, t, ht, rfl⟩
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t / √(2 * n)| < |δ| / √(2 * n) := by
      rw [abs_div, abs_of_pos hs]
      exact div_lt_div_of_pos_right ht hs
    have h4 := abs_add_le 1 (t / √(2 * n))
    have h5 := abs_sub_abs_le_abs_sub 1 (-(t / √(2 * n)))
    rw [abs_one, abs_neg, sub_neg_eq_add] at h5
    rw [abs_one] at h4
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hc : |‖w‖ / R - 1| < |δ| / √(2 * n) := by
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hR]; nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hR]; nlinarith
    refine ⟨if w = 0 then (R : ℂ) else ((R / ‖w‖ : ℝ) : ℂ) * w, ?_,
      √(2 * n) * (‖w‖ / R - 1), ?_, ?_⟩
    · split_ifs with hw
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
    · rw [abs_mul, abs_of_pos hs]
      calc √(2 * n) * |‖w‖ / R - 1| < √(2 * n) * (|δ| / √(2 * n)) :=
            mul_lt_mul_of_pos_left hc hs
        _ = |δ| := by field_simp
    · have e : 1 + √(2 * n) * (‖w‖ / R - 1) / √(2 * n) = ‖w‖ / R := by field_simp; ring
      rw [e]
      split_ifs with hw
      · simp [hw]
      · have hw' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
        have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
        push_cast
        field_simp

/-- **The microscopic dilations of the dilated Ginibre droplet** (12): for `n ≥ 1`,
`A_n(δ) = D(0, R(1 + δ/√(2n)))` for `δ > 0` and `D̄(0, R(1 + δ/√(2n)))` for `δ ≤ 0` (for
`δ < -√(2n)` the closed disc of negative radius is empty, and for `δ = -√(2n)` it is `{0}`). -/
theorem edgeDilation_dilatedGinibre {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) (δ : ℝ) :
    edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ =
      if 0 < δ then ball 0 (R * (1 + δ / √(2 * n)))
      else closedBall 0 (R * (1 + δ / √(2 * n))) := by
  have hs : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  unfold edgeDilation
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · rw [ite_eq_right hδ.not_ge, ite_eq_right hδ.not_gt]
    ext w
    simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_edgeTube_dilatedGinibre hR hn,
      abs_of_neg hδ]
    have hc : 0 < -δ / √(2 * n) := div_pos (neg_pos.2 hδ) hs
    have e : R * (1 - -δ / √(2 * n)) = R * (1 + δ / √(2 * n)) := by ring
    rw [e]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 ⟨lt_of_not_ge h3, h1.trans_lt (by nlinarith)⟩
    · intro h
      refine ⟨h.trans (by nlinarith), fun h' => ?_⟩
      linarith [h'.1]
  · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl 0)]
    ext w
    simp only [mem_union, mem_closedBall, dist_zero_right, mem_edgeTube_dilatedGinibre hR hn,
      abs_zero, zero_div, add_zero, sub_zero, mul_one]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact Or.inl
  · rw [ite_eq_left hδ.le, ite_eq_left hδ]
    ext w
    simp only [mem_union, mem_closedBall, mem_ball, dist_zero_right,
      mem_edgeTube_dilatedGinibre hR hn, abs_of_pos hδ]
    have hc : 0 < δ / √(2 * n) := div_pos hδ hs
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h.trans_lt (by nlinarith)
      · exact h
    · intro h
      by_cases h' : ‖w‖ ≤ R
      · exact Or.inl h'
      · exact Or.inr ⟨by nlinarith, h⟩

/-! ## Dilation invariance -/

/-- **Dilation invariance** of the number variance (general form of `CS.numberVariance_dilate`):
the law (3) of `Q_R(z) = |z|²/R²` is the image of the Ginibre law under `z ↦ R z`, so
`Var_{Q_R} N_A = Var_{Ginibre} N_{R⁻¹ A}` for measurable `A`. -/
theorem numberVariance_dilate_preimage {R : ℝ} (hR : R ≠ 0) (n : ℕ) {A : Set ℂ}
    (hA : MeasurableSet A) :
    numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n A =
      numberVariance ginibreQ n ((fun z : ℂ => R • z) ⁻¹' A) := by
  unfold numberVariance
  have hX : Measurable (linearStatistic (n := n) (A.indicator fun _ => (1 : ℝ))) := by
    unfold linearStatistic
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator hA).comp (measurable_pi_apply j)
  rw [eigenvalueLaw_smul hR, evariance_map_of_measurable (measurable_const_smul R) hX]
  congr 1

/-- `{z : R z ∈ D(0, R ρ)} = D(0, ρ)` for `R > 0`. -/
theorem preimage_smul_ball {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    (fun z : ℂ => R • z) ⁻¹' ball 0 (R * ρ) = ball 0 ρ := by
  ext z
  simp only [mem_preimage, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hR]
  exact mul_lt_mul_iff_right₀ hR

/-- `{z : R z ∈ D̄(0, R ρ)} = D̄(0, ρ)` for `R > 0`. -/
theorem preimage_smul_closedBall {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    (fun z : ℂ => R • z) ⁻¹' closedBall 0 (R * ρ) = closedBall 0 ρ := by
  ext z
  simp only [mem_preimage, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hR]
  exact mul_le_mul_iff_right₀ hR

/-! ## The Gram matrix of a centred disc -/

/-- **Angular orthogonality** for radial weights: `∫ z^j conj(z)^k g(|z|) dx dy = 0` for `j ≠ k`
(rotation by `e^{iπ/(j-k)}` multiplies the integral by `-1`; no integrability needed). -/
theorem integral_pow_mul_conj_pow_mul_radial_of_ne {j k : ℕ} (hjk : j ≠ k) (g : ℝ → ℂ) :
    ∫ z : ℂ, z ^ j * conj z ^ k * g ‖z‖ = 0 := by
  have hjk' : (j : ℂ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
  set θ : ℝ := π / ((j : ℝ) - k) with hθ
  set a : ℂ := cexp (θ * I) with ha_def
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hconj : conj a = cexp (-(θ * I)) := by
    rw [ha_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hc : a ^ j * conj a ^ k = -1 := by
    rw [hconj, ha_def, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    have e : (j : ℂ) * (θ * I) + k * (-(θ * I)) = π * I := by
      rw [hθ]
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_pi_mul_I]
  have hf : ∀ z : ℂ, (a * z) ^ j * conj (a * z) ^ k * g ‖a * z‖ =
      (a ^ j * conj a ^ k) * (z ^ j * conj z ^ k * g ‖z‖) := by
    intro z
    rw [norm_mul, ha, one_mul, map_mul]
    ring
  have key := integral_comp_mul_left_of_norm_eq_one
    (fun z : ℂ => z ^ j * conj z ^ k * g ‖z‖) ha
  simp only [hf, integral_const_mul, hc] at key
  linear_combination (-1 / 2 : ℂ) * key

/-- **Radial integrals** on `ℂ`: `∫ g(|z|) dx dy = 2π ∫_0^∞ y g(y) dy`. -/
theorem integral_radial (g : ℝ → ℝ) :
    ∫ z : ℂ, g ‖z‖ = 2 * π * ∫ y in Ioi (0 : ℝ), y * g y := by
  rw [integral_fun_norm_addHaar volume g, Complex.finrank_real_complex]
  have : volume.real (ball (0 : ℂ) 1) = π := by simp [Measure.real, Complex.volume_ball]
  simp [this, nsmul_eq_mul]
  ring

/-- **The incomplete Gamma integral**:
`(2 n^{j+1}/j!) ∫_0^r y^{2j+1} e^{-n y²} dy = 1 - G_j(n r²)`. -/
theorem integral_gamma_eq_one_sub_poissonCDF (n j : ℕ) (r : ℝ) :
    ∫ y in (0 : ℝ)..r, 2 * (n : ℝ) ^ (j + 1) / j.factorial * (y ^ (2 * j + 1) *
      Real.exp (-(n * y ^ 2))) = 1 - poissonCDF (n * r ^ 2) j := by
  have hF : ∀ y : ℝ, HasDerivAt (fun y => -poissonCDF (n * y ^ 2) j)
      (2 * (n : ℝ) ^ (j + 1) / j.factorial * (y ^ (2 * j + 1) * Real.exp (-(n * y ^ 2)))) y := by
    intro y
    have h := ((hasDerivAt_poissonCDF j (n * y ^ 2)).comp y
      ((hasDerivAt_pow 2 y).const_mul (n : ℝ))).neg
    refine h.congr_deriv ?_
    simp only [poissonWeight, mul_pow, ← pow_mul]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [poissonCDF_zero_left]
  ring

/-- The radial integral of the diagonal Gram entries:
`∫_{|z| ≤ r} |z|^{2j} e^{-n|z|²} dx dy = 2π ∫_0^r y^{2j+1} e^{-n y²} dy` for `r ≥ 0`. -/
theorem integral_norm_pow_mul_exp_closedBall (n j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z : ℂ, ‖z‖ ^ (2 * j) * Real.exp (-(n * ‖z‖ ^ 2)) *
        (closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z =
      2 * π * ∫ y in (0 : ℝ)..r, y ^ (2 * j + 1) * Real.exp (-(n * y ^ 2)) := by
  set g : ℝ → ℝ := fun y => y ^ (2 * j) * Real.exp (-(n * y ^ 2)) *
    (Iic r).indicator (fun _ => (1 : ℝ)) y with hg
  have hg' : (fun z : ℂ => ‖z‖ ^ (2 * j) * Real.exp (-(n * ‖z‖ ^ 2)) *
      (closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z) = fun z => g ‖z‖ := by
    funext z
    simp only [hg, Set.indicator, mem_closedBall, dist_zero_right, mem_Iic]
  rw [hg', integral_radial]
  congr 1
  have hy : ∀ y : ℝ, y * g y =
      (Iic r).indicator (fun y => y ^ (2 * j + 1) * Real.exp (-(n * y ^ 2))) y := by
    intro y
    by_cases h : y ≤ r
    · simp only [hg, Set.indicator, mem_Iic, h, ite_true, mul_one]
      ring
    · simp [hg, Set.indicator, h]
  simp_rw [hy]
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    intervalIntegral.integral_of_le hr]

/-- The Gram matrix only depends on the test function up to a Lebesgue null set. -/
theorem gram_congr_ae {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]} {h₁ h₂ : ℂ → ℂ}
    (h : h₁ =ᵐ[volume] h₂) : gram Q n p h₁ = gram Q n p h₂ := by
  ext j k
  simp only [gram, Matrix.of_apply]
  refine integral_congr_ae ?_
  have h' : h₁ =ᵐ[dA] h₂ := by
    unfold dA
    exact Measure.ae_smul_measure h _
  filter_upwards [h'] with z hz
  rw [hz]

/-- **The Gram matrix of a closed centred disc** for the Ginibre ensemble is diagonal:
`G_{jk} = δ_{jk} (1 - G_j(n r²))`. -/
theorem gram_ginibre_closedBall (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    gram ginibreQ n (ginibrePoly n)
        (fun z => (((closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ)) =
      Matrix.diagonal fun j : Fin n => ((1 - poissonCDF (n * r ^ 2) j : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun y =>
    ((Real.exp (-(n * y ^ 2)) * (Iic r).indicator (fun _ => (1 : ℝ)) y : ℝ) : ℂ) with hg
  have hpt : ∀ z : ℂ, (Real.exp (-((n : ℝ) * ‖z‖ ^ 2)) : ℂ) *
      (((closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ) = g ‖z‖ := by
    intro z
    simp only [hg, Set.indicator, mem_closedBall, dist_zero_right, mem_Iic]
    split_ifs <;> simp
  have hpt2 : ∀ (j k : ℕ) (z : ℂ), (ginibrePoly n j).eval z * conj ((ginibrePoly n k).eval z) *
      (weight ginibreQ n z : ℂ) *
        (((closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ) =
      ((√((n : ℝ) ^ (j + 1) / j.factorial) * √((n : ℝ) ^ (k + 1) / k.factorial) : ℝ) : ℂ) *
        (z ^ j * conj z ^ k * g ‖z‖) := by
    intro j k z
    rw [ginibre_integrand_eq, ← hpt]
    ring
  ext j k
  simp only [gram, Matrix.of_apply]
  simp_rw [hpt2]
  rw [integral_dA, integral_const_mul]
  by_cases hjk : j = k
  · subst hjk
    have h1 : ∀ z : ℂ, z ^ (j : ℕ) * conj z ^ (j : ℕ) * g ‖z‖ =
        ((‖z‖ ^ (2 * (j : ℕ)) * Real.exp (-(n * ‖z‖ ^ 2)) *
          (closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ) := by
      intro z
      rw [← hpt, ← mul_pow, Complex.mul_conj', pow_mul]
      push_cast
      ring
    simp_rw [h1]
    rw [integral_complex_ofReal, integral_norm_pow_mul_exp_closedBall n j hr,
      Matrix.diagonal_apply_eq, ← integral_gamma_eq_one_sub_poissonCDF n j r,
      intervalIntegral.integral_const_mul,
      Real.mul_self_sqrt (by positivity), Complex.real_smul]
    push_cast
    have : (((j : ℕ).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  · rw [integral_pow_mul_conj_pow_mul_radial_of_ne (Fin.val_ne_of_ne hjk) g,
      Matrix.diagonal_apply_ne _ hjk]
    simp

/-- The Gram matrix of any set between the open and the closed centred disc of radius `r`
(the circle is a null set). -/
theorem gram_ginibre_disc (n : ℕ) {r : ℝ} (hr : 0 ≤ r) {D : Set ℂ} (h1 : ball 0 r ⊆ D)
    (h2 : D ⊆ closedBall 0 r) :
    gram ginibreQ n (ginibrePoly n) (fun z => ((D.indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ)) =
      Matrix.diagonal fun j : Fin n => ((1 - poissonCDF (n * r ^ 2) j : ℝ) : ℂ) := by
  have hae : D =ᵐ[volume] closedBall (0 : ℂ) r := by
    rw [ae_eq_set]
    constructor
    · rw [Set.sdiff_eq_empty.2 h2, measure_empty]
    · refine measure_mono_null (fun z hz => ?_) (Measure.addHaar_sphere volume (0 : ℂ) r)
      have hz' : z ∈ closedBall (0 : ℂ) r \ ball 0 r := ⟨hz.1, fun h => hz.2 (h1 h)⟩
      rwa [closedBall_sdiff_ball] at hz'
  rw [← gram_ginibre_closedBall n hr]
  refine gram_congr_ae ?_
  have := (indicator_ae_eq_of_ae_eq_set (f := fun _ : ℂ => (1 : ℝ)) hae)
  filter_upwards [this] with z hz
  rw [hz]

/-- **The number variance of a centred disc** for the Ginibre ensemble:
`Var N_D = Σ_{j<n} G_j(n r²) (1 - G_j(n r²))` for measurable `D(0, r) ⊆ D ⊆ D̄(0, r)`. -/
theorem numberVariance_ginibre_disc (n : ℕ) {r : ℝ} (hr : 0 ≤ r) {D : Set ℂ}
    (hD : MeasurableSet D) (h1 : ball 0 r ⊆ D) (h2 : D ⊆ closedBall 0 r) :
    numberVariance ginibreQ n D = ENNReal.ofReal (edgeSum n (n * r ^ 2)) := by
  have hp := ginibre_isOrthonormalPolys n
  have h := ofReal_setIntegral_setIntegral_sq_norm_corrKernel hp hD
  rw [gram_ginibre_disc n hr h1 h2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Matrix.trace_diagonal, ← Finset.sum_sub_distrib] at h
  rw [numberVariance_eq_kernelVariance hp hD, kernelVariance_corrKernel_eq_ofReal hp]
  congr 1
  apply Complex.ofReal_injective
  rw [h, edgeSum, Complex.ofReal_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => ((poissonCDF (n * r ^ 2) j *
      (1 - poissonCDF (n * r ^ 2) j) : ℝ) : ℂ)) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **The number variance of `A_n(δ)`** for `Q_R(z) = |z|²/R²`: for `n ≥ 1` and
`1 + δ/√(2n) ≥ 0`, `Var N_{A_n(δ)} = Σ_{j<n} G_j(x_n)(1 - G_j(x_n))`, `x_n = n(1 + δ/√(2n))²`. -/
theorem numberVariance_edgeDilation_dilatedGinibre {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ 1 + δ / √(2 * n)) :
    numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
        (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ) =
      ENNReal.ofReal (edgeSum n (n * (1 + δ / √(2 * n)) ^ 2)) := by
  rw [edgeDilation_dilatedGinibre hR hn]
  split_ifs
  · rw [numberVariance_dilate_preimage hR.ne' n measurableSet_ball, preimage_smul_ball hR]
    exact numberVariance_ginibre_disc n hδ measurableSet_ball subset_rfl ball_subset_closedBall
  · rw [numberVariance_dilate_preimage hR.ne' n measurableSet_closedBall,
      preimage_smul_closedBall hR]
    exact numberVariance_ginibre_disc n hδ measurableSet_closedBall ball_subset_closedBall
      subset_rfl

end CS
