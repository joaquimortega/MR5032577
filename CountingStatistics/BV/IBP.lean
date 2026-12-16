/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV.Mollify

/-!
# Integration by parts and smooth test fields

For `g ∈ C¹_c` and a `C¹` field `ψ`: `∫ g div ψ = -∫ Dg(ψ)` (integration by parts).  This
gives (B1) (`weightedVariation_le_lintegral`, in `BV.lean`).  For (B2) we build, from the
continuous field `Φ = -((ω - η)₊ / √(|∇g|² + δ)) ∇g`, smooth test fields by mollification:
`ofReal (-∫ Dg(Φ)) ≤ [g]^ω` (`ofReal_neg_integral_le_weightedVariation`).
See `blueprint/M02_BV.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- Integration by parts in a direction `v`: `∫ g ∂ᵥψ = -∫ ∂ᵥg ψ`. -/
theorem integral_smul_fderiv_eq {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) (v : ℂ) :
    ∫ x, g x • fderiv ℝ ψ x v = -∫ x, fderiv ℝ g x v • ψ x := by
  have hDg : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDψ : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDgc : HasCompactSupport fun x => fderiv ℝ g x v :=
    (hgc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable ?_ ?_ ?_
    (fun x _ => hg.differentiable one_ne_zero x) (fun x _ => hψ.differentiable one_ne_zero x)
  · exact (hDg.smul hψ.continuous).integrable_of_hasCompactSupport (hDgc.smul_right)
  · exact (hg.continuous.smul hDψ).integrable_of_hasCompactSupport (hgc.smul_right)
  · exact (hg.continuous.smul hψ.continuous).integrable_of_hasCompactSupport (hgc.smul_right)

/-- Integration by parts: `∫ g div ψ = -∫ Dg(ψ)` for `g ∈ C¹_c` and `ψ ∈ C¹`. -/
theorem integral_mul_divergence {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ z, g z * divergence ψ z = -∫ z, fderiv ℝ g z (ψ z) := by
  have hDg : ∀ v : ℂ, Continuous fun x => fderiv ℝ g x v := fun v =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDgc : ∀ v : ℂ, HasCompactSupport fun x => fderiv ℝ g x v := fun v =>
    (hgc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
  have hre : Continuous fun x => (ψ x).re := Complex.continuous_re.comp hψ.continuous
  have him : Continuous fun x => (ψ x).im := Complex.continuous_im.comp hψ.continuous
  -- real and imaginary parts of the complex identities
  have h1 := congrArg Complex.re (integral_smul_fderiv_eq hg hgc hψ 1)
  have h2 := congrArg Complex.im (integral_smul_fderiv_eq hg hgc hψ Complex.I)
  have hi1 : Integrable fun x => fderiv ℝ g x 1 * (ψ x).re :=
    ((hDg 1).mul hre).integrable_of_hasCompactSupport ((hDgc 1).mul_right)
  have hi2 : Integrable fun x => fderiv ℝ g x Complex.I * (ψ x).im :=
    ((hDg Complex.I).mul him).integrable_of_hasCompactSupport ((hDgc Complex.I).mul_right)
  have hj1 : Integrable fun x => g x • fderiv ℝ ψ x 1 :=
    (hg.continuous.smul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hgc.smul_right
  have hj2 : Integrable fun x => g x • fderiv ℝ ψ x Complex.I :=
    (hg.continuous.smul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hgc.smul_right
  have hk1 : Integrable fun x => fderiv ℝ g x 1 • ψ x :=
    ((hDg 1).smul hψ.continuous).integrable_of_hasCompactSupport ((hDgc 1).smul_right)
  have hk2 : Integrable fun x => fderiv ℝ g x Complex.I • ψ x :=
    ((hDg Complex.I).smul hψ.continuous).integrable_of_hasCompactSupport
      ((hDgc Complex.I).smul_right)
  have e1 : ∫ x, g x * (fderiv ℝ ψ x 1).re = -∫ x, fderiv ℝ g x 1 * (ψ x).re := by
    have := h1
    rw [Complex.neg_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex, ← integral_re hj1,
      ← integral_re hk1] at this
    simpa using this
  have e2 : ∫ x, g x * (fderiv ℝ ψ x Complex.I).im = -∫ x, fderiv ℝ g x Complex.I * (ψ x).im := by
    have := h2
    rw [Complex.neg_im, ← RCLike.im_to_complex, ← RCLike.im_to_complex, ← integral_im hj2,
      ← integral_im hk2] at this
    simpa using this
  have hdec : ∀ x, fderiv ℝ g x (ψ x) =
      fderiv ℝ g x 1 * (ψ x).re + fderiv ℝ g x Complex.I * (ψ x).im := fun x => by
    have h : ψ x = (ψ x).re • (1 : ℂ) + (ψ x).im • Complex.I := by
      apply Complex.ext <;> simp
    have h' := congrArg (fderiv ℝ g x) h
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h'
    rw [h', mul_comm, mul_comm (fderiv ℝ g x Complex.I)]
  have hg1 : Integrable fun x => g x * (fderiv ℝ ψ x 1).re := by
    simpa using hj1.re
  have hg2 : Integrable fun x => g x * (fderiv ℝ ψ x Complex.I).im := by
    simpa using hj2.im
  simp only [divergence, mul_add, hdec]
  rw [integral_add hg1 hg2, integral_add hi1 hi2, e1, e2]
  ring

/-! ### The approximating fields of (B2) -/

/-- The continuous field `-((ω - η)₊ / √(|∇g|² + δ)) ∇g` approximating `-ω ∇g / |∇g|`;
`gradient g z ∈ ℂ` is the gradient vector (`⟪∇g, v⟫ = Dg(v)`, `‖∇g‖ = ‖Dg‖`). -/
noncomputable def gradField (ω : ℂ → ℝ) (η δ : ℝ) (g : ℂ → ℝ) (z : ℂ) : ℂ :=
  -((max (ω z - η) 0 / √(‖fderiv ℝ g z‖ ^ 2 + δ)) • gradient g z)

theorem continuous_gradField {ω : ℂ → ℝ} (hω : Continuous ω) (η : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradField ω η δ g) := by
  have h1 : Continuous (gradient g) := by
    have : gradient g = fun z => (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ g z) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
      (hg.continuous_fderiv one_ne_zero)
  have h2 : Continuous fun z => √(‖fderiv ℝ g z‖ ^ 2 + δ) :=
    Real.continuous_sqrt.comp (((hg.continuous_fderiv one_ne_zero).norm.pow 2).add continuous_const)
  unfold gradField
  refine Continuous.neg (Continuous.smul (Continuous.div ((hω.sub continuous_const).max
    continuous_const) h2 fun z => (Real.sqrt_pos.2 ?_).ne') h1)
  positivity

theorem hasCompactSupport_gradField (ω : ℂ → ℝ) (η δ : ℝ) {g : ℂ → ℝ}
    (hgc : HasCompactSupport g) : HasCompactSupport (gradField ω η δ g) := by
  refine HasCompactSupport.mono (hgc.fderiv (𝕜 := ℝ)) fun z hz => ?_
  by_contra h
  apply hz
  simp [gradField, gradient, Function.notMem_support.1 h]

theorem norm_gradField_le (ω : ℂ → ℝ) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : ℂ → ℝ) (z : ℂ) :
    ‖gradField ω η δ g z‖ ≤ max (ω z - η) 0 := by
  have hn : ‖gradient g z‖ = ‖fderiv ℝ g z‖ := by simp [gradient]
  have hs : 0 < √(‖fderiv ℝ g z‖ ^ 2 + δ) := Real.sqrt_pos.2 (by positivity)
  have hle : ‖fderiv ℝ g z‖ ≤ √(‖fderiv ℝ g z‖ ^ 2 + δ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  unfold gradField
  rw [norm_neg, norm_smul, hn, Real.norm_of_nonneg (div_nonneg (le_max_right _ _) hs.le),
    div_mul_eq_mul_div, div_le_iff₀ hs]
  exact mul_le_mul_of_nonneg_left hle (le_max_right _ _) |>.trans_eq (by ring)

theorem fderiv_apply_gradField (ω : ℂ → ℝ) (η δ : ℝ) (g : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ g z (gradField ω η δ g z) =
      -(max (ω z - η) 0 * ‖fderiv ℝ g z‖ ^ 2 / √(‖fderiv ℝ g z‖ ^ 2 + δ)) := by
  have hn : fderiv ℝ g z (gradient g z) = ‖fderiv ℝ g z‖ ^ 2 := by
    have h1 : (InnerProductSpace.toDual ℝ ℂ (gradient g z)) (gradient g z) =
        inner ℝ (gradient g z) (gradient g z) := InnerProductSpace.toDual_apply_apply
    rw [toDual_gradient, real_inner_self_eq_norm_sq] at h1
    rw [h1, show ‖gradient g z‖ = ‖fderiv ℝ g z‖ by simp [gradient]]
  unfold gradField
  rw [map_neg, map_smul, hn, smul_eq_mul, div_mul_eq_mul_div]

/-- Mollifications of a continuous compactly supported field with `‖Φ‖ ≤ (ω - η)₊` (`η > 0`)
are test fields for `ω` once the radius is small (uniform continuity of `ω`). -/
theorem exists_isTestField_mollify {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {η : ℝ} (hη : 0 < η)
    (hΦω : ∀ z, ‖Φ z‖ ≤ max (ω z - η) 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ → IsTestField ω (mollify φ Φ) := by
  have hK₁ : IsCompact (cthickening 1 (tsupport Φ)) := hΦc.isCompact.cthickening
  obtain ⟨ρ₀, hρ₀, hρ⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁.uniformContinuousOn_of_continuous hω.continuousOn) η hη
  refine ⟨min ρ₀ 1 / 2, by positivity, fun φ hφ => ?_⟩
  have hφ1 : φ.rOut ≤ 1 / 2 := hφ.trans (by have := min_le_right ρ₀ 1; linarith)
  have hφ0 : φ.rOut < ρ₀ := lt_of_le_of_lt hφ (by have := min_le_left ρ₀ 1; linarith)
  refine ⟨contDiff_mollify φ hΦ.locallyIntegrable,
    hasCompactSupport_mollify φ hΦc (subset_tsupport Φ), fun y => ?_⟩
  refine norm_mollify_le φ fun x hx => ?_
  have hxy : dist x y < φ.rOut := mem_ball.1 hx
  by_cases hΦx : Φ x = 0
  · rw [hΦx, norm_zero]; exact hω0 y
  · have hxK : x ∈ tsupport Φ := subset_tsupport Φ hΦx
    have hx1 : x ∈ cthickening 1 (tsupport Φ) := self_subset_cthickening _ hxK
    have hy1 : y ∈ cthickening 1 (tsupport Φ) :=
      mem_cthickening_of_dist_le y x 1 _ hxK (by rw [dist_comm]; linarith)
    have := hρ x hx1 y hy1 (hxy.trans hφ0)
    rw [Real.dist_eq, abs_lt] at this
    exact (hΦω x).trans (max_le (by linarith) (hω0 y))

/-- `∫ Dg(Φ_k) → ∫ Dg(Φ)` for the mollifications `Φ_k` of a continuous compactly supported
field (dominated convergence). -/
theorem tendsto_integral_fderiv_mollify {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) :
    Tendsto (fun k => ∫ z, fderiv ℝ g z (mollify (stdBump k) Φ z)) atTop
      (𝓝 (∫ z, fderiv ℝ g z (Φ z))) := by
  obtain ⟨C, hC⟩ := hΦ.bounded_above_of_compact_support hΦc
  have hcont : ∀ k, Continuous (mollify (stdBump k) Φ) := fun k =>
    (contDiff_mollify (stdBump k) hΦ.locallyIntegrable (n := 0)).continuous
  have hDg : Continuous fun z => fderiv ℝ g z := hg.continuous_fderiv one_ne_zero
  refine tendsto_integral_of_dominated_convergence (fun z => ‖fderiv ℝ g z‖ * C)
    (fun k => (hDg.clm_apply (hcont k)).aestronglyMeasurable)
    ((hDg.norm.mul_const C).integrable_of_hasCompactSupport (hgc.fderiv ℝ).norm.mul_right)
    (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · have : ‖mollify (stdBump k) Φ z‖ ≤ C := norm_mollify_le _ fun y _ => hC y
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left this (norm_nonneg _))
  · exact ((fderiv ℝ g z).continuous.tendsto (Φ z)).comp
      (ContDiffBump.convolution_tendsto_right_of_continuous tendsto_stdBump_rOut hΦ z)

/-- The smoothing step of (B2): a continuous compactly supported field `Φ` with
`‖Φ‖ ≤ (ω - η)₊` (`η > 0`) pairs with `Dg` to at most the weighted variation of `g`. -/
theorem ofReal_neg_integral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω)
    (hω0 : ∀ z, 0 ≤ ω z) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {η : ℝ} (hη : 0 < η)
    (hΦω : ∀ z, ‖Φ z‖ ≤ max (ω z - η) 0) :
    ENNReal.ofReal (-∫ z, fderiv ℝ g z (Φ z)) ≤ weightedVariation ω g := by
  obtain ⟨ε₀, hε₀, hT⟩ := exists_isTestField_mollify hω hω0 hΦ hΦc hη hΦω
  have hev : ∀ᶠ k in atTop, (stdBump k).rOut ≤ ε₀ :=
    ((tendsto_order.1 tendsto_stdBump_rOut).2 ε₀ hε₀).mono fun _ h => h.le
  refine le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_integral_fderiv_mollify hg hgc hΦ hΦc).neg)
    (hev.mono fun k hk => ?_)
  have h := ofReal_integral_le_weightedVariation (hT _ hk) g
  rwa [integral_mul_divergence hg hgc ((hT _ hk).1.of_le (by simp))] at h

end CS
