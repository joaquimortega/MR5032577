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

/-- Integration by parts: `∫ g div ψ = -∫ Dg(ψ)` for `g ∈ C¹_c` and `ψ ∈ C¹`. -/
theorem integral_mul_divergence {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ z, g z * divergence ψ z = -∫ z, fderiv ℝ g z (ψ z) := sorry

/-! ### The approximating fields of (B2) -/

/-- The continuous field `-((ω - η)₊ / √(|∇g|² + δ)) ∇g` approximating `-ω ∇g / |∇g|`;
`gradient g z ∈ ℂ` is the gradient vector (`⟪∇g, v⟫ = Dg(v)`, `‖∇g‖ = ‖Dg‖`). -/
noncomputable def gradField (ω : ℂ → ℝ) (η δ : ℝ) (g : ℂ → ℝ) (z : ℂ) : ℂ :=
  -((max (ω z - η) 0 / √(‖fderiv ℝ g z‖ ^ 2 + δ)) • gradient g z)

theorem continuous_gradField {ω : ℂ → ℝ} (hω : Continuous ω) (η : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradField ω η δ g) := sorry

theorem hasCompactSupport_gradField (ω : ℂ → ℝ) (η δ : ℝ) {g : ℂ → ℝ}
    (hgc : HasCompactSupport g) : HasCompactSupport (gradField ω η δ g) := sorry

theorem norm_gradField_le (ω : ℂ → ℝ) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) (g : ℂ → ℝ) (z : ℂ) :
    ‖gradField ω η δ g z‖ ≤ max (ω z - η) 0 := sorry

theorem fderiv_apply_gradField (ω : ℂ → ℝ) (η δ : ℝ) (g : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ g z (gradField ω η δ g z) =
      -(max (ω z - η) 0 * ‖fderiv ℝ g z‖ ^ 2 / √(‖fderiv ℝ g z‖ ^ 2 + δ)) := sorry

/-- Mollifications of a continuous compactly supported field with `‖Φ‖ ≤ (ω - η)₊` (`η > 0`)
are test fields for `ω` once the radius is small (uniform continuity of `ω`). -/
theorem exists_isTestField_mollify {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {η : ℝ} (hη : 0 < η)
    (hΦω : ∀ z, ‖Φ z‖ ≤ max (ω z - η) 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ → IsTestField ω (mollify φ Φ) :=
  sorry

/-- `∫ Dg(Φ_k) → ∫ Dg(Φ)` for the mollifications `Φ_k` of a continuous compactly supported
field (dominated convergence). -/
theorem tendsto_integral_fderiv_mollify {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) :
    Tendsto (fun k => ∫ z, fderiv ℝ g z (mollify (stdBump k) Φ z)) atTop
      (𝓝 (∫ z, fderiv ℝ g z (Φ z))) := sorry

/-- The smoothing step of (B2): a continuous compactly supported field `Φ` with
`‖Φ‖ ≤ (ω - η)₊` (`η > 0`) pairs with `Dg` to at most the weighted variation of `g`. -/
theorem ofReal_neg_integral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω)
    (hω0 : ∀ z, 0 ≤ ω z) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {η : ℝ} (hη : 0 < η)
    (hΦω : ∀ z, ‖Φ z‖ ≤ max (ω z - η) 0) :
    ENNReal.ofReal (-∫ z, fderiv ℝ g z (Φ z)) ≤ weightedVariation ω g := sorry

end CS
