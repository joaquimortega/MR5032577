/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Mollification

The mollification `f_φ = ρ_φ ⋆ f` by a normalized bump `ρ_φ = φ.normed volume` (`φ` a
`ContDiffBump` centred at `0`, so `ρ_φ ≥ 0`, `∫ ρ_φ = 1`, `ρ_φ(-x) = ρ_φ(x)`,
`support ρ_φ = ball 0 φ.rOut`), for real functions and vector fields `ℂ → ℂ`:
smoothness and support, the `L¹` bound `‖f_φ‖₁ ≤ ‖f‖₁`, `L¹` convergence `f_φ → f` as
`φ.rOut → 0` (B5 of `blueprint/README.md` §5.2; from Tau Ceti), the adjoint identity
`∫ f_φ g = ∫ f g_φ`, `div (ψ_φ) = (div ψ)_φ`, and the estimate (B3): mollification does not
increase the weighted variation, up to the change of the weight on a `φ.rOut`-neighbourhood.
See `blueprint/M02_BV.md`.
-/

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Real Convolution

namespace CS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mollification `f_φ(x) = ∫ ρ_φ(t) f(x - t) dt` of `f`, with `ρ_φ = φ.normed volume`. -/
noncomputable def mollify (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) : ℂ → E :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f

/-- The standard sequence of bumps, with radii `1/(k+2) < 1/(k+1)`. -/
noncomputable def stdBump (k : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / ((k : ℝ) + 2)
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem mollify_apply (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) (x : ℂ) :
    mollify φ f x = ∫ t, φ.normed volume t • f (x - t) := by
  simp [mollify, convolution_def]

theorem tendsto_stdBump_rOut : Tendsto (fun k => (stdBump k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-! ### Smoothness, support, integrability -/

theorem contDiff_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} (hf : LocallyIntegrable f)
    {n : ℕ∞} : ContDiff ℝ n (mollify φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

theorem support_mollify_subset (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hf : Function.support f ⊆ L) : Function.support (mollify φ f) ⊆ thickening φ.rOut L :=
  sorry

theorem tsupport_mollify_subset (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hf : Function.support f ⊆ L) : tsupport (mollify φ f) ⊆ cthickening φ.rOut L := sorry

theorem hasCompactSupport_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hL : IsCompact L) (hf : Function.support f ⊆ L) : HasCompactSupport (mollify φ f) :=
  sorry

theorem integrable_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (mollify φ f) := sorry

/-- Pointwise bound: `‖f_φ(x)‖ ≤ b` if `‖f‖ ≤ b` on `ball x φ.rOut`. -/
theorem norm_mollify_le [CompleteSpace E] (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E}
    (hf : AEStronglyMeasurable f)
    {x : ℂ} {b : ℝ} (hb : ∀ y ∈ ball x φ.rOut, ‖f y‖ ≤ b) : ‖mollify φ f x‖ ≤ b := sorry

/-- Young's inequality with `‖ρ_φ‖₁ = 1`: `‖f_φ‖₁ ≤ ‖f‖₁`. -/
theorem lintegral_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f) : ∫⁻ x, ‖mollify φ f x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := sorry

/-- Minkowski's inequality for the mollification:
`|f_φ(z) - f_φ(w)| ≤ ∫ ρ_φ(t) |f(z - t) - f(w - t)| dt`. -/
theorem enorm_mollify_sub_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f)
    (z w : ℂ) :
    ‖mollify φ f z - mollify φ f w‖ₑ ≤
      ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ‖f (z - t) - f (w - t)‖ₑ := sorry

theorem mollify_sub (φ : ContDiffBump (0 : ℂ)) {f g : ℂ → ℝ} (hf : Integrable f)
    (hg : Integrable g) : mollify φ (f - g) = mollify φ f - mollify φ g := sorry

/-- Mollification commutes with translations. -/
theorem mollify_comp_add_right (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) (h : ℂ) :
    mollify φ (fun z => f (z + h)) = fun x => mollify φ f (x + h) := by
  funext x; simp only [mollify_apply]; congr 1; funext t; rw [sub_add_eq_add_sub]

/-! ### `L¹` convergence (B5) -/

/-- (B5) `‖f_φ - f‖₁ → 0` as `φ.rOut → 0`, for `f ∈ L¹` (Tau Ceti's approximate identity). -/
theorem tendsto_lintegral_mollify_sub {φ : ℕ → ContDiffBump (0 : ℂ)}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0)) {f : ℂ → ℝ} (hf : Integrable f) :
    Tendsto (fun k => ∫⁻ z, ‖mollify (φ k) f z - f z‖ₑ) atTop (𝓝 0) := by
  have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 1) ENNReal.one_ne_top hφ
    (memLp_one_iff_integrable.2 hf)
  refine h.congr fun k => ?_
  rw [eLpNorm_one_eq_lintegral_eNorm
    (((φ k).integrable_normed.integrable_convolution _ hf).sub hf).aestronglyMeasurable]
  rfl

/-! ### Duality and divergence -/

/-- The adjoint identity `∫ f_φ g = ∫ f g_φ` (the bump `ρ_φ` is even). -/
theorem integral_mollify_mul (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f)
    {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, mollify φ f x * g x = ∫ x, f x * mollify φ g x := sorry

/-- The divergence commutes with mollification. -/
theorem divergence_mollify (φ : ContDiffBump (0 : ℂ)) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) : divergence (mollify φ ψ) = mollify φ (divergence ψ) := sorry

/-! ### Mollification and the weighted variation (B3) -/

/-- (B3), global form: `[f_φ]^ω ≤ [f]^{ω'}` whenever `ω x ≤ ω' y` for `dist x y < φ.rOut`. -/
theorem weightedVariation_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ}
    (hf : Integrable f) {ω ω' : ℂ → ℝ} (h : ∀ x y, dist x y < φ.rOut → ω x ≤ ω' y) :
    weightedVariation ω (mollify φ f) ≤ weightedVariation ω' f := sorry

/-- (B3), localised multiplicative form: if `support f ⊆ L` and `ω x ≤ (1 + η) ω y` for
`x ∈ thickening (2 φ.rOut) L`, `dist x y < φ.rOut`, then `[f_φ]^ω ≤ (1 + η) [f]^ω`. -/
theorem weightedVariation_mollify_le_mul (φ : ContDiffBump (0 : ℂ)) {L : Set ℂ}
    (hL : IsCompact L) {f : ℂ → ℝ} (hf : Integrable f) (hfL : Function.support f ⊆ L)
    {ω : ℂ → ℝ} (hω : ∀ z, 0 ≤ ω z) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x y, x ∈ thickening (2 * φ.rOut) L → dist x y < φ.rOut → ω x ≤ (1 + η) * ω y) :
    weightedVariation ω (mollify φ f) ≤ ENNReal.ofReal (1 + η) * weightedVariation ω f := sorry

end CS
