/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV.Basic
import CountingStatistics.BV.Mollify
import CountingStatistics.BV.IBP
import CountingStatistics.Perimeter

/-!
# Weighted bounded variation

Toolbox for the weighted total variation of Section 3 (corrected definition, NOTEBOOK N-02),
items (B1)–(B7) of `blueprint/README.md` §5.2:

* (B1) `weightedVariation_le_lintegral`: `[g]^ω ≤ ∫ |∇g| ω` for `g ∈ C¹_c` (pinned);
* (B2) `lintegral_le_weightedVariation`: `∫ |∇g| ω ≤ [g]^ω` for `g ∈ C¹_c` and a
  continuous weight `ω ≥ 0` everywhere (the first pin, with `0 < ω` only on `tsupport g`, was
  false: if `ω < 0` somewhere there is no test field);
* (B3) `weightedVariation_mollify_le`, `weightedVariation_mollify_le_mul` (`BV/Mollify.lean`);
* (B4) `weightedVariation_le_liminf` (`BV/Basic.lean`);
* (B5) `tendsto_lintegral_mollify_sub` (`BV/Mollify.lean`);
* (B6) `weightedVariation_le_of_le_on`, `weightedVariation_const_mul` (`BV/Basic.lean`);
* (B7) `lintegral_norm_sub_comp_add_le`: `∫ |f(z + h) - f(z)| ≤ |h| [f]^1` (Tau Ceti).

See `blueprint/M02_BV.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The integrand `J_j` of (B2) is between `0` and `ω a`, in real variables. -/
theorem gradJ_bounds {w a η δ : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hη : 0 ≤ η) (hδ : 0 < δ) :
    0 ≤ max (w - η) 0 * a ^ 2 / √(a ^ 2 + δ) ∧ max (w - η) 0 * a ^ 2 / √(a ^ 2 + δ) ≤ w * a := by
  have hs : 0 < √(a ^ 2 + δ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs]
  have h1 : max (w - η) 0 ≤ w := max_le (by linarith) hw
  have h2 : a ≤ √(a ^ 2 + δ) := Real.le_sqrt_of_sq_le (by linarith)
  calc max (w - η) 0 * a ^ 2 = max (w - η) 0 * a * a := by ring
    _ ≤ w * a * √(a ^ 2 + δ) := by gcongr

/-- The pointwise limit of the integrand `J_j` of (B2), in real variables. -/
theorem tendsto_gradJ {w a : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) :
    Tendsto (fun j : ℕ => max (w - 1 / ((j : ℝ) + 1)) 0 * a ^ 2 / √(a ^ 2 + 1 / ((j : ℝ) + 1)))
      atTop (𝓝 (w * a)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hε : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun j : ℕ => max (w - 1 / ((j : ℝ) + 1)) 0) atTop (𝓝 (max (w - 0) 0)) :=
    (hε.const_sub w).max tendsto_const_nhds
  have h2 : Tendsto (fun j : ℕ => √(a ^ 2 + 1 / ((j : ℝ) + 1))) atTop (𝓝 (√(a ^ 2 + 0))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add hε)
  have h3 := (h1.mul (tendsto_const_nhds (x := a ^ 2))).div h2
    (by rw [add_zero, Real.sqrt_sq ha.le]; exact ha.ne')
  convert h3 using 2
  rw [sub_zero, max_eq_left hw, add_zero, Real.sqrt_sq ha.le]
  field_simp

/-- (B1) `[g]^ω_BV ≤ ∫ |∇g| ω dx dy` for `g ∈ C¹_c`, by integration by parts (Section 3,
p. 12: "it is a simple exercise to verify that …"). -/
theorem weightedVariation_le_lintegral (ω : ℂ → ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    weightedVariation ω g ≤ ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) := by
  refine weightedVariation_le_of_forall fun ψ hψ => ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
  rw [integral_mul_divergence hg hgc hψ1]
  have hcont : Continuous fun z => fderiv ℝ g z (ψ z) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply hψ1.continuous
  have hcs : HasCompactSupport fun z => fderiv ℝ g z (ψ z) := by
    refine HasCompactSupport.mono (hgc.fderiv (𝕜 := ℝ)) fun z hz => ?_
    by_contra h
    exact hz (by simp [Function.notMem_support.1 h])
  have hint : Integrable fun z => fderiv ℝ g z (ψ z) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hn : |∫ z, fderiv ℝ g z (ψ z)| ≤ ∫ z, ‖fderiv ℝ g z (ψ z)‖ := by
    have := norm_integral_le_integral_norm (μ := volume) (fun z => fderiv ℝ g z (ψ z))
    rwa [Real.norm_eq_abs] at this
  calc ENNReal.ofReal (-∫ z, fderiv ℝ g z (ψ z))
      ≤ ENNReal.ofReal (∫ z, ‖fderiv ℝ g z (ψ z)‖) :=
        ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans hn)
    _ = ∫⁻ z, ‖fderiv ℝ g z (ψ z)‖ₑ := ofReal_integral_norm_eq_lintegral_eNorm hint
    _ ≤ ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) := by
        refine lintegral_mono fun z => ?_
        calc ‖fderiv ℝ g z (ψ z)‖ₑ ≤ ‖fderiv ℝ g z‖ₑ * ‖ψ z‖ₑ :=
              ContinuousLinearMap.le_opENorm _ _
          _ ≤ ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) := by
              rw [← ofReal_norm (ψ z)]
              exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hψ.2.2 z)) _

/-- (B2) `∫ |∇g| ω dx dy ≤ [g]^ω_BV` for `g ∈ C¹_c` and a continuous weight `ω ≥ 0` (the smooth
case of the approximation property (23), p. 13).  (The pin originally assumed `0 < ω` only on
`tsupport g`, which is false: if `ω < 0` somewhere there is no test field.) -/
theorem lintegral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) ≤ weightedVariation ω g := by
  have hDg : Continuous fun z => fderiv ℝ g z := hg.continuous_fderiv one_ne_zero
  have hint : Integrable fun z => ω z * ‖fderiv ℝ g z‖ :=
    (hω.mul hDg.norm).integrable_of_hasCompactSupport (hgc.fderiv ℝ).norm.mul_left
  have key : ∀ j : ℕ, ENNReal.ofReal (∫ z, max (ω z - 1 / ((j : ℝ) + 1)) 0 * ‖fderiv ℝ g z‖ ^ 2 /
      √(‖fderiv ℝ g z‖ ^ 2 + 1 / ((j : ℝ) + 1))) ≤ weightedVariation ω g := fun j => by
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h := ofReal_neg_integral_le_weightedVariation hω hω0 hg hgc
      (continuous_gradField hω _ hpos hg) (hasCompactSupport_gradField _ _ _ hgc) hpos
      (fun z => norm_gradField_le ω _ hpos g z)
    simpa only [fderiv_apply_gradField, integral_neg, neg_neg] using h
  have hlim : Tendsto (fun j : ℕ => ∫ z, max (ω z - 1 / ((j : ℝ) + 1)) 0 * ‖fderiv ℝ g z‖ ^ 2 /
      √(‖fderiv ℝ g z‖ ^ 2 + 1 / ((j : ℝ) + 1))) atTop (𝓝 (∫ z, ω z * ‖fderiv ℝ g z‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ω z * ‖fderiv ℝ g z‖) (fun j => ?_)
      hint (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => tendsto_gradJ (hω0 z)
        (norm_nonneg _))
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.div (((hω.sub continuous_const).max continuous_const).mul
        (hDg.norm.pow 2)) (Real.continuous_sqrt.comp ((hDg.norm.pow 2).add continuous_const))
        fun z => (Real.sqrt_pos.2 (by positivity)).ne'
    · have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨h0, h1⟩ := gradJ_bounds (hω0 z) (norm_nonneg (fderiv ℝ g z)) hpos.le hpos
      rw [Real.norm_of_nonneg h0]
      exact h1
  have hfin : ENNReal.ofReal (∫ z, ω z * ‖fderiv ℝ g z‖) ≤ weightedVariation ω g :=
    le_of_tendsto' (ENNReal.tendsto_ofReal hlim) key
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => mul_nonneg (hω0 z) (norm_nonneg _))] at hfin
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) hfin
  rw [ENNReal.ofReal_mul (hω0 z), ofReal_norm, mul_comm]

/-- `[g]^ω_BV = ∫ |∇g| ω dx dy` for `g ∈ C¹_c` and a continuous weight `ω ≥ 0`. -/
theorem weightedVariation_eq_lintegral {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    weightedVariation ω g = ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) :=
  le_antisymm (weightedVariation_le_lintegral ω hg hgc)
    (lintegral_le_weightedVariation hω hω0 hg hgc)

/-- (B7) The translation estimate `∫ |f(z + h) - f(z)| dx dy ≤ |h| [f]_BV` for `f ∈ L¹` (used on
p. 28 in the proof of Lemma 5.9), from Tau Ceti via `weightedVariation_one_eq_totalVariationOn`. -/
theorem lintegral_norm_sub_comp_add_le {f : ℂ → ℝ} (hf : Integrable f) (h : ℂ) :
    ∫⁻ z, ‖f (z + h) - f z‖ₑ ≤ ‖h‖ₑ * weightedVariation (fun _ => 1) f := by
  rw [weightedVariation_one_eq_totalVariationOn]
  exact TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn hf.locallyIntegrable h

end CS
