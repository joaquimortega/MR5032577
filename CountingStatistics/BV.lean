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
  continuous weight `ω ≥ 0` (pin corrected by the coordinator; the first pin was false)
  (it does not assume `ω ≥ 0` away from `tsupport g`; see `blueprint/M02_BV.md`, Requests);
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

/-- (B1) `[g]^ω_BV ≤ ∫ |∇g| ω dx dy` for `g ∈ C¹_c`, by integration by parts (Section 3,
p. 12: "it is a simple exercise to verify that …"). -/
theorem weightedVariation_le_lintegral (ω : ℂ → ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    weightedVariation ω g ≤ ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) := sorry

/-- (B2) `∫ |∇g| ω dx dy ≤ [g]^ω_BV` for `g ∈ C¹_c` and a continuous weight `ω ≥ 0` (the smooth
case of the approximation property (23), p. 13).  (The pin originally assumed `0 < ω` only on
`tsupport g`, which is false: if `ω < 0` somewhere there is no test field.) -/
theorem lintegral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) ≤ weightedVariation ω g := sorry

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
