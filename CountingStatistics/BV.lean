/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Weighted bounded variation

Toolbox for the weighted total variation of Section 3 (corrected definition, NOTEBOOK N-02).

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem weightedVariation_le_lintegral (ω : ℂ → ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    weightedVariation ω g ≤ ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) := sorry

theorem lintegral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω) {g : ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hpos : ∀ z ∈ tsupport g, 0 < ω z) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) ≤ weightedVariation ω g := sorry


end CS
