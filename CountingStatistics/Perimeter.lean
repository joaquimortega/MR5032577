/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.Weighted.VariationMeasure

/-!
# The weighted perimeter is the weighted length of the measure theoretic boundary: (24)

For a set `A` of finite perimeter contained in a compact subset of an open set `V` on which the
weight `ω` is positive and `C¹`, `[𝟙_A]^ω_BV = ∫_{∂_* A} ω dℋ¹` (equation (24) of the paper,
quoted there from [Ambrosio–Fusco–Pallara, Thm 3.84] and De Giorgi). Derived from Tau Ceti:
the weighted variation is the integral of the weight against the variation measure
(`TauCeti.weightedVariation_eq_lintegral_variationMeasure`), De Giorgi's theorem
`|D𝟙_A| = ℋ¹ ⌊ ∂^* A` (`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`) and Federer's
theorem (`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`).

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- **(24)**: for a set `A` of finite perimeter, compactly contained in an open set `V` on which
the weight `ω ≥ 0` is positive and `C¹`, the weighted perimeter is the integral of `ω` against the
one-dimensional Hausdorff measure on the measure theoretic boundary. -/
theorem weightedVariation_indicator_eq_lintegral {ω : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z) {V : Set ℂ}
    (hV : IsOpen V) (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L)
    (hper : weightedVariation (fun _ => 1) (A.indicator fun _ => 1) ≠ ⊤) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1] := sorry

end CS
