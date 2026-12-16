/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk
import CountingStatistics.Ginibre

/-!
# Theorem 1.1 for the Ginibre ensemble

Theorem 1.1 for the Ginibre ensemble (unconditional) and the failure of the printed constant of
Proposition 5.1.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

theorem theorem11_ginibre {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance ginibreQ n (ginibrePoly n) A)
      atTop (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun _ => 1) (A.indicator fun _ => 1))) := sorry

theorem prop51_printed_false_ginibre :
    ∃ f : ℂ → ℝ, Integrable f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball 0 1 ∧
      ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
          pairEnergy (corrKernel ginibreQ n (ginibrePoly n)) f) atTop
        (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun _ => 1) f)) := sorry


end CS
