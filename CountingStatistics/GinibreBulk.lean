/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk
import CountingStatistics.Ginibre

/-!
# Theorem 1.1 for the Ginibre ensemble

Theorem 1.1 for the Ginibre ensemble `Q = |z|²` (unconditional: the hypotheses are proved in
`Ginibre.lean`), and the failure of the printed constant `1/(2π√π)` of Proposition 5.1 for the
Ginibre ensemble, with a smooth bump as witness.  See `blueprint/M06_Bulk.md`, § 12.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The witness of `prop51_printed_false_ginibre`: a smooth bump equal to `1` on
`closedBall 0 (1/4)` and supported in `closedBall 0 (1/2)`. -/
noncomputable def ginibreBump : ContDiffBump (0 : ℂ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The total variation of the bump is finite and positive. -/
theorem weightedVariation_ginibreBump :
    weightedVariation (fun _ => 1) (ginibreBump : ℂ → ℝ) ≠ 0 ∧
      weightedVariation (fun _ => 1) (ginibreBump : ℂ → ℝ) ≠ ⊤ := sorry

/-- ★ Theorem 1.1 for the Ginibre ensemble, unconditionally ([Lin], [LMOC]):
`Var N_A / √n → [𝟙_A]_BV / (2π√π)` for Borel `A` in a compact subset of the unit disc. -/
theorem theorem11_ginibre {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance ginibreQ n A)
      atTop (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun _ => 1) (A.indicator fun _ => 1))) := by
  have h := theorem11 ginibre_bulkPotential ginibre_isOrthonormalPolys ginibre_kernelEstimates hL
    hLU hA hAL
  simpa only [qLap_ginibreQ, Real.sqrt_one] using h

/-- ★ The printed constant of Proposition 5.1 fails for the Ginibre ensemble (NOTEBOOK N-01). -/
theorem prop51_printed_false_ginibre :
    ∃ f : ℂ → ℝ, Integrable f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball 0 1 ∧
      ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
          pairEnergy (corrKernel ginibreQ n (ginibrePoly n)) f) atTop
        (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun _ => 1) f)) := sorry


end CS
