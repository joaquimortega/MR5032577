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
Ginibre ensemble, with a smooth bump as witness.  See `blueprint/M06_Bulk.md`, § 9.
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
      weightedVariation (fun _ => 1) (ginibreBump : ℂ → ℝ) ≠ ⊤ := by
  have hc : ContDiff ℝ 1 (ginibreBump : ℂ → ℝ) := ginibreBump.contDiff
  have hD : Continuous fun z => fderiv ℝ (ginibreBump : ℂ → ℝ) z :=
    hc.continuous_fderiv one_ne_zero
  have h := weightedVariation_eq_lintegral (ω := fun _ => 1) continuous_const
    (fun _ => zero_le_one) hc ginibreBump.hasCompactSupport
  simp only [ENNReal.ofReal_one, mul_one] at h
  rw [h]
  refine ⟨fun h0 => ?_, (hD.integrable_of_hasCompactSupport
    (ginibreBump.hasCompactSupport.fderiv (𝕜 := ℝ))).hasFiniteIntegral.ne⟩
  rw [lintegral_eq_zero_iff hD.measurable.eNorm] at h0
  have hae : (fun z => fderiv ℝ (ginibreBump : ℂ → ℝ) z) =ᵐ[volume] fun _ => 0 :=
    h0.mono fun z hz => by simpa using hz
  have hz := (Continuous.ae_eq_iff_eq volume hD continuous_const).1 hae
  have hconst := is_const_of_fderiv_eq_zero (hc.differentiable one_ne_zero)
    (fun x => congrFun hz x) 0 1
  have h1 : (ginibreBump : ℂ → ℝ) 0 = 1 :=
    ginibreBump.one_of_mem_closedBall (by simp [ginibreBump])
  have h2 : (ginibreBump : ℂ → ℝ) 1 = 0 :=
    ginibreBump.zero_of_le_dist (by simp [ginibreBump]; norm_num)
  rw [h1, h2] at hconst
  exact one_ne_zero hconst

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
        (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun _ => 1) f)) := by
  have hw : (fun z => √(qLap ginibreQ z)) = fun _ => 1 := by
    funext z; simp [qLap_ginibreQ]
  obtain ⟨h0, htop⟩ := weightedVariation_ginibreBump
  have hfi : Integrable (ginibreBump : ℂ → ℝ) :=
    ginibreBump.continuous.integrable_of_hasCompactSupport ginibreBump.hasCompactSupport
  have hball : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hsub : tsupport (ginibreBump : ℂ → ℝ) ⊆ closedBall 0 (1 / 2) := by
    rw [ginibreBump.tsupport_eq]; exact le_rfl
  refine ⟨ginibreBump, hfi, ginibreBump.hasCompactSupport, hsub.trans hball, ?_⟩
  have := prop51_printed_false (Q := ginibreQ) (Qc := ginibreQc) (U := ball 0 1)
    (K := fun n => corrKernel ginibreQ n (ginibrePoly n)) ginibre_bulkPotential
    (isReproducingFamily_corrKernel ginibre_bulkPotential.contDiff.continuous
      ginibre_isOrthonormalPolys) ginibre_kernelEstimates (isCompact_closedBall _ _) hball hfi
    (subset_tsupport _ |>.trans hsub) (by rwa [hw]) (by rwa [hw])
  rwa [hw] at this

end CS
