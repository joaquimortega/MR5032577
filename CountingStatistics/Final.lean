/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Main
import CountingStatistics.Canonical
import CountingStatistics.Obstacle
import CountingStatistics.Equilibrium

/-!
# The main theorems in the paper's own terms

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 5, 11, 21, 27.

Theorem 1.1, Proposition 5.1 and Corollary 5.8 with every object of the paper defined from `Q`:

* the orthonormal polynomials of p. 3 (`CS.orthoPolys`, `OrthoPolys.lean`);
* the obstacle function `Q̌` of p. 11 (`CS.obstacle`, `Obstacle.lean`: the greatest subharmonic
  function `≤ Q` with `log|z|² + O(1)` growth);
* the bulk `S̊_Q`, the interior of the droplet `S_Q = supp σ_Q` of the equilibrium measure
  (`CS.droplet`, `Equilibrium.lean`).

The hypotheses on `Q` are those of Theorem 1.1 (p. 5) and of p. 2, with `ΔQ > 0` required only on
the bulk: `Q` of class `C²` with the growth (2), real analytic on `S̊_Q`, and `ΔQ > 0` on `S̊_Q`
(the paper assumes it on `S_Q`, a stronger hypothesis). There is no hypothesis on the kernels: the
estimates (14)–(15) and (17), quoted by the paper from [Berman] and [AHM], are proved in
`BulkKernel/` (`CS.kernelEstimates_droplet`). The statements are corollaries of `Canonical.lean`,
with `Qc := Q̌` (`CS.bulkPotential_obstacle`) and `U := S̊_Q`.

The Ginibre ensemble satisfies the hypotheses on `Q` (`CS.theorem11_droplet_ginibre`): they are
not vacuous.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The hypotheses of Theorem 1.1 on `Q` (p. 5; `ΔQ > 0` only on the bulk), with the true obstacle
function and the true bulk, give `CS.BulkPotential`. -/
theorem bulkPotential_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z) :
    BulkPotential Q (obstacle Q) (interior (droplet Q)) :=
  bulkPotential_obstacle hQ hgrowth isOpen_interior han hpos

/-- ★ Proposition 5.1 (p. 21), corrected (NOTEBOOK N-01, N-03, N-04), in the paper's terms: for
`f ∈ L¹` supported in a compact subset of the bulk `S̊_Q`,
`n^{-1/2} ∬ |f(z) − f(w)| |𝒦_n(z,w)|² → [f]^{√ΔQ}_BV / (π√π)`. -/
theorem prop51_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {f : ℂ → ℝ}
    (hf : Integrable f) (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) :=
  prop51_canonical (bulkPotential_droplet hQ hgrowth han hpos)
    (kernelEstimates_droplet hQ hgrowth han hpos) hL hLU hf hfL

/-- ★ The printed constant `1/(2π√π)` of Proposition 5.1 is false whenever `0 < [f] < ∞`
(NOTEBOOK N-01), in the paper's terms. -/
theorem prop51_printed_false_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {f : ℂ → ℝ}
    (hf : Integrable f) (hfL : Function.support f ⊆ L)
    (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) :=
  prop51_printed_false_canonical (bulkPotential_droplet hQ hgrowth han hpos)
    (kernelEstimates_droplet hQ hgrowth han hpos) hL hLU hf hfL h0 htop

/-- ★ Theorem 1.1 (p. 5), weighted-perimeter form, in the paper's terms: for every Borel set
`A ⋐ S̊_Q`, `Var N_A / √n → [𝟙_A]^{√ΔQ}_BV / (2π√π)`. -/
theorem theorem11_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1))) :=
  theorem11_canonical (bulkPotential_droplet hQ hgrowth han hpos)
    (kernelEstimates_droplet hQ hgrowth han hpos) hL hLU hA hAL

/-- ★ Theorem 1.1 (p. 5), as printed (`ℋ¹` form, NOTEBOOK N-20), in the paper's terms: for every
Borel set `A ⋐ S̊_Q`, `Var N_A / √n → ∫_{∂_* A} √ΔQ dℋ¹ / (2π√π)`. -/
theorem theorem11_hausdorff_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1])) :=
  theorem11_hausdorff_canonical (bulkPotential_droplet hQ hgrowth han hpos)
    (kernelEstimates_droplet hQ hgrowth han hpos) hL hLU hA hAL

/-- ★ Corollary 5.8 (p. 27), corrected (NOTEBOOK N-15), in the paper's terms: for a compact
`L ⊂ S̊_Q` there is `C` with `Var N_A ≤ √n [𝟙_A]^{√ΔQ}_BV/(2π√π) + C([𝟙_A]^{√ΔQ}_BV + 1)` for every
`n` and every Borel `A ⊆ L`. The hypotheses on `Q` are those of Theorem 1.1, weaker than the
printed ones (real analytic on a neighbourhood of `S_Q`, `ΔQ > 0` on `S_Q`). -/
theorem cor58_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1) :=
  cor58_canonical (bulkPotential_droplet hQ hgrowth han hpos)
    (kernelEstimates_droplet hQ hgrowth han hpos) hL hLU

/-! ## The Ginibre ensemble: every hypothesis holds -/

/-- The droplet of the Ginibre ensemble equals its predroplet `{Q̌ = Q}`, the closed unit disc. -/
theorem droplet_ginibreQ_eq_predroplet : droplet ginibreQ = predroplet ginibreQ := by
  rw [droplet_ginibreQ, predroplet_ginibreQ]

/-- The identity `Q̌ + 2U_Q = c_Q` (p. 11) for the Ginibre ensemble, with `c_Q = 1`
(`p_σ = −U_Q` is Tau Ceti's logarithmic potential of `σ_Q`). -/
theorem obstacle_ginibreQ_sub_two_mul_logarithmicPotential (z : ℂ) :
    obstacle ginibreQ z - 2 * (equilibriumMeasure ginibreQ : Measure ℂ).logarithmicPotential z =
      1 := by
  rw [obstacle_ginibreQ]
  exact ginibreQc_sub_two_mul_logarithmicPotential z

/-- ★ The kernel estimates (14)–(15), (17) hold for the Ginibre ensemble with the true obstacle
function and the true bulk (direct proof, without `CS.kernelEstimates_droplet`). -/
theorem ginibre_kernelEstimates_droplet :
    KernelEstimates ginibreQ (obstacle ginibreQ) (interior (droplet ginibreQ))
      (fun n => corrKernel ginibreQ n (orthoPolys ginibreQ n)) := by
  rw [interior_droplet_ginibreQ, obstacle_ginibreQ]
  exact ginibre_kernelEstimates_orthoPolys

/-- ★ Theorem 1.1 for the Ginibre ensemble, from `CS.theorem11_droplet`: all its hypotheses hold. -/
theorem theorem11_droplet_ginibre {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ interior (droplet ginibreQ)) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance ginibreQ n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap ginibreQ z)) (A.indicator fun _ => 1))) :=
  theorem11_droplet ginibre_bulkPotential_droplet.contDiff ginibre_bulkPotential_droplet.growth
    ginibre_bulkPotential_droplet.analyticOnNhd ginibre_bulkPotential_droplet.qLap_pos
    hL hLU hA hAL

end CS
