/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV
import CountingStatistics.Smooth
import CountingStatistics.Reduction
import CountingStatistics.Determinantal

/-!
# The bulk theorem

Proposition 5.1 (corrected constant), Theorem 1.1, Corollary 5.8.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem prop51 {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) := sorry

theorem prop51_printed_false {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) :=
  sorry

theorem theorem11 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1))) := sorry

theorem theorem11_hausdorff {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L)
    (hDG : weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1]) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := sorry

theorem cor58 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1) := sorry


end CS
