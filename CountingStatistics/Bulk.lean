/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV
import CountingStatistics.Smooth
import CountingStatistics.Reduction
import CountingStatistics.Determinantal
import CountingStatistics.Perimeter
import CountingStatistics.Bulk.Lower
import CountingStatistics.Bulk.Upper

/-!
# The bulk theorem

Proposition 5.1 (corrected constant `1/(π√π)`, NOTEBOOK N-01; support in the bulk, N-03;
`[f] = ∞` allowed, N-04), the failure of the printed constant, Theorem 1.1 (weighted perimeter
form, and `ℋ¹` form via (24), `Perimeter.lean`), Corollary 5.8
(N-15).  The lower bound is in `Bulk/Lower.lean`, the upper bound in `Bulk/Upper.lean`.
See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The diagonal of the correlation kernel is bounded on compact sets (for each fixed `n`). -/
theorem exists_norm_corrKernel_diag_le {Q : ℂ → ℝ} (hQ : Continuous Q) (n : ℕ)
    (p : ℕ → ℂ[X]) {L : Set ℂ} (hL : IsCompact L) :
    ∃ B : ℝ, ∀ z ∈ L, ‖corrKernel Q n p z z‖ ≤ B :=
  hL.exists_bound_of_continuousOn
    ((continuous_corrKernel hQ n p).comp (continuous_id.prodMk continuous_id)).continuousOn

/-- Corollary 5.8 for the finitely many `n < N`: `Var N_A ≤ ∫_A K_n(z,z) dA ≤ C`. -/
theorem exists_numberVariance_le_of_lt {Q : ℂ → ℝ} (hQ : Continuous Q) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) {L : Set ℂ} (hL : IsCompact L) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n < N, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤ ENNReal.ofReal C := sorry

/-- ★ Proposition 5.1 (p. 21), corrected: `n^{-1/2} ∫∫ |f(z) - f(w)| |K_n(z,w)|² dA dA →
[f]^{√ΔQ}_BV / (π√π)` for every `f ∈ L¹` supported in a compact subset of the bulk (NOTEBOOK
N-01, N-03, N-04). -/
theorem prop51 {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) := sorry

/-- ★ The printed constant `1/(2π√π)` of Proposition 5.1 is false whenever `0 < [f] < ∞`
(NOTEBOOK N-01). -/
theorem prop51_printed_false {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) :=
  sorry

/-- ★ Theorem 1.1 (p. 5), weighted-perimeter form:
`Var N_A / √n → [𝟙_A]^{√ΔQ}_BV / (2π√π)` for every Borel `A` in a compact subset of the bulk. -/
theorem theorem11 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1))) := sorry

/-- ★ Theorem 1.1 (p. 5), `ℋ¹` form, for every Borel `A ⋐ S̊_Q`: the limit is
`∫_{∂_* A} √ΔQ dℋ¹ / (2π√π)`, by (24) (`weightedVariation_indicator_eq_lintegral`, which covers
infinite perimeter by Federer's criterion, NOTEBOOK N-20). -/
theorem theorem11_hausdorff {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  rw [← weightedVariation_indicator_eq_lintegral (ω := fun z => √(qLap Q z))
    (fun _ => Real.sqrt_nonneg _) hQ.isOpen (contDiffOn_sqrt_qLap hQ.analyticOnNhd hQ.qLap_pos)
    (fun z hz => Real.sqrt_pos.2 (hQ.qLap_pos z hz)) hL hLU hA hAL]
  exact theorem11 hQ hp hE hL hLU hA hAL

/-- ★ Corollary 5.8 (p. 27), with the `O(1)` made explicit as `C ([𝟙_A] + 1)` and
`A ⊆ L ⋐ S̊_Q` (NOTEBOOK N-15). -/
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
