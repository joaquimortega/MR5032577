/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk.Limits
import CountingStatistics.Bulk.Potential
import CountingStatistics.Bulk.Compare
import CountingStatistics.Smooth
import CountingStatistics.Reduction

/-!
# The lower bound of Proposition 5.1

`c [f]^{√a} ≤ liminf n^{-1/2} G_n(f)` for the Gaussian energy `G_n = gaussEnergy a n r_n`,
`r_n = M log n / √n`, `c = 1/(π√π)`, and every integrable `f` supported in a compact subset of
the bulk: for `[f] = ∞` by freezing the coefficient (NOTEBOOK N-04), for `[f] < ∞` by the
mollification comparison of Lemma 5.9 (`gaussEnergy_mollify_le`) and lower semicontinuity.
Then the same lower bound for the pair energy, by the reduction of Lemmas 5.2, 5.3.
See `blueprint/M06_Bulk.md`, §§ 5–7.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- Infinite variation (NOTEBOOK N-04): if `[f]^{√a} = ∞` then `n^{-1/2} G_n(f) → ∞`. -/
theorem liminf_gaussEnergy_eq_top {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) (htop : weightedVariation (fun z => √(a z)) f = ⊤) :
    liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
      atTop = ⊤ := sorry

/-- Lemma 5.9 in the form used: for every `η > 0` and every mollifier of small radius,
eventually `n^{-1/2} G_n(f_φ) ≤ (1 + η) (n^{-1/2} G_n(f) + η [f]^1)`. -/
theorem exists_eventually_gaussEnergy_mollify_le {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) (M : ℝ) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ → ∀ᶠ n : ℕ in atTop,
      (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) (mollify φ f) ≤
        ENNReal.ofReal (1 + η) *
          ((ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f +
            ENNReal.ofReal η * weightedVariation (fun _ => 1) f) := sorry

/-- Finite variation: `c [f]^{√a} ≤ liminf n^{-1/2} G_n(f)` (Lemma 5.9 and the proof of
Proposition 5.1, p. 29, corrected: `liminf`, lower semicontinuity, constant `1/(π√π)`). -/
theorem le_liminf_gaussEnergy_of_ne_top {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) (htop : weightedVariation (fun z => √(a z)) f ≠ ⊤) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(a z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
        atTop := sorry

/-- The lower bound for the Gaussian energy. -/
theorem le_liminf_gaussEnergy {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(a z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
        atTop := sorry

/-- Lemmas 5.2, 5.3 in the direction `G ≤ F`, with the relative error `G³ ≤ d_n G` absorbed:
eventually `n^{-1/2} G_n(f) ≤ (1 - d_n)⁻¹ (n^{-1/2} F_n(f) + C n^{-3/2} ‖f‖₁)`,
`d_n = C (r_n + n r_n³ + 1/n)`. -/
theorem exists_eventually_gaussEnergy_le_pairEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ}
    {K : ℕ → ℂ → ℂ → ℂ} (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K)
    (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℝ, Measurable f → Integrable f →
      Function.support f ⊆ L → ∀ᶠ n : ℕ in atTop,
        (ENNReal.ofReal √n)⁻¹ * gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤
          ENNReal.ofReal
              (1 - C * (M * Real.log n / √n + n * (M * Real.log n / √n) ^ 3 + 1 / n))⁻¹ *
            ((ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f +
              ENNReal.ofReal (C / (n * √n)) * ∫⁻ z, ‖f z‖ₑ) := sorry

/-- The lower bound of Proposition 5.1 for the pair energy (measurable `f`). -/
theorem le_liminf_pairEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (hfL : Function.support f ⊆ L) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop := sorry

end CS
