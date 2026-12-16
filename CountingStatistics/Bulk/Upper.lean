/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk.Limits
import CountingStatistics.Bulk.Potential
import CountingStatistics.Bulk.Energy
import CountingStatistics.Smooth
import CountingStatistics.Reduction

/-!
# The upper bound of Proposition 5.1 (Lemma 5.7)

For fixed `n`, compare `F_n(f)` with `F_n(f_φ)` for a mollification `f_φ` (the difference is
`≤ 2 sup_{L₁} K_n(w,w) ‖f - f_φ‖_{L¹(dA)}`), bound `F_n(f_φ)` by the Gaussian energy (Lemma 5.3)
and the smooth case (Lemma 5.6), and let `φ.rOut → 0` first: this gives
`F_n(f) ≤ (√n/(π√π) + C) [f]^{√ΔQ} + (C/n) ‖f‖₁` uniformly in `f`, which yields
`limsup n^{-1/2} F_n(f) ≤ [f]^{√ΔQ}/(π√π)` and Corollary 5.8.  See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- (B3) for the weight `√a`: for every `η > 0` and every mollifier of small radius,
`[f_φ]^{√a} ≤ (1 + η) [f]^{√a}`. -/
theorem exists_weightedVariation_mollify_le {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f) (hfL : Function.support f ⊆ L) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ →
      weightedVariation (fun z => √(a z)) (mollify φ f) ≤
        ENNReal.ofReal (1 + η) * weightedVariation (fun z => √(a z)) f := sorry

/-- The smooth case of the upper bound (Lemmas 5.2, 5.3, 5.6), uniformly in `g ∈ C¹_c` supported
in a compact subset `L₁` of the bulk. -/
theorem exists_pairEnergy_le_of_contDiff {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L₁ : Set ℂ} (hL₁ : IsCompact L₁) (hL₁U : L₁ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g →
      HasCompactSupport g → tsupport g ⊆ L₁ →
        pairEnergy (K n) g ≤
          ENNReal.ofReal (√n / (π * √π) + C) *
              ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(qLap Q z) +
            ENNReal.ofReal (C / n) * ∫⁻ z, ‖g z‖ₑ := sorry

/-- The fixed-`n` upper bound (Lemma 5.7 and the proof of Corollary 5.8), uniform in `f`. -/
theorem exists_pairEnergy_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤
          ENNReal.ofReal (√n / (π * √π) + C) * weightedVariation (fun z => √(qLap Q z)) f +
            ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ := sorry

/-- The upper bound of Proposition 5.1 (Lemma 5.7, corrected constant). -/
theorem limsup_pairEnergy_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    limsup (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop ≤
      ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f := sorry

end CS
