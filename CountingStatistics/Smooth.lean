/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Gaussian

/-!
# The smooth case

Lemmas 5.4, 5.6 and Corollary 5.5 of the paper (corrected constant, NOTEBOOK N-01), for the Gaussian
model energy.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

theorem tendsto_gaussEnergy_smooth {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (ha : ContinuousOn a V) (hapos : ∀ z ∈ V, 0 < a z) {M : ℝ} (hM : 0 < M) {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z))) := sorry

theorem gaussEnergy_smooth_le {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hal : LocallyLipschitzOn V a) (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLV : L ⊆ V) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      tsupport g ⊆ L →
        (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (1 / (π * √π) + C / √n) *
              ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ∧
          (ENNReal.ofReal √n)⁻¹ * gaussEnergy3 a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (C / √n) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := sorry



end CS
