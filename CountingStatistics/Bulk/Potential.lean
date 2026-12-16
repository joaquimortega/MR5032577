/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV

/-!
# The weight `√ΔQ` on compact subsets of the bulk

Regularity of `a = qLap Q` (continuity for `Q ∈ C²` is M04's `Reduction.continuous_qLap`;
`C¹` and locally Lipschitz on the bulk `U` where `Q` is real analytic), two-sided bounds and
uniform continuity on compact sets, and the comparison of the weighted variations `[f]^{√a}`
and `[f]^1` for `f` supported in a compact subset of the bulk (localisation (B6)).
See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real Laplacian

namespace CS

/-- `ΔQ` is `C¹` near every point where `Q` is real analytic. -/
theorem contDiffAt_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U) {z : ℂ}
    (hz : z ∈ U) : ContDiffAt ℝ 1 (qLap Q) z := sorry

/-- `√ΔQ` is `C¹` on the open set where `Q` is real analytic and `ΔQ > 0` (the hypothesis of
(24), `weightedVariation_indicator_eq_lintegral`). -/
theorem contDiffOn_sqrt_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U)
    (hpos : ∀ z ∈ U, 0 < qLap Q z) : ContDiffOn ℝ 1 (fun z => √(qLap Q z)) U := sorry

/-- `ΔQ` is locally Lipschitz where `Q` is real analytic. -/
theorem locallyLipschitzOn_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U) :
    LocallyLipschitzOn U (qLap Q) := sorry

/-- Two-sided bounds for a continuous positive function on a compact set. -/
theorem exists_pos_bounds {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (ha : ContinuousOn a K)
    (hpos : ∀ z ∈ K, 0 < a z) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ z ∈ K, a₀ ≤ a z ∧ a z ≤ a₁ := sorry

/-- Uniform continuity on a compact set, in `ε`–`δ` form. -/
theorem exists_pos_forall_dist_lt {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (ha : ContinuousOn a K) {m : ℝ} (hm : 0 < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < ρ → |a x - a y| < m := sorry

/-- A compact subset of an open set has a closed `2δ`-neighbourhood inside it. -/
theorem exists_cthickening_two_mul_subset {L U : Set ℂ} (hL : IsCompact L) (hU : IsOpen U)
    (hLU : L ⊆ U) : ∃ δ : ℝ, 0 < δ ∧ cthickening (2 * δ) L ⊆ U := sorry

/-- `[f]^1 ≤ a₀^{-1/2} [f]^{√a}` if `a ≥ a₀ > 0` on a neighbourhood `W` of `K ⊇ support f`. -/
theorem weightedVariation_one_le {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {a : ℂ → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ z ∈ W, a₀ ≤ a z) :
    weightedVariation (fun _ => 1) f ≤
      ENNReal.ofReal (1 / √a₀) * weightedVariation (fun z => √(a z)) f := sorry

/-- `[f]^{√a} ≤ √a₁ [f]^1` if `a ≤ a₁` on a neighbourhood `W` of `K ⊇ support f`. -/
theorem weightedVariation_sqrt_le {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {a : ℂ → ℝ} {a₁ : ℝ}
    (ha : ∀ z ∈ W, a z ≤ a₁) :
    weightedVariation (fun z => √(a z)) f ≤
      ENNReal.ofReal √a₁ * weightedVariation (fun _ => 1) f := sorry

end CS
