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
    (hz : z ∈ U) : ContDiffAt ℝ 1 (qLap Q) z := by
  have h3 : ContDiffAt ℝ 3 Q z := (hQ z hz).contDiffAt
  have h2 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 Q) z :=
    h3.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)
  have heq : qLap Q = fun x => (iteratedFDeriv ℝ 2 Q x ![1, 1] +
      iteratedFDeriv ℝ 2 Q x ![Complex.I, Complex.I]) / 4 := by
    funext x
    unfold qLap
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have ev : ∀ v : Fin 2 → ℂ, ContDiffAt ℝ 1 (fun x => iteratedFDeriv ℝ 2 Q x v) z := fun v =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ v).contDiff.contDiffAt.comp z h2
  rw [heq]
  exact ((ev _).add (ev _)).div_const 4

/-- `√ΔQ` is `C¹` on the open set where `Q` is real analytic and `ΔQ > 0` (the hypothesis of
(24), `weightedVariation_indicator_eq_lintegral`). -/
theorem contDiffOn_sqrt_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U)
    (hpos : ∀ z ∈ U, 0 < qLap Q z) : ContDiffOn ℝ 1 (fun z => √(qLap Q z)) U :=
  fun z hz => ((contDiffAt_qLap hQ hz).sqrt (hpos z hz).ne').contDiffWithinAt

/-- `ΔQ` is locally Lipschitz where `Q` is real analytic. -/
theorem locallyLipschitzOn_qLap {Q : ℂ → ℝ} {U : Set ℂ} (hQ : AnalyticOnNhd ℝ Q U) :
    LocallyLipschitzOn U (qLap Q) := by
  intro z hz
  obtain ⟨K, t, ht, hlip⟩ := (contDiffAt_qLap hQ hz).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩

/-- Two-sided bounds for a continuous positive function on a compact set. -/
theorem exists_pos_bounds {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (ha : ContinuousOn a K)
    (hpos : ∀ z ∈ K, 0 < a z) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ z ∈ K, a₀ ≤ a z ∧ a z ≤ a₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, one_pos, le_rfl, by simp⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne ha
  obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne ha
  exact ⟨a z₀, a z₁, hpos z₀ hz₀, hmin hz₁, fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- Uniform continuity on a compact set, in `ε`–`δ` form. -/
theorem exists_pos_forall_dist_lt {a : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (ha : ContinuousOn a K) {m : ℝ} (hm : 0 < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < ρ → |a x - a y| < m := by
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous ha) m hm
  exact ⟨ρ, hρ, fun x hx y hy hxy => by simpa [Real.dist_eq] using h x hx y hy hxy⟩

/-- A compact subset of an open set has a closed `2δ`-neighbourhood inside it. -/
theorem exists_cthickening_two_mul_subset {L U : Set ℂ} (hL : IsCompact L) (hU : IsOpen U)
    (hLU : L ⊆ U) : ∃ δ : ℝ, 0 < δ ∧ cthickening (2 * δ) L ⊆ U := by
  obtain ⟨δ, hδ, h⟩ := hL.exists_cthickening_subset_open hU hLU
  exact ⟨δ / 2, half_pos hδ, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩

/-- `[f]^1 ≤ a₀^{-1/2} [f]^{√a}` if `a ≥ a₀ > 0` on a neighbourhood `W` of `K ⊇ support f`. -/
theorem weightedVariation_one_le {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {a : ℂ → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ z ∈ W, a₀ ≤ a z) :
    weightedVariation (fun _ => 1) f ≤
      ENNReal.ofReal (1 / √a₀) * weightedVariation (fun z => √(a z)) f := by
  have h0 : 0 < √a₀ := Real.sqrt_pos.2 ha₀
  calc weightedVariation (fun _ => 1) f
      ≤ weightedVariation (fun z => 1 / √a₀ * √(a z)) f :=
        weightedVariation_le_of_le_on hK hW hKW hf
          (fun z => mul_nonneg (by positivity) (Real.sqrt_nonneg _)) fun z hz => by
          calc (1 : ℝ) = 1 / √a₀ * √a₀ := (div_mul_cancel₀ _ h0.ne').symm
            _ ≤ 1 / √a₀ * √(a z) := by gcongr; exact ha z hz
    _ = _ := weightedVariation_const_mul (by positivity) _ _

/-- `[f]^{√a} ≤ √a₁ [f]^1` if `a ≤ a₁` on a neighbourhood `W` of `K ⊇ support f`. -/
theorem weightedVariation_sqrt_le {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {a : ℂ → ℝ} {a₁ : ℝ}
    (ha : ∀ z ∈ W, a z ≤ a₁) :
    weightedVariation (fun z => √(a z)) f ≤
      ENNReal.ofReal √a₁ * weightedVariation (fun _ => 1) f := by
  calc weightedVariation (fun z => √(a z)) f
      ≤ weightedVariation (fun z => √a₁ * (fun _ : ℂ => (1 : ℝ)) z) f :=
        weightedVariation_le_of_le_on hK hW hKW hf
          (fun z => by simp [Real.sqrt_nonneg]) fun z hz => by
          simpa using Real.sqrt_le_sqrt (ha z hz)
    _ = _ := weightedVariation_const_mul (Real.sqrt_nonneg _) _ _

end CS
