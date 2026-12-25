/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.Analytic.Complexification.Neighborhood

/-!
# The polarization of a real analytic function

Blueprint: `blueprint/M18_BulkKernel.md`, §9. The holomorphic extension of `(x, y) ↦ Q(x + iy)`
(Tau Ceti, `AnalyticOnNhd.exists_complexification`) in the variables `a = x + iy`, `b = x - iy`.
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate

namespace CS

/-- The point `x + iy` of `ℂ`, as a real linear map of `(x, y)`. -/
noncomputable def pairToComplex : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight I

theorem pairToComplex_apply (x : Fin 2 → ℝ) : pairToComplex x = x 0 + x 1 * I := by
  simp [pairToComplex]

/-- The change of variables `(a, b) ↦ ((a + b)/2, (a - b)/(2i))`. -/
noncomputable def polarCoord₂ (q : ℂ × ℂ) : Fin 2 → ℂ :=
  ![(q.1 + q.2) / 2, (q.1 - q.2) / (2 * I)]

theorem analyticOnNhd_polarCoord₂ (V : Set (ℂ × ℂ)) : AnalyticOnNhd ℂ polarCoord₂ V := by
  intro q _
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact (analyticAt_fst.add analyticAt_snd).div_const
  · exact (analyticAt_fst.sub analyticAt_snd).div_const

theorem polarCoord₂_diag (z : ℂ) :
    polarCoord₂ (z, conj z) = fun i => ((![z.re, z.im] i : ℝ) : ℂ) := by
  funext i
  fin_cases i
  · simp [polarCoord₂, Complex.add_conj]
  · simp [polarCoord₂, Complex.sub_conj]
    field_simp

/-- **The polarization** (blueprint M18, 9.1). -/
theorem exists_polarization {Q : ℂ → ℝ} {U L : Set ℂ} (hU : IsOpen U)
    (hQ : AnalyticOnNhd ℝ Q U) (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℂ × ℂ), IsOpen V ∧ ∃ Q₂ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ Q₂ V ∧
      ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε →
        (z, conj w) ∈ V ∧ (z, conj z) ∈ V ∧ Q₂ (z, conj z) = Q z := by
  have hf : AnalyticOnNhd ℝ (fun x => Q (pairToComplex x)) (pairToComplex ⁻¹' U) :=
    fun x hx => (hQ _ hx).comp (pairToComplex.analyticAt x)
  obtain ⟨W, hW, hWr, -, F, hF, hFr, -⟩ :=
    hf.exists_complexification (hU.preimage pairToComplex.continuous)
  have hcont : Continuous polarCoord₂ :=
    continuousOn_univ.1 (analyticOnNhd_polarCoord₂ univ).continuousOn
  have hre : ∀ z : ℂ, pairToComplex ![z.re, z.im] = z := fun z => by
    rw [pairToComplex_apply]; simp
  set V := polarCoord₂ ⁻¹' W with hV
  have hVo : IsOpen V := hW.preimage hcont
  have hdiagV : ∀ z ∈ U, (z, conj z) ∈ V := fun z hz => by
    rw [hV, mem_preimage, polarCoord₂_diag, hWr, mem_preimage, hre]; exact hz
  -- a uniform neighbourhood of the antidiagonal over `L`
  set d : ℂ → ℂ × ℂ := fun w => (w, conj w) with hd
  have hdc : Continuous d := continuous_id.prodMk continuous_conj
  obtain ⟨ε₁, hε₁, h₁⟩ := (hL.image hdc).exists_thickening_subset_open hVo (by
    rintro _ ⟨w, hw, rfl⟩; exact hdiagV w (hLU hw))
  obtain ⟨ε₂, hε₂, h₂⟩ := hL.exists_thickening_subset_open hU hLU
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, V, hVo, fun q => F (polarCoord₂ q),
    fun q hq => (hF _ hq).comp (analyticOnNhd_polarCoord₂ V q hq), fun w hw z hz => ?_⟩
  have hzU : z ∈ U := h₂ (mem_thickening_iff.2 ⟨w, hw, by
    rw [dist_eq_norm]; exact hz.trans_le (min_le_right _ _)⟩)
  refine ⟨h₁ (mem_thickening_iff.2 ⟨d w, mem_image_of_mem d hw, ?_⟩), hdiagV z hzU, ?_⟩
  · rw [hd, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    exact hz.trans_le (min_le_left _ _)
  · have := hFr ![z.re, z.im] (by rw [mem_preimage, hre]; exact hzU)
    simp only [polarCoord₂_diag]
    rw [this, hre]

end CS
