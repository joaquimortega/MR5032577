/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.OffDiag
import CountingStatistics.BulkKernel.Minorant
import CountingStatistics.BulkKernel.Frostman
import CountingStatistics.BulkKernel.Complexify
import CountingStatistics.OrthoPolys

/-!
# The kernel estimates (14)–(15), (17) in the bulk

Blueprint: `blueprint/M18_BulkKernel.md`, §10. For `Q` of class `C²` with the growth (2), real
analytic with `ΔQ > 0` on the interior of the droplet, the correlation kernel satisfies
`CS.KernelEstimates` there, with the true obstacle function: `CS.kernelEstimates_droplet`.
-/

open Metric Set Filter Polynomial Complex
open scoped Topology ComplexConjugate

namespace CS

/-- **The estimates (14)–(15) and (17)** on an open subset of the coincidence set `{Q̌ = Q}` on
which `Q` is real analytic with `ΔQ > 0`. -/
theorem kernelEstimates_of_subset_predroplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {U : Set ℂ} (hU : IsOpen U) (hUQ : U ⊆ predroplet Q) (han : AnalyticOnNhd ℝ Q U)
    (hpos : ∀ z ∈ U, 0 < qLap Q z) :
    KernelEstimates Q (obstacle Q) U (fun n => corrKernel Q n (orthoPolys Q n)) := by
  have hp : ∀ n, IsOrthonormalPolys Q n (orthoPolys Q n) :=
    isOrthonormalPolys_orthoPolys hQ.continuous hg
  -- nested compact neighbourhoods
  have hnest : ∀ L : Set ℂ, IsCompact L → L ⊆ U → ∃ η : ℝ, 0 < η ∧ ∃ L₁ L₂ : Set ℂ,
      IsCompact L₁ ∧ IsCompact L₂ ∧ L₁ ⊆ U ∧ L₂ ⊆ U ∧ (∀ w ∈ L, closedBall w η ⊆ L₁) ∧
      ∀ w ∈ L₁, closedBall w η ⊆ L₂ := fun L hL hLU => by
    obtain ⟨δ, hδ, h⟩ := hL.exists_cthickening_subset_open hU hLU
    have hin : ∀ (s : ℝ) (w : ℂ), w ∈ cthickening s L → 0 ≤ s →
        closedBall w (δ / 2) ⊆ cthickening (δ / 2 + s) L := fun s w hw hs => by
      refine (closedBall_subset_cthickening hw _).trans ?_
      exact cthickening_cthickening_subset (by positivity) hs L
    refine ⟨δ / 2, by positivity, cthickening (δ / 2) L, cthickening δ L, hL.cthickening,
      hL.cthickening, (cthickening_mono (by linarith) L).trans h, h,
      fun w hw => closedBall_subset_cthickening hw _, fun w hw => ?_⟩
    have := hin (δ / 2) w hw (by positivity)
    rwa [add_halves] at this
  constructor
  · intro L hL hLU
    obtain ⟨η, hη, L₁, L₂, hL₁, hL₂, hL₁U, hL₂U, h₁, h₂⟩ := hnest L hL hLU
    obtain ⟨ε, hε, V, hV, F, hF, hdiag⟩ := exists_polarization hU han hL₁ hL₁U
    obtain ⟨c, B, hc, n₀, hmin⟩ := exists_isSmoothMinorant hQ hg hU hUQ hpos hL₂ hL₂U
    obtain ⟨ε', hε', C, n₁, h⟩ := exists_norm_corrKernel_sub_firstOrder_le hQ hL hL₁
      (fun w hw => hpos w (hL₁U hw)) hη
      (fun w hw z hz => h₁ w hw (by rw [mem_closedBall, dist_eq_norm]; exact hz.le)) h₂ hε hV hF
      (fun w hw z hz => (hdiag w hw z hz).2) hc (fun n hn => (hmin n hn).imp fun Φ h => h.1) hp
    have hLL₁ : L ⊆ L₁ := fun w hw => h₁ w hw (mem_closedBall_self hη.le)
    exact ⟨min ε ε', lt_min hε hε', V, hV, F, hF,
      fun w hw z hz => hdiag w (hLL₁ hw) z (hz.trans_le (min_le_left _ _)), C, n₁,
      fun n hn w hw z hz => h n hn w hw z (hz.trans_le (min_le_right _ _))⟩
  · intro L hL hLU
    obtain ⟨η, hη, L₁, L₂, hL₁, _hL₂, hL₁U, _hL₂U, h₁, _h₂⟩ := hnest L hL hLU
    obtain ⟨c, B, hc, n₀, hmin⟩ := exists_isSmoothMinorant hQ hg hU hUQ hpos hL₁ hL₁U
    exact exists_norm_corrKernel_le_offdiag hQ hg hL hη h₁ hc hmin hp

/-- ★ **The kernel estimates (14)–(15) and (17) in the bulk**, quoted by the paper from [Berman]
and [AHM], for the obstacle function `Q̌`, the interior of the droplet and the orthonormal
polynomials of `Q`, under the hypotheses of Theorem 1.1 on `Q`. -/
theorem kernelEstimates_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z) :
    KernelEstimates Q (obstacle Q) (interior (droplet Q))
      (fun n => corrKernel Q n (orthoPolys Q n)) :=
  kernelEstimates_of_subset_predroplet hQ hgrowth isOpen_interior
    (interior_subset.trans (droplet_subset_predroplet hQ.continuous hgrowth)) han hpos

end CS
