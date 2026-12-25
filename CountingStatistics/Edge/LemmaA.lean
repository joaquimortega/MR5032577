/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.SubMean
import CountingStatistics.Edge.Potential

/-!
# Quadratic contact of the potential with `Q` at the droplet

Blueprint: `blueprint/M19_EdgeKernel.md`, 1.2; `reviews/rv21_M19_A.md`, 2.2. For `Q ∈ C²` with the
growth (2), the potential `s = CS.Edge.frostmanPot Q` of the equilibrium measure satisfies
`0 ≤ Q - s ≤ C dist(·, S)²` near the droplet `S` and outside it. No regularity of `S` is used.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal Real

namespace CS
namespace Edge

variable {Q : ℂ → ℝ}

/-- Continuous functions are integrable over discs. -/
theorem integrable_discMeasure_of_continuous {f : ℂ → ℝ} (hf : Continuous f) (z : ℂ) {r : ℝ}
    (hr : 0 < r) : Integrable f (discMeasure z r) := by
  rw [discMeasure_eq z hr]
  exact Integrable.smul_measure
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall z r))
    (ENNReal.inv_ne_top.2 (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity))

/-- A property which holds almost everywhere holds almost everywhere on discs. -/
theorem ae_discMeasure {p : ℂ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℂ), p x) (z : ℂ) {r : ℝ}
    (hr : 0 < r) : ∀ᵐ x ∂(discMeasure z r), p x := by
  rw [discMeasure_eq z hr]
  exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

/-- Real linear functions have mean zero over the unit disc. -/
theorem integral_clm_unitDisc (L : ℂ →L[ℝ] ℝ) :
    ∫ y, L y ∂(dA.restrict (closedBall (0 : ℂ) 1)) = 0 := by
  rw [dA, Measure.restrict_smul, integral_smul_measure, ← integral_indicator
    measurableSet_closedBall]
  have h := integral_neg_eq_self ((closedBall (0 : ℂ) 1).indicator fun y => L y) volume
  have h1 : ∀ y : ℂ, (closedBall (0 : ℂ) 1).indicator (fun y => L y) (-y) =
      -(closedBall (0 : ℂ) 1).indicator (fun y => L y) y := fun y => by
    simp only [indicator, mem_closedBall, dist_zero_right, norm_neg, map_neg]
    split_ifs <;> simp
  simp only [h1, integral_neg] at h
  rw [show ∫ y, (closedBall (0 : ℂ) 1).indicator (fun y => L y) y = 0 by linarith, smul_zero]

/-- The means of a `C²` function over discs of radius `r` differ from its value at the centre by
`O(r²)`, uniformly for centres in a compact set. -/
theorem exists_abs_integral_discMeasure_sub_le (hQ : ContDiff ℝ 2 Q) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      |∫ y, Q y ∂(discMeasure x r) - Q x| ≤ A * r ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_sub_fderiv_le hQ hK
  refine ⟨A, hA0, fun x hx r hr hr1 => ?_⟩
  have hem := measurableEmbedding_affine x hr
  have hpr := isProbabilityMeasure_dA_restrict_closedBall
  have hi : Integrable (fun y => Q (x + r * y)) (dA.restrict (closedBall (0 : ℂ) 1)) :=
    hem.integrable_map_iff.1 (integrable_discMeasure_of_continuous hQ.continuous x hr)
  have hL : ∫ y : ℂ, fderiv ℝ Q x (r * y) ∂(dA.restrict (closedBall (0 : ℂ) 1)) = 0 := by
    have h := integral_clm_unitDisc (r • fderiv ℝ Q x)
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change fderiv ℝ Q x (r * y) = r • fderiv ℝ Q x y
    rw [← map_smul, Complex.real_smul]
  have hLi : Integrable (fun y : ℂ => fderiv ℝ Q x (r * y))
      (dA.restrict (closedBall (0 : ℂ) 1)) := by
    have h := hem.integrable_map_iff.1 (integrable_discMeasure_of_continuous
      (f := fun y => fderiv ℝ Q x (y - x)) (by fun_prop) x hr)
    refine h.congr (ae_of_all _ fun y => ?_)
    simp
  have hic : Integrable (fun y => Q (x + r * y) - Q x) (dA.restrict (closedBall (0 : ℂ) 1)) :=
    hi.sub (integrable_const _)
  have h1 : ∫ y, Q y ∂(discMeasure x r) - Q x =
      ∫ y : ℂ, (Q (x + r * y) - Q x - fderiv ℝ Q x (r * y))
        ∂(dA.restrict (closedBall (0 : ℂ) 1)) := by
    rw [integral_sub hic hLi, hL, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_zero, discMeasure, hem.integral_map]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := A * r ^ 2) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  have hy1 : ‖y‖ ≤ 1 := by simpa using hy
  have h2 : ‖x + r * y - x‖ ≤ r := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hy1
  have h3 := hA x hx (x + r * y) (h2.trans hr1)
  rw [Real.norm_eq_abs]
  rw [add_sub_cancel_left] at h2 h3
  refine h3.trans ?_
  gcongr

/-- A disc in a disc of twice the radius. -/
theorem discMeasure_le {z z₀ : ℂ} {d : ℝ} (hd : 0 < d) (h : ‖z - z₀‖ ≤ d) :
    discMeasure z d ≤ (4 : ℝ≥0∞) • discMeasure z₀ (2 * d) := by
  rw [discMeasure_eq z hd, discMeasure_eq z₀ (by positivity : 0 < 2 * d), smul_smul]
  have h1 : (4 : ℝ≥0∞) * (ENNReal.ofReal (π * (2 * d) ^ 2))⁻¹ =
      (ENNReal.ofReal (π * d ^ 2))⁻¹ := by
    rw [show π * (2 * d) ^ 2 = 4 * (π * d ^ 2) by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
    simp only [ENNReal.ofReal_ofNat]
    rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [h1]
  gcongr
  refine closedBall_subset_closedBall' ?_
  rw [dist_eq_norm]
  linarith

section

variable (hQ : ContDiff ℝ 2 Q)
  (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)

include hQ hg

/-- The potential is at most `Q` off the droplet. -/
theorem frostmanPot_le {z : ℂ} (hz : z ∉ droplet Q) : frostmanPot Q z ≤ Q z :=
  (frostmanPot_le_obstacle hQ.continuous hg
    (integrable_log_of_notMem hQ.continuous hg hz)).trans
      (obstacle_le hQ.continuous (log_sub_le_of_growth hg) z)

/-- **Lemma A** (rv21, 2.2): off the droplet `S`, `Q - s ≤ C dist(·, S)²` near `S`, where `s` is the
potential `CS.Edge.frostmanPot Q`. -/
theorem exists_sub_frostmanPot_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∉ droplet Q, infDist z (droplet Q) ≤ 1 / 2 →
      Q z - frostmanPot Q z ≤ C * infDist z (droplet Q) ^ 2 := by
  have hQc := hQ.continuous
  have hS : IsCompact (droplet Q) := isCompact_droplet hQc.lowerSemicontinuous hg
  obtain ⟨A, hA0, hA⟩ := exists_abs_integral_discMeasure_sub_le hQ (hS.cthickening (r := 1))
  refine ⟨17 * A, by positivity, fun z hz hd2 => ?_⟩
  obtain ⟨z₀, hz₀, hdz⟩ := hS.exists_infDist_eq_dist (droplet_nonempty Q) z
  have hd : 0 < infDist z (droplet Q) :=
    (hS.isClosed.notMem_iff_infDist_pos (droplet_nonempty Q)).1 hz
  have hfar : ∀ w ∈ droplet Q, infDist z (droplet Q) ≤ ‖w - z‖ := fun w hw => by
    rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hw
  set d := infDist z (droplet Q)
  have hd' : 0 < 2 * d := by positivity
  have hzK : z ∈ cthickening 1 (droplet Q) :=
    mem_cthickening_of_dist_le z z₀ 1 _ hz₀ (by rw [← hdz]; linarith)
  have hz₀K : z₀ ∈ cthickening 1 (droplet Q) := self_subset_cthickening _ hz₀
  have hnn : ∀ᵐ x ∂(volume : Measure ℂ), 0 ≤ Q x - frostmanPot Q x := by
    filter_upwards [ae_integrable_log hQc hg] with x hx
    exact sub_nonneg.2 ((frostmanPot_le_obstacle hQc hg hx).trans
      (obstacle_le hQc (log_sub_le_of_growth hg) x))
  have hint : ∀ x {r : ℝ}, 0 < r →
      Integrable (fun y => Q y - frostmanPot Q y) (discMeasure x r) := fun x r hr =>
    (integrable_discMeasure_of_continuous hQc x hr).sub (integrable_frostmanPot hQc hg x hr)
  -- the disc centred at the droplet
  have h1 : ∫ x, (Q x - frostmanPot Q x) ∂(discMeasure z₀ (2 * d)) ≤ 4 * A * d ^ 2 := by
    rw [integral_sub (integrable_discMeasure_of_continuous hQc z₀ hd')
      (integrable_frostmanPot hQc hg z₀ hd'), integral_frostmanPot hQc hg z₀ hd']
    have h2 := (abs_le.1 (hA z₀ hz₀K (2 * d) hd' (by linarith))).2
    have h3 := le_frostmanMean hQc hg hd' hz₀
    linarith
  -- the disc centred at `z`
  have h2 : ∫ x, (Q x - frostmanPot Q x) ∂(discMeasure z d) ≤ 16 * A * d ^ 2 := by
    have h3 := integral_mono_measure (discMeasure_le hd (z := z) (z₀ := z₀)
      (by rw [← dist_eq_norm, ← hdz]))
      (Measure.ae_smul_measure (ae_discMeasure hnn z₀ hd') 4)
      ((hint z₀ hd').smul_measure (by simp))
    rw [integral_smul_measure] at h3
    simp only [ENNReal.toReal_ofNat, smul_eq_mul] at h3
    linarith
  rw [integral_sub (integrable_discMeasure_of_continuous hQc z hd)
    (integrable_frostmanPot hQc hg z hd), integral_frostmanPot hQc hg z hd,
    frostmanMean_eq_frostmanPot hQc hg hd hfar] at h2
  have h4 := (abs_le.1 (hA z hzK d hd (by linarith))).1
  linarith

end

end Edge
end CS
