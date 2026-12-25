/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.LemmaA
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# The gradient of the potential at the boundary of the droplet

Blueprint: `blueprint/M20_ExteriorChart.md`, E4. Off the droplet `S` the potential
`s = CS.Edge.frostmanPot Q` of the equilibrium measure is harmonic and
`|∇s - ∇Q| ≤ C dist(·, S)` near `S`. No regularity of `S` is used.
-/

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Topology Real

namespace CS
namespace Edge

variable {Q : ℂ → ℝ}
  (hQ : ContDiff ℝ 2 Q)
  (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)

include hQ hg in
/-- The potential of the equilibrium measure is harmonic off the droplet. -/
theorem harmonicOnNhd_frostmanPot_compl_droplet :
    HarmonicOnNhd (frostmanPot Q) (droplet Q)ᶜ := by
  have hS : IsCompact (droplet Q) := isCompact_droplet hQ.continuous.lowerSemicontinuous hg
  have hU : IsOpen (droplet Q)ᶜ := hS.isClosed.isOpen_compl
  set W : Set (ℂ × ℂ) := {p | p.1 ∈ (droplet Q)ᶜ ∧ p.1 - p.2 ≠ 0}
  have hsub : ∀ p : ℂ × ℂ, ContDiffAt ℝ 2 (fun p : ℂ × ℂ => p.1 - p.2) p :=
    fun p => contDiffAt_fst.sub contDiffAt_snd
  have hW : IsOpen W :=
    (hU.preimage continuous_fst).inter
      (isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const)
  have hF : ContDiffOn ℝ 2 (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) W := fun p hp =>
    (((hsub p).norm ℝ hp.2).log (norm_ne_zero_iff.2 hp.2)).contDiffWithinAt
  have hne : ∀ z ∈ (droplet Q)ᶜ, ∀ w ∈ droplet Q, z - w ≠ 0 := fun z hz w hw h0 => by
    rw [sub_eq_zero] at h0
    exact hz (h0 ▸ hw)
  have h1 := TauCeti.harmonicOnNhd_integral_mul_of_measure_compl_eq_zero hS
    (equilibriumMeasure_compl_droplet Q) (g := fun _ => (1 : ℝ)) (integrable_const _) hW hF hU
    (fun z hz w hw => ⟨hz, hne z hz w hw⟩)
    (fun w hw z hz => (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (hne z hz w hw))
  simp only [mul_one] at h1
  exact (h1.const_smul (c := (2 : ℝ))).add (harmonicOnNhd_const (frostmanConst Q))

/-- Real linear functions on `ℂ`, translated, are harmonic. -/
theorem harmonicAt_clm_sub (L : ℂ →L[ℝ] ℝ) (z y : ℂ) :
    HarmonicAt (fun w => L (w - z)) y := by
  have ha : AnalyticAt ℂ (fun w : ℂ => w - z) y := analyticAt_id.sub analyticAt_const
  have h : (fun w => L (w - z)) =
      L 1 • (fun w : ℂ => (w - z).re) + L Complex.I • (fun w : ℂ => (w - z).im) := by
    funext w
    have hw : w - z = (w - z).re • (1 : ℂ) + (w - z).im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact (ha.harmonicAt_re.const_smul (c := L 1)).add
    (ha.harmonicAt_im.const_smul (c := L Complex.I))

include hQ hg in
/-- Off the droplet `S` the potential `s = CS.Edge.frostmanPot Q` is harmonic, and near `S` its
gradient differs from that of `Q` by `O(dist(·, S))` (M20, E4). -/
theorem exists_norm_fderiv_frostmanPot_sub_le :
    HarmonicOnNhd (frostmanPot Q) (droplet Q)ᶜ ∧
      ∃ C : ℝ, ∀ z ∉ droplet Q, infDist z (droplet Q) ≤ 1 / 4 →
        ‖fderiv ℝ (frostmanPot Q) z - fderiv ℝ Q z‖ ≤ C * infDist z (droplet Q) := by
  have hharm := harmonicOnNhd_frostmanPot_compl_droplet hQ hg
  refine ⟨hharm, ?_⟩
  have hS : IsCompact (droplet Q) := isCompact_droplet hQ.continuous.lowerSemicontinuous hg
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_sub_frostmanPot_le hQ hg
  obtain ⟨A, hA0, hA⟩ := exists_abs_sub_fderiv_le hQ (hS.cthickening (r := 1))
  refine ⟨16 * (4 * C₁ + A), fun z hz hd4 => ?_⟩
  obtain ⟨z₀, hz₀, hdz⟩ := hS.exists_infDist_eq_dist (droplet_nonempty Q) z
  have hd : 0 < infDist z (droplet Q) :=
    (hS.isClosed.notMem_iff_infDist_pos (droplet_nonempty Q)).1 hz
  set d := infDist z (droplet Q) with hddef
  have hzK : z ∈ cthickening 1 (droplet Q) :=
    mem_cthickening_of_dist_le z z₀ 1 _ hz₀ (by rw [← hdz]; linarith)
  set v : ℂ → ℝ := fun y => frostmanPot Q y - Q z - fderiv ℝ Q z (y - z) with hv
  have hout : ∀ y ∈ ball z d, y ∉ droplet Q := fun y hy hyS => by
    have h1 : d ≤ dist z y := infDist_le_dist_of_mem hyS
    rw [mem_ball, dist_comm] at hy
    linarith
  have hvh : HarmonicOnNhd v (ball z (2 * (d / 2))) := by
    rw [mul_div_cancel₀ d two_ne_zero]
    exact fun y hy => ((hharm y (hout y hy)).sub (harmonicOnNhd_const (s := univ) (Q z) y
      (mem_univ _))).sub (harmonicAt_clm_sub (fderiv ℝ Q z) z y)
  have hvb : ∀ y ∈ ball z (2 * (d / 2)), ‖v y‖ ≤ (4 * C₁ + A) * d ^ 2 := by
    rw [mul_div_cancel₀ d two_ne_zero]
    intro y hy
    have hyS := hout y hy
    have hyz : ‖y - z‖ < d := by rwa [mem_ball, dist_eq_norm] at hy
    have hdy : infDist y (droplet Q) ≤ 2 * d := by
      have h1 := infDist_le_infDist_add_dist (s := droplet Q) (x := y) (y := z)
      rw [← hddef, dist_eq_norm] at h1
      linarith
    have h1 := hC₁ y hyS (by linarith)
    have h2 := frostmanPot_le hQ hg hyS
    have h3 : infDist y (droplet Q) ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ infDist_nonneg hdy 2
    have h4 := mul_le_mul_of_nonneg_left h3 hC₁0
    have h5 := abs_le.1 (hA z hzK y (by linarith))
    have h6 : A * ‖y - z‖ ^ 2 ≤ A * d ^ 2 := by gcongr
    rw [Real.norm_eq_abs, abs_le]
    simp only [hv]
    constructor <;> linarith [h5.1, h5.2]
  have h := hvh.norm_fderiv_le_of_norm_le hvb (half_pos hd)
  have hfd : fderiv ℝ v z = fderiv ℝ (frostmanPot Q) z - fderiv ℝ Q z := by
    have h1 : HasFDerivAt (frostmanPot Q) (fderiv ℝ (frostmanPot Q) z) z :=
      ((hharm z hz).1.differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun y => fderiv ℝ Q z (y - z)) (fderiv ℝ Q z) z :=
      (fderiv ℝ Q z).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)
    exact ((h1.sub_const (Q z)).sub h2).fderiv
  rw [hfd, Complex.finrank_real_complex] at h
  refine h.trans_eq ?_
  field_simp
  ring

end Edge
end CS
