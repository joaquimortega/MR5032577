/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import CountingStatistics.BulkKernel.PolyDbar

/-!
# Hörmander's estimate for polynomials of degree `< n`, for `g` of polynomial growth

Blueprint: `blueprint/M19_EdgeKernel.md`; review `reviews/rv20_edge_B.md`, R1.
This is `CS.exists_polynomial_dbar` with `θ = 0`, where the compact support of `g` is replaced by
the compact support of `∂̄g` and a growth condition.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real ENNReal

namespace CS

variable {Q Φ : ℂ → ℝ} {L : Set ℂ} {n : ℕ} {c B : ℝ}

/-- `exists_polynomial_dbar_of_growth` with lower Lebesgue integrals. -/
theorem exists_polynomial_dbar_lintegral_of_growth (hn : 1 ≤ n) (hc : 0 < c)
    (hm : IsSmoothMinorant Q L c B n Φ) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (hgd : HasCompactSupport (dbar g)) (hgL : ∀ z ∉ L, dbar g z = 0)
    (hgi : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 *
      Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) < ∞) :
    ∃ q : ℂ[X], q.degree < n ∧
      ∫⁻ z, ENNReal.ofReal (‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z))) ≤
        ENNReal.ofReal (2 * Real.exp (2 * B) / (c * n)) *
          ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z))) := by
  obtain ⟨hΦ, hΦ0, hΦc, hlow, hup, hgr⟩ := hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set l : ℂ → ℝ := fun w => 1 / 2 * Real.log (‖w‖ ^ 2 + 1) + 0 with hl
  have hlc : ContDiff ℝ 2 l := (contDiff_const.mul (((contDiff_norm_sq ℝ).add contDiff_const).log
      (fun w => by positivity))).add contDiff_const
  set ψ : ℂ → ℝ := fun z => n * Φ z + l z with hψ
  have hψc : ContDiff ℝ 2 ψ := (contDiff_const.mul hΦ).add hlc
  have hddψ : ∀ z, ddbar ψ z = n * ddbar Φ z + ddbar l z := fun z => by
    rw [hψ, ddbar_add (contDiff_const.mul hΦ).contDiffAt hlc.contDiffAt, ddbar_const_mul]
  have hψL : ∀ z ∈ L, c * n / 2 ≤ ddbar ψ z := fun z hz => by
    have h2 := ddbar_half_log_pos z
    have h3 : n * c ≤ n * ddbar Φ z := by gcongr; exact hΦc z hz
    have h4 : 0 ≤ c * n := by positivity
    rw [hddψ]
    linarith
  have hψ0 : ∀ z, 0 < ddbar ψ z := fun z => by
    by_cases hz : z ∈ L
    · exact lt_of_lt_of_le (by positivity) (hψL z hz)
    · rw [hddψ]
      have h2 := ddbar_half_log_pos z
      have h3 : 0 ≤ n * ddbar Φ z := mul_nonneg hn0.le (hΦ0 z)
      linarith
  have hψcont : Continuous (ddbar ψ) :=
    continuousOn_univ.1 (continuousOn_ddbar isOpen_univ hψc.contDiffOn)
  have hgdc : Continuous (dbar g) := continuous_dbar hg
  -- the right hand side of Hörmander's estimate
  have hl0 : ∀ z, 0 ≤ l z := fun z => by
    have : 0 ≤ Real.log (‖z‖ ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
    simp only [hl]; positivity
  have hR : ∀ z, ‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z ≤
      2 * Real.exp B / (c * n) * (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z))) := by
    intro z
    by_cases hz : z ∈ L
    · have h1 : Real.exp (-ψ z) ≤ Real.exp B * Real.exp (-(n * Q z)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := hlow z hz
        have := hl0 z
        simp only [hψ]
        linarith
      calc _ ≤ ‖dbar g z‖ ^ 2 * (Real.exp B * Real.exp (-(n * Q z))) / (c * n / 2) := by
            gcongr
            exact hψL z hz
        _ = _ := by field_simp
    · simp [hgL z hz]
  have hRI : ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z) < ∞ := by
    have hc1 : Continuous fun z => ‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z :=
      ((hgdc.norm.pow 2).mul hψc.continuous.neg.rexp).div hψcont fun z => (hψ0 z).ne'
    have hc2 : HasCompactSupport fun z => ‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z :=
      hgd.mono fun z hz h0 => hz (by simp only at h0 ⊢; simp [h0])
    exact (hc1.integrable_of_hasCompactSupport hc2).lintegral_lt_top
  obtain ⟨u, hu, huI⟩ := exists_isWeakDbarSol_setLIntegral_le (Ω := univ) (Λ := ddbar ψ)
    isOpen_univ hψc.contDiffOn hψcont.continuousOn (fun z _ => hψ0 z) (fun z _ => le_rfl)
    hgdc.aestronglyMeasurable (by simpa only [Measure.restrict_univ] using hRI)
  simp only [Measure.restrict_univ] at huI
  -- `g - u` is an entire function
  have hw := (isWeakDbarSol_of_contDiffOn isOpen_univ hg.contDiffOn).sub hu
  rw [sub_self] at hw
  obtain ⟨H, hH, hHu⟩ := hw.exists_differentiableOn_ae_eq isOpen_univ
  rw [Measure.restrict_univ] at hHu
  -- its growth
  obtain ⟨D, hD⟩ := hgr
  have hψup : ∀ z, ψ z ≤ (n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2) + n * D := fun z => by
    have h1 : n * Φ z ≤ n * (Real.log (1 + ‖z‖ ^ 2) + D) := by gcongr; exact hD z
    have h2 : l z = 1 / 2 * Real.log (1 + ‖z‖ ^ 2) := by
      simp only [hl, add_zero, add_comm (‖z‖ ^ 2)]
    simp only [hψ]
    linarith
  have hHI : ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ 2 *
      Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) < ∞ := by
    have h1 : ∀ᵐ z, ENNReal.ofReal (‖H z‖ ^ 2 *
        Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (‖g z‖ ^ 2 *
          Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) +
        ENNReal.ofReal (2 * Real.exp (n * D)) *
          ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := by
      filter_upwards [hHu] with z hz
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2))) ≤
          Real.exp (n * D) * Real.exp (-ψ z) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [hψup z])
      have h3 : ‖H z‖ ^ 2 ≤ 2 * (‖g z‖ ^ 2 + ‖u z‖ ^ 2) := by
        rw [← hz]
        have := norm_sub_le (g z) (u z)
        simp only [Pi.sub_apply]
        calc _ ≤ (‖g z‖ + ‖u z‖) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (‖g z‖ - ‖u z‖)]
      set e := Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))
      calc ‖H z‖ ^ 2 * e ≤ 2 * (‖g z‖ ^ 2 + ‖u z‖ ^ 2) * e := by gcongr
        _ = 2 * (‖g z‖ ^ 2 * e) + 2 * (‖u z‖ ^ 2 * e) := by ring
        _ ≤ 2 * (‖g z‖ ^ 2 * e) + 2 * (‖u z‖ ^ 2 * (Real.exp (n * D) * Real.exp (-ψ z))) := by
          gcongr
        _ = _ := by ring
    refine (lintegral_mono_ae h1).trans_lt ?_
    rw [lintegral_add_left' (by
      have := hg.continuous
      fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgi,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (huI.trans_lt hRI)⟩
  obtain ⟨q, hq, hHq⟩ := exists_polynomial_of_lintegral_lt_top (differentiableOn_univ.1 hH) hn hHI
  refine ⟨q, hq, ?_⟩
  -- the estimate
  have h1 : ∀ᵐ z, ENNReal.ofReal (‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z))) ≤
      ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := by
    filter_upwards [hHu] with z hz
    have h2 : g z - q.eval z = u z := by rw [← hHq, ← hz]; simp
    rw [h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(n * Q z)) ≤ Real.exp B * Real.exp (-ψ z) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := hup z
      have h5 := hl0 z
      have h6 : l z = 1 / 2 * Real.log (1 + ‖z‖ ^ 2) := by
        simp only [hl, add_zero, add_comm (‖z‖ ^ 2)]
      simp only [hψ]
      linarith
    calc _ ≤ ‖u z‖ ^ 2 * (Real.exp B * Real.exp (-ψ z)) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z) ≤
      ENNReal.ofReal (2 * Real.exp B / (c * n)) *
        ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hR z)
  calc _ ≤ ENNReal.ofReal (Real.exp B) * (ENNReal.ofReal (2 * Real.exp B / (c * n)) *
        ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z)))) := by
        gcongr
        exact huI.trans h2
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        rw [two_mul B, Real.exp_add]
        ring

/-- `exists_polynomial_dbar` with `θ = 0` for `g` of growth `O(|z|^{n-1})`. -/
theorem exists_polynomial_dbar_of_growth {Q : ℂ → ℝ} {L : Set ℂ} {c B : ℝ} {n : ℕ} {Φ : ℂ → ℝ}
    (hn : 1 ≤ n) (hc : 0 < c) (hQ : Continuous Q) (hm : IsSmoothMinorant Q L c B n Φ) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (hgd : HasCompactSupport (dbar g)) (hgL : ∀ z ∉ L, dbar g z = 0)
    (hgi : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 *
      Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) < ∞) :
    ∃ q : ℂ[X], q.degree < n ∧ Integrable (fun z => ‖g z - q.eval z‖ ^ 2 * weight Q n z) ∧
      ∫ z, ‖g z - q.eval z‖ ^ 2 * weight Q n z ≤
        2 * Real.exp (2 * B) / (c * n) * ∫ z, ‖dbar g z‖ ^ 2 * weight Q n z := by
  obtain ⟨q, hq, h⟩ := exists_polynomial_dbar_lintegral_of_growth hn hc hm hg hgd hgL hgi
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : Continuous fun z => Real.exp (-(n * Q z)) := by fun_prop
  have hi1 : Integrable fun z => ‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z)) :=
    (((continuous_dbar hg).norm.pow 2).mul hw).integrable_of_hasCompactSupport
      (hgd.mono fun z hz h0 => hz (by simp [h0]))
  have hc2 : Continuous fun z => ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z)) :=
    ((hg.continuous.sub q.continuous).norm.pow 2).mul hw
  have h0 : ∀ z, 0 ≤ ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z)) := fun z => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun z => by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h
  have hi2 : Integrable fun z => ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z)) :=
    (lintegral_ofReal_ne_top_iff_integrable hc2.aestronglyMeasurable (ae_of_all _ h0)).1
      (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨q, hq, hi2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))).1 h

end CS
