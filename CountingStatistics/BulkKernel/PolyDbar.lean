/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Obstacle.Subharmonic
import CountingStatistics.Foundations.Hormander
import CountingStatistics.Foundations.WeakDbar
import CountingStatistics.Foundations.LocalEstimates
import TauCeti.Analysis.Complex.Liouville

/-!
# Hörmander's estimate for polynomials of degree `< n`

Blueprint: `blueprint/M18_BulkKernel.md`, §3.

## Main results

* `CS.exists_polynomial_of_lintegral_lt_top`: an entire function with
  `∫ |f|² (1 + |z|²)^{-(n + 1/2)} < ∞` is a polynomial of degree `< n`.
* `CS.exists_polynomial_dbar`: approximation of a compactly supported `g` by a polynomial of degree
  `< n` in `L²(e^{-nQ - 2θ})`, with the norm of `∂̄g`.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real ENNReal

namespace CS

/-- **Weighted Liouville theorem.** An entire function with `∫ |f|² (1 + |z|²)^{-(n+1/2)} < ∞` is a
polynomial of degree `< n`. -/
theorem exists_polynomial_of_lintegral_lt_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ}
    (hn : 1 ≤ n) (h : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 *
      Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) < ∞) :
    ∃ q : ℂ[X], q.degree < n ∧ ∀ z, f z = q.eval z := by
  set I := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 *
      Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) with hI
  set a : ℝ := n + 1 / 2 with ha
  have hbound : ∀ R : ℝ, 1 ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      ‖f z‖ ≤ √(4 / π * (4 : ℝ) ^ a * I.toReal) * R ^ ((n : ℝ) - 1 / 2) := by
    intro R hR z hz
    have hR0 : 0 < R := by linarith
    have hzR : ‖z‖ = R := by simpa using hz
    have h1 := ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball (a := z) (r := R / 2)
      (by positivity) hf.differentiableOn
    have h2 : ∀ ζ ∈ ball z (R / 2), ENNReal.ofReal (‖f ζ‖ ^ 2) ≤
        ENNReal.ofReal ((4 * R ^ 2) ^ a) *
          ENNReal.ofReal (‖f ζ‖ ^ 2 * Real.exp (-(a * Real.log (1 + ‖ζ‖ ^ 2)))) := by
      intro ζ hζ
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : ‖ζ‖ ≤ 3 / 2 * R := by
        have := norm_le_norm_add_norm_sub' ζ z
        have h4 : ‖ζ - z‖ < R / 2 := by simpa [dist_eq_norm] using mem_ball.1 hζ
        rw [hzR] at this
        linarith
      have h5 : 1 + ‖ζ‖ ^ 2 ≤ 4 * R ^ 2 := by
        have : ‖ζ‖ ^ 2 ≤ (3 / 2 * R) ^ 2 := by gcongr
        nlinarith
      have hp : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
      have h6 : Real.exp (-(a * Real.log (1 + ‖ζ‖ ^ 2))) = ((1 + ‖ζ‖ ^ 2) ^ a)⁻¹ := by
        rw [Real.exp_neg, Real.rpow_def_of_pos hp, mul_comm a]
      have h7 : (1 + ‖ζ‖ ^ 2) ^ a ≤ (4 * R ^ 2) ^ a :=
        Real.rpow_le_rpow hp.le h5 (by positivity)
      have _h8 : 0 < (1 + ‖ζ‖ ^ 2) ^ a := Real.rpow_pos_of_pos hp a
      rw [h6]
      calc ‖f ζ‖ ^ 2 = (1 + ‖ζ‖ ^ 2) ^ a * (‖f ζ‖ ^ 2 * ((1 + ‖ζ‖ ^ 2) ^ a)⁻¹) := by field_simp
        _ ≤ _ := by gcongr
    have h9 : ENNReal.ofReal (π * (R / 2) ^ 2 * ‖f z‖ ^ 2) ≤
        ENNReal.ofReal ((4 * R ^ 2) ^ a * I.toReal) := by
      refine h1.trans ((setLIntegral_mono' measurableSet_ball h2).trans ?_)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal h.ne]
      gcongr
      exact setLIntegral_le_lintegral _ _
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h9
    have h10 : (4 * R ^ 2) ^ a = 4 ^ a * (R ^ ((n : ℝ) - 1 / 2)) ^ 2 * R ^ 2 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast R 2,
        ← Real.rpow_mul hR0.le, ← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hR0.le, mul_assoc,
        ← Real.rpow_add hR0]
      congr 2
      rw [ha]; push_cast; ring
    set X := R ^ ((n : ℝ) - 1 / 2) with hX
    have hX0 : 0 ≤ X := by positivity
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [h10] at h9
    calc ‖f z‖ ^ 2 = 4 / (π * R ^ 2) * (π * (R / 2) ^ 2 * ‖f z‖ ^ 2) := by field_simp; ring
      _ ≤ 4 / (π * R ^ 2) * (4 ^ a * X ^ 2 * R ^ 2 * I.toReal) := by gcongr
      _ = _ := by field_simp
  obtain ⟨q, hq, hfq⟩ := hf.exists_eq_polynomial_eval_of_frequently_norm_le_rpow
    (Filter.Eventually.frequently (eventually_atTop.2 ⟨1, hbound⟩))
  refine ⟨q, ?_, fun z => congrFun hfq z⟩
  have h1 : ⌊(n : ℝ) - 1 / 2⌋₊ < n := by
    rw [Nat.floor_lt (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                         linarith)]
    linarith
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hq.trans_lt h1)

variable {Q Φ θ : ℂ → ℝ} {L : Set ℂ} {n : ℕ} {c B : ℝ}

/-- `∂∂̄ (½ log(1 + |z|²)) > 0`. -/
theorem ddbar_half_log_pos (z : ℂ) :
    0 < ddbar (fun w : ℂ => 1 / 2 * Real.log (‖w‖ ^ 2 + 1) + 0) z := by
  rw [ddbar, laplacian_log_normSq_add (1 / 2) 0 one_pos z]
  positivity

/-- `Φ` is a smooth subharmonic minorant of `Q` at the level `n`, up to `B / n`, strictly
subharmonic and close to `Q` on `L`, with logarithmic growth (the function `Φ_n` of blueprint M18,
§2). -/
structure IsSmoothMinorant (Q : ℂ → ℝ) (L : Set ℂ) (c B : ℝ) (n : ℕ) (Φ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 Φ
  ddbar_nonneg : ∀ z, 0 ≤ ddbar Φ z
  le_ddbar : ∀ z ∈ L, c ≤ ddbar Φ z
  low : ∀ z ∈ L, n * Q z - B ≤ n * Φ z
  up : ∀ z, n * Φ z + Real.log (1 + ‖z‖ ^ 2) ≤ n * Q z + B
  growth : ∃ D, ∀ z, Φ z ≤ Real.log (1 + ‖z‖ ^ 2) + D

/-- **Hörmander's estimate for polynomials of degree `< n`** (blueprint M18, 3.1). `Φ` is the smooth
subharmonic minorant of `Q` of §2; `θ` is a bounded perturbation, harmonic off `L`. -/
theorem exists_polynomial_dbar (hn : 1 ≤ n) (hc : 0 < c) (hm : IsSmoothMinorant Q L c B n Φ)
    (hθ : ContDiff ℝ 2 θ) (hθM : ∃ M, ∀ z, |θ z| ≤ M) (hθL : ∀ z ∉ L, ddbar θ z = 0)
    (hθc : ∀ z, |ddbar θ z| ≤ c * n / 4) {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (hgL : ∀ z ∉ L, dbar g z = 0) :
    ∃ q : ℂ[X], q.degree < n ∧
      ∫⁻ z, ENNReal.ofReal (‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z)) ≤
        ENNReal.ofReal (2 * Real.exp (2 * B) / (c * n)) *
          ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z)) := by
  obtain ⟨hΦ, hΦ0, hΦc, hlow, hup, hgr⟩ := hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set l : ℂ → ℝ := fun w => 1 / 2 * Real.log (‖w‖ ^ 2 + 1) + 0 with hl
  have hlc : ContDiff ℝ 2 l := (contDiff_const.mul (((contDiff_norm_sq ℝ).add contDiff_const).log
      (fun w => by positivity))).add contDiff_const
  set ψ : ℂ → ℝ := fun z => (n * Φ z + 2 * θ z) + l z with hψ
  have hψc : ContDiff ℝ 2 ψ :=
    ((contDiff_const.mul hΦ).add (contDiff_const.mul hθ)).add hlc
  have hddψ : ∀ z, ddbar ψ z = n * ddbar Φ z + 2 * ddbar θ z + ddbar l z := fun z => by
    rw [hψ, ddbar_add ((contDiff_const.mul hΦ).add (contDiff_const.mul hθ)).contDiffAt
      hlc.contDiffAt, ddbar_add (contDiff_const.mul hΦ).contDiffAt
      (contDiff_const.mul hθ).contDiffAt, ddbar_const_mul, ddbar_const_mul]
  have hψL : ∀ z ∈ L, c * n / 2 ≤ ddbar ψ z := fun z hz => by
    have h1 := (abs_le.1 (hθc z)).1
    have h2 := ddbar_half_log_pos z
    have h3 : n * c ≤ n * ddbar Φ z := by gcongr; exact hΦc z hz
    rw [hddψ]
    linarith
  have hψ0 : ∀ z, 0 < ddbar ψ z := fun z => by
    by_cases hz : z ∈ L
    · exact lt_of_lt_of_le (by positivity) (hψL z hz)
    · rw [hddψ, hθL z hz]
      have h2 := ddbar_half_log_pos z
      have h3 : 0 ≤ n * ddbar Φ z := mul_nonneg hn0.le (hΦ0 z)
      linarith
  have hψcont : Continuous (ddbar ψ) :=
    continuousOn_univ.1 (continuousOn_ddbar isOpen_univ hψc.contDiffOn)
  have hgdc : Continuous (dbar g) := continuous_dbar hg
  have hgdcs : HasCompactSupport (dbar g) := hasCompactSupport_dbar hgc
  -- the right hand side of Hörmander's estimate
  have hl0 : ∀ z, 0 ≤ l z := fun z => by
    have : 0 ≤ Real.log (‖z‖ ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
    simp only [hl]; positivity
  have hR : ∀ z, ‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z ≤
      2 * Real.exp B / (c * n) * (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z)) := by
    intro z
    by_cases hz : z ∈ L
    · have h1 : Real.exp (-ψ z) ≤ Real.exp B * Real.exp (-(n * Q z) - 2 * θ z) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := hlow z hz
        have := hl0 z
        simp only [hψ]
        linarith
      calc _ ≤ ‖dbar g z‖ ^ 2 * (Real.exp B * Real.exp (-(n * Q z) - 2 * θ z)) / (c * n / 2) := by
            gcongr
            exact hψL z hz
        _ = _ := by field_simp
    · simp [hgL z hz]
  have hRI : ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z) < ∞ := by
    have hc1 : Continuous fun z => ‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z :=
      ((hgdc.norm.pow 2).mul hψc.continuous.neg.rexp).div hψcont fun z => (hψ0 z).ne'
    have hc2 : HasCompactSupport fun z => ‖dbar g z‖ ^ 2 * Real.exp (-ψ z) / ddbar ψ z :=
      hgdcs.mono fun z hz h0 => hz (by simp only at h0 ⊢; simp [h0])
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
  obtain ⟨M, hM⟩ := hθM
  have hψup : ∀ z, ψ z ≤ (n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2) + (n * D + 2 * M) := fun z => by
    have h1 : n * Φ z ≤ n * (Real.log (1 + ‖z‖ ^ 2) + D) := by gcongr; exact hD z
    have h2 := (abs_le.1 (hM z)).2
    simp only [hψ, hl, add_comm (‖z‖ ^ 2)]
    linarith
  have hgI : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z)) < ∞ := by
    have hc1 : Continuous fun z => ‖g z‖ ^ 2 * Real.exp (-ψ z) :=
      (hg.continuous.norm.pow 2).mul hψc.continuous.neg.rexp
    have hc2 : HasCompactSupport fun z => ‖g z‖ ^ 2 * Real.exp (-ψ z) :=
      hgc.mono fun z hz h0 => hz (by simp only at h0 ⊢; simp [h0])
    exact (hc1.integrable_of_hasCompactSupport hc2).lintegral_lt_top
  have hHI : ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ 2 *
      Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) < ∞ := by
    set E := Real.exp (n * D + 2 * M) with hE
    have h1 : ∀ᵐ z, ENNReal.ofReal (‖H z‖ ^ 2 *
        Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2)))) ≤
        ENNReal.ofReal (2 * E) * (ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z)) +
          ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))) := by
      filter_upwards [hHu] with z hz
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Real.exp (-((n + 1 / 2) * Real.log (1 + ‖z‖ ^ 2))) ≤ E * Real.exp (-ψ z) := by
        rw [hE, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [hψup z])
      have h3 : ‖H z‖ ^ 2 ≤ 2 * (‖g z‖ ^ 2 + ‖u z‖ ^ 2) := by
        rw [← hz]
        have := norm_sub_le (g z) (u z)
        simp only [Pi.sub_apply]
        calc _ ≤ (‖g z‖ + ‖u z‖) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (‖g z‖ - ‖u z‖)]
      calc _ ≤ 2 * (‖g z‖ ^ 2 + ‖u z‖ ^ 2) * (E * Real.exp (-ψ z)) := by gcongr
        _ = _ := by ring
    refine (lintegral_mono_ae h1).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (by
      have := hg.continuous
      have := hψc.continuous
      fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hgI, huI.trans_lt hRI⟩)
  obtain ⟨q, hq, hHq⟩ := exists_polynomial_of_lintegral_lt_top (differentiableOn_univ.1 hH) hn hHI
  refine ⟨q, hq, ?_⟩
  -- the estimate
  have h1 : ∀ᵐ z, ENNReal.ofReal (‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z)) ≤
      ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := by
    filter_upwards [hHu] with z hz
    have h2 : g z - q.eval z = u z := by rw [← hHq, ← hz]; simp
    rw [h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(n * Q z) - 2 * θ z) ≤ Real.exp B * Real.exp (-ψ z) := by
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
        ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hR z)
  calc _ ≤ ENNReal.ofReal (Real.exp B) * (ENNReal.ofReal (2 * Real.exp B / (c * n)) *
        ∫⁻ z, ENNReal.ofReal (‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z))) := by
        gcongr
        exact huI.trans h2
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        rw [two_mul B, Real.exp_add]
        ring

/-- The estimate of `CS.exists_polynomial_dbar` with Bochner integrals, for `Q` continuous. -/
theorem exists_polynomial_dbar_integral (hn : 1 ≤ n) (hc : 0 < c) (hQ : Continuous Q)
    (hm : IsSmoothMinorant Q L c B n Φ)
    (hθ : ContDiff ℝ 2 θ) (hθM : ∃ M, ∀ z, |θ z| ≤ M) (hθL : ∀ z ∉ L, ddbar θ z = 0)
    (hθc : ∀ z, |ddbar θ z| ≤ c * n / 4) {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (hgL : ∀ z ∉ L, dbar g z = 0) :
    ∃ q : ℂ[X], q.degree < n ∧
      Integrable (fun z => ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z)) ∧
      ∫ z, ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z) ≤
        2 * Real.exp (2 * B) / (c * n) *
          ∫ z, ‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z) := by
  obtain ⟨q, hq, h⟩ := exists_polynomial_dbar hn hc hm hθ hθM hθL hθc hg hgc hgL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : Continuous fun z => Real.exp (-(n * Q z) - 2 * θ z) := by
    have := hθ.continuous
    fun_prop
  have hc1 : Continuous fun z => ‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z) :=
    ((continuous_dbar hg).norm.pow 2).mul hw
  have hi1 : Integrable fun z => ‖dbar g z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z) :=
    hc1.integrable_of_hasCompactSupport ((hasCompactSupport_dbar hgc).mono
      fun z hz h0 => hz (by simp only at h0 ⊢; simp [h0]))
  have hc2 : Continuous fun z => ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z) :=
    ((hg.continuous.sub q.continuous).norm.pow 2).mul hw
  have h0 : ∀ z, 0 ≤ ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z) :=
    fun z => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun z => by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h
  have hi2 : Integrable fun z => ‖g z - q.eval z‖ ^ 2 * Real.exp (-(n * Q z) - 2 * θ z) :=
    (lintegral_ofReal_ne_top_iff_integrable hc2.aestronglyMeasurable (ae_of_all _ h0)).1
      (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨q, hq, hi2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun z => by positivity))).1 h

end CS
