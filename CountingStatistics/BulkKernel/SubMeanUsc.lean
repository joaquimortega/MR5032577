/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Obstacle.Basic
import CountingStatistics.Foundations.WirtingerLaplacian
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Sub-mean value inequalities over discs

Blueprint: `blueprint/M18_BulkKernel.md`, §2. `CS.SubMean f a x r` is the inequality
`∫_{B(0,r)} (f (x + y) - f x - a |y|²) dy ≥ 0`: for `f` of class `C²` it follows from `∂∂̄f ≥ a` on
the disc, for the obstacle function it holds with `a = 0`, and conversely it gives `∂∂̄f(x) ≥ a`.
-/

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped Topology ENNReal NNReal

namespace CS

/-- The sub-mean value inequality of `f` on `B(x, r)` with gain `a |y|²`. -/
def SubMean (f : ℂ → ℝ) (a : ℝ) (x : ℂ) (r : ℝ) : Prop :=
  0 ≤ ∫ y in ball (0 : ℂ) r, (f (x + y) - f x - a * ‖y‖ ^ 2)

theorem setIntegral_ball_add (F : ℂ → ℝ) (x : ℂ) (r : ℝ) :
    ∫ y in ball (0 : ℂ) r, F (x + y) = ∫ y in ball x r, F y := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) F (ball x r)
  have h2 : (fun y => x + y) ⁻¹' ball x r = ball (0 : ℂ) r := by
    ext y; simp [mem_ball, dist_eq_norm]
  rwa [h2] at h

/-- The ordinary area sub-mean value inequality of a real subharmonic function, bounded on the
disc. -/
theorem mul_le_setIntegral_of_isSubharmonicOn {f : ℂ → ℝ}
    (hf : IsSubharmonicOn (fun z => (f z : EReal)) univ) (hfu : UpperSemicontinuous f)
    {x : ℂ} {r K : ℝ} (hr : 0 < r) (hK : ∀ y ∈ closedBall x r, |f y| ≤ K) :
    volume.real (ball x r) * f x ≤ ∫ y in ball x r, f y := by
  set v := volume.real (ball x r) with _hv
  have hv0 : 0 < v := measureReal_ball_pos volume x hr
  have : IsFiniteMeasure (volume.restrict (ball x r)) := isFiniteMeasure_restrict.2
    measure_ball_lt_top.ne
  have hfi : IntegrableOn f (ball x r) := Measure.integrableOn_of_bounded (M := K)
    measure_ball_lt_top.ne hfu.measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_ball).2
      (ae_of_all _ fun y hy => hK y (ball_subset_closedBall hy)))
  have hlsc : LowerSemicontinuous fun y => ENNReal.ofReal (K - f y) := by
    intro y b hb
    have h1 : LowerSemicontinuous fun y => K - f y := fun y b hb => by
      have := hfu y (K - b) (by linarith)
      filter_upwards [this] with u hu
      linarith
    exact (ENNReal.continuous_ofReal.comp_lowerSemicontinuous h1 ENNReal.ofReal_mono) y b hb
  have hle : ∀ y ∈ closedBall x r, f y ≤ K := fun y hy => (abs_le.1 (hK y hy)).2
  have hfx : f x ≤ K := hle x (mem_closedBall_self hr.le)
  have key : ∫⁻ y in ball x r, ENNReal.ofReal (K - f y) ≤ ENNReal.ofReal (v * (K - f x)) := by
    rw [TauCeti.lintegral_eq_iSup_lintegral_lscApprox hlsc]
    refine iSup_le fun n => ?_
    set g := TauCeti.lscApprox (fun y => ENNReal.ofReal (K - f y)) n with _hg
    have hgle : ∀ y, (g y : ℝ≥0∞) ≤ ENNReal.ofReal (K - f y) := fun y => by
      rw [← TauCeti.iSup_coe_lscApprox (hlsc y)]
      exact le_iSup (fun n => ((TauCeti.lscApprox (fun y => ENNReal.ofReal (K - f y)) n y : ℝ≥0) :
        ℝ≥0∞)) n
    have hgc : Continuous fun y => (g y : ℝ) := NNReal.continuous_coe.comp g.continuous
    have hgi : IntegrableOn (fun y => (g y : ℝ)) (ball x r) :=
      (hgc.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall
    let φ : C(ℂ, ℝ) := ⟨fun y => K - (g y : ℝ), continuous_const.sub hgc⟩
    have hφ : ∀ y, φ y = K - (g y : ℝ) := fun _ => rfl
    have h1 := hf.2.2.1 hr (subset_univ _) φ
      fun y hy => by
        rw [EReal.coe_le_coe_iff]
        have h2 := hgle y
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff
          (sub_nonneg.2 (hle y hy))] at h2
        rw [hφ]
        linarith
    rw [EReal.coe_le_coe_iff, setAverage_eq, smul_eq_mul] at h1
    simp only [hφ] at h1
    rw [integral_sub (integrable_const _) hgi, setIntegral_const, smul_eq_mul] at h1
    have h3 : ∫ y in ball x r, (g y : ℝ) ≤ v * (K - f x) := by
      have h4 : v * f x ≤ v * (v⁻¹ * (v * K - ∫ y in ball x r, (g y : ℝ))) := by gcongr
      rw [mul_inv_cancel_left₀ hv0.ne'] at h4
      linarith
    calc ∫⁻ y in ball x r, (g y : ℝ≥0∞) = ENNReal.ofReal (∫ y in ball x r, (g y : ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun y => NNReal.coe_nonneg _)]
          simp only [ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h3
  have h5 : ∫ y in ball x r, (K - f y) ≤ v * (K - f x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y => K - f y)
      ((integrable_const _).sub hfi)
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy =>
        sub_nonneg.2 (hle y (ball_subset_closedBall hy))))] at key
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hv0.le (by linarith))).1 key
  rw [integral_sub (integrable_const _) hfi, setIntegral_const, smul_eq_mul] at h5
  linarith

theorem integrableOn_ball_norm_sq (r a : ℝ) :
    IntegrableOn (fun y : ℂ => a * ‖y‖ ^ 2) (ball 0 r) :=
  ((show Continuous fun y : ℂ => a * ‖y‖ ^ 2 by fun_prop).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

/-- The sub-mean value inequality of the obstacle function. -/
theorem subMean_zero_of_isSubharmonicOn {f : ℂ → ℝ}
    (hf : IsSubharmonicOn (fun z => (f z : EReal)) univ) (hfu : UpperSemicontinuous f)
    {x : ℂ} {r K : ℝ} (hr : 0 < r) (hK : ∀ y ∈ closedBall x r, |f y| ≤ K) : SubMean f 0 x r := by
  have h := mul_le_setIntegral_of_isSubharmonicOn hf hfu hr hK
  have hfi : IntegrableOn f (ball x r) := Measure.integrableOn_of_bounded (M := K)
    measure_ball_lt_top.ne hfu.measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_ball).2
      (ae_of_all _ fun y hy => hK y (ball_subset_closedBall hy)))
  rw [SubMean]
  simp only [zero_mul, sub_zero]
  rw [setIntegral_ball_add (fun y => f y - f x), integral_sub hfi
    (integrableOn_const measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul]
  linarith

/-- For `f` of class `C²`, `∂∂̄f ≥ a` on the disc gives the inequality with gain `a`. -/
theorem subMean_of_le_ddbar {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {a : ℝ} {x : ℂ} {r : ℝ}
    (h : ∀ y ∈ ball x r, a ≤ ddbar f y) : SubMean f a x r := by
  have hf' : ContDiff ℝ 2 fun y => f (x + y) := hf.comp (contDiff_const.add contDiff_id)
  have hn : ContDiff ℝ 2 fun y : ℂ => a * ‖y‖ ^ 2 := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hc : Continuous fun y => f (x + y) - a * ‖y‖ ^ 2 := (hf'.sub hn).continuous
  have h1 := TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume) (x₀ := (0 : ℂ))
    (R := r) (hf'.sub hn).contDiffOn hc.continuousOn fun y hy => by
      rw [laplacian_eq_four_mul_ddbar, ddbar_sub hf'.contDiffAt hn.contDiffAt,
        ddbar_const_mul_norm_sq]
      have h2 : ddbar (fun y => f (x + y)) y = ddbar f (x + y) := by
        have := ddbar_comp_sub f (-x) y
        simpa only [sub_neg_eq_add, add_comm] using this
      rw [h2]
      have := h (x + y) (by simpa [dist_eq_norm] using hy)
      linarith
  have hi : ∀ F : ℂ → ℝ, Continuous F → IntegrableOn F (ball 0 r) := fun F hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have e : ∀ y : ℂ, f (x + y) - f x - a * ‖y‖ ^ 2 = (f (x + y) - a * ‖y‖ ^ 2) - f x :=
    fun y => by ring
  rw [SubMean]
  simp only [e]
  rw [integral_sub (hi _ hc) (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
    smul_eq_mul]
  simpa using h1

/-- **Lemma 2.2** of blueprint M18: the converse at a point. -/
theorem le_ddbar_of_subMean {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {a : ℝ} {x : ℂ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), SubMean f a x r) : a ≤ ddbar f x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a', ha1, ha2⟩ := exists_between hcon
  have hcd : Continuous (ddbar f) := continuousOn_univ.1 (continuousOn_ddbar isOpen_univ
    hf.contDiffOn)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage hcd) x ha1
  obtain ⟨r, hr, hr1, hr2⟩ := (h.and ((Ioo_mem_nhdsGT hr₀))).exists
  have hneg : SubMean (fun y => -f y) (-a') x r := subMean_of_le_ddbar hf.neg fun y hy => by
    rw [ddbar_neg]
    have : ddbar f y < a' := hball (ball_subset_ball hr2.le hy)
    linarith
  have hcf : Continuous fun y => f (x + y) - f x :=
    (hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have hi1 : IntegrableOn (fun y => f (x + y) - f x) (ball 0 r) :=
    (hcf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have e : ∀ y : ℂ, -f (x + y) - -f x - -a' * ‖y‖ ^ 2 = a' * ‖y‖ ^ 2 - (f (x + y) - f x) :=
    fun y => by ring
  rw [SubMean, integral_sub hi1 (integrableOn_ball_norm_sq r a), integral_const_mul] at hr
  rw [SubMean] at hneg
  simp only [e] at hneg
  rw [integral_sub (integrableOn_ball_norm_sq r a') hi1, integral_const_mul] at hneg
  have hκ : 0 < ∫ y in ball (0 : ℂ) r, ‖y‖ ^ 2 := by
    have hi2 : IntegrableOn (fun y : ℂ => ‖y‖ ^ 2) (ball 0 r) := by
      simpa using integrableOn_ball_norm_sq r 1
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => by positivity) hi2]
    have hsub : ball (0 : ℂ) r \ {0} ⊆ Function.support (fun y : ℂ => ‖y‖ ^ 2) ∩ ball 0 r :=
      fun y hy => ⟨by simpa using hy.2, hy.1⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null (measure_singleton 0)]
    exact measure_ball_pos _ _ hr1
  nlinarith

end CS
