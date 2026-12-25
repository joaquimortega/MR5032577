/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.SubMeanUsc

/-!
# Mollification by a radial kernel

Blueprint: `blueprint/M18_BulkKernel.md`, §2. The kernel is `φ_δ(t) = σ(1 - |t|²/δ²)` with
`σ = Real.smoothTransition`, a superposition of indicators of discs centred at `0`; so the
mollification of a function with the sub-mean value property is larger than the function.
-/

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped Topology ENNReal NNReal ContDiff

namespace CS

/-- The profile `s ↦ σ(1 - s/δ²)`. -/
noncomputable def mollProfile (δ s : ℝ) : ℝ := Real.smoothTransition (1 - s / δ ^ 2)

/-- The radial kernel `φ_δ(t) = σ(1 - |t|²/δ²)`. -/
noncomputable def mollKernel (δ : ℝ) (t : ℂ) : ℝ := mollProfile δ (‖t‖ ^ 2)

/-- The mollification `(∫ φ_δ)⁻¹ ∫ φ_δ(t) f(z - t) dt`. -/
noncomputable def radialMollify (δ : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (∫ t, mollKernel δ t)⁻¹ * ∫ t, mollKernel δ t * f (z - t)

variable {δ : ℝ} {f : ℂ → ℝ}

theorem contDiff_mollProfile (δ : ℝ) {n : ℕ∞} : ContDiff ℝ n (mollProfile δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_mollKernel (δ : ℝ) {n : ℕ∞} : ContDiff ℝ n (mollKernel δ) :=
  (contDiff_mollProfile δ).comp (contDiff_norm_sq ℝ)

theorem continuous_mollKernel (δ : ℝ) : Continuous (mollKernel δ) :=
  (contDiff_mollKernel δ (n := 0)).continuous

theorem mollKernel_nonneg (δ : ℝ) (t : ℂ) : 0 ≤ mollKernel δ t := Real.smoothTransition.nonneg _

theorem mollProfile_eq_zero (hδ : 0 < δ) {s : ℝ} (hs : δ ^ 2 ≤ s) : mollProfile δ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ s / δ ^ 2 := by rwa [le_div_iff₀ (by positivity), one_mul]
  linarith

theorem mollKernel_eq_zero (hδ : 0 < δ) {t : ℂ} (ht : δ ≤ ‖t‖) : mollKernel δ t = 0 :=
  mollProfile_eq_zero hδ (by gcongr)

theorem hasCompactSupport_mollKernel (hδ : 0 < δ) : HasCompactSupport (mollKernel δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) δ) fun t ht => by
    by_contra hcon
    rw [mem_closedBall, dist_zero_right, not_le] at hcon
    exact ht (mollKernel_eq_zero hδ hcon.le)

theorem integrable_mollKernel (hδ : 0 < δ) : Integrable (mollKernel δ) :=
  (continuous_mollKernel δ).integrable_of_hasCompactSupport (hasCompactSupport_mollKernel hδ)

theorem integral_mollKernel_pos (hδ : 0 < δ) : 0 < ∫ t, mollKernel δ t := by
  refine (continuous_mollKernel δ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_mollKernel hδ) (mollKernel_nonneg δ) (x := 0) ?_
  have : mollKernel δ 0 = 1 := by
    simp [mollKernel, mollProfile, Real.smoothTransition.one_of_one_le]
  rw [this]; exact one_ne_zero

/-- The derivative of the profile is `≤ 0`. -/
theorem deriv_mollProfile_nonpos (hδ : 0 < δ) (s : ℝ) : deriv (mollProfile δ) s ≤ 0 := by
  refine Antitone.deriv_nonpos (fun a b hab => ?_)
  refine Real.smoothTransition.monotone ?_
  have : a / δ ^ 2 ≤ b / δ ^ 2 := by gcongr
  linarith

theorem continuous_deriv_mollProfile (δ : ℝ) : Continuous (deriv (mollProfile δ)) :=
  (contDiff_mollProfile δ (n := 1)).continuous_deriv le_rfl

/-- **Layer cake**: `φ_δ(t) = ∫_0^{δ²} (-σ_δ')(u) 1_{|t|² < u} du`. -/
theorem mollKernel_eq_integral (hδ : 0 < δ) (t : ℂ) :
    mollKernel δ t = ∫ u in Ioc 0 (δ ^ 2),
      (Ioi (‖t‖ ^ 2)).indicator (fun u => -deriv (mollProfile δ) u) u := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have hs : Ioc 0 (δ ^ 2) ∩ Ioi (‖t‖ ^ 2) = Ioc (‖t‖ ^ 2) (δ ^ 2) := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    have := sq_nonneg ‖t‖
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hs]
  rcases le_or_gt (‖t‖ ^ 2) (δ ^ 2) with h | h
  · rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_neg,
      intervalIntegral.integral_deriv_eq_sub
        (fun u _ => ((contDiff_mollProfile δ (n := 1)).differentiable one_ne_zero) u)
        ((continuous_deriv_mollProfile δ).intervalIntegrable _ _),
      mollProfile_eq_zero hδ le_rfl]
    simp [mollKernel]
  · rw [Ioc_eq_empty (not_lt.2 h.le), setIntegral_empty]
    exact mollProfile_eq_zero hδ h.le

/-- If the integrals of `h` over the discs centred at `0` are `≥ 0`, so is `∫ φ_δ h`. -/
theorem integral_mollKernel_mul_nonneg (hδ : 0 < δ) {h : ℂ → ℝ} (hm : AEStronglyMeasurable h)
    (hi : ∀ r, IntegrableOn h (ball 0 r)) (H : ∀ r, 0 < r → 0 ≤ ∫ t in ball (0 : ℂ) r, h t) :
    0 ≤ ∫ t, mollKernel δ t * h t := by
  set w : ℝ → ℝ := fun u => -deriv (mollProfile δ) u with _hw
  have hwc : Continuous w := (continuous_deriv_mollProfile δ).neg
  have hw0 : ∀ u, 0 ≤ w u := fun u => neg_nonneg.2 (deriv_mollProfile_nonpos hδ u)
  set F : ℂ × ℝ → ℝ := fun p => {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2}.indicator (fun _ => (1 : ℝ)) p *
    (h p.1 * w p.2) with hF
  have hS : MeasurableSet {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hwi : IntegrableOn w (Ioc 0 (δ ^ 2)) :=
    (hwc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  -- integrability on the product
  have hdom : Integrable (fun p : ℂ × ℝ => (ball (0 : ℂ) (δ + 1)).indicator h p.1 * w p.2)
      (volume.prod (volume.restrict (Ioc 0 (δ ^ 2)))) :=
    ((integrable_indicator_iff measurableSet_ball).2 (hi (δ + 1))).mul_prod hwi
  have hae : ∀ᵐ p : ℂ × ℝ ∂(volume.prod (volume.restrict (Ioc 0 (δ ^ 2)))),
      p.2 ∈ Ioc 0 (δ ^ 2) :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℂ))
      (ν := volume.restrict (Ioc 0 (δ ^ 2)))).ae (ae_restrict_mem measurableSet_Ioc)
  have hFi : Integrable F (volume.prod (volume.restrict (Ioc 0 (δ ^ 2)))) := by
    refine hdom.mono ?_ ?_
    · refine ((measurable_const.indicator hS).aestronglyMeasurable).mul ?_
      exact (hm.comp_fst (ν := volume.restrict (Ioc 0 (δ ^ 2)))).mul
        (hwc.measurable.comp measurable_snd).aestronglyMeasurable
    · filter_upwards [hae] with p hp
      by_cases hps : ‖p.1‖ ^ 2 < p.2
      · have h1 : p.1 ∈ ball (0 : ℂ) (δ + 1) := by
          rw [mem_ball, dist_zero_right]
          have : ‖p.1‖ < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le (hps.trans_le hp.2)
          linarith
        rw [hF]
        simp only [indicator_of_mem (show p ∈ {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2} from hps), one_mul,
          indicator_of_mem h1]
        exact le_rfl
      · rw [hF]
        simp only [indicator_of_notMem (show p ∉ {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2} from hps),
          zero_mul, norm_zero]
        positivity
  have h1 : ∀ t, mollKernel δ t * h t = ∫ u in Ioc 0 (δ ^ 2), F (t, u) := fun t => by
    rw [mollKernel_eq_integral hδ, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : ‖t‖ ^ 2 < u
    · simp only [hF]
      rw [indicator_of_mem (show u ∈ Ioi (‖t‖ ^ 2) from hu),
        indicator_of_mem (show (t, u) ∈ {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2} from hu)]
      ring
    · simp only [hF]
      rw [indicator_of_notMem (show u ∉ Ioi (‖t‖ ^ 2) from hu),
        indicator_of_notMem (show (t, u) ∉ {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2} from hu)]
      ring
  simp only [h1]
  rw [integral_integral_swap (f := fun t u => F (t, u)) hFi]
  refine setIntegral_nonneg measurableSet_Ioc fun u hu => ?_
  have h2 : ∀ t : ℂ, F (t, u) = w u * (ball (0 : ℂ) (√u)).indicator h t := fun t => by
    simp only [hF]
    by_cases ht : ‖t‖ ^ 2 < u
    · rw [indicator_of_mem (show (t, u) ∈ {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2} from ht),
        indicator_of_mem (by rw [mem_ball, dist_zero_right]; exact Real.lt_sqrt_of_sq_lt ht)]
      ring
    · rw [indicator_of_notMem (show (t, u) ∉ {p : ℂ × ℝ | ‖p.1‖ ^ 2 < p.2} from ht),
        indicator_of_notMem (by
          rw [mem_ball, dist_zero_right]
          intro hcon
          exact ht ((Real.lt_sqrt (norm_nonneg _)).1 hcon))]
      ring
  simp only [h2]
  rw [integral_const_mul, integral_indicator measurableSet_ball]
  exact mul_nonneg (hw0 u) (H _ (Real.sqrt_pos.2 hu.1))

/-- A measurable function, bounded on every disc. -/
structure LocBdd (f : ℂ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ R : ℝ, ∃ C, ∀ z : ℂ, ‖z‖ ≤ R → |f z| ≤ C

theorem LocBdd.integrableOn (hf : LocBdd f) (x : ℂ) (r : ℝ) : IntegrableOn f (ball x r) := by
  obtain ⟨C, hC⟩ := hf.bound (‖x‖ + r)
  refine Measure.integrableOn_of_bounded (M := C) measure_ball_lt_top.ne
    hf.measurable.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy => hC y ?_))
  have h1 : ‖y - x‖ < r := by simpa [dist_eq_norm] using hy
  linarith [norm_le_norm_add_norm_sub' y x]

theorem LocBdd.locallyIntegrable (hf : LocBdd f) : LocallyIntegrable f := fun x =>
  ⟨ball x 1, ball_mem_nhds x one_pos, hf.integrableOn x 1⟩

theorem LocBdd.comp_const_sub (hf : LocBdd f) (z : ℂ) : LocBdd fun t => f (z - t) where
  measurable := hf.measurable.comp (measurable_const.sub measurable_id)
  bound R := by
    obtain ⟨C, hC⟩ := hf.bound (‖z‖ + R)
    exact ⟨C, fun t ht => hC _ ((norm_sub_le _ _).trans (by linarith))⟩

theorem LocBdd.integrable_mollKernel_mul (hδ : 0 < δ) (hf : LocBdd f) :
    Integrable fun t => mollKernel δ t * f t := by
  obtain ⟨C, hC⟩ := hf.bound δ
  refine ((integrable_mollKernel hδ).mul_const C).mono'
    ((continuous_mollKernel δ).measurable.mul hf.measurable).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_of_nonneg (mollKernel_nonneg δ t)]
  rcases le_or_gt δ ‖t‖ with h | h
  · rw [mollKernel_eq_zero hδ h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hC t h.le) (mollKernel_nonneg δ t)

/-- The mollification is of class `C²`. -/
theorem contDiff_radialMollify (hδ : 0 < δ) (hf : LocBdd f) : ContDiff ℝ 2 (radialMollify δ f) := by
  have h := (hasCompactSupport_mollKernel hδ).contDiff_convolution_left (n := 2)
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollKernel δ) hf.locallyIntegrable
    (μ := (volume : Measure ℂ))
  exact contDiff_const.mul h

/-- Bounds of `f` on `B̄(z, δ)` pass to the mollification. -/
theorem radialMollify_le (hδ : 0 < δ) (hf : LocBdd f) {z : ℂ} {C : ℝ}
    (h : ∀ t, ‖t‖ ≤ δ → f (z - t) ≤ C) : radialMollify δ f z ≤ C := by
  have hM := integral_mollKernel_pos hδ
  rw [radialMollify, inv_mul_le_iff₀ hM, ← integral_mul_const]
  refine integral_mono ((hf.comp_const_sub z).integrable_mollKernel_mul hδ)
    ((integrable_mollKernel hδ).mul_const C) fun t => ?_
  rcases le_or_gt δ ‖t‖ with ht | ht
  · simp [mollKernel_eq_zero hδ ht]
  · exact mul_le_mul_of_nonneg_left (h t ht.le) (mollKernel_nonneg δ t)

/-- The mollification of a function with the sub-mean value property is larger. -/
theorem le_radialMollify (hδ : 0 < δ) (hf : LocBdd f) {z : ℂ} (h : ∀ r, 0 < r → SubMean f 0 z r) :
    f z ≤ radialMollify δ f z := by
  have hM := integral_mollKernel_pos hδ
  have hg := hf.comp_const_sub z
  have key : 0 ≤ ∫ t, mollKernel δ t * (f (z - t) - f z) := by
    refine integral_mollKernel_mul_nonneg hδ
      (hg.measurable.sub measurable_const).aestronglyMeasurable
      (fun r => (hg.integrableOn 0 r).sub (integrableOn_const measure_ball_lt_top.ne))
      fun r hr => ?_
    have h1 := h r hr
    rw [SubMean] at h1
    simp only [zero_mul, sub_zero] at h1
    have h2 := (Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℂ).measurableEmbedding (fun y => f (z + y) - f z) (ball 0 r)
    have h3 : Neg.neg ⁻¹' ball (0 : ℂ) r = ball 0 r := by ext y; simp
    simp only [h3] at h2
    rw [← h2] at h1
    simpa only [← sub_eq_add_neg] using h1
  have e : ∀ t, mollKernel δ t * (f (z - t) - f z) =
      mollKernel δ t * f (z - t) - mollKernel δ t * f z := fun t => by ring
  simp only [e] at key
  rw [integral_sub (hg.integrable_mollKernel_mul hδ) ((integrable_mollKernel hδ).mul_const _),
    integral_mul_const] at key
  rw [radialMollify, le_inv_mul_iff₀ hM]
  linarith

/-- The sub-mean value property passes to the mollification. -/
theorem subMean_radialMollify (hδ : 0 < δ) (hf : LocBdd f) {a r : ℝ} {x : ℂ}
    (h : ∀ t, ‖t‖ < δ → SubMean f a (x - t) r) : SubMean (radialMollify δ f) a x r := by
  have hM := integral_mollKernel_pos hδ
  set M := ∫ t, mollKernel δ t with hMd
  set H : ℂ → ℂ → ℝ := fun y t => f (x + y - t) - f (x - t) - a * ‖y‖ ^ 2 with hH
  have h1 : ∀ y, radialMollify δ f (x + y) - radialMollify δ f x - a * ‖y‖ ^ 2 =
      M⁻¹ * ∫ t, mollKernel δ t * H y t := fun y => by
    have i1 := (hf.comp_const_sub (x + y)).integrable_mollKernel_mul hδ
    have i2 := (hf.comp_const_sub x).integrable_mollKernel_mul hδ
    have i3 := (integrable_mollKernel hδ).mul_const (a * ‖y‖ ^ 2)
    have i12 : Integrable fun t => mollKernel δ t * f (x + y - t) - mollKernel δ t * f (x - t) :=
      i1.sub i2
    have e : ∀ t, mollKernel δ t * H y t = mollKernel δ t * f (x + y - t) -
        mollKernel δ t * f (x - t) - mollKernel δ t * (a * ‖y‖ ^ 2) := fun t => by
      simp only [hH]; ring
    simp only [e]
    rw [integral_sub i12 i3, integral_sub i1 i2, integral_mul_const,
      radialMollify, radialMollify, ← hMd]
    field_simp
  rw [SubMean]
  simp only [h1]
  rw [integral_const_mul]
  refine mul_nonneg (inv_nonneg.2 hM.le) ?_
  -- Fubini
  obtain ⟨C₁, hC₁⟩ := hf.bound (‖x‖ + |r| + δ)
  have _hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 (by rw [norm_zero]; positivity))
  have hint : Integrable (fun p : ℂ × ℂ => mollKernel δ p.2 * H p.1 p.2)
      ((volume.restrict (ball (0 : ℂ) r)).prod volume) := by
    have hdom : Integrable (fun p : ℂ × ℂ => (2 * C₁ + |a| * r ^ 2) * mollKernel δ p.2)
        ((volume.restrict (ball (0 : ℂ) r)).prod volume) :=
      (integrableOn_const (C := 2 * C₁ + |a| * r ^ 2) (measure_ball_lt_top (μ := volume)
        (x := (0 : ℂ)) (r := r)).ne).mul_prod (integrable_mollKernel hδ)
    refine hdom.mono' ?_ ?_
    · have hfm := hf.measurable
      have hkm := (continuous_mollKernel δ).measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · have hae : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (ball (0 : ℂ) r)).prod volume),
          p.1 ∈ ball (0 : ℂ) r :=
        (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (ball (0 : ℂ) r))
          (ν := (volume : Measure ℂ))).ae (ae_restrict_mem measurableSet_ball)
      filter_upwards [hae] with p hp
      rw [mem_ball, dist_zero_right] at hp
      rw [norm_mul, Real.norm_of_nonneg (mollKernel_nonneg δ _), mul_comm]
      rcases le_or_gt δ ‖p.2‖ with ht | ht
      · simp [mollKernel_eq_zero hδ ht]
      · refine mul_le_mul_of_nonneg_right ?_ (mollKernel_nonneg δ _)
        have hr : ‖p.1‖ ≤ |r| := hp.le.trans (le_abs_self r)
        have b1 := hC₁ (x + p.1 - p.2) ((norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (by gcongr)) ht.le))
        have b2 := hC₁ (x - p.2) ((norm_sub_le _ _).trans
          (by have := abs_nonneg r; linarith))
        have b3 : |a * ‖p.1‖ ^ 2| ≤ |a| * r ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p.1‖)]
          gcongr
        simp only [hH, Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) b3)
        linarith
  rw [integral_integral_swap (f := fun y t => mollKernel δ t * H y t) hint]
  refine integral_nonneg fun t => ?_
  simp only
  rw [integral_const_mul]
  rcases le_or_gt δ ‖t‖ with ht | ht
  · simp [mollKernel_eq_zero hδ ht]
  · refine mul_nonneg (mollKernel_nonneg δ t) ?_
    have h2 := h t ht
    rw [SubMean] at h2
    have e : ∀ y, H y t = f (x - t + y) - f (x - t) - a * ‖y‖ ^ 2 := fun y => by
      simp only [hH]; rw [show x + y - t = x - t + y by ring]
    simpa only [e] using h2

end CS
