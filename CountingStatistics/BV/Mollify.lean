/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Mollification

The mollification `f_φ = ρ_φ ⋆ f` by a normalized bump `ρ_φ = φ.normed volume` (`φ` a
`ContDiffBump` centred at `0`, so `ρ_φ ≥ 0`, `∫ ρ_φ = 1`, `ρ_φ(-x) = ρ_φ(x)`,
`support ρ_φ = ball 0 φ.rOut`), for real functions and vector fields `ℂ → ℂ`:
smoothness and support, the `L¹` bound `‖f_φ‖₁ ≤ ‖f‖₁`, `L¹` convergence `f_φ → f` as
`φ.rOut → 0` (B5 of `blueprint/README.md` §5.2; from Tau Ceti), the adjoint identity
`∫ f_φ g = ∫ f g_φ`, `div (ψ_φ) = (div ψ)_φ`, and the estimate (B3): mollification does not
increase the weighted variation, up to the change of the weight on a `φ.rOut`-neighbourhood.
See `blueprint/M02_BV.md`.
-/

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Real Convolution Pointwise

namespace CS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mollification `f_φ(x) = ∫ ρ_φ(t) f(x - t) dt` of `f`, with `ρ_φ = φ.normed volume`. -/
noncomputable def mollify (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) : ℂ → E :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f

/-- The standard sequence of bumps, with radii `1/(k+2) < 1/(k+1)`. -/
noncomputable def stdBump (k : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / ((k : ℝ) + 2)
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem mollify_apply (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) (x : ℂ) :
    mollify φ f x = ∫ t, φ.normed volume t • f (x - t) := by
  simp [mollify, convolution_def]

theorem tendsto_stdBump_rOut : Tendsto (fun k => (stdBump k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-! ### Smoothness, support, integrability -/

theorem contDiff_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} (hf : LocallyIntegrable f)
    {n : ℕ∞} : ContDiff ℝ n (mollify φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

theorem support_mollify_subset (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hf : Function.support f ⊆ L) : Function.support (mollify φ f) ⊆ thickening φ.rOut L := by
  refine (support_convolution_subset (L := lsmul ℝ ℝ) (μ := volume)).trans ?_
  rw [φ.support_normed_eq]
  refine (add_subset_add_left hf).trans (le_of_eq ?_)
  rw [add_comm, add_ball_zero]

theorem tsupport_mollify_subset (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hf : Function.support f ⊆ L) : tsupport (mollify φ f) ⊆ cthickening φ.rOut L :=
  closure_minimal ((support_mollify_subset φ hf).trans (thickening_subset_cthickening _ _))
    isClosed_cthickening

theorem hasCompactSupport_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E} {L : Set ℂ}
    (hL : IsCompact L) (hf : Function.support f ⊆ L) : HasCompactSupport (mollify φ f) :=
  IsCompact.of_isClosed_subset (hL.cthickening (r := φ.rOut)) (isClosed_tsupport _)
    (tsupport_mollify_subset φ hf)

/-- `∫⁻ ρ_φ = 1`: the mollifier has total mass one. -/
theorem lintegral_ofReal_normed (φ : ContDiffBump (0 : ℂ)) :
    ∫⁻ t, ENNReal.ofReal (φ.normed volume t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (ae_of_all _ φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

/-- The integrand `t ↦ ρ_φ(t) f(x - t)` of the mollification is integrable if `f` is locally
integrable. -/
theorem integrable_normed_smul_comp_sub (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E}
    (hf : LocallyIntegrable f) (x : ℂ) :
    Integrable (fun t => φ.normed volume t • f (x - t)) :=
  (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hf) x

theorem integrable_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (mollify φ f) :=
  φ.integrable_normed.integrable_convolution _ hf

/-- Pointwise bound: `‖f_φ(x)‖ ≤ b` if `‖f‖ ≤ b` on `ball x φ.rOut`. -/
theorem norm_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → E}
    {x : ℂ} {b : ℝ} (hb : ∀ y ∈ ball x φ.rOut, ‖f y‖ ≤ b) : ‖mollify φ f x‖ ≤ b := by
  rw [mollify_apply]
  calc ‖∫ t, φ.normed volume t • f (x - t)‖ ≤ ∫ t, φ.normed volume t * b := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const b)
          (ae_of_all _ fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
        by_cases ht : t ∈ ball (0 : ℂ) φ.rOut
        · exact mul_le_mul_of_nonneg_left
            (hb (x - t) (by simpa [mem_ball, dist_eq_norm] using ht)) (φ.nonneg_normed t)
        · have : φ.normed volume t = 0 := by
            rw [← Function.notMem_support, φ.support_normed_eq]; exact ht
          simp [this]
    _ = b := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- Young's inequality with `‖ρ_φ‖₁ = 1`: `‖f_φ‖₁ ≤ ‖f‖₁`. -/
theorem lintegral_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f) : ∫⁻ x, ‖mollify φ f x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
  have h1 : ∀ x, ‖mollify φ f x‖ₑ ≤
      ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ‖f (x - t)‖ₑ := fun x => by
    rw [mollify_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
    rw [eNorm_smul, Real.eNorm_eq_ofReal (φ.nonneg_normed t)]
  have hmeas : AEMeasurable (Function.uncurry fun (x t : ℂ) =>
      ENNReal.ofReal (φ.normed volume t) * ‖f (x - t)‖ₑ) (volume.prod volume) := by
    have h : AEStronglyMeasurable (fun p : ℂ × ℂ => f (p.1 - p.2)) (volume.prod volume) :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact ((φ.continuous_normed.measurable.ennreal_ofReal).comp measurable_snd).aemeasurable.mul
      h.aemeasurable.eNorm
  calc ∫⁻ x, ‖mollify φ f x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ‖f (x - t)‖ₑ := lintegral_mono h1
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (φ.normed volume t) * ‖f (x - t)‖ₑ :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ∫⁻ x, ‖f x‖ₑ := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) t]
    _ = ∫⁻ x, ‖f x‖ₑ := by
        rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal,
          lintegral_ofReal_normed, one_mul]

/-- Minkowski's inequality for the mollification:
`|f_φ(z) - f_φ(w)| ≤ ∫ ρ_φ(t) |f(z - t) - f(w - t)| dt`. -/
theorem enorm_mollify_sub_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f)
    (z w : ℂ) :
    ‖mollify φ f z - mollify φ f w‖ₑ ≤
      ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ‖f (z - t) - f (w - t)‖ₑ := by
  have h : mollify φ f z - mollify φ f w =
      ∫ t, φ.normed volume t • (f (z - t) - f (w - t)) := by
    simp only [mollify_apply, smul_sub]
    exact (integral_sub (integrable_normed_smul_comp_sub φ hf.locallyIntegrable z)
      (integrable_normed_smul_comp_sub φ hf.locallyIntegrable w)).symm
  rw [h]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
  rw [eNorm_smul, Real.eNorm_eq_ofReal (φ.nonneg_normed t)]

theorem mollify_sub (φ : ContDiffBump (0 : ℂ)) {f g : ℂ → ℝ} (hf : Integrable f)
    (hg : Integrable g) : mollify φ (f - g) = mollify φ f - mollify φ g := by
  funext x
  simp only [mollify_apply, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_normed_smul_comp_sub φ hf.locallyIntegrable x)
    (integrable_normed_smul_comp_sub φ hg.locallyIntegrable x)

/-- Mollification commutes with translations. -/
theorem mollify_comp_add_right (φ : ContDiffBump (0 : ℂ)) (f : ℂ → E) (h : ℂ) :
    mollify φ (fun z => f (z + h)) = fun x => mollify φ f (x + h) := by
  funext x; simp only [mollify_apply]; congr 1; funext t; rw [sub_add_eq_add_sub]

/-! ### `L¹` convergence (B5) -/

/-- (B5) `‖f_φ - f‖₁ → 0` as `φ.rOut → 0`, for `f ∈ L¹` (Tau Ceti's approximate identity). -/
theorem tendsto_lintegral_mollify_sub {φ : ℕ → ContDiffBump (0 : ℂ)}
    (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0)) {f : ℂ → ℝ} (hf : Integrable f) :
    Tendsto (fun k => ∫⁻ z, ‖mollify (φ k) f z - f z‖ₑ) atTop (𝓝 0) := by
  have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 1) ENNReal.one_ne_top hφ
    (memLp_one_iff_integrable.2 hf)
  refine h.congr fun k => ?_
  rw [eLpNorm_one_eq_lintegral_eNorm
    (((φ k).integrable_normed.integrable_convolution _ hf).sub hf).aestronglyMeasurable]
  rfl

/-! ### Duality and divergence -/

/-- The adjoint identity `∫ f_φ g = ∫ f g_φ` (the bump `ρ_φ` is even). -/
theorem integral_mollify_mul (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f)
    {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, mollify φ f x * g x = ∫ x, f x * mollify φ g x := by
  set ρ := φ.normed volume with hρ
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  have h1 : ∫ x, mollify φ f x * g x = ∫ t, ρ t * ∫ x, g x * f (x - t) := by
    have := integral_mul_convolution_eq_integral_mul_integral_comp_sub (μ := volume) (ψ := g)
      (ρ := ρ) (u := f) (s := Set.univ) hg hgc φ.integrable_normed φ.hasCompactSupport_normed
      (hf.locallyIntegrable.locallyIntegrableOn _) (fun _ _ _ _ => mem_univ _)
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have h2 : ∀ t, ∫ x, g x * f (x - t) = ∫ y, f y * g (y + t) := fun t => by
    rw [← integral_sub_right_eq_self (fun y => f y * g (y + t)) t]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
  have hint : Integrable (Function.uncurry fun (t y : ℂ) => ρ t * (f y * g (y + t)))
      (volume.prod volume) := by
    refine ((φ.integrable_normed.mul_prod hf.norm).const_mul B).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (φ.continuous_normed.comp continuous_fst).aestronglyMeasurable.mul
        ((hf.aestronglyMeasurable.comp_snd).mul
          (hg.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable)
    · change ‖ρ p.1 * (f p.2 * g (p.2 + p.1))‖ ≤ B * (ρ p.1 * ‖f p.2‖)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed p.1)]
      calc ρ p.1 * (‖f p.2‖ * ‖g (p.2 + p.1)‖) ≤ ρ p.1 * (‖f p.2‖ * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
              (φ.nonneg_normed _)
        _ = B * (ρ p.1 * ‖f p.2‖) := by ring
  have h3 : ∀ y, ∫ t, ρ t * g (y + t) = mollify φ g y := fun y => by
    rw [mollify_apply, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [hρ, φ.normed_neg, sub_eq_add_neg]
  calc ∫ x, mollify φ f x * g x = ∫ t, ρ t * ∫ y, f y * g (y + t) := by
        rw [h1]; exact integral_congr_ae (ae_of_all _ fun t => by simp only [h2])
    _ = ∫ t, ∫ y, ρ t * (f y * g (y + t)) := by simp only [integral_const_mul]
    _ = ∫ y, ∫ t, ρ t * (f y * g (y + t)) := integral_integral_swap hint
    _ = ∫ y, f y * mollify φ g y := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [← h3, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun t => by ring)

theorem mollify_re (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ} (hf : LocallyIntegrable f) (x : ℂ) :
    (mollify φ f x).re = mollify φ (fun a => (f a).re) x := by
  rw [mollify_apply, mollify_apply, ← RCLike.re_to_complex, ← integral_re
    (integrable_normed_smul_comp_sub φ hf x)]
  simp

theorem mollify_im (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ} (hf : LocallyIntegrable f) (x : ℂ) :
    (mollify φ f x).im = mollify φ (fun a => (f a).im) x := by
  rw [mollify_apply, mollify_apply, ← RCLike.im_to_complex, ← integral_im
    (integrable_normed_smul_comp_sub φ hf x)]
  simp

theorem mollify_add (φ : ContDiffBump (0 : ℂ)) {f g : ℂ → ℝ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (x : ℂ) :
    mollify φ (fun a => f a + g a) x = mollify φ f x + mollify φ g x := by
  simp only [mollify_apply, smul_add]
  exact integral_add (integrable_normed_smul_comp_sub φ hf x)
    (integrable_normed_smul_comp_sub φ hg x)

/-- The derivative of a mollification in a direction `v` is the mollification of the
derivative in that direction. -/
theorem fderiv_mollify_apply (φ : ContDiffBump (0 : ℂ)) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (x v : ℂ) :
    fderiv ℝ (mollify φ ψ) x v = mollify φ (fun a => fderiv ℝ ψ a v) x := by
  have h := HasCompactSupport.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hψc
    (φ.integrable_normed (μ := volume)).locallyIntegrable hψ x
  unfold mollify
  rw [h.fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ)
    (φ.integrable_normed (μ := volume)).locallyIntegrable (hψc.fderiv ℝ)
    (hψ.continuous_fderiv one_ne_zero) x v

/-- The divergence commutes with mollification. -/
theorem divergence_mollify (φ : ContDiffBump (0 : ℂ)) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) : divergence (mollify φ ψ) = mollify φ (divergence ψ) := by
  funext x
  have hc : ∀ v : ℂ, Continuous fun a => fderiv ℝ ψ a v := fun v =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hre : LocallyIntegrable fun a => (fderiv ℝ ψ a 1).re :=
    (Complex.continuous_re.comp (hc 1)).locallyIntegrable
  have him : LocallyIntegrable fun a => (fderiv ℝ ψ a Complex.I).im :=
    (Complex.continuous_im.comp (hc Complex.I)).locallyIntegrable
  unfold divergence
  rw [fderiv_mollify_apply φ hψ hψc, fderiv_mollify_apply φ hψ hψc,
    mollify_re φ (hc 1).locallyIntegrable, mollify_im φ (hc Complex.I).locallyIntegrable,
    ← mollify_add φ hre him]

/-! ### Mollification and the weighted variation (B3) -/

/-- (B3), global form: `[f_φ]^ω ≤ [f]^{ω'}` whenever `ω x ≤ ω' y` for `dist x y < φ.rOut`. -/
theorem weightedVariation_mollify_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ}
    (hf : Integrable f) {ω ω' : ℂ → ℝ} (h : ∀ x y, dist x y < φ.rOut → ω x ≤ ω' y) :
    weightedVariation ω (mollify φ f) ≤ weightedVariation ω' f := by
  refine weightedVariation_le_of_forall fun ψ hψ => ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
  have hT : IsTestField ω' (mollify φ ψ) :=
    ⟨contDiff_mollify φ hψ.1.continuous.locallyIntegrable,
      hasCompactSupport_mollify φ hψ.2.1 (subset_tsupport ψ), fun y =>
      norm_mollify_le φ fun x hx => (hψ.2.2 x).trans (h x y (mem_ball.mp hx))⟩
  have hI : ∫ z, mollify φ f z * divergence ψ z = ∫ z, f z * divergence (mollify φ ψ) z := by
    rw [integral_mollify_mul φ hf (continuous_divergence hψ1) (hasCompactSupport_divergence hψ.2.1),
      divergence_mollify φ hψ1 hψ.2.1]
  rw [hI]
  exact ofReal_integral_le_weightedVariation hT f

/-- (B3), localised multiplicative form: if `support f ⊆ L` and `ω x ≤ (1 + η) ω y` for
`x ∈ thickening (2 φ.rOut) L`, `dist x y < φ.rOut`, then `[f_φ]^ω ≤ (1 + η) [f]^ω`. -/
theorem weightedVariation_mollify_le_mul (φ : ContDiffBump (0 : ℂ)) {L : Set ℂ}
    (hL : IsCompact L) {f : ℂ → ℝ} (hf : Integrable f) (hfL : Function.support f ⊆ L)
    {ω : ℂ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x y, x ∈ thickening (2 * φ.rOut) L → dist x y < φ.rOut → ω x ≤ (1 + η) * ω y) :
    weightedVariation ω (mollify φ f) ≤ ENNReal.ofReal (1 + η) * weightedVariation ω f := by
  by_cases hω : ∀ z, 0 ≤ ω z
  swap
  · obtain ⟨z₀, hz₀⟩ := not_forall.1 hω
    refine (weightedVariation_le_of_forall fun ψ hψ => ?_).trans bot_le
    exact absurd (hψ.nonneg z₀) hz₀
  have hr := φ.rOut_pos
  have hKW : cthickening φ.rOut L ⊆ thickening (2 * φ.rOut) L :=
    cthickening_subset_thickening' (by positivity) (by linarith) L
  have hωi : ∀ z, 0 ≤ (thickening (2 * φ.rOut) L).indicator ω z := fun z =>
    indicator_nonneg (fun z _ => hω z) z
  calc weightedVariation ω (mollify φ f)
      ≤ weightedVariation ((thickening (2 * φ.rOut) L).indicator ω) (mollify φ f) :=
        weightedVariation_le_of_le_on (hL.cthickening (r := φ.rOut)) isOpen_thickening hKW
          ((support_mollify_subset φ hfL).trans (thickening_subset_cthickening _ _)) hωi
          fun z hz => le_of_eq (indicator_of_mem hz ω).symm
    _ ≤ weightedVariation (fun y => (1 + η) * ω y) f := by
        refine weightedVariation_mollify_le φ hf fun x y hxy => ?_
        by_cases hx : x ∈ thickening (2 * φ.rOut) L
        · rw [indicator_of_mem hx]; exact h x y hx hxy
        · rw [indicator_of_notMem hx]; exact mul_nonneg (by linarith) (hω y)
    _ = ENNReal.ofReal (1 + η) * weightedVariation ω f :=
        weightedVariation_const_mul (by linarith) ω f

end CS
