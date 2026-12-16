/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Weighted variation: basic properties

Elementary properties of the weighted total variation `CS.weightedVariation` (Section 3, corrected
definition of NOTEBOOK N-02): the test fields, the divergence of a test field, congruence almost
everywhere, monotonicity and homogeneity in the weight, localisation of the weight to a
neighbourhood of the support (B6 of `blueprint/README.md` §5.2), and lower semicontinuity under
`L¹` convergence (B4).  See `blueprint/M02_BV.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-! ### Test fields -/

/-- A test field for the weight `ω`: a smooth compactly supported vector field `ψ : ℂ → ℂ` with
`‖ψ z‖ ≤ ω z` everywhere.  `weightedVariation ω f` is the supremum of `∫ f div ψ` over them. -/
def IsTestField (ω : ℂ → ℝ) (ψ : ℂ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∀ z, ‖ψ z‖ ≤ ω z

theorem weightedVariation_eq_iSup (ω f : ℂ → ℝ) :
    weightedVariation ω f =
      ⨆ (ψ : ℂ → ℂ) (_ : IsTestField ω ψ), ENNReal.ofReal (∫ z, f z * divergence ψ z) := by
  simp only [weightedVariation, IsTestField, iSup_and]

/-- Every test field gives a lower bound for the weighted variation. -/
theorem ofReal_integral_le_weightedVariation {ω : ℂ → ℝ} {ψ : ℂ → ℂ} (hψ : IsTestField ω ψ)
    (f : ℂ → ℝ) :
    ENNReal.ofReal (∫ z, f z * divergence ψ z) ≤ weightedVariation ω f := by
  rw [weightedVariation_eq_iSup]
  exact le_iSup₂ (f := fun ψ (_ : IsTestField ω ψ) =>
    ENNReal.ofReal (∫ z, f z * divergence ψ z)) ψ hψ

/-- Upper bounds for the weighted variation are checked on test fields. -/
theorem weightedVariation_le_of_forall {ω f : ℂ → ℝ} {c : ℝ≥0∞}
    (h : ∀ ψ : ℂ → ℂ, IsTestField ω ψ → ENNReal.ofReal (∫ z, f z * divergence ψ z) ≤ c) :
    weightedVariation ω f ≤ c := by
  rw [weightedVariation_eq_iSup]
  exact iSup₂_le h

/-- A test field forces the weight to be nonnegative. -/
theorem IsTestField.nonneg {ω : ℂ → ℝ} {ψ : ℂ → ℂ} (hψ : IsTestField ω ψ) (z : ℂ) :
    0 ≤ ω z :=
  (norm_nonneg _).trans (hψ.2.2 z)

/-! ### The divergence of a test field -/

theorem continuous_divergence {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) : Continuous (divergence ψ) := by
  have h : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  unfold divergence
  exact (Complex.continuous_re.comp (h.clm_apply continuous_const)).add
    (Complex.continuous_im.comp (h.clm_apply continuous_const))

theorem hasCompactSupport_divergence {ψ : ℂ → ℂ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (divergence ψ) := by
  refine HasCompactSupport.mono (hψ.fderiv (𝕜 := ℝ)) fun z hz => ?_
  by_contra h
  apply hz
  simp [divergence, Function.notMem_support.1 h]

/-- The divergence only depends on the germ of the field. -/
theorem divergence_congr_of_eventuallyEq {ψ₁ ψ₂ : ℂ → ℂ} {z : ℂ} (h : ψ₁ =ᶠ[𝓝 z] ψ₂) :
    divergence ψ₁ z = divergence ψ₂ z := by
  unfold divergence
  rw [h.fderiv_eq]

theorem divergence_const_smul (c : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    divergence (fun x => c • ψ x) z = c * divergence ψ z := by
  have h : fderiv ℝ (fun x => c • ψ x) z = c • fderiv ℝ ψ z :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := ψ) c) z
  unfold divergence
  rw [h]
  simp only [_root_.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The pairing `∫ f div ψ` is an honest (integrable) integral for `f ∈ L¹` and `ψ ∈ C¹_c`. -/
theorem integrable_mul_divergence {f : ℂ → ℝ} (hf : Integrable f) {ψ : ℂ → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun z => f z * divergence ψ z) := by
  obtain ⟨B, hB⟩ := (continuous_divergence hψ).bounded_above_of_compact_support
    (hasCompactSupport_divergence hψc)
  exact hf.mul_bdd (continuous_divergence hψ).aestronglyMeasurable (ae_of_all _ hB)

/-! ### Congruence, monotonicity, homogeneity -/

theorem weightedVariation_congr_ae (ω : ℂ → ℝ) {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    weightedVariation ω f = weightedVariation ω g := by
  simp only [weightedVariation_eq_iSup]
  congr! 4 with _
  exact integral_congr_ae (h.mono fun z hz => by simp [hz])

theorem weightedVariation_mono {ω₁ ω₂ : ℂ → ℝ} (h : ∀ z, ω₁ z ≤ ω₂ z) (f : ℂ → ℝ) :
    weightedVariation ω₁ f ≤ weightedVariation ω₂ f :=
  weightedVariation_le_of_forall fun _ hψ =>
    ofReal_integral_le_weightedVariation ⟨hψ.1, hψ.2.1, fun z => (hψ.2.2 z).trans (h z)⟩ f

/-- The easy half of homogeneity: `[f]^{cω} ≤ c [f]^ω` for `c > 0`. -/
theorem weightedVariation_const_mul_le {c : ℝ} (hc : 0 < c) (ω f : ℂ → ℝ) :
    weightedVariation (fun z => c * ω z) f ≤ ENNReal.ofReal c * weightedVariation ω f := by
  refine weightedVariation_le_of_forall fun ψ hψ => ?_
  have hψ' : IsTestField ω (fun z => c⁻¹ • ψ z) := by
    refine ⟨hψ.1.const_smul c⁻¹, hψ.2.1.smul_left (f := fun _ => c⁻¹), fun z => ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    calc c⁻¹ * ‖ψ z‖ ≤ c⁻¹ * (c * ω z) := by gcongr; exact hψ.2.2 z
      _ = ω z := inv_mul_cancel_left₀ hc.ne' _
  have hdiv : ∀ z, divergence ψ z = c * divergence (fun z => c⁻¹ • ψ z) z := fun z => by
    rw [divergence_const_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hI : ∫ z, f z * divergence ψ z = c * ∫ z, f z * divergence (fun z => c⁻¹ • ψ z) z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [hdiv z]; ring)
  rw [hI, ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_right (ofReal_integral_le_weightedVariation hψ' f) _

/-- Homogeneity in the weight (B6): `[f]^{cω} = c [f]^ω` for `c ≥ 0`. -/
theorem weightedVariation_const_mul {c : ℝ} (hc : 0 ≤ c) (ω f : ℂ → ℝ) :
    weightedVariation (fun z => c * ω z) f = ENNReal.ofReal c * weightedVariation ω f := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul, ENNReal.ofReal_zero]
    refine nonpos_iff_eq_zero.1 (weightedVariation_le_of_forall fun ψ hψ => ?_)
    have : ψ = 0 := funext fun z => norm_le_zero_iff.1 (by simpa using hψ.2.2 z)
    simp [this, divergence]
  · refine le_antisymm (weightedVariation_const_mul_le hc ω f) ?_
    have h := weightedVariation_const_mul_le (inv_pos.2 hc) (fun z => c * ω z) f
    simp only [inv_mul_cancel_left₀ hc.ne'] at h
    calc ENNReal.ofReal c * weightedVariation ω f
        ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ *
          weightedVariation (fun z => c * ω z) f) := mul_le_mul_right h _
      _ = weightedVariation (fun z => c * ω z) f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]

/-! ### Localisation of the weight (B6) -/

/-- A smooth cutoff: `χ = 1` near the compact set `K`, `0 ≤ χ ≤ 1`, `tsupport χ ⊆ W`. -/
theorem exists_smooth_cutoff {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨χ, hχ, hr, h1, hc, hs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hW hKW
  exact ⟨χ, hχ, hc, hs, fun z => hr (mem_range_self z), h1⟩

/-- Localisation (B6): only the values of the weight on a neighbourhood `W` of a compact set `K`
containing the support of `f` matter.  If `ω₁ ≤ ω₂` on `W` and `ω₂ ≥ 0` everywhere, then
`[f]^{ω₁} ≤ [f]^{ω₂}`. -/
theorem weightedVariation_le_of_le_on {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {ω₁ ω₂ : ℂ → ℝ}
    (h₂ : ∀ z, 0 ≤ ω₂ z) (h : ∀ z ∈ W, ω₁ z ≤ ω₂ z) :
    weightedVariation ω₁ f ≤ weightedVariation ω₂ f := by
  obtain ⟨χ, hχ, -, hχW, hχr, hχ1⟩ := exists_smooth_cutoff hK hW hKW
  refine weightedVariation_le_of_forall fun ψ hψ => ?_
  have hψ' : IsTestField ω₂ (fun z => χ z • ψ z) := by
    refine ⟨hχ.smul hψ.1, hψ.2.1.smul_left (f := χ), fun z => ?_⟩
    by_cases hz : z ∈ W
    · rw [norm_smul, Real.norm_of_nonneg (hχr z).1]
      calc χ z * ‖ψ z‖ ≤ 1 * ‖ψ z‖ := by gcongr; exact (hχr z).2
        _ ≤ ω₂ z := by rw [one_mul]; exact (hψ.2.2 z).trans (h z hz)
    · change ‖χ z • ψ z‖ ≤ ω₂ z
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hz (hχW h')), zero_smul, norm_zero]
      exact h₂ z
  have hint : ∫ z, f z * divergence (fun z => χ z • ψ z) z = ∫ z, f z * divergence ψ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : f z = 0
    · simp [hz]
    · have heq : (fun y => χ y • ψ y) =ᶠ[𝓝 z] ψ :=
        (hχ1 z (hf hz)).mono fun y hy => by simp [hy]
      simp only [divergence_congr_of_eventuallyEq heq]
  rw [← hint]
  exact ofReal_integral_le_weightedVariation hψ' f

/-! ### Lower semicontinuity (B4) -/

/-- Lower semicontinuity of the weighted variation under `L¹` convergence (B4). -/
theorem weightedVariation_le_liminf {ω f : ℂ → ℝ} {F : ℕ → ℂ → ℝ} (hf : Integrable f)
    (hF : ∀ k, Integrable (F k))
    (hlim : Tendsto (fun k => ∫⁻ z, ‖F k z - f z‖ₑ) atTop (𝓝 0)) :
    weightedVariation ω f ≤ liminf (fun k => weightedVariation ω (F k)) atTop := by
  rw [weightedVariation_eq_iSup]
  refine iSup₂_le fun ψ hψ => ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
  obtain ⟨B, hB⟩ := (continuous_divergence hψ1).bounded_above_of_compact_support
    (hasCompactSupport_divergence hψ.2.1)
  have h1 : Tendsto (fun k => ∫ z, F k z * divergence ψ z) atTop
      (𝓝 (∫ z, f z * divergence ψ z)) := by
    refine tendsto_integral_of_L1 _ (integrable_mul_divergence hf hψ1 hψ.2.1).aestronglyMeasurable
      (Eventually.of_forall fun k => integrable_mul_divergence (hF k) hψ1 hψ.2.1) ?_
    have hle : ∀ k, ∫⁻ z, ‖F k z * divergence ψ z - f z * divergence ψ z‖ₑ ≤
        (∫⁻ z, ‖F k z - f z‖ₑ) * ENNReal.ofReal B := fun k => by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [← sub_mul, eNorm_mul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB z)
    have h0 : Tendsto (fun k => (∫⁻ z, ‖F k z - f z‖ₑ) * ENNReal.ofReal B) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hlim (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) hle
  have h2 := ENNReal.tendsto_ofReal h1
  rw [← h2.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k =>
    ofReal_integral_le_weightedVariation hψ (F k))

end CS
