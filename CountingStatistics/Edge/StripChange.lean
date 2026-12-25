/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Heart

/-!
# Change of variables in the strip

Blueprint: `blueprint/M19_EdgeKernel.md`, 3.3. The integral over the region `|b(θ) v + d(θ)| ≤ U`,
`0 < θ ≤ 2π`, in the variable `u = b(θ) v + d(θ)`.
-/

open MeasureTheory Metric Set Filter
open scoped Topology Real

namespace CS
namespace Edge

/-- The region `|b(θ) v + d(θ)| ≤ U`, `0 < θ ≤ 2π`. -/
def region (b d : ℝ → ℝ) (U : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioc 0 (2 * π) ∧ |b p.2 * p.1 + d p.2| ≤ U}

theorem measurableSet_region {b d : ℝ → ℝ} (hb : Continuous b) (hd : Continuous d) (U : ℝ) :
    MeasurableSet (region b d U) := by
  have h1 : MeasurableSet (Prod.snd ⁻¹' Ioc 0 (2 * π) : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioc
  have h2 : Continuous fun p : ℝ × ℝ => |b p.2 * p.1 + d p.2| := by fun_prop
  exact h1.inter (isClosed_le h2 continuous_const).measurableSet

/-- The region is contained in a compact set, the image of a rectangle. -/
theorem region_subset_image {b d : ℝ → ℝ} (hb0 : ∀ θ, 0 < b θ) {U : ℝ} :
    region b d U ⊆
      (fun q : ℝ × ℝ => ((q.1 - d q.2) / b q.2, q.2)) '' (Icc (-U) U ×ˢ Icc 0 (2 * π)) := by
  rintro ⟨v, θ⟩ ⟨h1, h2⟩
  refine ⟨(b θ * v + d θ, θ), ⟨abs_le.1 h2, Ioc_subset_Icc_self h1⟩, ?_⟩
  have := (hb0 θ).ne'
  simp only [Prod.mk.injEq, and_true]
  field_simp
  ring

/-- **The change of variables** `v = (u - d(θ)) / b(θ)`, and Fubini. -/
theorem setIntegral_region {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b d : ℝ → ℝ}
    (hb : Continuous b) (hd : Continuous d) (hb0 : ∀ θ, 0 < b θ) {U : ℝ} (hU : 0 ≤ U)
    {f : ℝ × ℝ → E} (hf : ContinuousOn f ((fun q : ℝ × ℝ => ((q.1 - d q.2) / b q.2, q.2)) ''
      (Icc (-U) U ×ˢ Icc 0 (2 * π)))) :
    IntegrableOn f (region b d U) ∧ ∫ p in region b d U, f p =
      ∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, (b θ)⁻¹ • f ((u - d θ) / b θ, θ) := by
  have hne : ∀ θ, b θ ≠ 0 := fun θ => (hb0 θ).ne'
  have hΨ : Continuous fun q : ℝ × ℝ => ((q.1 - d q.2) / b q.2, q.2) :=
    ((continuous_fst.sub (hd.comp continuous_snd)).div (hb.comp continuous_snd)
      fun q => hne q.2).prodMk continuous_snd
  have hS : IsCompact (Icc (-U) U ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn f (region b d U) :=
    (hf.integrableOn_compact (hS.image hΨ)).mono_set (region_subset_image hb0)
  refine ⟨hi, ?_⟩
  have hRm := measurableSet_region hb hd U
  have hUU : -U ≤ U := by linarith
  have hg : ContinuousOn (fun q : ℝ × ℝ => (b q.2)⁻¹ • f ((q.1 - d q.2) / b q.2, q.2))
      (Icc (-U) U ×ˢ Icc 0 (2 * π)) :=
    ((hb.comp continuous_snd).inv₀ fun q => hne q.2).continuousOn.smul
      (hf.comp hΨ.continuousOn (mapsTo_image _ _))
  have h1 := setIntegral_rect hU hg
  rw [← h1]
  -- both sides as an integral in `θ` first
  have hgi : Integrable (fun q : ℝ × ℝ => (b q.2)⁻¹ • f ((q.1 - d q.2) / b q.2, q.2))
      ((volume.restrict (Icc (-U) U)).prod (volume.restrict (Icc 0 (2 * π)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hg.integrableOn_compact hS
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hgi,
    ← Measure.volume_eq_prod, ← integral_indicator hRm, Measure.volume_eq_prod,
    integral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hRm).2 hi),
    integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only
  by_cases hθ : θ ∈ Ioc 0 (2 * π)
  · rw [indicator_of_mem hθ, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hUU]
    have e1 : (fun v => (region b d U).indicator f (v, θ)) =
        (Icc ((-U - d θ) / b θ) ((U - d θ) / b θ)).indicator fun v => f (v, θ) := by
      funext v
      have : (v, θ) ∈ region b d U ↔ v ∈ Icc ((-U - d θ) / b θ) ((U - d θ) / b θ) := by
        rw [mem_Icc, div_le_iff₀ (hb0 θ), le_div_iff₀ (hb0 θ)]
        simp only [region, mem_ofPred_eq, hθ, true_and, abs_le]
        constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
      by_cases hv : (v, θ) ∈ region b d U
      · rw [indicator_of_mem hv, indicator_of_mem (this.1 hv)]
      · rw [indicator_of_notMem hv, indicator_of_notMem fun h => hv (this.2 h)]
    have hle : (-U - d θ) / b θ ≤ (U - d θ) / b θ := by
      have := hb0 θ
      gcongr
    rw [e1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_smul]
    have e2 := intervalIntegral.integral_comp_div_sub (a := -U) (b := U) (fun v => f (v, θ))
      (hne θ) (d θ / b θ)
    simp only [← sub_div] at e2
    rw [e2, smul_smul, inv_mul_cancel₀ (hne θ), one_smul]
  · rw [indicator_of_notMem hθ]
    refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
    exact indicator_of_notMem (fun h : (v, θ) ∈ region b d U => hθ h.1) _

/-- `e^{-|v|}` is integrable in the strip. -/
theorem integrableOn_exp_strip (v₁ : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => Real.exp (-|p.1|)) (strip v₁) := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-|v|)) (Ioi (-v₁)) := by
    refine (exp_neg_integrableOn_Ioi (-v₁) one_pos).mono' (by fun_prop) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith [le_abs_self v])
  have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 (2 * π)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h3 := Integrable.mul_prod h1 h2
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h3
  simp only [mul_one] at h3
  exact h3

theorem integrableOn_strip_of_le {E : Type*} [NormedAddCommGroup E] {v₁ B : ℝ} {f : ℝ × ℝ → E}
    (hf : ContinuousOn f (Ici (-v₁) ×ˢ univ))
    (h : ∀ p ∈ strip v₁, ‖f p‖ ≤ B * Real.exp (-|p.1|)) : IntegrableOn f (strip v₁) := by
  have hS := measurableSet_strip (v₁ := v₁)
  refine ((integrableOn_exp_strip v₁).const_mul B).mono' ?_
    ((ae_restrict_iff' hS).2 (ae_of_all _ h))
  exact (hf.mono (prod_mono Ioi_subset_Ici_self (subset_univ _))).aestronglyMeasurable hS

end Edge
end CS
