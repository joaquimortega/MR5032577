/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.CircleExtension

/-!
# Extension of a holomorphic function across the unit circle

Blueprint: `blueprint/M20_ExteriorChart.md`, E6. If `f` and `g` are holomorphic on the annulus
`1 < ‖ζ‖ < R` and `g - conj f → 0` at the unit circle, then `f` extends holomorphically across the
circle. No continuity up to the circle is assumed: the extension is given by Cauchy integrals over
a circle of radius `R' ∈ (1, R)`.
-/

open Metric Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate Real

namespace CS
namespace Edge

/-- Complex conjugation of an integral over a circle centred at `0`. -/
theorem conj_circleIntegral (F : ℂ → ℂ) {r : ℝ} (hr : 0 < r) :
    conj (∮ z in C(0, r), F z) = ∮ z in C(0, r), -((r : ℂ) ^ 2 / z ^ 2) * conj (F z) := by
  unfold circleIntegral
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
  have h1 : conj (circleMap 0 r θ) = (r : ℂ) ^ 2 / circleMap 0 r θ := by
    rw [eq_div_iff h0, mul_comm, mul_conj', norm_circleMap_zero, abs_of_pos hr]
  simp only [deriv_circleMap, smul_eq_mul, map_mul, conj_I, h1]
  generalize circleMap 0 r θ = z at h0 ⊢
  generalize conj (F z) = y
  field_simp

/-- The integral of `(w - ζ)⁻¹ conj (g w)` over a small circle, written with the Cauchy integral of
`g w / w` over a large circle. -/
theorem circleIntegral_inv_mul_conj_eq {g : ℂ → ℂ} {r S : ℝ} (hr : 0 < r) (hrS : r ≤ S)
    (hg : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ S → DifferentiableAt ℂ g z) {ζ : ℂ} (hζ : r < ‖ζ‖) :
    (∮ w in C(0, r), (w - ζ)⁻¹ * conj (g w)) =
      conj ((r : ℂ) ^ 2 / conj ζ *
        ∮ w in C(0, S), (w - (r : ℂ) ^ 2 / conj ζ)⁻¹ * (g w / w)) := by
  have hζ0 : conj ζ ≠ 0 := by
    rw [Ne, map_eq_zero, ← norm_eq_zero]; exact (hr.trans hζ).ne'
  set h : ℂ → ℂ := fun w => (r : ℂ) ^ 2 * ((r : ℂ) ^ 2 - conj ζ * w)⁻¹ * g w with hh
  have hne : ∀ w : ℂ, r ≤ ‖w‖ → (r : ℂ) ^ 2 - conj ζ * w ≠ 0 := fun w hw h0 => by
    have h1 := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_pow, norm_mul, RCLike.norm_conj, norm_real, Real.norm_of_nonneg hr.le] at h1
    nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg ζ), mul_lt_mul_of_pos_right hζ hr]
  have hhd : ∀ w : ℂ, r ≤ ‖w‖ → ‖w‖ ≤ S → DifferentiableAt ℂ h w := fun w h1 h2 => by
    have h3 : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) ^ 2 - conj ζ * w) w :=
      (differentiableAt_id.const_mul (conj ζ)).const_sub ((r : ℂ) ^ 2)
    have h4 : DifferentiableAt ℂ (fun w : ℂ => ((r : ℂ) ^ 2 - conj ζ * w)⁻¹) w :=
      DifferentiableAt.fun_inv h3 (hne w h1)
    exact DifferentiableAt.fun_mul (h4.const_mul ((r : ℂ) ^ 2)) (hg w h1 h2)
  have key := circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := 0) (f := h) hr hrS countable_empty
    (fun z hz => (hhd z (by simpa using hz.2)
      (by simpa using hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hhd z (by simpa using hz.1.2 : r < ‖z‖).le
      (by simpa using hz.1.1 : ‖z‖ < S).le)
  simp only [sub_zero, smul_eq_mul] at key
  have h1 : conj (∮ w in C(0, r), (w - ζ)⁻¹ * conj (g w)) = -∮ w in C(0, r), w⁻¹ * h w := by
    rw [conj_circleIntegral _ hr, neg_eq_neg_one_mul, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr.le fun w hw => ?_
    have hw' : ‖w‖ = r := by simpa using hw
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw'; exact hr.ne hw'
    have hcw : conj w = (r : ℂ) ^ 2 / w := by
      rw [eq_div_iff hw0, mul_comm, mul_conj', hw']
    have := hne w hw'.ge
    simp only [map_mul, map_inv₀, map_sub, conj_conj, hcw, hh]
    have h3 : (r : ℂ) ^ 2 / w - conj ζ = ((r : ℂ) ^ 2 - conj ζ * w) / w := by
      field_simp
    rw [h3, inv_div]
    field_simp
  have h2 : (∮ w in C(0, S), w⁻¹ * h w) = -((r : ℂ) ^ 2 / conj ζ *
      ∮ w in C(0, S), (w - (r : ℂ) ^ 2 / conj ζ)⁻¹ * (g w / w)) := by
    rw [← neg_mul, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr (hr.le.trans hrS) fun w hw => ?_
    have hw' : ‖w‖ = S := by simpa using hw
    have := hne w (hw'.symm ▸ hrS)
    have h4 : w - (r : ℂ) ^ 2 / conj ζ = -((r : ℂ) ^ 2 - conj ζ * w) / conj ζ := by
      field_simp; ring
    simp only [hh, h4, inv_div, div_neg]
    field_simp
  rw [← key, h2, neg_neg] at h1
  rw [← h1, conj_conj]

/-- The Cauchy representation of `f` on the annulus `1 < ‖ζ‖ < S` through the values of `f` and `g`
on the circle of radius `S`, when `g - conj f → 0` at the unit circle. -/
theorem circleIntegral_sub_conj_circleIntegral_eq {f g : ℂ → ℂ} {S : ℝ}
    (hf : ∀ z, 1 < ‖z‖ → ‖z‖ ≤ S → DifferentiableAt ℂ f z)
    (hg : ∀ z, 1 < ‖z‖ → ‖z‖ ≤ S → DifferentiableAt ℂ g z)
    (hC : ContinuousOn (fun s => ∮ w in C(0, S), (w - s)⁻¹ * (g w / w)) (ball 0 S))
    (h : ∀ ε > 0, ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ → ‖g ζ - conj (f ζ)‖ ≤ ε)
    {ζ : ℂ} (h1 : 1 < ‖ζ‖) (h2 : ‖ζ‖ < S) :
    (∮ w in C(0, S), (w - ζ)⁻¹ * f w) -
        ζ⁻¹ * conj (∮ w in C(0, S), (w - conj ζ⁻¹)⁻¹ * (g w / w)) = 2 * π * I * f ζ := by
  set P : ℂ → ℂ := fun s => ∮ w in C(0, S), (w - s)⁻¹ * (g w / w)
  set c : ℂ := (∮ w in C(0, S), (w - ζ)⁻¹ * f w) - 2 * π * I * f ζ with hc
  set G : ℝ → ℂ := fun r => conj ((r : ℂ) ^ 2 / conj ζ * P ((r : ℂ) ^ 2 / conj ζ)) with hG
  have hG1 : ContinuousAt G 1 := by
    have h0 : ((1 : ℝ) : ℂ) ^ 2 / conj ζ ∈ ball (0 : ℂ) S := by
      rw [mem_ball_zero_iff, ofReal_one, one_pow, one_div, norm_inv, RCLike.norm_conj]
      exact (inv_lt_one_of_one_lt₀ h1).trans (h1.trans h2)
    have hq : ContinuousAt (fun r : ℝ => (r : ℂ) ^ 2 / conj ζ) 1 :=
      ((continuous_ofReal.pow 2).div_const _).continuousAt
    have hPq : ContinuousAt (fun r : ℝ => P ((r : ℂ) ^ 2 / conj ζ)) 1 :=
      ContinuousAt.comp (g := P) (f := fun r : ℝ => (r : ℂ) ^ 2 / conj ζ)
        (hC.continuousAt (isOpen_ball.mem_nhds h0)) hq
    exact Complex.continuous_conj.continuousAt.comp' (hq.mul hPq)
  have hlim : Tendsto (fun r => c - G r) (𝓝[>] 1) (𝓝 (c - G 1)) :=
    tendsto_const_nhds.sub (hG1.tendsto.mono_left nhdsWithin_le_nhds)
  have hzero : Tendsto (fun r => c - G r) (𝓝[>] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have : 0 < ‖ζ‖ - 1 := sub_pos.2 h1
    set η := ε * (‖ζ‖ - 1) / (8 * π * ‖ζ‖) with hη
    have hη0 : 0 < η := by have := Real.pi_pos; have := one_pos.trans h1; positivity
    obtain ⟨τ, hτ, hτh⟩ := h η hη0
    have hm : (1 : ℝ) < min (1 + τ) ((1 + ‖ζ‖) / 2) := lt_min (by linarith) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hm] with r hr
    have hr1 : 1 < r := hr.1
    have hr0 : 0 < r := one_pos.trans hr1
    have hrτ : r < 1 + τ := hr.2.trans_le (min_le_left _ _)
    have hrm : r < (1 + ‖ζ‖) / 2 := hr.2.trans_le (min_le_right _ _)
    have hrζ : r < ‖ζ‖ := by linarith
    have hrS : r ≤ S := (hrζ.trans h2).le
    have hfr : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ S → DifferentiableAt ℂ f z :=
      fun z h3 h4 => hf z (hr1.trans_le h3) h4
    have hgr : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ S → DifferentiableAt ℂ g z :=
      fun z h3 h4 => hg z (hr1.trans_le h3) h4
    have hI : (∮ w in C(0, r), (w - ζ)⁻¹ * f w) = c := by
      have := circleIntegral_sub_circleIntegral_eq hr0 hfr hrζ h2
      rw [hc]; linear_combination -this
    have hJ : (∮ w in C(0, r), (w - ζ)⁻¹ * conj (g w)) = G r :=
      circleIntegral_inv_mul_conj_eq hr0 hrS hgr hrζ
    have hne : ∀ z ∈ sphere (0 : ℂ) r, z - ζ ≠ 0 := fun z hz h0 => by
      rw [sub_eq_zero.1 h0, mem_sphere_zero_iff_norm] at hz
      exact hrζ.ne' hz
    have hci : ContinuousOn (fun z : ℂ => (z - ζ)⁻¹) (sphere 0 r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hcont : ∀ u : ℂ → ℂ, (∀ z, r ≤ ‖z‖ → ‖z‖ ≤ S → DifferentiableAt ℂ u z) →
        ContinuousOn u (sphere 0 r) := fun u hu z hz => by
      have hz' : ‖z‖ = r := by simpa using hz
      exact (hu z hz'.ge (hz' ▸ hrS)).continuousAt.continuousWithinAt
    have hD : c - G r = ∮ w in C(0, r), ((w - ζ)⁻¹ * f w - (w - ζ)⁻¹ * conj (g w)) := by
      rw [← hI, ← hJ, circleIntegral.integral_sub (f := fun w => (w - ζ)⁻¹ * f w)
        (g := fun w => (w - ζ)⁻¹ * conj (g w))
        ((hci.mul (hcont f hfr)).circleIntegrable hr0.le)
        ((hci.mul (continuous_conj.comp_continuousOn (hcont g hgr))).circleIntegrable hr0.le)]
    have hb : ∀ z ∈ sphere (0 : ℂ) r, ‖(z - ζ)⁻¹ * f z - (z - ζ)⁻¹ * conj (g z)‖
        ≤ η / ((‖ζ‖ - 1) / 2) := fun z hz => by
      have hz' : ‖z‖ = r := by simpa using hz
      have h3 : (‖ζ‖ - 1) / 2 ≤ ‖z - ζ‖ := by
        have := norm_sub_norm_le ζ z
        rw [norm_sub_rev, hz'] at this
        linarith
      have h4 : ‖f z - conj (g z)‖ ≤ η := by
        rw [← RCLike.norm_conj, map_sub, conj_conj, norm_sub_rev]
        exact hτh z (hz' ▸ hr1) (hz' ▸ hrτ)
      rw [← mul_sub, norm_mul, norm_inv, inv_mul_eq_div]
      exact div_le_div₀ hη0.le h4 (by positivity) h3
    have hbound := circleIntegral.norm_integral_le_of_norm_le_const hr0.le hb
    rw [dist_zero_right, hD]
    refine hbound.trans_lt ?_
    have hπ := Real.pi_pos
    have hζ0 : 0 < ‖ζ‖ := one_pos.trans h1
    have h5 : η / ((‖ζ‖ - 1) / 2) = ε / (4 * π * ‖ζ‖) := by
      rw [hη]; field_simp; ring
    rw [h5, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hrζ (mul_pos hπ hε), mul_pos (mul_pos hπ hε) hζ0]
  have hcG : c = G 1 := sub_eq_zero.1 (tendsto_nhds_unique hlim hzero)
  have hG1v : G 1 = ζ⁻¹ * conj (P (conj ζ⁻¹)) := by
    simp only [hG, ofReal_one, one_pow, one_div, map_mul, map_inv₀, conj_conj]
  rw [← hG1v, ← hcG, hc]
  ring

/-- **Extension across the unit circle** (M20, E6): if `f`, `g` are holomorphic on `1 < ‖ζ‖ < R`
and `g - conj f → 0` at the circle, then `f` extends holomorphically to `r < ‖ζ‖ < R`, `r < 1`. -/
theorem exists_extension_circle {f g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ < R})
    (hg : DifferentiableOn ℂ g {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ < R})
    (h : ∀ ε > 0, ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ → ‖g ζ - conj (f ζ)‖ ≤ ε) :
    ∃ (Ψ : ℂ → ℂ) (r : ℝ), 0 < r ∧ r < 1 ∧
      DifferentiableOn ℂ Ψ {ζ | r < ‖ζ‖ ∧ ‖ζ‖ < R} ∧
      EqOn Ψ f {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ < R} := by
  set S : ℝ := (1 + R) / 2 with hS
  have hS1 : 1 < S := by rw [hS]; linarith
  have hSR : S < R := by rw [hS]; linarith
  have hS0 : 0 < S := one_pos.trans hS1
  set s : ℝ := (1 + S) / 2 with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hsS : s < S := by rw [hs]; linarith
  have hopen : ∀ a b : ℝ, IsOpen {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} := fun a b =>
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hfa : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < R → AnalyticAt ℂ f z := fun z h1 h2 =>
    hf.analyticOnNhd (hopen 1 R) z ⟨h1, h2⟩
  have hga : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < R → AnalyticAt ℂ g z := fun z h1 h2 =>
    hg.analyticOnNhd (hopen 1 R) z ⟨h1, h2⟩
  set Q : ℂ → ℂ := fun t => ∮ w in C(0, S), (w - t)⁻¹ * f w with hQ
  set P : ℂ → ℂ := fun t => ∮ w in C(0, S), (w - t)⁻¹ * (g w / w) with hP
  have hQd : DifferentiableOn ℂ Q (ball 0 S) :=
    differentiableOn_circleIntegral_sub_inv hS0 fun z hz =>
      hfa z (hz.symm ▸ hS1) (hz.symm ▸ hSR)
  have hPd : DifferentiableOn ℂ P (ball 0 S) :=
    differentiableOn_circleIntegral_sub_inv (g := fun w => g w / w) hS0 fun z hz => by
      have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; exact hS0.ne hz
      exact (hga z (hz.symm ▸ hS1) (hz.symm ▸ hSR)).fun_div analyticAt_id hz0
  set F : ℂ → ℂ := fun ζ => (2 * π * I)⁻¹ * (Q ζ - ζ⁻¹ * conj (P (conj ζ⁻¹))) with hF
  have hFd : ∀ ζ : ℂ, S⁻¹ < ‖ζ‖ → ‖ζ‖ < S → DifferentiableAt ℂ F ζ := fun ζ h1 h2 => by
    have hζ0 : ζ ≠ 0 := by
      rintro rfl; rw [norm_zero] at h1; exact (inv_pos.2 hS0).not_gt h1
    have hm : conj ζ⁻¹ ∈ ball (0 : ℂ) S := by
      rw [mem_ball_zero_iff, RCLike.norm_conj, norm_inv]
      exact inv_lt_of_inv_lt₀ hS0 h1
    have h3 : DifferentiableAt ℂ (conj ∘ P ∘ conj) ζ⁻¹ := by
      have := (hPd.differentiableAt (isOpen_ball.mem_nhds hm)).conj_conj
      rwa [conj_conj] at this
    have h4 := h3.comp ζ (differentiableAt_inv hζ0)
    exact ((hQd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))).sub
      ((differentiableAt_inv hζ0).mul h4)).const_mul _
  have hFf : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < S → F ζ = f ζ := fun ζ h1 h2 => by
    have := circleIntegral_sub_conj_circleIntegral_eq (f := f) (g := g) (S := S)
      (fun z h3 h4 => (hfa z h3 (h4.trans_lt hSR)).differentiableAt)
      (fun z h3 h4 => (hga z h3 (h4.trans_lt hSR)).differentiableAt)
      hPd.continuousOn h h1 h2
    simp only [hF, hQ, hP, this]
    rw [inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
  set Ψ : ℂ → ℂ := fun ζ => if s ≤ ‖ζ‖ then f ζ else F ζ with hΨ
  have heq : EqOn Ψ f {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ < R} := fun ζ hζ => by
    simp only [hΨ]
    split_ifs with h1
    · rfl
    · exact hFf ζ hζ.1 ((not_le.1 h1).trans hsS)
  have hSi : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ hS1
  refine ⟨Ψ, S⁻¹, inv_pos.2 hS0, hSi, fun ζ hζ => DifferentiableAt.differentiableWithinAt ?_,
    heq⟩
  rcases lt_or_ge ‖ζ‖ s with h1 | h1
  · refine (hFd ζ hζ.1 (h1.trans hsS)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with z hz
    exact ite_eq_right (not_le.2 hz)
  · have h2 : ζ ∈ {ζ : ℂ | 1 < ‖ζ‖ ∧ ‖ζ‖ < R} := ⟨hs1.trans_le h1, hζ.2⟩
    exact (hfa ζ h2.1 h2.2).differentiableAt.congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem ((hopen 1 R).mem_nhds h2))

end Edge
end CS
