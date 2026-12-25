/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Amplitude
import CountingStatistics.Foundations.CauchyTransform
import CountingStatistics.Kernel
import TauCeti.Analysis.Calculus.ContDiff.Indicator

/-!
# The local reproducing formula

Blueprint: `blueprint/M18_BulkKernel.md`, 5.2. One application of Pompeiu's formula to
`χ u e^{n(Q₂(z, ζ̄) - Q(ζ))} (1 - (ζ - z) W(ζ, ζ̄))`, `W = V₁ + V₂ / n`, gives the exact formula
`CS.eq_integral_local`: the holomorphic function `u` is reproduced by the first order kernel
`n B₀(z, ζ̄) + B₁(z, ζ̄)` up to two error terms.
-/

open MeasureTheory Metric Set Filter Complex AnalysisToolkit
open scoped Topology ComplexConjugate Real

namespace CS

variable {F : ℂ × ℂ → ℂ} {z : ℂ} {s : ℝ}

theorem conj_mem_ball {ζ : ℂ} (h : ζ ∈ ball z s) : conj ζ ∈ ball (conj z) s := by
  rw [mem_ball, dist_eq_norm] at h ⊢
  rwa [← map_sub, norm_conj]

theorem antiDiag_mem_polyBall {ζ : ℂ} (h : ζ ∈ ball z s) :
    (ζ, conj ζ) ∈ polyBall z (conj z) s := ⟨h, conj_mem_ball h⟩

/-- `∂̄ (H(ζ, ζ̄)) = ∂_ω H(ζ, ζ̄)`. -/
theorem dbar_comp_antiDiag {H : ℂ × ℂ → ℂ} {ζ : ℂ} (hH : AnalyticAt ℂ H (ζ, conj ζ)) :
    dbar (fun ζ => H (ζ, conj ζ)) ζ = deriv (fun ω => H (ζ, ω)) (conj ζ) := by
  have h1 : HasFDerivAt (fun ζ => H (ζ, conj ζ))
      (((fderiv ℂ H (ζ, conj ζ)).restrictScalars ℝ).comp antiDiag) ζ :=
    HasFDerivAt.comp (g := H) (f := fun ζ : ℂ => (ζ, conj ζ)) ζ
      (hH.differentiableAt.hasFDerivAt.restrictScalars ℝ) antiDiag.hasFDerivAt
  rw [dbar, h1.fderiv, (TauCeti.hasDerivAt_slice_right hH.differentiableAt).deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    antiDiag_apply, map_one, conj_I]
  have e1 : ((1 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) := by simp
  have e2 : (I, -I) = I • ((1 : ℂ), (0 : ℂ)) + (-I) • ((0 : ℂ), (1 : ℂ)) := by simp
  rw [e1, e2]
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * (fderiv ℂ H (ζ, conj ζ) (1, 0) -
    fderiv ℂ H (ζ, conj ζ) (0, 1)) * I_sq

/-- `ζ ↦ H(ζ, ζ̄)` is smooth where `H` is analytic. -/
theorem contDiffOn_comp_antiDiag {H : ℂ × ℂ → ℂ} {m : ℕ∞}
    (hH : AnalyticOnNhd ℂ H (polyBall z (conj z) s)) :
    ContDiffOn ℝ m (fun ζ => H (ζ, conj ζ)) (ball z s) := by
  intro ζ hζ
  have h1 : ContDiffAt ℝ m H (antiDiag ζ) :=
    ((hH (ζ, conj ζ) (antiDiag_mem_polyBall hζ)).contDiffAt (n := m)).restrict_scalars ℝ
  exact (h1.comp ζ antiDiag.contDiff.contDiffAt).contDiffWithinAt

/-- The integrand of the local reproducing formula: main term, term with `∂_ω V₂`, cutoff term. -/
noncomputable def localIntegrand (F V₁ V₂ : ℂ × ℂ → ℂ) (Q : ℂ → ℝ) (χ u : ℂ → ℂ) (n : ℕ)
    (z ζ : ℂ) : ℂ :=
  (χ ζ * (n * polB0 F z (conj ζ) + polB1 F z (conj ζ) +
      deriv (fun ω => V₂ (ζ, ω)) (conj ζ) / n) +
    (z - ζ)⁻¹ * dbar χ ζ * (1 - (ζ - z) * (V₁ (ζ, conj ζ) + V₂ (ζ, conj ζ) / n))) *
      (u ζ * Complex.exp (n * (F (z, conj ζ) - Q ζ)))

/-- **The local reproducing formula** (blueprint M18, 5.2). -/
theorem eq_integral_local {T V₁ V₂ : ℂ × ℂ → ℂ} {Q : ℂ → ℝ} (hs : 0 < s)
    (hF : AnalyticOnNhd ℂ F (polyBall z (conj z) s))
    (hdiag : ∀ ζ ∈ ball z s, F (ζ, conj ζ) = Q ζ)
    (hV₁ : AnalyticOnNhd ℂ V₁ (polyBall z (conj z) s))
    (hV₂ : AnalyticOnNhd ℂ V₂ (polyBall z (conj z) s))
    (hid : ∀ p ∈ polyBall z (conj z) s,
      deriv (fun ω => F (p.1, ω)) p.2 - deriv (fun ω => F (z, ω)) p.2 = (p.1 - z) * T p ∧
      T p * (1 - (p.1 - z) * V₁ p) = polB0 F z p.2 ∧
      deriv (fun ω => V₁ (p.1, ω)) p.2 = polB1 F z p.2 + (p.1 - z) * T p * V₂ p)
    {n : ℕ} (hn : 1 ≤ n) {χ u : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball z s) (hχz : χ z = 1) (hu : DifferentiableOn ℂ u (ball z s)) :
    Integrable (localIntegrand F V₁ V₂ Q χ u n z) dA ∧
      u z = ∫ ζ, localIntegrand F V₁ V₂ Q χ u n z ζ ∂dA := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hz : z ∈ ball z s := mem_ball_self hs
  -- the phase `H(ζ, ω) = F(z, ω) - F(ζ, ω)` and the factor `P = 1 - (ζ - z) W`
  set H : ℂ × ℂ → ℂ := fun p => n * (F (z, p.2) - F p) with hH
  set W : ℂ × ℂ → ℂ := fun p => V₁ p + V₂ p / n with hW
  set P : ℂ × ℂ → ℂ := fun p => 1 - (p.1 - z) * W p with hP
  have hHan : AnalyticOnNhd ℂ H (polyBall z (conj z) s) :=
    analyticOnNhd_const.mul ((analyticOnNhd_center hs hF).sub hF)
  have hWan : AnalyticOnNhd ℂ W (polyBall z (conj z) s) :=
    hV₁.add fun p hp => (hV₂ p hp).div_const
  have hPan : AnalyticOnNhd ℂ P (polyBall z (conj z) s) :=
    analyticOnNhd_const.sub ((analyticOnNhd_fst.sub analyticOnNhd_const).mul hWan)
  set f : ℂ → ℂ := fun ζ => u ζ * (Complex.exp (H (ζ, conj ζ)) * P (ζ, conj ζ)) with hf
  set G : ℂ → ℂ := fun ζ => χ ζ * f ζ with hG
  have hu1 : ContDiffOn ℝ 1 u (ball z s) :=
    (hu.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hf1 : ContDiffOn ℝ 1 f (ball z s) :=
    hu1.mul ((contDiffOn_comp_antiDiag (m := 1) hHan).cexp.mul
      (contDiffOn_comp_antiDiag (m := 1) hPan))
  have hGs : tsupport G ⊆ ball z s := (tsupport_mul_subset_left).trans hχs
  have hG1 : ContDiff ℝ 1 G :=
    ContDiffOn.contDiff_of_tsupport_subset (hχ.contDiffOn.mul hf1) isOpen_ball hGs
  have hGc : HasCompactSupport G := hχc.mul_right
  have hpomp := cauchyTransform_dbar hG1 hGc z
  have hGz : G z = u z := by simp [hG, hf, hH, hP, hχz]
  rw [hGz, TauCeti.cauchyTransform_apply] at hpomp
  suffices hae : (fun ζ => (z - ζ)⁻¹ • dbar G ζ) =ᵐ[volume] localIntegrand F V₁ V₂ Q χ u n z by
    refine ⟨integrable_dA_iff.2 (Integrable.congr ?_ hae), ?_⟩
    · refine (integrable_div_sub (continuous_dbar hG1) (hasCompactSupport_dbar hGc) z).congr ?_
      exact ae_of_all _ fun ζ => by simp only [smul_eq_mul, div_eq_inv_mul]
    · rw [← hpomp, integral_dA, Complex.real_smul, integral_congr_ae hae, smul_eq_mul]
      push_cast
      rfl
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) z)] with ζ hζz
  have hζz' : z - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζz)
  rw [smul_eq_mul]
  by_cases hζ : ζ ∈ ball z s
  · have hζ' := antiDiag_mem_polyBall hζ
    have hnhds : ball z s ∈ 𝓝 ζ := isOpen_ball.mem_nhds hζ
    have dχ : DifferentiableAt ℝ χ ζ := (hχ.differentiable one_ne_zero) ζ
    have du : DifferentiableAt ℂ u ζ := hu.differentiableAt hnhds
    have dH : DifferentiableAt ℝ (fun ζ => H (ζ, conj ζ)) ζ :=
      ((contDiffOn_comp_antiDiag (m := 1) hHan).differentiableOn one_ne_zero).differentiableAt hnhds
    have dP : DifferentiableAt ℝ (fun ζ => P (ζ, conj ζ)) ζ :=
      ((contDiffOn_comp_antiDiag (m := 1) hPan).differentiableOn one_ne_zero).differentiableAt hnhds
    have bH : dbar (fun ζ => H (ζ, conj ζ)) ζ = -(n * ((ζ - z) * T (ζ, conj ζ))) := by
      rw [dbar_comp_antiDiag (hHan _ hζ'), ← (hid _ hζ').1]
      have h1 := ((hasDerivAt_snd (hF (z, conj ζ) ⟨hz, hζ'.2⟩)).sub
        (hasDerivAt_snd (hF (ζ, conj ζ) hζ'))).const_mul (n : ℂ)
      rw [show (fun ω => H (ζ, ω)) = fun ω => (n : ℂ) * (F (z, ω) - F (ζ, ω)) from rfl]
      refine h1.deriv.trans ?_
      ring
    have bP : dbar (fun ζ => P (ζ, conj ζ)) ζ = -((ζ - z) *
        (deriv (fun ω => V₁ (ζ, ω)) (conj ζ) + deriv (fun ω => V₂ (ζ, ω)) (conj ζ) / n)) := by
      rw [dbar_comp_antiDiag (hPan _ hζ')]
      have h1 := (((hasDerivAt_snd (hV₁ _ hζ')).add
        ((hasDerivAt_snd (hV₂ _ hζ')).div_const (n : ℂ))).const_mul (ζ - z)).const_sub 1
      exact h1.deriv
    have key : dbar G ζ = dbar χ ζ * f ζ + χ ζ * (u ζ * (Complex.exp (H (ζ, conj ζ)) *
        (dbar (fun ζ => H (ζ, conj ζ)) ζ * P (ζ, conj ζ) + dbar (fun ζ => P (ζ, conj ζ)) ζ))) := by
      have d1 : DifferentiableAt ℝ (fun ζ => Complex.exp (H (ζ, conj ζ))) ζ := dH.cexp
      have du' : DifferentiableAt ℝ u ζ := du.restrictScalars ℝ
      have d2 : DifferentiableAt ℝ
          (fun ζ => Complex.exp (H (ζ, conj ζ)) * P (ζ, conj ζ)) ζ := d1.mul dP
      have e1 : dbar G ζ = dbar χ ζ * f ζ + χ ζ * dbar f ζ := dbar_mul dχ (du'.mul d2)
      have e2 : dbar f ζ = dbar u ζ * (Complex.exp (H (ζ, conj ζ)) * P (ζ, conj ζ)) +
          u ζ * dbar (fun ζ => Complex.exp (H (ζ, conj ζ)) * P (ζ, conj ζ)) ζ := dbar_mul du' d2
      rw [e1, e2, dbar_mul d1 dP, dbar_cexp dH, dbar_eq_zero_of_differentiableAt du]
      ring
    have hexp : (n : ℂ) * (F (z, conj ζ) - Q ζ) = H (ζ, conj ζ) := by
      simp only [hH, hdiag ζ hζ]
    obtain ⟨-, h2, h3⟩ := hid _ hζ'
    simp only at h2 h3
    rw [key, bH, bP, localIntegrand, hexp, h3, ← h2]
    simp only [hf, hP, hW]
    field_simp
    ring
  · have h0 : χ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hχs h)
    have h1 : dbar χ ζ = 0 := dbar_eq_zero_of_notMem_tsupport fun h => hζ (hχs h)
    have h2 : dbar G ζ = 0 := dbar_eq_zero_of_notMem_tsupport fun h => hζ (hGs h)
    simp [localIntegrand, h0, h1, h2]

end CS
