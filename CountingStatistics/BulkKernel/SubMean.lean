/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import CountingStatistics.Foundations.LocalEstimates

/-!
# Pointwise bounds from weighted `L²` bounds

Blueprint: `blueprint/M18_BulkKernel.md`, §4: for `f` holomorphic on `B(w, 1/√n)`,
`|f(w)|² e^{-nQ(w)} ≤ C n ∫_{B(w, 1/√n)} |f|² e^{-nQ}`, with `C` uniform for `w` in a compact set.
-/

open MeasureTheory Metric Set Filter Complex
open scoped Topology ComplexConjugate Real

namespace CS

/-- Taylor's formula of order one with a uniform quadratic remainder. -/
theorem exists_abs_sub_fderiv_le {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q) {K : Set ℂ} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w ∈ K, ∀ ζ : ℂ, ‖ζ - w‖ ≤ 1 →
      |Q ζ - Q w - fderiv ℝ Q w (ζ - w)| ≤ A * ‖ζ - w‖ ^ 2 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  obtain ⟨A, hA⟩ := (hK.cthickening (r := 1)).exists_bound_of_continuousOn
    (hD.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max A 0, le_max_right _ _, fun w hw ζ hζ => ?_⟩
  have hsub : closedBall w ‖ζ - w‖ ⊆ cthickening 1 K := fun y hy =>
    mem_cthickening_of_dist_le y w 1 K hw ((mem_closedBall.1 hy).trans hζ)
  have hw0 : w ∈ closedBall w ‖ζ - w‖ := mem_closedBall_self (norm_nonneg _)
  have hζ0 : ζ ∈ closedBall w ‖ζ - w‖ := by rw [mem_closedBall, dist_eq_norm]
  have h1 : ∀ y ∈ closedBall w ‖ζ - w‖, ‖fderiv ℝ Q y - fderiv ℝ Q w‖ ≤ max A 0 * ‖ζ - w‖ := by
    intro y hy
    have := (convex_closedBall w ‖ζ - w‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ Q) (C := max A 0)
      (fun x _ => (hD.differentiable one_ne_zero) x)
      (fun x hx => (hA x (hsub hx)).trans (le_max_left _ _)) hw0 hy
    refine this.trans ?_
    gcongr
    simpa [dist_eq_norm] using hy
  have h2 := (convex_closedBall w ‖ζ - w‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := Q) (φ := fderiv ℝ Q w) (fun x _ => (hQ.differentiable two_ne_zero) x) h1 hw0 hζ0
  rw [Real.norm_eq_abs] at h2
  exact h2.trans (le_of_eq (by ring))

/-- A real-linear functional on `ℂ` is the real part of a complex-linear one. -/
theorem clm_eq_re (φ : ℂ →L[ℝ] ℝ) (h : ℂ) : φ h = ((φ 1 - I * φ I) * h).re := by
  have : h = h.re • (1 : ℂ) + h.im • I := by
    simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]
  simp [Complex.mul_re]
  ring

/-- **Weighted sub-mean value inequality** (blueprint M18, 4.1). -/
theorem exists_norm_sq_mul_weight_le {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ K, ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball w (1 / √n)) →
      IntegrableOn (fun ζ => ‖f ζ‖ ^ 2 * weight Q n ζ) (ball w (1 / √n)) →
      ‖f w‖ ^ 2 * weight Q n w ≤ C * n * ∫ ζ in ball w (1 / √n), ‖f ζ‖ ^ 2 * weight Q n ζ := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_sub_fderiv_le hQ hK
  refine ⟨Real.exp A / π, by positivity, fun n hn w hw f hf hfi => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < 1 / √(n : ℝ) := by positivity
  have hr1 : 1 / √(n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity), Real.one_le_sqrt]; exact_mod_cast hn
  have hr2 : (1 / √(n : ℝ)) ^ 2 = 1 / n := by rw [div_pow, one_pow, Real.sq_sqrt hn0.le]
  set c : ℂ := fderiv ℝ Q w 1 - I * fderiv ℝ Q w I with hc
  set g : ℂ → ℂ := fun ζ => f ζ * Complex.exp (-(n / 2) * (c * (ζ - w))) with hg
  have hgd : DifferentiableOn ℂ g (ball w (1 / √n)) := hf.mul (by fun_prop)
  have hpt : ∀ ζ ∈ ball w (1 / √n), ‖g ζ‖ ^ 2 ≤
      Real.exp (A + n * Q w) * (‖f ζ‖ ^ 2 * weight Q n ζ) := by
    intro ζ hζ
    have hd : ‖ζ - w‖ < 1 / √n := by simpa [dist_eq_norm] using mem_ball.1 hζ
    have h1 := (abs_le.1 (hA w hw ζ (hd.le.trans hr1))).2
    have h2 : A * ‖ζ - w‖ ^ 2 ≤ A * (1 / n) := by rw [← hr2]; gcongr
    have h3 : n * (Q ζ - Q w - fderiv ℝ Q w (ζ - w)) ≤ A := by
      calc _ ≤ (n : ℝ) * (A * (1 / n)) := by gcongr; exact h1.trans h2
        _ = A := by field_simp
    have h4 : ‖Complex.exp (-(n / 2) * (c * (ζ - w)))‖ ^ 2 =
        Real.exp (-(n * fderiv ℝ Q w (ζ - w))) := by
      rw [Complex.norm_exp, ← Real.exp_natCast_mul, clm_eq_re (fderiv ℝ Q w), ← hc]
      congr 1
      have : (-((n : ℂ) / 2) * (c * (ζ - w))) = ((-(n / 2) : ℝ) : ℂ) * (c * (ζ - w)) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      push_cast
      ring
    rw [hg, norm_mul, mul_pow, h4, weight, mul_left_comm, ← Real.exp_add]
    gcongr
    linarith
  have h5 := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_sq_le_setLIntegral_ball hr hgd
  have hgw : g w = f w := by simp [hg]
  have h6 : ENNReal.ofReal (π * (1 / √n) ^ 2 * ‖g w‖ ^ 2) ≤ ENNReal.ofReal
      (∫ ζ in ball w (1 / √n), Real.exp (A + n * Q w) * (‖f ζ‖ ^ 2 * weight Q n ζ)) := by
    refine h5.trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
      (ae_of_all _ fun ζ => by unfold weight; positivity)]
    exact setLIntegral_mono' measurableSet_ball fun ζ hζ => ENNReal.ofReal_le_ofReal (hpt ζ hζ)
  rw [ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_ball fun ζ _ => by
    unfold weight; positivity), integral_const_mul, hgw, hr2, Real.exp_add] at h6
  set J := ∫ ζ in ball w (1 / √n), ‖f ζ‖ ^ 2 * weight Q n ζ
  have h7 : weight Q n w * Real.exp (n * Q w) = 1 := by
    rw [weight, ← Real.exp_add]; simp
  have hw0 : 0 < weight Q n w := Real.exp_pos _
  calc ‖f w‖ ^ 2 * weight Q n w
      = n / π * weight Q n w * (π * (1 / n) * ‖f w‖ ^ 2) := by field_simp
    _ ≤ n / π * weight Q n w * (Real.exp A * Real.exp (n * Q w) * J) := by gcongr
    _ = Real.exp A / π * n * J * (weight Q n w * Real.exp (n * Q w)) := by ring
    _ = _ := by rw [h7, mul_one]

end CS
