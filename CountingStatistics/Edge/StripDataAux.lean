/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripDefs
import TauCeti.Analysis.Complex.Conformal.Laplacian

/-!
# Real analytic functions in a strip, periodic in the vertical direction

Blueprint: `blueprint/M19_EdgeKernel.md`, 2.3. A function `K` real analytic in the strip
`{|Re l| < v₀}` with period `2πi` satisfies the bounds of Taylor's formula in the variable `Re l`,
uniformly in `Im l`, on every smaller closed strip.
-/

open Metric Set Filter Complex
open scoped Topology Real

namespace CS
namespace Edge

/-- The open vertical strip `{|Re l| < v}`. -/
def vstrip (v : ℝ) : Set ℂ := {l | |l.re| < v}

/-- The derivative in the horizontal direction. -/
noncomputable def dre (K : ℂ → ℝ) (l : ℂ) : ℝ := fderiv ℝ K l 1

/-- The horizontal derivative of a real analytic function is real analytic. -/
theorem analyticOnNhd_dre {K : ℂ → ℝ} {v₀ : ℝ} (hK : AnalyticOnNhd ℝ K (vstrip v₀)) :
    AnalyticOnNhd ℝ (dre K) (vstrip v₀) := fun l hl =>
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).analyticAt _).comp (hK l hl).fderiv

/-- The horizontal derivative of a periodic function is periodic. -/
theorem periodic_dre {K : ℂ → ℝ} {T : ℂ} (hp : Function.Periodic K T) :
    Function.Periodic (dre K) T := fun l => by
  have h : (fun x => K (x + T)) = K := funext hp
  rw [dre, dre, ← fderiv_comp_add_right T, h]

/-- The derivative of `v ↦ K(v + iθ)`. -/
theorem hasDerivAt_dre {K : ℂ → ℝ} {v θ : ℝ} (hK : DifferentiableAt ℝ K (v + θ * I)) :
    HasDerivAt (fun x : ℝ => K (x + θ * I)) (dre K (v + θ * I)) v := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + θ * I) 1 v :=
    (Complex.ofRealCLM.hasDerivAt (x := v)).add_const _
  exact hK.hasFDerivAt.comp_hasDerivAt v h1

/-- A bounded continuous periodic function in a closed strip. -/
theorem exists_abs_le_of_periodic {K : ℂ → ℝ} {a b : ℝ}
    (hK : ContinuousOn K {l | a ≤ l.re ∧ l.re ≤ b}) (hp : Function.Periodic K (2 * π * I)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v θ : ℝ, a ≤ v → v ≤ b → |K (v + θ * I)| ≤ C := by
  have hc : IsCompact (Icc a b ×ℂ Icc 0 (2 * π)) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hK.mono fun l hl => hl.1)
  refine ⟨max C 0, le_max_right _ _, fun v θ hv hv' => ?_⟩
  obtain ⟨y, hy, hKy⟩ := (show Function.Periodic (fun t : ℝ => K (v + t * I)) (2 * π) from
    fun t => by
      have := hp (v + t * I)
      simp only
      rw [← this]; push_cast; ring_nf).exists_mem_Ico₀ Real.two_pi_pos θ
  rw [show K (v + θ * I) = K (v + y * I) from hKy]
  refine (hC _ ?_).trans (le_max_left _ _)
  simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]
  exact ⟨⟨hv, hv'⟩, hy.1, hy.2.le⟩

/-- Integration of a bound `|g'(v)| ≤ C|v|^k`. -/
theorem abs_le_of_deriv_le {g g' : ℝ → ℝ} {v₁ C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hg : ∀ v, |v| ≤ v₁ → HasDerivAt g (g' v) v) (hg' : ∀ v, |v| ≤ v₁ → |g' v| ≤ C * |v| ^ k)
    (h0 : g 0 = 0) {v : ℝ} (hv : |v| ≤ v₁) : |g v| ≤ C * |v| ^ (k + 1) := by
  have hs : ∀ x ∈ uIcc 0 v, |x| ≤ |v| := fun x hx => by
    simpa using abs_sub_left_of_mem_uIcc hx
  have := (convex_uIcc 0 v).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (C := C * |v| ^ k) (fun x hx => (hg x ((hs x hx).trans hv)).hasDerivWithinAt)
    (fun x hx => (hg' x ((hs x hx).trans hv)).trans (by
      gcongr C * ?_ ^ k
      exact hs x hx))
    left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [pow_succ]
  linarith

variable {K : ℂ → ℝ} {v₀ v₁ : ℝ}

/-- `v + iθ` is in the strip when `|v| ≤ v₁ < v₀`. -/
theorem mem_vstrip_of_le (h01 : v₁ < v₀) {v θ : ℝ} (hv : |v| ≤ v₁) :
    (v + θ * I : ℂ) ∈ vstrip v₀ := by
  simpa [vstrip] using hv.trans_lt h01

/-- The horizontal derivative is bounded on a smaller closed strip. -/
theorem exists_abs_dre_le (hK : AnalyticOnNhd ℝ K (vstrip v₀))
    (hp : Function.Periodic K (2 * π * I)) (h01 : v₁ < v₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v θ : ℝ, |v| ≤ v₁ → |dre K (v + θ * I)| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_le_of_periodic (a := -v₁) (b := v₁)
    ((analyticOnNhd_dre hK).continuousOn.mono fun l hl =>
      (abs_le.2 hl).trans_lt h01) (periodic_dre hp)
  exact ⟨C, hC, fun v θ hv => h v θ (abs_le.1 hv).1 (abs_le.1 hv).2⟩

/-- The first order bound `|K(v + iθ) - K(iθ)| ≤ C|v|`. -/
theorem exists_abs_sub_le (hK : AnalyticOnNhd ℝ K (vstrip v₀))
    (hp : Function.Periodic K (2 * π * I)) (h01 : v₁ < v₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v θ : ℝ, |v| ≤ v₁ → |K (v + θ * I) - K (θ * I)| ≤ C * |v| := by
  obtain ⟨C, hC, h⟩ := exists_abs_dre_le hK hp h01
  refine ⟨C, hC, fun v θ hv => ?_⟩
  have := abs_le_of_deriv_le (g := fun x : ℝ => K (x + θ * I) - K (θ * I)) hC 0
    (fun x hx => (hasDerivAt_dre (hK _ (mem_vstrip_of_le h01 hx)).differentiableAt).sub_const _)
    (fun x hx => by simpa using h x θ hx) (by simp) hv
  simpa using this

/-- **Taylor's formula of order three**, uniform in `θ`. -/
theorem exists_abs_sub_sq_le (hK : AnalyticOnNhd ℝ K (vstrip v₀))
    (hp : Function.Periodic K (2 * π * I)) (h01 : v₁ < v₀) (h0 : ∀ θ : ℝ, K (θ * I) = 0)
    (h1 : ∀ θ : ℝ, dre K (θ * I) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v θ : ℝ, |v| ≤ v₁ →
      |K (v + θ * I) - dre (dre K) (θ * I) / 2 * v ^ 2| ≤ C * |v| ^ 3 := by
  have hK1 := analyticOnNhd_dre hK
  have hK2 := analyticOnNhd_dre hK1
  obtain ⟨C, hC, h⟩ := exists_abs_sub_le hK2 (periodic_dre (periodic_dre hp)) h01
  refine ⟨C, hC, fun v θ hv => ?_⟩
  set b := dre (dre K) (θ * I)
  have e1 : ∀ x : ℝ, |x| ≤ v₁ → |dre K (x + θ * I) - b * x| ≤ C * |x| ^ 2 := fun x hx => by
    refine abs_le_of_deriv_le (g := fun x : ℝ => dre K (x + θ * I) - b * x)
      (g' := fun x : ℝ => dre (dre K) (x + θ * I) - b) hC 1 (fun y hy => ?_)
      (fun y hy => by simpa using h y θ hy) (by simp [h1]) hx
    simpa using (hasDerivAt_dre (hK1 _ (mem_vstrip_of_le h01 hy)).differentiableAt).fun_sub
      ((hasDerivAt_id' y).const_mul b)
  refine abs_le_of_deriv_le (g := fun x : ℝ => K (x + θ * I) - b / 2 * x ^ 2)
    (g' := fun x : ℝ => dre K (x + θ * I) - b * x) hC 2 (fun y hy => ?_) e1 (by simp [h0]) hv
  refine ((hasDerivAt_dre (hK _ (mem_vstrip_of_le h01 hy)).differentiableAt).sub
    ((hasDerivAt_pow 2 y).const_mul (b / 2))).congr_deriv ?_
  push_cast
  ring

/-- The derivative of a directional derivative. -/
theorem hasFDerivAt_fderiv_apply {l : ℂ} (hK : DifferentiableAt ℝ (fderiv ℝ K) l) (u : ℂ) :
    HasFDerivAt (fun w => fderiv ℝ K w u) ((fderiv ℝ (fderiv ℝ K) l).flip u) l :=
  (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp l hK.hasFDerivAt

/-- If `K = 0` on the imaginary axis, then `∂²K(I, I) = 0` there. -/
theorem fderiv_fderiv_I_eq_zero (hv₀ : 0 < v₀) (hK : AnalyticOnNhd ℝ K (vstrip v₀))
    (h0 : ∀ θ : ℝ, K (θ * I) = 0) (θ : ℝ) : fderiv ℝ (fderiv ℝ K) (θ * I) I I = 0 := by
  have hmem : ∀ t : ℝ, (t * I : ℂ) ∈ vstrip v₀ := fun t => by simpa [vstrip] using hv₀
  have hl : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) * I) I t := fun t => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
  have hI : ∀ t : ℝ, fderiv ℝ K (t * I) I = 0 := fun t => by
    have h2 : HasDerivAt (fun x : ℝ => K (x * I)) (fderiv ℝ K (t * I) I) t :=
      (hK _ (hmem t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hl t)
    rw [funext h0] at h2
    exact h2.unique (hasDerivAt_const t 0)
  have h2 : HasDerivAt (fun x : ℝ => fderiv ℝ K (x * I) I)
      ((fderiv ℝ (fderiv ℝ K) (θ * I)).flip I I) θ := by
    have h3 := hasFDerivAt_fderiv_apply (hK _ (hmem θ)).fderiv.differentiableAt I
    exact h3.comp_hasDerivAt θ (hl θ)
  rw [funext hI] at h2
  exact h2.unique (hasDerivAt_const θ 0)

open Laplacian in
/-- If `K = 0` on the imaginary axis, the second horizontal derivative there is the Laplacian. -/
theorem dre_dre_eq_laplacian (hv₀ : 0 < v₀) (hK : AnalyticOnNhd ℝ K (vstrip v₀))
    (h0 : ∀ θ : ℝ, K (θ * I) = 0) (θ : ℝ) : dre (dre K) (θ * I) = Δ K (θ * I) := by
  have hmem : (θ * I : ℂ) ∈ vstrip v₀ := by simpa [vstrip] using hv₀
  have h1 : dre (dre K) (θ * I) = fderiv ℝ (fderiv ℝ K) (θ * I) 1 1 := by
    have := (hasFDerivAt_fderiv_apply (hK _ hmem).fderiv.differentiableAt 1).fderiv
    change fderiv ℝ (fun w => fderiv ℝ K w 1) (θ * I) 1 = _
    rw [this]
    rfl
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, h1]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_fderiv_I_eq_zero hv₀ hK h0, add_zero]

end Edge
end CS
