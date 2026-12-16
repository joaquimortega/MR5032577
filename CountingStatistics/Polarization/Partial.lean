/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.GaussEnergy

/-!
# Partial derivatives of a holomorphic function of two variables

For `F : ℂ × ℂ → ℂ` analytic near a point, the iterated one-variable derivative
`polB0 F z w = ∂_w ∂_z F(z, w)` of `Defs.lean` is the second Fréchet derivative
`D²F(z, w)((0,1), (1,0))`; hence `(z, w) ↦ polB0 F z w` and `(z, w) ↦ polB1 F z w` are analytic
where `F` is (for `polB1`, where moreover `polB0 F z w` lies in the slit plane).  The Laplacian of
`z ↦ F(z, z̄)` is `4 ∂_w ∂_z F(z, z̄)`; for a polarization `Q₂` of `Q` this gives
`B₀(w, w̄) = ΔQ(w)` (quarter Laplacian), the identity behind (16).

Blueprint: `blueprint/M04a_Polarization.md`, §§ 3.1–3.3.
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate Laplacian

namespace CS

variable {F : ℂ × ℂ → ℂ}

/-- The derivative of `z' ↦ F(z', w)` is the Fréchet derivative of `F` in the direction `(1, 0)`.
-/
theorem hasDerivAt_fst {z w : ℂ} (hF : DifferentiableAt ℂ F (z, w)) :
    HasDerivAt (fun z' => F (z', w)) (fderiv ℂ F (z, w) (1, 0)) z :=
  hF.hasFDerivAt.comp_hasDerivAt (f := fun z' : ℂ => (z', w)) z
    ((hasDerivAt_id z).prodMk (hasDerivAt_const z w))

/-- The mixed partial derivative `∂_w ∂_z F` as a second Fréchet derivative. -/
theorem hasDerivAt_deriv_fst {z w : ℂ} (hF : AnalyticAt ℂ F (z, w)) :
    HasDerivAt (fun w' => deriv (fun z' => F (z', w')) z)
      (fderiv ℂ (fderiv ℂ F) (z, w) (0, 1) (1, 0)) w := by
  have hev : ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ F (z, w') :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := w)).eventually
      hF.eventually_analyticAt
  have heq : (fun w' => deriv (fun z' => F (z', w')) z) =ᶠ[𝓝 w]
      fun w' => fderiv ℂ F (z, w') (1, 0) :=
    hev.mono fun w' hw' => (hasDerivAt_fst hw'.differentiableAt).deriv
  have hd : HasFDerivAt (fderiv ℂ F) (fderiv ℂ (fderiv ℂ F) (z, w)) (z, w) :=
    hF.fderiv.differentiableAt.hasFDerivAt
  have h2 := hd.clm_apply (hasFDerivAt_const ((1 : ℂ), (0 : ℂ)) (z, w))
  have h3 := h2.comp_hasDerivAt (f := fun w' : ℂ => (z, w')) w
    ((hasDerivAt_const w z).prodMk (hasDerivAt_id w))
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h3
  exact h3.congr_of_eventuallyEq heq

/-- `B₀ = ∂_w ∂_z F` is the second Fréchet derivative `D²F((0,1),(1,0))`. -/
theorem polB0_eq_fderiv {z w : ℂ} (hF : AnalyticAt ℂ F (z, w)) :
    polB0 F z w = fderiv ℂ (fderiv ℂ F) (z, w) (0, 1) (1, 0) :=
  (hasDerivAt_deriv_fst hF).deriv

/-- The derivative of `w' ↦ ∂_z F(z, w')` is `polB0 F z w`. -/
theorem hasDerivAt_polB0 {z w : ℂ} (hF : AnalyticAt ℂ F (z, w)) :
    HasDerivAt (fun w' => deriv (fun z' => F (z', w')) z) (polB0 F z w) w := by
  rw [polB0_eq_fderiv hF]
  exact hasDerivAt_deriv_fst hF

/-- `(z, w) ↦ B₀(z, w)` is analytic where `F` is. -/
theorem analyticOnNhd_polB0 {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => polB0 F q.1 q.2) V := by
  have h : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => fderiv ℂ (fderiv ℂ F) q (0, 1) (1, 0)) V := by
    intro q hq
    have h1 : AnalyticAt ℂ (fderiv ℂ (fderiv ℂ F)) q := (hF q hq).fderiv.fderiv
    have e1 := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ)
      (F := ℂ × ℂ →L[ℂ] ℂ) (ContinuousLinearMap.apply ℂ (ℂ × ℂ →L[ℂ] ℂ) ((0 : ℂ), (1 : ℂ)))
      (fderiv ℂ (fderiv ℂ F) q)
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => fderiv ℂ (fderiv ℂ F) q (0, 1)) q := e1.comp h1
    have e2 := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ × ℂ →L[ℂ] ℂ)
      (F := ℂ) (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ)))
      (fderiv ℂ (fderiv ℂ F) q (0, 1))
    exact AnalyticAt.comp (f := fun q : ℂ × ℂ => fderiv ℂ (fderiv ℂ F) q (0, 1)) (x := q) e2 h2
  exact h.congr hV fun q hq => (polB0_eq_fderiv (hF q hq)).symm

/-- The set where `F` is analytic and `B₀` takes values in the slit plane (where `log B₀` is
analytic) is open. -/
theorem isOpen_polB0_mem_slitPlane {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hF : AnalyticOnNhd ℂ F V) :
    IsOpen {q ∈ V | polB0 F q.1 q.2 ∈ slitPlane} :=
  (analyticOnNhd_polB0 hV hF).continuousOn.isOpen_inter_preimage hV isOpen_slitPlane

/-- `(z, w) ↦ B₁(z, w)` is analytic where `F` is analytic and `B₀` lies in the slit plane. -/
theorem analyticOnNhd_polB1 {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => polB1 F q.1 q.2) {q ∈ V | polB0 F q.1 q.2 ∈ slitPlane} := by
  have hG : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => Complex.log (polB0 F q.1 q.2))
      {q ∈ V | polB0 F q.1 q.2 ∈ slitPlane} := fun q hq =>
    (analyticAt_clog hq.2).comp (f := fun q : ℂ × ℂ => polB0 F q.1 q.2)
      (analyticOnNhd_polB0 hV hF q hq.1)
  have h := analyticOnNhd_polB0 (isOpen_polB0_mem_slitPlane hV hF) hG
  intro q hq
  exact (h q hq).div_const

/-- The real-linear embedding `z ↦ (z, z̄)` of `ℂ` onto the totally real plane of `ℂ × ℂ`. -/
noncomputable def antiDiag : ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.id ℝ ℂ).prod (conjCLE : ℂ →L[ℝ] ℂ)

/-- `antiDiag z = (z, z̄)`. -/
@[simp]
theorem antiDiag_apply (z : ℂ) : antiDiag z = (z, conj z) := rfl

/-- The Laplacian of `z ↦ F(z, z̄)` is `4 ∂_w ∂_z F(z, z̄)` (Mathlib's `Δ` is the standard
Laplacian, four times the paper's). -/
theorem laplacian_comp_antiDiag {w : ℂ} (hF : AnalyticAt ℂ F (w, conj w)) :
    Δ (fun z => F (z, conj z)) w = 4 * polB0 F w (conj w) := by
  set s : Set (ℂ × ℂ) := {q | AnalyticAt ℂ F q}
  have hs : IsOpen s := isOpen_analyticAt ℂ F
  have hws : antiDiag w ∈ s := hF
  have hFs : ContDiffOn ℝ 2 F s := by
    have hA : AnalyticOnNhd ℂ F s := fun q hq => hq
    exact (hA.contDiffOn hs.uniqueDiffOn).restrict_scalars ℝ
  have hs' : IsOpen (antiDiag ⁻¹' s) := hs.preimage antiDiag.continuous
  have hcomp : iteratedFDeriv ℝ 2 (F ∘ antiDiag) w =
      (iteratedFDeriv ℝ 2 F (antiDiag w)).compContinuousLinearMap fun _ => antiDiag := by
    have h := antiDiag.iteratedFDerivWithin_comp_right hFs hs.uniqueDiffOn hs'.uniqueDiffOn
      hws (i := 2) le_rfl
    rwa [iteratedFDerivWithin_of_isOpen 2 hs' (show w ∈ antiDiag ⁻¹' s from hws),
      iteratedFDerivWithin_of_isOpen 2 hs hws] at h
  have hres : iteratedFDeriv ℝ 2 F (antiDiag w) =
      (iteratedFDeriv ℂ 2 F (antiDiag w)).restrictScalars ℝ :=
    ((hF.contDiffAt (n := 2)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)).symm
  have hsymm : IsSymmSndFDerivAt ℂ F (w, conj w) := hF.contDiffAt.isSymmSndFDerivAt_of_omega
  have hfun : (fun z => F (z, conj z)) = F ∘ antiDiag := rfl
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hfun]
  dsimp only
  rw [hcomp, hres, polB0_eq_fderiv hF]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.coe_restrictScalars, iteratedFDeriv_two_apply, antiDiag_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one,
    conj_I]
  set B := fderiv ℂ (fderiv ℂ F) (w, conj w)
  have e1 : ((1 : ℂ), (1 : ℂ)) = ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) := by simp
  have e2 : (I, -I) = I • ((1 : ℂ), (0 : ℂ)) + (-I) • ((0 : ℂ), (1 : ℂ)) := by simp
  have h12 : B (1, 0) (0, 1) = B (0, 1) (1, 0) := hsymm _ _
  rw [e1, e2]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h12]
  ring_nf
  rw [I_sq]
  ring

/-- **`B₀(w, w̄) = ΔQ(w)`.** If `F(z, z̄) = Q(z)` near `w`, then `∂_w ∂_z F(w, w̄)` is the quarter
Laplacian of `Q` at `w` (the paper's `ΔQ(w)`, eq. (6)). -/
theorem polB0_antiDiag_eq_qLap {Q : ℂ → ℝ} {w : ℂ} (hF : AnalyticAt ℂ F (w, conj w))
    (hQ : ∀ᶠ z in 𝓝 w, F (z, conj z) = Q z) :
    polB0 F w (conj w) = qLap Q w := by
  have hg : ContDiffAt ℝ 2 (fun z => F (z, conj z)) w :=
    (hF.contDiffAt.restrict_scalars ℝ).comp (f := antiDiag) w antiDiag.contDiff.contDiffAt
  have heq : (ofRealCLM ∘ Q) =ᶠ[𝓝 w] fun z => F (z, conj z) :=
    hQ.mono fun z hz => by simp [hz]
  have hQc : ContDiffAt ℝ 2 Q w := by
    have h1 : ContDiffAt ℝ 2 (ofRealCLM ∘ Q) w := hg.congr_of_eventuallyEq heq
    have h2 := (reCLM.contDiff (n := 2)).contDiffAt.comp w h1
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
  have h1 : Δ (ofRealCLM ∘ Q) w = ofRealCLM (Δ Q w) := hQc.laplacian_CLM_comp_left
  have h2 : Δ (ofRealCLM ∘ Q) w = Δ (fun z => F (z, conj z)) w :=
    (InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds
  rw [laplacian_comp_antiDiag hF, h1] at h2
  simp only [qLap, ofRealCLM_apply] at h2 ⊢
  push_cast
  linear_combination (-1 / 4 : ℂ) * h2

end CS
