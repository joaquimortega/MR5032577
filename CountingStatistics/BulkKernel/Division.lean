/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Polarization.Partial
import TauCeti.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Division by `ζ - z` with bounds, for functions of two complex variables

Blueprint: `blueprint/M18_BulkKernel.md`, §5. `polyBall z b r` is the bidisc of centre `(z, b)`.

## Main results

* `CS.exists_eq_sub_mul`: an analytic function on the bidisc, bounded by `M` and zero for `ζ = z`,
  is `(ζ - z) G(ζ, ω)` with `G` analytic and bounded by `M / r`.
* `CS.norm_deriv_snd_le`: Cauchy's estimate for `∂_ω` on the half bidisc.
-/

open Metric Set Filter Complex
open scoped Topology

namespace CS

/-- The open bidisc `B(z, r) × B(b, r)`. -/
noncomputable abbrev polyBall (z b : ℂ) (r : ℝ) : Set (ℂ × ℂ) := ball z r ×ˢ ball b r

variable {F : ℂ × ℂ → ℂ} {z b : ℂ} {r M : ℝ}

theorem isOpen_polyBall (z b : ℂ) (r : ℝ) : IsOpen (polyBall z b r) := isOpen_ball.prod isOpen_ball

theorem polyBall_mono {s : ℝ} (h : s ≤ r) : polyBall z b s ⊆ polyBall z b r :=
  prod_mono (ball_subset_ball h) (ball_subset_ball h)

/-- The partial derivative in the first variable of an analytic function. -/
theorem hasDerivAt_fst {ζ ω : ℂ} (hF : AnalyticAt ℂ F (ζ, ω)) :
    HasDerivAt (fun ζ' => F (ζ', ω)) (deriv (fun ζ' => F (ζ', ω)) ζ) ζ :=
  (TauCeti.hasDerivAt_slice_left hF.differentiableAt).differentiableAt.hasDerivAt

/-- The partial derivative in the second variable of an analytic function. -/
theorem hasDerivAt_snd {ζ ω : ℂ} (hF : AnalyticAt ℂ F (ζ, ω)) :
    HasDerivAt (fun ω' => F (ζ, ω')) (deriv (fun ω' => F (ζ, ω')) ω) ω :=
  (TauCeti.hasDerivAt_slice_right hF.differentiableAt).differentiableAt.hasDerivAt

private theorem analyticOnNhd_fderiv_apply {V : Set (ℂ × ℂ)} (hF : AnalyticOnNhd ℂ F V)
    (v : ℂ × ℂ) : AnalyticOnNhd ℂ (fun p => fderiv ℂ F p v) V := by
  intro p hp
  have e := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ × ℂ →L[ℂ] ℂ)
    (F := ℂ) (ContinuousLinearMap.apply ℂ ℂ v) (fderiv ℂ F p)
  exact AnalyticAt.comp (f := fun q : ℂ × ℂ => fderiv ℂ F q) (x := p) e (hF p hp).fderiv

/-- `∂_ζ F` is analytic where `F` is. -/
theorem analyticOnNhd_deriv_fst {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (fun ζ => F (ζ, p.2)) p.1) V :=
  (analyticOnNhd_fderiv_apply hF (1, 0)).congr hV fun p hp =>
    (TauCeti.hasDerivAt_slice_left (s := p.1) (b := p.2) (hF p hp).differentiableAt).deriv.symm

/-- `∂_ω F` is analytic where `F` is. -/
theorem analyticOnNhd_deriv_snd {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (fun ω => F (p.1, ω)) p.2) V :=
  (analyticOnNhd_fderiv_apply hF (0, 1)).congr hV fun p hp =>
    (TauCeti.hasDerivAt_slice_right (a := p.1) (t := p.2) (hF p hp).differentiableAt).deriv.symm

/-- `(ζ, ω) ↦ F(z, ω)` is analytic on the bidisc of centre `(z, b)`. -/
theorem analyticOnNhd_center (hr : 0 < r) (hF : AnalyticOnNhd ℂ F (polyBall z b r)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => F (z, p.2)) (polyBall z b r) := fun p hp =>
  AnalyticAt.comp (f := fun p : ℂ × ℂ => (z, p.2)) (x := p)
    (hF (z, p.2) ⟨mem_ball_self hr, hp.2⟩) (analyticAt_const.prod analyticAt_snd)

/-- Cauchy's estimate for `∂_ω F` on the half bidisc. -/
theorem norm_deriv_snd_le (hr : 0 < r) (hF : AnalyticOnNhd ℂ F (polyBall z b r))
    (hM : ∀ p ∈ polyBall z b r, ‖F p‖ ≤ M) {p : ℂ × ℂ} (hp : p ∈ polyBall z b (r / 2)) :
    ‖deriv (fun ω => F (p.1, ω)) p.2‖ ≤ 2 * M / r := by
  have h1 : p.1 ∈ ball z r := ball_subset_ball (by linarith) hp.1
  have hsub : closedBall p.2 (r / 2) ⊆ ball b r := closedBall_subset_ball' (by
    have := mem_ball.1 hp.2
    linarith)
  have hd : DifferentiableOn ℂ (fun ω => F (p.1, ω)) (closedBall p.2 (r / 2)) := fun ω hω =>
    (hasDerivAt_snd (hF (p.1, ω) ⟨h1, hsub hω⟩)).differentiableAt.differentiableWithinAt
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (hd.diffContOnCl_ball Subset.rfl)
    fun ω hω => hM (p.1, ω) ⟨h1, hsub (sphere_subset_closedBall hω)⟩
  calc _ ≤ M / (r / 2) := this
    _ = 2 * M / r := by field_simp

/-- **Division by `ζ - z`.** An analytic function on a bidisc of centre `(z, b)`, bounded by `M`
and zero for `ζ = z`, is `(ζ - z) G(ζ, ω)` with `G` analytic and bounded by `M / r`. -/
theorem exists_eq_sub_mul (hr : 0 < r) (hF : AnalyticOnNhd ℂ F (polyBall z b r))
    (hM : ∀ p ∈ polyBall z b r, ‖F p‖ ≤ M) (h0 : ∀ ω ∈ ball b r, F (z, ω) = 0) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (polyBall z b r) ∧
      (∀ p ∈ polyBall z b r, F p = (p.1 - z) * G p) ∧ ∀ p ∈ polyBall z b r, ‖G p‖ ≤ M / r := by
  have hsch : ∀ ζ ∈ ball z r, ∀ ω ∈ ball b r, ‖F (ζ, ω)‖ ≤ M / r * ‖ζ - z‖ := by
    intro ζ hζ ω hω
    have hd : DifferentiableOn ℂ (fun ζ => F (ζ, ω)) (ball z r) := fun ζ' hζ' =>
      (hasDerivAt_fst (hF (ζ', ω) ⟨hζ', hω⟩)).differentiableAt.differentiableWithinAt
    have := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := M) hd (fun ζ' hζ' => by
      simpa [h0 ω hω] using hM (ζ', ω) ⟨hζ', hω⟩) hζ
    simpa [h0 ω hω, dist_eq_norm] using this
  have hq : ∀ ζ ∈ ball z r, ∀ ω ∈ ball b r, ‖(ζ - z)⁻¹ * F (ζ, ω)‖ ≤ M / r := by
    intro ζ hζ ω hω
    have hM0 : 0 ≤ M / r := div_nonneg
      ((norm_nonneg _).trans (hM (ζ, ω) ⟨hζ, hω⟩)) hr.le
    rcases eq_or_ne ζ z with rfl | hne
    · simpa using hM0
    · have hpos : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_comm]
      exact hsch ζ hζ ω hω
  obtain ⟨g, hg, hgf⟩ := TauCeti.exists_analyticOnNhd_prod_eqOn (V := ℂ) (E := ℂ)
    (f := fun p : ℂ × ℂ => (p.2 - z)⁻¹ * F (p.2, p.1)) (U := ball b r) (s := ball z r) (c := z)
    isOpen_ball isOpen_ball
    (fun p hp => ((analyticAt_snd.sub analyticAt_const).inv (sub_ne_zero.2 hp.2.2)).mul
      (AnalyticAt.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (x := p) (hF (p.2, p.1) ⟨hp.2.1, hp.1⟩)
        (analyticAt_snd.prod analyticAt_fst)))
    (fun _ ω hω => ⟨ball z r, ball_mem_nhds z hr, M / r, by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact hq ζ hζ.1 ω hω⟩)
  have hslice : ∀ ω ∈ ball b r, ContinuousOn (fun ζ => g (ω, ζ)) (ball z r) := fun ω hω =>
    hg.continuousOn.comp (by fun_prop) fun ζ hζ => ⟨hω, hζ⟩
  refine ⟨fun p => g (p.2, p.1), fun p hp => AnalyticAt.comp (f := fun p : ℂ × ℂ => (p.2, p.1))
    (x := p) (hg (p.2, p.1) ⟨hp.2, hp.1⟩) (analyticAt_snd.prod analyticAt_fst), ?_, ?_⟩
  · rintro ⟨ζ, ω⟩ ⟨hζ, hω⟩
    rcases eq_or_ne ζ z with rfl | hne
    · simp [h0 ω hω]
    · have := hgf (x := (ω, ζ)) ⟨hω, hζ, hne⟩
      simp only at this ⊢
      rw [this, mul_inv_cancel_left₀ (sub_ne_zero.2 hne)]
  · rintro ⟨ζ, ω⟩ ⟨hζ, hω⟩
    have hne : ∀ ζ' ∈ ball z r \ {z}, ‖g (ω, ζ')‖ ≤ M / r := fun ζ' hζ' => by
      rw [hgf (x := (ω, ζ')) ⟨hω, hζ'⟩]
      exact hq ζ' hζ'.1 ω hω
    rcases eq_or_ne ζ z with rfl | hz
    · have hc : Tendsto (fun ζ' => ‖g (ω, ζ')‖) (𝓝[≠] ζ) (𝓝 ‖g (ω, ζ)‖) :=
        ((hslice ω hω).continuousAt (ball_mem_nhds ζ hr)).norm.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds ζ hr)] with ζ' h h'
      exact hne ζ' ⟨h', h⟩
    · exact hne ζ ⟨hζ, hz⟩

end CS
