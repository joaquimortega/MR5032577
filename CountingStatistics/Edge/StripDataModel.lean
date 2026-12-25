/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripDataAux
import CountingStatistics.Edge.CircleExtension
import CountingStatistics.Edge.ChartBasic

/-!
# The functions of the strip data as functions of `l = v + iθ`

Blueprint: `blueprint/M19_EdgeKernel.md`, 2.2, 2.3. The functions `edgeD`, `edgeL`, `edgeG` are
real analytic near the imaginary axis, continuous to its right and have period `2πi`; the second
derivative of `edgeD` on the axis is `4 ΔQ(ψ) |ψ'|²`; `edgeD` grows linearly at `+∞`.
-/

open Metric Set Filter Complex Bornology
open scoped Topology Real

namespace CS
namespace Edge

variable {Q : ℂ → ℝ} {ν ψ Fh : ℂ → ℂ} {ρ₀ R v₀ : ℝ}

/-- `ΔQ(ψ(ζ))` -/
noncomputable def chartLap (Q : ℂ → ℝ) (ψ : ℂ → ℂ) (ζ : ℂ) : ℝ := qLap Q (ψ ζ)

/-- `|ψ'(ζ)|²` -/
noncomputable def chartJac (ψ : ℂ → ℂ) (ζ : ℂ) : ℝ := ‖deriv ψ ζ‖ ^ 2

/-- `Re F(e^{-l})` -/
noncomputable def reExpNeg (Fh : ℂ → ℂ) (l : ℂ) : ℝ := (Fh (cexp (-l))).re

/-- `eexp` in terms of `v + iθ`. -/
theorem eexp_eq (v θ : ℝ) : eexp v θ = cexp (v + θ * I) := rfl

/-- `e^{-v - iθ}` in terms of `v + iθ`. -/
theorem eexp_neg (v θ : ℝ) : eexp (-v) (-θ) = cexp (-(v + θ * I)) := by
  rw [eexp]; push_cast; ring_nf

/-- `e^{iθ}` is on the unit circle. -/
theorem eexp_zero_mem_sphere (θ : ℝ) : eexp 0 θ ∈ sphere (0 : ℂ) 1 := by
  simp [norm_eexp]

/-- A function of `e^l` has period `2πi`. -/
theorem periodic_comp_exp {α : Type*} (f : ℂ → α) :
    Function.Periodic (fun l => f (cexp l)) (2 * π * I) := fun l => by
  simp only [Complex.exp_periodic l]

/-- `Re F(e^{-l})` has period `2πi`. -/
theorem periodic_reExpNeg (Fh : ℂ → ℂ) : Function.Periodic (reExpNeg Fh) (2 * π * I) := fun l => by
  simp only [reExpNeg, neg_add]
  rw [← sub_eq_add_neg, Complex.exp_periodic.sub_eq]

/-- The real part of a holomorphic function is real analytic. -/
theorem analyticAt_ofReal_comp_re {f : ℂ → ℂ} {l : ℂ} (hf : AnalyticAt ℂ f l) :
    AnalyticAt ℝ (fun z => (f z).re) l :=
  (reCLM.analyticAt _).comp hf.restrictScalars

/-- `|ψ'|²` is real analytic where `ψ` is holomorphic. -/
theorem analyticAt_chartJac {ζ : ℂ} (hψ : AnalyticAt ℂ ψ ζ) : AnalyticAt ℝ (chartJac ψ) ζ := by
  have h1 : AnalyticAt ℝ (deriv ψ) ζ := hψ.deriv.restrictScalars
  have h2 : chartJac ψ = fun z => (deriv ψ z).re ^ 2 + (deriv ψ z).im ^ 2 := by
    funext z
    rw [chartJac, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h2]
  have h3 : AnalyticAt ℝ (fun z => (deriv ψ z).re) ζ := (reCLM.analyticAt _).comp h1
  have h4 : AnalyticAt ℝ (fun z => (deriv ψ z).im) ζ := (imCLM.analyticAt _).comp h1
  exact (h3.fun_pow 2).fun_add (h4.fun_pow 2)

/-- `ΔQ` is real analytic where `Q` is. -/
theorem analyticAt_qLap {z : ℂ} (hQ : AnalyticAt ℝ Q z) : AnalyticAt ℝ (qLap Q) z := by
  have h : qLap Q = fun z =>
      (fderiv ℝ (fderiv ℝ Q) z 1 1 + fderiv ℝ (fderiv ℝ Q) z I I) * (1 / 4) := by
    funext z
    rw [qLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply, div_eq_mul_inv]
  have h1 : ∀ (u : ℂ) (f : ℂ → ℝ), AnalyticAt ℝ f z → AnalyticAt ℝ (fun w => fderiv ℝ f w u) z :=
    fun u f hf => ((ContinuousLinearMap.apply ℝ ℝ u).analyticAt _).comp hf.fderiv
  have h2 : ∀ u : ℂ, AnalyticAt ℝ (fun z => fderiv ℝ (fderiv ℝ Q) z u u) z := fun u => by
    refine (h1 u _ (h1 u Q hQ)).congr ?_
    filter_upwards [hQ.eventually_analyticAt] with w hw
    rw [(hasFDerivAt_fderiv_apply hw.fderiv.differentiableAt u).fderiv]
    rfl
  rw [h]
  exact ((h2 1).fun_add (h2 I)).fun_mul analyticAt_const

/-- `ΔQ(ψ)` is real analytic where `ψ` is holomorphic and `Q` is analytic at `ψ`. -/
theorem analyticAt_chartLap {ζ : ℂ} (hψ : AnalyticAt ℂ ψ ζ) (hQ : AnalyticAt ℝ Q (ψ ζ)) :
    AnalyticAt ℝ (chartLap Q ψ) ζ :=
  (analyticAt_qLap hQ).comp hψ.restrictScalars

/-- Composition of a real analytic function with the exponential. -/
theorem analyticAt_comp_exp {f : ℂ → ℝ} {l : ℂ} (hf : AnalyticAt ℝ f (cexp l)) :
    AnalyticAt ℝ (fun l => f (cexp l)) l :=
  hf.comp (analyticAt_cexp.restrictScalars (𝕜 := ℝ))

/-- `Re F(e^{-l})` is analytic where `e^{-l}` is in the disc. -/
theorem analyticAt_reExpNeg (hF : DifferentiableOn ℂ Fh (ball 0 R)) {l : ℂ}
    (hl : ‖cexp (-l)‖ < R) : AnalyticAt ℂ (fun l => Fh (cexp (-l))) l ∧
      AnalyticAt ℝ (reExpNeg Fh) l := by
  have h1 : AnalyticAt ℂ Fh (cexp (-l)) := hF.analyticAt (isOpen_ball.mem_nhds (by simpa using hl))
  have h3 : AnalyticAt ℂ (fun l : ℂ => cexp (-l)) l := analyticAt_id.fun_neg.cexp
  have h2 : AnalyticAt ℂ (fun l => Fh (cexp (-l))) l := h1.comp_of_eq h3 rfl
  exact ⟨h2, analyticAt_ofReal_comp_re h2⟩

/-- A strip on which the functions of the model are real analytic. -/
theorem exists_vstrip (h : EdgePotential Q ν ψ ρ₀) (hR : 1 < R) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ l ∈ vstrip v₀, ρ₀ < ‖cexp l‖ ∧ ‖cexp (-l)‖ < R ∧
      AnalyticAt ℝ Q (ψ (cexp l)) := by
  set A : Set ℂ := {ζ | ρ₀ < ‖ζ‖} ∩ ψ ⁻¹' {z | AnalyticAt ℝ Q z}
  have hAo : IsOpen A :=
    h.chart.differentiableOn.continuousOn.isOpen_inter_preimage h.chart.isOpen_domain
      (isOpen_analyticAt ℝ Q)
  have hSA : sphere (0 : ℂ) 1 ⊆ A := fun ζ hζ => ⟨by
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hζ]; exact h.chart.radius_lt_one,
    h.analytic _ (h.chart.image_circle ▸ mem_image_of_mem ψ hζ)⟩
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hAo hSA
  have hc : ∀ᶠ v : ℝ in 𝓝 0, |Real.exp v - 1| < δ ∧ Real.exp v < R := by
    refine ((Real.continuous_exp.sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simpa using hδ)).and
      (Real.continuous_exp.continuousAt.eventually_lt continuousAt_const (by simpa using hR))
  obtain ⟨v₀, hv₀, hb⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨v₀, hv₀, fun l (hl : |l.re| < v₀) => ?_⟩
  have h1 := hb (y := l.re) (by simpa using hl)
  have h2 := hb (y := -l.re) (by simpa using hl)
  have h3 : cexp l ∈ A := by
    refine hδA (mem_thickening_iff.2 ⟨cexp (l.im * I), by simp [Complex.norm_exp], ?_⟩)
    have : cexp l - cexp (l.im * I) = ((Real.exp l.re - 1 : ℝ) : ℂ) * cexp (l.im * I) := by
      conv_lhs => rw [← re_add_im l, Complex.exp_add]
      push_cast
      simp
      ring
    rw [dist_eq_norm, this, norm_mul, norm_real, Complex.norm_exp]
    simpa using h1.1
  exact ⟨h3.1, by simpa [Complex.norm_exp] using h2.2, h3.2⟩

/-- `edgeD` as a function of `l = v + iθ`. -/
noncomputable def modelD (Q : ℂ → ℝ) (ψ Qh : ℂ → ℂ) (l : ℂ) : ℝ :=
  Q (ψ (cexp l)) - 2 * l.re - reExpNeg Qh l

/-- `edgeL` as a function of `l = v + iθ`. -/
noncomputable def modelL (ψ Eh : ℂ → ℂ) (l : ℂ) : ℝ :=
  2 * reExpNeg Eh l + Real.log (chartJac ψ (cexp l)) + 2 * l.re

/-- `modelD` at `v + iθ` is `edgeD`. -/
theorem modelD_eq (Qh : ℂ → ℂ) (v θ : ℝ) : modelD Q ψ Qh (v + θ * I) = edgeD Q ψ Qh v θ := by
  rw [modelD, edgeD, reExpNeg, eexp_neg, eexp_eq]; simp

/-- `modelL` at `v + iθ` is `edgeL`. -/
theorem modelL_eq (Eh : ℂ → ℂ) (v θ : ℝ) : modelL ψ Eh (v + θ * I) = edgeL ψ Eh v θ := by
  rw [modelL, edgeL, reExpNeg, eexp_neg, eexp_eq, chartJac]; simp

/-- `2 Re G₁(e^{-l})` at `l = v + iθ` is `edgeG`. -/
theorem modelG_eq (Gh : ℂ → ℂ) (v θ : ℝ) : 2 * reExpNeg Gh (v + θ * I) = edgeG Gh v θ := by
  rw [edgeG, reExpNeg, eexp_neg]

/-- `2 Re l` has period `2πi`. -/
theorem periodic_re : Function.Periodic (fun l : ℂ => 2 * l.re) (2 * π * I) := fun l => by simp

/-- `modelD` has period `2πi`. -/
theorem periodic_modelD (Qh : ℂ → ℂ) : Function.Periodic (modelD Q ψ Qh) (2 * π * I) := fun l => by
  have h1 := periodic_comp_exp (fun z => Q (ψ z)) l
  have h2 := periodic_re l
  have h3 := periodic_reExpNeg Qh l
  simp only at h1 h2
  rw [modelD, h1, h2, h3, modelD]

/-- `modelL` has period `2πi`. -/
theorem periodic_modelL (Eh : ℂ → ℂ) : Function.Periodic (modelL ψ Eh) (2 * π * I) := fun l => by
  have h1 := periodic_comp_exp (chartJac ψ) l
  have h2 := periodic_re l
  have h3 := periodic_reExpNeg Eh l
  simp only at h1 h2
  rw [modelL, h1, h2, h3, modelL]

/-- `2 Re l` is real analytic. -/
theorem analyticAt_two_re (l : ℂ) : AnalyticAt ℝ (fun l : ℂ => 2 * l.re) l :=
  analyticAt_const.fun_mul (reCLM.analyticAt l)

/-- `|ψ'|² > 0` on the domain of the chart. -/
theorem chartJac_pos (h : IsExteriorChart (droplet Q) ν ψ ρ₀) {ζ : ℂ} (hζ : ρ₀ < ‖ζ‖) :
    0 < chartJac ψ ζ := by
  have := norm_pos_iff.2 (h.deriv_ne_zero hζ)
  rw [chartJac]; positivity

/-- `modelD` is real analytic where `Q` is analytic at `ψ(e^l)`. -/
theorem analyticAt_modelD {Qh : ℂ → ℂ} (hF : DifferentiableOn ℂ Qh (ball 0 R)) {l : ℂ}
    (hψ : AnalyticAt ℂ ψ (cexp l)) (hQ : AnalyticAt ℝ Q (ψ (cexp l))) (hl : ‖cexp (-l)‖ < R) :
    AnalyticAt ℝ (modelD Q ψ Qh) l := by
  have h1 : AnalyticAt ℝ (fun z => Q (ψ z)) (cexp l) := hQ.comp hψ.restrictScalars
  exact ((analyticAt_comp_exp h1).fun_sub (analyticAt_two_re l)).fun_sub
    (analyticAt_reExpNeg hF hl).2

/-- `modelL` is real analytic. -/
theorem analyticAt_modelL (h : IsExteriorChart (droplet Q) ν ψ ρ₀) {Eh : ℂ → ℂ}
    (hF : DifferentiableOn ℂ Eh (ball 0 R)) {l : ℂ} (hρ : ρ₀ < ‖cexp l‖) (hl : ‖cexp (-l)‖ < R) :
    AnalyticAt ℝ (modelL ψ Eh) l := by
  have h1 : AnalyticAt ℝ (fun z => Real.log (chartJac ψ z)) (cexp l) :=
    (analyticAt_log (chartJac_pos h hρ)).comp (analyticAt_chartJac (h.analyticAt hρ))
  exact ((analyticAt_const.fun_mul (analyticAt_reExpNeg hF hl).2).fun_add
    (analyticAt_comp_exp h1)).fun_add (analyticAt_two_re l)

/-- `modelD` is continuous, also where `Q` is only continuous. -/
theorem continuousAt_modelD (hQ : Continuous Q) {Qh : ℂ → ℂ}
    (hF : DifferentiableOn ℂ Qh (ball 0 R)) {l : ℂ} (hψ : AnalyticAt ℂ ψ (cexp l))
    (hl : ‖cexp (-l)‖ < R) : ContinuousAt (modelD Q ψ Qh) l := by
  have h1 : ContinuousAt (fun l => Q (ψ (cexp l))) l :=
    hQ.continuousAt.comp (hψ.continuousAt.comp Complex.continuous_exp.continuousAt)
  exact (h1.sub (analyticAt_two_re l).continuousAt).sub (analyticAt_reExpNeg hF hl).2.continuousAt

open Laplacian in
/-- `Δ` of `edgeD` on the imaginary axis (M19, 2.3). -/
theorem laplacian_modelD {Qh : ℂ → ℂ} (hF : DifferentiableOn ℂ Qh (ball 0 R)) {l : ℂ}
    (hψ : AnalyticAt ℂ ψ (cexp l)) (hQ : ContDiffAt ℝ 2 Q (ψ (cexp l))) (hl : ‖cexp (-l)‖ < R)
    (hl1 : ‖cexp l‖ = 1) :
    Δ (modelD Q ψ Qh) l = 4 * (chartLap Q ψ (cexp l) * chartJac ψ (cexp l)) := by
  have hm : AnalyticAt ℂ (fun l => ψ (cexp l)) l := hψ.comp analyticAt_cexp
  have hu : AnalyticAt ℂ (fun l => 2 * l + Qh (cexp (-l))) l :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add (analyticAt_reExpNeg hF hl).1
  have hh := hu.harmonicAt_re
  have heq : modelD Q ψ Qh =
      Q ∘ (fun l => ψ (cexp l)) - fun l => (2 * l + Qh (cexp (-l))).re := by
    funext l
    simp [modelD, reExpNeg]
    ring
  have hQm : ContDiffAt ℝ 2 (Q ∘ fun l => ψ (cexp l)) l :=
    hQ.comp l (hm.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hd : deriv (fun l => ψ (cexp l)) l = deriv ψ (cexp l) * cexp l :=
    (hψ.differentiableAt.hasDerivAt.comp l (Complex.hasDerivAt_exp l)).deriv
  have hc := TauCeti.laplacian_comp_eq_norm_deriv_sq_smul (m := fun l => ψ (cexp l)) hQ
    hm.contDiffAt
  rw [heq, hQm.laplacian_sub hh.1, hh.2.self_of_nhds, hc, hd, norm_mul, hl1]
  simp only [mul_one, smul_eq_mul, Pi.zero_apply, sub_zero, chartLap, chartJac, qLap]
  ring

/-- `edgeD` grows at least linearly. -/
theorem exists_le_edgeD (h : EdgePotential Q ν ψ ρ₀) (hR : 1 < R) {Qh : ℂ → ℂ}
    (hF : DifferentiableOn ℂ Qh (ball 0 R)) :
    ∃ η V : ℝ, 0 < η ∧ 0 < V ∧ ∀ v θ : ℝ, V ≤ v → η * v ≤ edgeD Q ψ Qh v θ := by
  obtain ⟨η, hη, R₁, hg⟩ := h.growth
  obtain ⟨c, hc, ht⟩ := h.chart.tendsto_div
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 : ∀ᶠ ζ in cobounded ℂ, ‖c‖ / 2 < ‖ψ ζ / ζ‖ ∧ R₁ ≤ ‖ψ ζ‖ :=
    (ht.norm.eventually_const_lt (half_lt_self hc0)).and
      ((tendsto_norm_atTop_iff_cobounded.2 h.chart.tendsto_cobounded).eventually_ge_atTop _)
  obtain ⟨T, -, hT⟩ := hasBasis_cobounded_norm.eventually_iff.1 h1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hF.continuousOn.mono (closedBall_subset_ball hR))
  set B := |(1 + η) * (2 * Real.log (‖c‖ / 2))| + |M|
  refine ⟨η, max (max 1 (Real.log (max T 1))) (B / η), hη,
    lt_max_of_lt_left (lt_max_of_lt_left one_pos), fun v θ hv => ?_⟩
  have hv1 : 1 ≤ v := (le_max_left _ _).trans ((le_max_left _ _).trans hv)
  have hvT : max T 1 ≤ Real.exp v := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hv)
  have hvB : B ≤ η * v := by
    have := (le_max_right _ _).trans hv
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hn := norm_eexp v θ
  obtain ⟨h2, h3⟩ := hT (show T ≤ ‖eexp v θ‖ by rw [hn]; exact (le_max_left _ _).trans hvT)
  rw [norm_div, hn, lt_div_iff₀ (Real.exp_pos _)] at h2
  have h4 : 2 * Real.log (‖c‖ / 2) + 2 * v ≤ Real.log (‖ψ (eexp v θ)‖ ^ 2) := by
    have h5 := Real.log_le_log (by positivity) h2.le
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h5
    rw [Real.log_pow]
    push_cast
    linarith
  have h6 := hg _ h3
  have h7 : (Qh (eexp (-v) (-θ))).re ≤ |M| := by
    refine ((re_le_norm _).trans (hM _ ?_)).trans (le_abs_self _)
    rw [mem_closedBall_zero_iff, norm_eexp, Real.exp_le_one_iff]
    linarith
  have h8 := neg_abs_le ((1 + η) * (2 * Real.log (‖c‖ / 2)))
  have h9 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + η)
  rw [edgeD]
  nlinarith

end Edge
end CS
