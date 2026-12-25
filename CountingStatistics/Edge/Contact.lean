/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.ChartBasic
import CountingStatistics.Edge.LemmaA
import CountingStatistics.Edge.StripDefs
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# The potential in the exterior chart and the contact with `Q`

Blueprint: `blueprint/M19_EdgeKernel.md`, 1.2, 1.3; `reviews/rv21_M19_A.md`, 2.3, 2.4. In the
exterior chart `ψ` the potential of the equilibrium measure is `u(ζ) = 2 log|ζ| + Re Qh(1/ζ)`, where
`Re Qh(1/ζ) = Q(ψ(ζ))` on the unit circle (`CS.Edge.frostmanPot_apply_eq`). With Lemma A this gives
`0 < Q(ψ(ζ)) - u(ζ) = O((|ζ| - 1)²)` for `|ζ| > 1` (`CS.Edge.exists_edgeD_le`).
-/

open MeasureTheory Metric Set Filter Complex Bornology InnerProductSpace
open scoped Topology Real

namespace CS
namespace Edge

/-! ## A maximum principle in the exterior of the disc -/

/-- A harmonic function on `{|ζ| > 1}` which is bounded above at `∞`, with upper limit `≤ 0` at the
unit circle, is `≤ 0`. -/
theorem nonpos_of_harmonicOnNhd_exterior {h : ℂ → ℝ} (hh : HarmonicOnNhd h {ζ | 1 < ‖ζ‖})
    (hcirc : ∀ ε > 0, ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ → h ζ ≤ ε)
    (hinf : ∃ B : ℝ, ∀ᶠ ζ in cobounded ℂ, h ζ ≤ B) {ζ : ℂ} (hζ : 1 < ‖ζ‖) : h ζ ≤ 0 := by
  have hlog : 0 < Real.log ‖ζ‖ := Real.log_pos hζ
  -- it suffices to prove `h ζ ≤ ε (1 + log|ζ|)`
  suffices H : ∀ ε > 0, h ζ - ε * Real.log ‖ζ‖ ≤ ε by
    refine le_of_forall_pos_le_add fun e he => ?_
    have h1 := H (e / (1 + Real.log ‖ζ‖)) (by positivity)
    have h2 : e / (1 + Real.log ‖ζ‖) * (1 + Real.log ‖ζ‖) = e := by field_simp
    linarith
  intro ε hε
  obtain ⟨τ₀, hτ₀, hτ⟩ := hcirc ε hε
  obtain ⟨B, hB⟩ := hinf
  obtain ⟨T₀, -, hT₀⟩ := hasBasis_cobounded_norm.eventually_iff.1 hB
  set r := 1 + min (τ₀ / 2) ((‖ζ‖ - 1) / 2) with hr
  have hr1 : 1 < r := by rw [hr]; linarith [lt_min (half_pos hτ₀) (half_pos (sub_pos.2 hζ))]
  have hr2 : r < 1 + τ₀ := by rw [hr]; linarith [min_le_left (τ₀ / 2) ((‖ζ‖ - 1) / 2)]
  have hr3 : r < ‖ζ‖ := by rw [hr]; linarith [min_le_right (τ₀ / 2) ((‖ζ‖ - 1) / 2)]
  set T := max (max T₀ ‖ζ‖) (Real.exp (B / ε))
  have hT1 : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT2 : ‖ζ‖ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT3 : B ≤ ε * Real.log T := by
    have h1 : B / ε ≤ Real.log T :=
      (Real.le_log_iff_exp_le (by linarith)).2 (le_max_right _ _)
    rwa [div_le_iff₀ hε, mul_comm] at h1
  set K : Set ℂ := closedBall 0 T ∩ {w | r ≤ ‖w‖}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 T).inter_right (isClosed_le continuous_const continuous_norm)
  have hζK : ζ ∈ K := ⟨by simpa using hT2, hr3.le⟩
  have hK1 : ∀ w ∈ K, 1 < ‖w‖ := fun w hw => hr1.trans_le hw.2
  have hf : HarmonicOnNhd (h - ε • fun w : ℂ => Real.log ‖w‖) K := fun w hw =>
    (hh w (hK1 w hw)).sub (HarmonicAt.const_smul (analyticAt_id.harmonicAt_log_norm
      (norm_pos_iff.1 (one_pos.trans (hK1 w hw)))))
  obtain ⟨x, hx, hmax⟩ := TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd hK ⟨ζ, hζK⟩
    (fun w hw => (hf w hw).1.continuousAt.continuousWithinAt)
    (fun w hw => hf w (interior_subset hw))
  have hxK : x ∈ K := hK.isClosed.frontier_subset hx
  have h1 := hmax hζK
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mem_ofPred_eq] at h1
  refine h1.trans ?_
  have hxn : ‖x‖ = r ∨ ‖x‖ = T := by
    by_contra! hcon
    have hxT : ‖x‖ ≤ T := by simpa using hxK.1
    have h2 : {w : ℂ | r < ‖w‖ ∧ ‖w‖ < T} ⊆ interior K :=
      interior_maximal (fun w hw => ⟨by simpa using hw.2.le, hw.1.le⟩)
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
    exact hx.2 (h2 ⟨lt_of_le_of_ne hxK.2 hcon.1.symm, lt_of_le_of_ne hxT hcon.2⟩)
  rcases hxn with hxr | hxT
  · have h2 := hτ x (hK1 x hxK) (hxr ▸ hr2)
    have h3 : 0 ≤ Real.log ‖x‖ := (Real.log_pos (hK1 x hxK)).le
    nlinarith
  · have h2 := hT₀ (show T₀ ≤ ‖x‖ by rw [hxT]; exact hT1)
    rw [hxT]
    linarith

/-! ## The potential in the exterior chart -/

section

variable {Q : ℂ → ℝ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ}

/-- `dist(ψ(ζ), S) ≤ C (|ζ| - 1)` for `|ζ| ≥ 1`. -/
theorem exists_infDist_apply_le {S : Set ℂ} (h : IsExteriorChart S ν ψ ρ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → infDist (ψ ζ) S ≤ C * (‖ζ‖ - 1) := by
  obtain ⟨C, hC, hd⟩ := h.exists_norm_deriv_le h.radius_lt_one
  refine ⟨C, hC, fun ζ hζ => ?_⟩
  have hζ0 : ‖ζ‖ ≠ 0 := by linarith
  have hζc : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hζ0
  set ζ₁ : ℂ := ζ / ‖ζ‖ with hζ₁
  have hn : ‖ζ₁‖ = 1 := by
    rw [hζ₁, norm_div, Complex.norm_real, norm_norm, div_self hζ0]
  have hS : ψ ζ₁ ∈ S := (h.apply_mem_iff (by rw [hn]; exact h.radius_lt_one)).2 hn.le
  have he : ζ = ‖ζ‖ • ζ₁ := by rw [hζ₁, Complex.real_smul]; field_simp
  have hseg : ∀ w ∈ segment ℝ ζ₁ ζ, 1 ≤ ‖w‖ := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : a • ζ₁ + b • ζ = (a + b * ‖ζ‖) • ζ₁ := by
      rw [add_smul, mul_smul, ← he]
    rw [h1, norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have h1 := (convex_segment (𝕜 := ℝ) ζ₁ ζ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := ψ)
    (fun w hw => (h.analyticAt (h.radius_lt_one.trans_le (hseg w hw))).differentiableAt)
    (fun w hw => hd w (hseg w hw)) (left_mem_segment ℝ ζ₁ ζ) (right_mem_segment ℝ ζ₁ ζ)
  have h2 : ‖ζ - ζ₁‖ = ‖ζ‖ - 1 := by
    have h3 : ζ - ζ₁ = (‖ζ‖ - 1) • ζ₁ := by rw [sub_smul, ← he, one_smul]
    rw [h3, norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)]
  rw [h2] at h1
  refine (infDist_le_dist_of_mem hS).trans ?_
  rwa [dist_eq_norm]

/-- The potential of the equilibrium measure is harmonic in the exterior chart. -/
theorem harmonicOnNhd_frostmanPot_comp (h : EdgePotential Q ν ψ ρ₀) :
    HarmonicOnNhd (fun ζ => frostmanPot Q (ψ ζ)) {ζ | 1 < ‖ζ‖} := by
  have hS : IsCompact (droplet Q) :=
    isCompact_droplet h.contDiff.continuous.lowerSemicontinuous h.growth
  have hc := h.chart
  have hψ : ∀ ζ : ℂ, 1 < ‖ζ‖ → AnalyticAt ℂ ψ ζ := fun ζ hζ =>
    hc.analyticAt (hc.radius_lt_one.trans hζ)
  have hne : ∀ ζ : ℂ, 1 < ‖ζ‖ → ∀ w ∈ droplet Q, ψ ζ - w ≠ 0 := fun ζ hζ w hw h0 => by
    rw [sub_eq_zero] at h0
    have h1 := (hc.apply_mem_iff (hc.radius_lt_one.trans hζ)).1 (h0 ▸ hw)
    linarith
  have hU : IsOpen {ζ : ℂ | 1 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  set W : Set (ℂ × ℂ) := {p | 1 < ‖p.1‖ ∧ ψ p.1 - p.2 ≠ 0}
  have hsub : ∀ p : ℂ × ℂ, 1 < ‖p.1‖ → ContDiffAt ℝ 2 (fun p : ℂ × ℂ => ψ p.1 - p.2) p :=
    fun p hp => (((hψ p.1 hp).contDiffAt.restrict_scalars ℝ).comp p contDiffAt_fst).sub
      contDiffAt_snd
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    exact inter_mem ((hU.preimage continuous_fst).mem_nhds hp.1)
      ((hsub p hp.1).continuousAt.eventually_ne hp.2)
  have hF : ContDiffOn ℝ 2 (fun p : ℂ × ℂ => Real.log ‖ψ p.1 - p.2‖) W := fun p hp =>
    (((hsub p hp.1).norm ℝ hp.2).log (norm_ne_zero_iff.2 hp.2)).contDiffWithinAt
  have h1 := TauCeti.harmonicOnNhd_integral_mul_of_measure_compl_eq_zero hS
    (equilibriumMeasure_compl_droplet Q) (g := fun _ => (1 : ℝ)) (integrable_const _) hW hF hU
    (fun ζ hζ w hw => ⟨hζ, hne ζ hζ w hw⟩)
    (fun w hw ζ hζ => ((hψ ζ hζ).sub analyticAt_const).harmonicAt_log_norm (hne ζ hζ w hw))
  simp only [mul_one] at h1
  have h2 := (h1.const_smul (c := (2 : ℝ))).add (harmonicOnNhd_const (frostmanConst Q))
  exact h2

/-- `u(ζ) = 2 log|ζ| + Re Qh(1/ζ)`, the potential in the exterior chart. -/
noncomputable def chartPot (Qh : ℂ → ℂ) (ζ : ℂ) : ℝ := 2 * Real.log ‖ζ‖ + (Qh ζ⁻¹).re

/-- `ζ ↦ Qh(1/ζ)` is analytic on `{|ζ| ≥ 1}`. -/
theorem analyticAt_comp_inv {Qh : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hQh : DifferentiableOn ℂ Qh (ball 0 R)) {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) :
    AnalyticAt ℂ (fun w => Qh w⁻¹) ζ := by
  have h0 : ζ ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hζ)
  have h1 : ζ⁻¹ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_inv]
    exact (inv_le_one_of_one_le₀ hζ).trans_lt hR
  exact (hQh.analyticAt (isOpen_ball.mem_nhds h1)).comp (f := fun w : ℂ => w⁻¹)
    (analyticAt_inv h0)

/-- `CS.Edge.chartPot Qh` is harmonic on `{|ζ| > 1}`. -/
theorem harmonicOnNhd_chartPot {Qh : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hQh : DifferentiableOn ℂ Qh (ball 0 R)) : HarmonicOnNhd (chartPot Qh) {ζ | 1 < ‖ζ‖} := by
  intro ζ hζ
  have h0 : ζ ≠ 0 := norm_pos_iff.1 (one_pos.trans hζ)
  exact (HarmonicAt.const_smul (c := (2 : ℝ)) (analyticAt_id.harmonicAt_log_norm h0)).add
    (analyticAt_comp_inv hR hQh (le_of_lt hζ)).harmonicAt_re

/-- At `∞` the two potentials differ by a bounded function. -/
theorem exists_eventually_abs_sub_chartPot_le (h : EdgePotential Q ν ψ ρ₀) {Qh : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hQh : DifferentiableOn ℂ Qh (ball 0 R)) :
    ∃ B : ℝ, ∀ᶠ ζ in cobounded ℂ, |frostmanPot Q (ψ ζ) - chartPot Qh ζ| ≤ B := by
  obtain ⟨C, R₁, hC⟩ := exists_abs_frostmanPot_sub_le h.contDiff.continuous h.growth
  obtain ⟨c, hc0, hc⟩ := h.chart.tendsto_div
  have h1 : ∀ᶠ ζ in cobounded ℂ, R₁ ≤ ‖ψ ζ‖ :=
    (tendsto_norm_atTop_iff_cobounded.2 h.chart.tendsto_cobounded).eventually_ge_atTop _
  have h2 : Tendsto (fun ζ => 2 * Real.log ‖ψ ζ / ζ‖ - (Qh ζ⁻¹).re) (cobounded ℂ)
      (𝓝 (2 * Real.log ‖c‖ - (Qh 0).re)) := by
    have h3 : Tendsto (fun ζ : ℂ => Qh ζ⁻¹) (cobounded ℂ) (𝓝 (Qh 0)) :=
      ((hQh.analyticAt (ball_mem_nhds 0 (by linarith))).continuousAt.tendsto).comp
        tendsto_inv₀_cobounded
    exact ((hc.norm.log (norm_ne_zero_iff.2 hc0)).const_mul 2).sub
      ((Complex.continuous_re.tendsto _).comp h3)
  refine ⟨C + (|2 * Real.log ‖c‖ - (Qh 0).re| + 1), ?_⟩
  filter_upwards [h1, h2.abs.eventually_lt_const (lt_add_one _), eventually_ne_cobounded (0 : ℂ),
    (tendsto_norm_atTop_iff_cobounded.2 h.chart.tendsto_cobounded).eventually_gt_atTop 0]
    with ζ h3 h4 h5 h6
  have h7 : Real.log ‖ψ ζ / ζ‖ = Real.log ‖ψ ζ‖ - Real.log ‖ζ‖ := by
    rw [norm_div, Real.log_div h6.ne' (norm_ne_zero_iff.2 h5)]
  have h8 := hC (ψ ζ) h3
  have h9 : frostmanPot Q (ψ ζ) - chartPot Qh ζ =
      (frostmanPot Q (ψ ζ) - Real.log (‖ψ ζ‖ ^ 2)) +
        (2 * Real.log ‖ψ ζ / ζ‖ - (Qh ζ⁻¹).re) := by
    rw [chartPot, h7, Real.log_pow]; push_cast; ring
  rw [h9]
  exact (abs_add_le _ _).trans (add_le_add h8 h4.le)

/-- Near the unit circle the two potentials are uniformly close. -/
theorem exists_abs_sub_chartPot_le (h : EdgePotential Q ν ψ ρ₀) {Qh : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hQh : DifferentiableOn ℂ Qh (ball 0 R))
    (hre : ∀ ζ ∈ sphere (0 : ℂ) 1, (Qh ζ⁻¹).re = Q (ψ ζ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ →
      |frostmanPot Q (ψ ζ) - chartPot Qh ζ| ≤ ε := by
  have hc := h.chart
  obtain ⟨A, hA0, hA⟩ := exists_sub_frostmanPot_le h.contDiff h.growth
  obtain ⟨C, hC, hd⟩ := exists_infDist_apply_le hc
  -- uniform continuity of `Q ∘ ψ - u`
  set K : Set ℂ := closedBall 0 2 ∩ {w | 1 ≤ ‖w‖}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (fun w => Q (ψ w) - chartPot Qh w) K := fun w hw => by
    have hw0 : ‖w‖ ≠ 0 := by have : 1 ≤ ‖w‖ := hw.2; linarith
    have h1 : ContinuousAt (fun w => Q (ψ w)) w := h.contDiff.continuous.continuousAt.comp
      (hc.analyticAt (hc.radius_lt_one.trans_le hw.2)).continuousAt
    have h2 : ContinuousAt (chartPot Qh) w :=
      ((continuous_norm.continuousAt.log hw0).const_mul 2).add
        (Complex.continuous_re.continuousAt.comp (analyticAt_comp_inv hR hQh hw.2).continuousAt)
    exact (h1.sub h2).continuousWithinAt
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  set m := min (1 / 2) (ε / (2 * (A + 1)))
  have hm0 : 0 < m := by positivity
  refine ⟨min (min δ 1) (m / C), by positivity, fun ζ hζ hζτ => ?_⟩
  have ht1 : ‖ζ‖ - 1 < δ :=
    (sub_lt_iff_lt_add'.2 hζτ).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : ‖ζ‖ - 1 < 1 :=
    (sub_lt_iff_lt_add'.2 hζτ).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : ‖ζ‖ - 1 < m / C := (sub_lt_iff_lt_add'.2 hζτ).trans_le (min_le_right _ _)
  have hζ0 : ‖ζ‖ ≠ 0 := by linarith
  -- Lemma A
  have hdist : infDist (ψ ζ) (droplet Q) ≤ m := by
    refine (hd ζ hζ.le).trans ?_
    rw [lt_div_iff₀ hC] at ht3
    linarith
  have hnot : ψ ζ ∉ droplet Q := fun hmem => by
    have := (hc.apply_mem_iff (hc.radius_lt_one.trans hζ)).1 hmem
    linarith
  have h1 := hA (ψ ζ) hnot (hdist.trans (min_le_left _ _))
  have h2 := frostmanPot_le h.contDiff h.growth hnot
  have h3 : A * infDist (ψ ζ) (droplet Q) ^ 2 ≤ ε / 2 := by
    have h4 : infDist (ψ ζ) (droplet Q) ^ 2 ≤ m := by
      have h0 : 0 ≤ infDist (ψ ζ) (droplet Q) := infDist_nonneg
      have : m ≤ 1 / 2 := min_le_left _ _
      nlinarith
    have h5 : m * (2 * (A + 1)) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  -- the projection to the circle
  set ζ₁ : ℂ := ζ / ‖ζ‖ with hζ₁
  have hn : ‖ζ₁‖ = 1 := by
    rw [hζ₁, norm_div, Complex.norm_real, norm_norm, div_self hζ0]
  have hdz : dist ζ ζ₁ ≤ δ := by
    have he : ζ - ζ₁ = (‖ζ‖ - 1 : ℝ) * ζ₁ := by
      have hζc : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hζ0
      rw [hζ₁]; push_cast; field_simp
    rw [dist_eq_norm, he, norm_mul, hn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact ht1.le
  have h6 := hunif ζ ⟨by rw [mem_closedBall, dist_zero_right]; linarith, hζ.le⟩ ζ₁
    ⟨by rw [mem_closedBall, dist_zero_right]; linarith, hn.ge⟩ hdz
  have h7 : Q (ψ ζ₁) - chartPot Qh ζ₁ = 0 := by
    rw [chartPot, hre ζ₁ (by simpa using hn), hn, Real.log_one]; ring
  rw [h7, Real.dist_eq, sub_zero] at h6
  have h8 := abs_le.1 h6
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma B** (rv21, 2.3): in the exterior chart the potential of the equilibrium measure is
`u(ζ) = 2 log|ζ| + Re Qh(1/ζ)`. -/
theorem frostmanPot_apply_eq (h : EdgePotential Q ν ψ ρ₀) {Qh : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hQh : DifferentiableOn ℂ Qh (ball 0 R))
    (hre : ∀ ζ ∈ sphere (0 : ℂ) 1, (Qh ζ⁻¹).re = Q (ψ ζ)) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    frostmanPot Q (ψ ζ) = chartPot Qh ζ := by
  have h1 := harmonicOnNhd_frostmanPot_comp h
  have h2 := harmonicOnNhd_chartPot hR hQh
  obtain ⟨B, hB⟩ := exists_eventually_abs_sub_chartPot_le h hR hQh
  have h3 := nonpos_of_harmonicOnNhd_exterior (h1.sub h2)
    (fun ε hε => by
      obtain ⟨τ, hτ, H⟩ := exists_abs_sub_chartPot_le h hR hQh hre hε
      exact ⟨τ, hτ, fun w hw hw' => (abs_le.1 (H w hw hw')).2⟩)
    ⟨B, hB.mono fun w hw => (abs_le.1 hw).2⟩ hζ
  have h4 := nonpos_of_harmonicOnNhd_exterior (h2.sub h1)
    (fun ε hε => by
      obtain ⟨τ, hτ, H⟩ := exists_abs_sub_chartPot_le h hR hQh hre hε
      refine ⟨τ, hτ, fun w hw hw' => ?_⟩
      have := (abs_le.1 (H w hw hw')).1
      simp only [Pi.sub_apply]
      linarith)
    ⟨B, hB.mono fun w hw => by
      have := (abs_le.1 hw).1
      simp only [Pi.sub_apply]
      linarith⟩ hζ
  simp only [Pi.sub_apply] at h3 h4
  linarith

/-- Off the droplet the potential is strictly below `Q`. -/
theorem frostmanPot_lt (h : EdgePotential Q ν ψ ρ₀) {z : ℂ} (hz : z ∉ droplet Q) :
    frostmanPot Q z < Q z := by
  have hQc := h.contDiff.continuous
  refine (frostmanPot_le_obstacle hQc h.growth
    (integrable_log_of_notMem hQc h.growth hz)).trans_lt
      (lt_of_le_of_ne (obstacle_le hQc (log_sub_le_of_growth h.growth) z) fun he => ?_)
  rw [← h.predroplet_eq] at hz
  exact hz he

/-! ## The contact -/

/-- `𝔇(v, θ) = Q(ψ(ζ)) - u(ζ)` at `ζ = e^{v + iθ}`. -/
theorem edgeD_eq_sub_chartPot (Q : ℂ → ℝ) (ψ Qh : ℂ → ℂ) (v θ : ℝ) :
    edgeD Q ψ Qh v θ = Q (ψ (eexp v θ)) - chartPot Qh (eexp v θ) := by
  rw [edgeD, chartPot, norm_eexp, ← inv_eexp, Real.log_exp]; ring

/-- **The contact** (rv21, 2.4): `0 < 𝔇(v, θ)` for `v > 0`, and `𝔇(v, θ) ≤ C v²` for small
`v ≥ 0`. -/
theorem exists_edgeD_le {Q : ℂ → ℝ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ} (h : EdgePotential Q ν ψ ρ₀)
    {Qh : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hQh : DifferentiableOn ℂ Qh (ball 0 R))
    (hre : ∀ ζ ∈ sphere (0 : ℂ) 1, (Qh ζ⁻¹).re = Q (ψ ζ)) :
    (∃ C v' : ℝ, 0 < v' ∧ ∀ v θ : ℝ, 0 ≤ v → v ≤ v' → edgeD Q ψ Qh v θ ≤ C * v ^ 2) ∧
      ∀ v θ : ℝ, 0 < v → 0 < edgeD Q ψ Qh v θ := by
  have hc := h.chart
  have hn1 : ∀ v θ : ℝ, 0 < v → 1 < ‖eexp v θ‖ := fun v θ hv => by
    rw [norm_eexp]; exact Real.one_lt_exp_iff.2 hv
  have hnot : ∀ v θ : ℝ, 0 < v → ψ (eexp v θ) ∉ droplet Q := fun v θ hv hmem => by
    have := (hc.apply_mem_iff (hc.radius_lt_one.trans (hn1 v θ hv))).1 hmem
    linarith [hn1 v θ hv]
  have heq : ∀ v θ : ℝ, 0 < v →
      edgeD Q ψ Qh v θ = Q (ψ (eexp v θ)) - frostmanPot Q (ψ (eexp v θ)) := fun v θ hv => by
    rw [edgeD_eq_sub_chartPot, frostmanPot_apply_eq h hR hQh hre (hn1 v θ hv)]
  refine ⟨?_, fun v θ hv => ?_⟩
  · obtain ⟨A, hA0, hA⟩ := exists_sub_frostmanPot_le h.contDiff h.growth
    obtain ⟨C, hC, hd⟩ := exists_infDist_apply_le hc
    refine ⟨A * (2 * C) ^ 2, min 1 (1 / (4 * C)), by positivity, fun v θ hv hv' => ?_⟩
    rcases hv.eq_or_lt with rfl | hv0
    · have h1 : ‖eexp 0 θ‖ = 1 := by rw [norm_eexp, Real.exp_zero]
      rw [edgeD_eq_sub_chartPot, chartPot, hre _ (by simpa using h1), h1, Real.log_one]
      simp
    · have h1 : |Real.exp v - 1| ≤ 2 * |v| :=
        Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hv]; exact hv'.trans (min_le_left _ _))
      rw [abs_of_nonneg hv] at h1
      have h2 := hd (eexp v θ) (hn1 v θ hv0).le
      rw [norm_eexp] at h2
      have h3 : infDist (ψ (eexp v θ)) (droplet Q) ≤ 2 * C * v := by
        nlinarith [le_abs_self (Real.exp v - 1)]
      have h4 : v * (4 * C) ≤ 1 := by
        rw [← le_div_iff₀ (by positivity)]; exact hv'.trans (min_le_right _ _)
      have h5 := hA _ (hnot v θ hv0) (h3.trans (by linarith))
      rw [heq v θ hv0]
      calc _ ≤ A * infDist (ψ (eexp v θ)) (droplet Q) ^ 2 := h5
        _ ≤ A * (2 * C * v) ^ 2 := by gcongr; exact infDist_nonneg
        _ = _ := by ring
  · rw [heq v θ hv]
    exact sub_pos.2 (frostmanPot_lt h (hnot v θ hv))

end

end Edge
end CS
