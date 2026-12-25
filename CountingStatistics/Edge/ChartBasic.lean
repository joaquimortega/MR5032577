/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Basic facts on the exterior chart of a droplet

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 6-7.

Elementary consequences of `CS.IsExteriorChart`: the derivative of `ψ` does not vanish, `ψ` is
open, `S` is closed, `ψ ζ ∈ S` exactly when `|ζ| ≤ 1`, and the behaviour of `ψ` at infinity.
-/

open Metric Set Filter Complex Bornology
open scoped Topology Real

namespace CS

namespace IsExteriorChart

variable {S : Set ℂ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ}

/-- The domain `{ρ₀ < |ζ|}` of the chart is open. -/
theorem isOpen_domain (_h : IsExteriorChart S ν ψ ρ₀) : IsOpen {ζ : ℂ | ρ₀ < ‖ζ‖} :=
  isOpen_lt continuous_const continuous_norm

/-- `ψ` is analytic on its domain. -/
theorem analyticAt (h : IsExteriorChart S ν ψ ρ₀) {ζ : ℂ} (hζ : ρ₀ < ‖ζ‖) :
    AnalyticAt ℂ ψ ζ :=
  h.differentiableOn.analyticAt (h.isOpen_domain.mem_nhds hζ)

/-- The derivative of `ψ` does not vanish. -/
theorem deriv_ne_zero (h : IsExteriorChart S ν ψ ρ₀) {ζ : ℂ} (hζ : ρ₀ < ‖ζ‖) :
    deriv ψ ζ ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn h.differentiableOn h.isOpen_domain h.injOn hζ

/-- `ψ` is strictly differentiable on its domain. -/
theorem hasStrictDerivAt (h : IsExteriorChart S ν ψ ρ₀) {ζ : ℂ} (hζ : ρ₀ < ‖ζ‖) :
    HasStrictDerivAt ψ (deriv ψ ζ) ζ :=
  (h.analyticAt hζ).hasStrictDerivAt

/-- `ψ` maps open subsets of its domain to open sets. -/
theorem isOpen_image (h : IsExteriorChart S ν ψ ρ₀) {V : Set ℂ} (hV : IsOpen V)
    (hVU : V ⊆ {ζ | ρ₀ < ‖ζ‖}) : IsOpen (ψ '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [← (h.hasStrictDerivAt (hVU hζ)).map_nhds_eq (h.deriv_ne_zero (hVU hζ))]
  exact image_mem_map (hV.mem_nhds hζ)

/-- The droplet is closed. -/
theorem isClosed (h : IsExteriorChart S ν ψ ρ₀) : IsClosed S := by
  rw [← isOpen_compl_iff, ← h.image_exterior]
  exact h.isOpen_image (isOpen_lt continuous_const continuous_norm)
    fun ζ (hζ : 1 < ‖ζ‖) => h.radius_lt_one.trans hζ

/-- For `ρ₀ < |ζ|`, the point `ψ ζ` lies in `S` exactly when `|ζ| ≤ 1`. -/
theorem apply_mem_iff (h : IsExteriorChart S ν ψ ρ₀) {ζ : ℂ} (hζ : ρ₀ < ‖ζ‖) :
    ψ ζ ∈ S ↔ ‖ζ‖ ≤ 1 := by
  rw [← not_iff_not, ← mem_compl_iff, ← h.image_exterior, not_le]
  constructor
  · rintro ⟨w, hw, he⟩
    rwa [← h.injOn (h.radius_lt_one.trans hw) hζ he]
  · exact fun hz => ⟨ζ, hz, rfl⟩

/-- For `ρ₀ < |ζ| < 1`, the point `ψ ζ` is interior to `S`. -/
theorem apply_mem_interior (h : IsExteriorChart S ν ψ ρ₀) {ζ : ℂ} (hζ : ρ₀ < ‖ζ‖)
    (hζ1 : ‖ζ‖ < 1) : ψ ζ ∈ interior S := by
  have hV : IsOpen {w : ℂ | ρ₀ < ‖w‖ ∧ ‖w‖ < 1} :=
    h.isOpen_domain.inter (isOpen_lt continuous_norm continuous_const)
  refine interior_maximal ?_ (h.isOpen_image hV fun w hw => hw.1) ⟨ζ, ⟨hζ, hζ1⟩, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (h.apply_mem_iff hw.1).2 hw.2.le

/-- `ψ` tends to infinity at infinity. -/
theorem tendsto_cobounded (h : IsExteriorChart S ν ψ ρ₀) :
    Tendsto ψ (cobounded ℂ) (cobounded ℂ) := by
  obtain ⟨c, hc, ht⟩ := h.tendsto_div
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine (ht.norm.pos_mul_atTop (norm_pos_iff.2 hc)
    (tendsto_norm_cobounded_atTop (E := ℂ))).congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with ζ hζ
  rw [← norm_mul, div_mul_cancel₀ _ hζ]

/-- `|ψ ζ| ≤ C |ζ|` for `|ζ| ≥ r`, for any `r > ρ₀`. -/
theorem exists_norm_apply_le (h : IsExteriorChart S ν ψ ρ₀) {r : ℝ} (hr : ρ₀ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, r ≤ ‖ζ‖ → ‖ψ ζ‖ ≤ C * ‖ζ‖ := by
  obtain ⟨c, -, ht⟩ := h.tendsto_div
  have hr0 : 0 < r := h.radius_pos.trans hr
  have he : ∀ᶠ ζ in cobounded ℂ, ‖ψ ζ / ζ‖ < ‖c‖ + 1 :=
    ht.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 he
  have hK : IsCompact (closedBall (0 : ℂ) R ∩ {ζ | r ≤ ‖ζ‖}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (fun ζ => ψ ζ / ζ) (closedBall (0 : ℂ) R ∩ {ζ | r ≤ ‖ζ‖}) := by
    intro ζ hζ
    have hζr : r ≤ ‖ζ‖ := hζ.2
    exact ((h.analyticAt (hr.trans_le hζr)).continuousAt.div continuousAt_id
      (norm_pos_iff.1 (hr0.trans_le hζr))).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M (‖c‖ + 1), lt_max_of_lt_right (by positivity), fun ζ hζ => ?_⟩
  have hζ0 : 0 < ‖ζ‖ := hr0.trans_le hζ
  rw [← div_le_iff₀ hζ0, ← norm_div]
  by_cases hζR : ‖ζ‖ ≤ R
  · exact (hM ζ ⟨mem_closedBall_zero_iff.2 hζR, hζ⟩).trans (le_max_left _ _)
  · exact (hR (show R ≤ ‖ζ‖ from (not_le.1 hζR).le)).le.trans (le_max_right _ _)

/-- `|ψ' ζ| ≤ C` for `|ζ| ≥ r`, for any `r > ρ₀`. -/
theorem exists_norm_deriv_le (h : IsExteriorChart S ν ψ ρ₀) {r : ℝ} (hr : ρ₀ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, r ≤ ‖ζ‖ → ‖deriv ψ ζ‖ ≤ C := by
  have hr0 : 0 < r := h.radius_pos.trans hr
  set r' := (ρ₀ + r) / 2 with hr'
  have hr'1 : ρ₀ < r' := by rw [hr']; linarith
  have hr'2 : r' < r := by rw [hr']; linarith
  obtain ⟨C, hC, hψ⟩ := h.exists_norm_apply_le hr'1
  set t := (r - r') / r with ht
  have ht0 : 0 < t := div_pos (by linarith) hr0
  refine ⟨C * (1 + t) / t, by positivity, fun ζ hζ => ?_⟩
  have hζ0 : 0 < ‖ζ‖ := hr0.trans_le hζ
  have hfar : ∀ w ∈ closedBall ζ (t * ‖ζ‖), r' ≤ ‖w‖ ∧ ‖w‖ ≤ (1 + t) * ‖ζ‖ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le ζ w
    have h2 := norm_sub_norm_le w ζ
    rw [norm_sub_rev] at h1
    have h3 : (1 - t) * r = r' := by rw [ht]; field_simp; ring
    have h4 : t ≤ 1 := by
      rw [ht, div_le_one hr0]; linarith [h.radius_pos]
    have h5 : (1 - t) * r ≤ (1 - t) * ‖ζ‖ := mul_le_mul_of_nonneg_left hζ (by linarith)
    constructor <;> nlinarith
  have hd : DiffContOnCl ℂ ψ (ball ζ (t * ‖ζ‖)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball ζ (by positivity)]
    exact fun w hw =>
      (h.analyticAt (hr'1.trans_le (hfar w hw).1)).differentiableAt.differentiableWithinAt
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (C := C * ((1 + t) * ‖ζ‖))
    (mul_pos ht0 hζ0) hd fun w hw => ?_).trans_eq (by field_simp)
  have hw' := hfar w (sphere_subset_closedBall hw)
  exact (hψ w hw'.1).trans (mul_le_mul_of_nonneg_left hw'.2 hC.le)

/-- The image under `ψ` of `{r ≤ |ζ|}` is closed, for `r > ρ₀`. -/
theorem isClosed_image_le_norm (h : IsExteriorChart S ν ψ ρ₀) {r : ℝ} (hr : ρ₀ < r) :
    IsClosed (ψ '' {ζ | r ≤ ‖ζ‖}) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  have he : ∀ᶠ ζ in cobounded ℂ, ‖w‖ + 1 < ‖ψ ζ‖ :=
    ((tendsto_norm_atTop_iff_cobounded.2 h.tendsto_cobounded).eventually_gt_atTop _)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 he
  have hK : IsCompact (closedBall (0 : ℂ) R ∩ {ζ | r ≤ ‖ζ‖}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
  have hK' : IsClosed (ψ '' (closedBall (0 : ℂ) R ∩ {ζ | r ≤ ‖ζ‖})) :=
    (hK.image_of_continuousOn fun ζ hζ =>
      (h.analyticAt (hr.trans_le hζ.2)).continuousAt.continuousWithinAt).isClosed
  have : w ∈ closure (ψ '' (closedBall (0 : ℂ) R ∩ {ζ | r ≤ ‖ζ‖})) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨y, ⟨hyt, hy1⟩, ζ, hζ, rfl⟩ :=
      mem_closure_iff_nhds.1 hw _ (inter_mem ht (ball_mem_nhds w one_pos))
    refine ⟨ψ ζ, hyt, ζ, ⟨mem_closedBall_zero_iff.2 ?_, hζ⟩, rfl⟩
    by_contra hc
    have h1 := hR (show R ≤ ‖ζ‖ from (not_le.1 hc).le)
    rw [mem_ball, dist_eq_norm] at hy1
    have h2 := norm_sub_norm_le (ψ ζ) w
    exact absurd (show ‖w‖ + 1 < ‖ψ ζ‖ from h1) (by linarith)
  rw [hK'.closure_eq] at this
  exact image_mono inter_subset_right this

end IsExteriorChart

end CS
