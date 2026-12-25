/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Frostman

/-!
# The logarithmic potential of the equilibrium measure

Blueprint: `blueprint/M19_EdgeKernel.md`, 1.1; `reviews/rv21_M19_A.md`, 2.1. For the equilibrium
measure `σ` of `Q`, the function `CS.Edge.frostmanPot Q z = 2 ∫ log|z - w| dσ(w) + c` and its disc
means `CS.Edge.frostmanMean Q r` are compared with `Q` and with the obstacle function. The
argument is the one of `CS.droplet_subset_predroplet`, split into the statements used at the edge.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal Real Pointwise

namespace CS
namespace Edge

variable {Q : ℂ → ℝ}

/-- The potential `2 ∫ log|z - w| dσ(w) + c` of the equilibrium measure `σ`. -/
noncomputable def frostmanPot (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  2 * ∫ w, Real.log ‖z - w‖ ∂(equilibriumMeasure Q : Measure ℂ) + frostmanConst Q

/-! ## The normalised disc as a restriction of the Lebesgue measure -/

/-- `CS.discMeasure z r` is the normalised Lebesgue measure on `B̄(z, r)`. -/
theorem discMeasure_eq (z : ℂ) {r : ℝ} (hr : 0 < r) :
    discMeasure z r =
      (ENNReal.ofReal (π * r ^ 2))⁻¹ • (volume : Measure ℂ).restrict (closedBall z r) := by
  have hem := measurableEmbedding_affine z hr
  have hpre : (fun y : ℂ => z + r * y) ⁻¹' closedBall z r = closedBall 0 1 := by
    ext y
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_iff_le_one_right hr
  have hvol : (volume : Measure ℂ).map (fun y : ℂ => z + r * y) =
      ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℂ) := by
    have h1 : (fun y : ℂ => z + r * y) = (fun y => z + y) ∘ (fun y => r • y) := by
      ext y; simp
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul _ hr.ne',
      Measure.map_smul, map_add_left_eq_self,
      Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
    fun_prop
  rw [discMeasure, dA, ← hpre, ← hem.restrict_map, Measure.map_smul, hvol,
    Measure.restrict_smul, Measure.restrict_smul, smul_smul]
  swap
  · fun_prop
  congr 1
  rw [ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.mul_inv (by simp [Real.pi_pos]) (by simp)]

/-! ## Integrability -/

section

variable (hQ : Continuous Q)
  (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)

include hQ hg

/-- `log|z - w|` is integrable for the product of the equilibrium measure and a disc. -/
theorem integrable_log_equilibriumMeasure_prod_discMeasure (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℂ × ℂ => Real.log ‖x.1 - x.2‖)
      ((equilibriumMeasure Q : Measure ℂ).prod (discMeasure z r)) := by
  have := nullSingletonClass_equilibriumMeasure hQ hg
  have := nullSingletonClass_discMeasure z hr
  have := isProbabilityMeasure_discMeasure z hr
  exact integrable_log_norm_sub_prod (integrable_log_equilibriumMeasure_prod hQ hg)
    (integrable_log_discMeasure z hr)

/-- Functions continuous on the droplet are integrable for the equilibrium measure. -/
theorem integrable_equilibriumMeasure_of_continuousOn {f : ℂ → ℝ}
    (hf : ContinuousOn f (droplet Q)) : Integrable f (equilibriumMeasure Q : Measure ℂ) := by
  have h : (equilibriumMeasure Q : Measure ℂ).restrict (droplet Q) = equilibriumMeasure Q :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (equilibriumMeasure_compl_droplet Q))
  rw [← h]
  exact hf.integrableOn_compact (isCompact_droplet hQ.lowerSemicontinuous hg)

omit hg hQ in
/-- `w ↦ ginibreQc((w - z)/r)` is continuous. -/
theorem continuous_ginibreQc_affine (z : ℂ) (r : ℝ) :
    Continuous fun w : ℂ => ginibreQc ((w - z) / r) :=
  continuous_ginibreQc.comp (by fun_prop)

/-! ## Comparison with the obstacle function

(F1) is `CS.Edge.exists_frostmanMean_sub_le_obstacle`, in `BulkKernel/Frostman.lean`. -/

/-- (F2) The potential is at most its disc means. -/
theorem frostmanPot_le_frostmanMean {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : Integrable (fun w => Real.log ‖z - w‖) (equilibriumMeasure Q : Measure ℂ)) :
    frostmanPot Q z ≤ frostmanMean Q r z := by
  have hnσ := nullSingletonClass_equilibriumMeasure hQ hg
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 := integrable_equilibriumMeasure_of_continuousOn hQ hg
    (continuous_ginibreQc_affine z r).continuousOn
  have h1 : 2 * ∫ w, Real.log ‖z - w‖ ∂(equilibriumMeasure Q : Measure ℂ) ≤
      ∫ w, (ginibreQc ((w - z) / r) + (Real.log (r ^ 2) - 1))
        ∂(equilibriumMeasure Q : Measure ℂ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hz.const_mul 2) (h3.add (integrable_const _)) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton z)] with w hw
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hw
    have h2 := one_add_log_le_ginibreQc (div_ne_zero hwz hrc)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow,
      Real.log_div (by have := norm_pos_iff.2 hwz; positivity) (by positivity),
      Real.log_pow, norm_sub_rev] at h2
    push_cast at h2
    linarith
  rw [integral_add h3 (integrable_const _)] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  rw [frostmanPot, frostmanMean]
  linarith

/-- (F3) The potential is at most the obstacle function. -/
theorem frostmanPot_le_obstacle {z : ℂ}
    (hz : Integrable (fun w => Real.log ‖z - w‖) (equilibriumMeasure Q : Measure ℂ)) :
    frostmanPot Q z ≤ obstacle Q z := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨r, hr0, h⟩ := exists_frostmanMean_sub_le_obstacle hQ hg he
  linarith [h z, frostmanPot_le_frostmanMean hQ hg hr0 hz]

/-- (F4) The potential equals `Q`, `σ`-almost everywhere. -/
theorem ae_eq_frostmanPot : ∀ᵐ z ∂(equilibriumMeasure Q : Measure ℂ),
    Integrable (fun w => Real.log ‖z - w‖) (equilibriumMeasure Q : Measure ℂ) ∧
      Q z = frostmanPot Q z := by
  have hQg := log_sub_le_of_growth hg
  have hQσ := integrable_equilibriumMeasure hQ hg
  have hσσ := integrable_log_equilibriumMeasure_prod hQ hg
  have hpi : Integrable (fun z => ∫ w, Real.log ‖z - w‖ ∂(equilibriumMeasure Q : Measure ℂ))
      (equilibriumMeasure Q : Measure ℂ) := hσσ.integral_prod_left
  have hpa := integral_prod _ hσσ
  have h2pi : Integrable (frostmanPot Q) (equilibriumMeasure Q : Measure ℂ) :=
    (hpi.const_mul 2).add (integrable_const _)
  have hzero : ∫ z, (Q z - frostmanPot Q z) ∂(equilibriumMeasure Q : Measure ℂ) = 0 := by
    rw [integral_sub hQσ h2pi]
    simp only [frostmanPot]
    rw [integral_add (hpi.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, frostmanConst, hpa]
    ring
  have hnn : 0 ≤ᵐ[(equilibriumMeasure Q : Measure ℂ)] fun z => Q z - frostmanPot Q z := by
    filter_upwards [hσσ.prod_right_ae] with z hz
    exact sub_nonneg.2 ((frostmanPot_le_obstacle hQ hg hz).trans (obstacle_le hQ hQg z))
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hQσ.sub h2pi)).1 hzero,
    hσσ.prod_right_ae] with z h1 h2
  exact ⟨h2, sub_eq_zero.1 h1⟩

/-- The disc means of the potential are continuous. -/
theorem continuous_frostmanMean (r : ℝ) : Continuous (frostmanMean Q r) := by
  have hG : Continuous (Function.uncurry fun z w : ℂ => ginibreQc ((w - z) / r)) :=
    continuous_ginibreQc.comp ((continuous_snd.sub continuous_fst).div_const _)
  have := continuous_parametric_integral_of_continuous
    (μ := (equilibriumMeasure Q : Measure ℂ)) hG (isCompact_droplet hQ.lowerSemicontinuous hg)
  rw [Measure.restrict_eq_self_of_ae_mem
    (mem_ae_iff.2 (equilibriumMeasure_compl_droplet Q))] at this
  exact this.add continuous_const

/-- (F5) On the droplet `Q` is at most the disc means of the potential. -/
theorem le_frostmanMean {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ droplet Q) :
    Q z ≤ frostmanMean Q r z := by
  refine Measure.support_subset_of_isClosed (μ := (equilibriumMeasure Q : Measure ℂ))
    (t := {z | Q z ≤ frostmanMean Q r z})
    (isClosed_le hQ (continuous_frostmanMean hQ hg r)) ?_ hz
  filter_upwards [ae_eq_frostmanPot hQ hg] with z h1
  exact h1.2.le.trans (frostmanPot_le_frostmanMean hQ hg hr h1.1)

/-- (F6), off the droplet. -/
theorem integrable_log_of_notMem {z : ℂ} (hz : z ∉ droplet Q) :
    Integrable (fun w => Real.log ‖z - w‖) (equilibriumMeasure Q : Measure ℂ) := by
  refine integrable_equilibriumMeasure_of_continuousOn hQ hg ?_
  refine ContinuousOn.log (by fun_prop) fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 ?_)
  rintro rfl
  exact hz hw

/-- (F6), almost everywhere. -/
theorem ae_integrable_log : ∀ᵐ z ∂(volume : Measure ℂ),
    Integrable (fun w => Real.log ‖z - w‖) (equilibriumMeasure Q : Measure ℂ) := by
  have h : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ closedBall (0 : ℂ) (n + 1) →
      Integrable (fun w => Real.log ‖z - w‖) (equilibriumMeasure Q : Measure ℂ) := fun n => by
    have hr : (0 : ℝ) < n + 1 := by positivity
    have := isProbabilityMeasure_discMeasure 0 hr
    have h1 := (integrable_log_equilibriumMeasure_prod_discMeasure hQ hg 0 hr).swap.prod_right_ae
    rw [discMeasure_eq 0 hr, Measure.ae_ennreal_smul_measure_iff (by simp),
      ae_restrict_iff' measurableSet_closedBall] at h1
    filter_upwards [h1] with z hz hzn
    simpa [norm_sub_rev] using hz hzn
  filter_upwards [ae_all_iff.2 h] with z hz
  refine hz ⌈‖z‖⌉₊ ?_
  rw [mem_closedBall, dist_zero_right]
  linarith [Nat.le_ceil ‖z‖]

/-- (F7) The disc means are the potential itself on discs which do not meet the droplet. -/
theorem frostmanMean_eq_frostmanPot {r : ℝ} (hr : 0 < r) {z : ℂ}
    (h : ∀ w ∈ droplet Q, r ≤ ‖w - z‖) : frostmanMean Q r z = frostmanPot Q z := by
  have hz : z ∉ droplet Q := fun hz => by have := h z hz; simp at this; linarith
  have h1 : ∫ w, ginibreQc ((w - z) / r) ∂(equilibriumMeasure Q : Measure ℂ) =
      ∫ w, (2 * Real.log ‖z - w‖ + (1 - Real.log (r ^ 2)))
        ∂(equilibriumMeasure Q : Measure ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 (equilibriumMeasure_compl_droplet Q)] with w hw
    have hw0 : 0 < ‖w - z‖ := hr.trans_le (h w hw)
    have hn : ‖(w - z) / r‖ = ‖w - z‖ / r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h1 : 1 ≤ ‖(w - z) / r‖ := by rw [hn, one_le_div hr]; exact h w hw
    have h2 : Real.log (‖(w - z) / r‖ ^ 2) = 2 * Real.log ‖z - w‖ - Real.log (r ^ 2) := by
      rw [hn, div_pow, Real.log_div (by positivity) (by positivity), Real.log_pow, norm_sub_rev]
      push_cast; ring
    rw [ginibreQc]
    split_ifs with h3
    · have h4 := le_antisymm h3 h1
      rw [h4] at h2 ⊢
      simp only [one_pow, Real.log_one] at h2 ⊢
      linarith
    · linarith
  rw [frostmanMean, h1, integral_add ((integrable_log_of_notMem hQ hg hz).const_mul 2)
    (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul, frostmanPot]
  ring

/-- (F8) The potential is integrable over discs. -/
theorem integrable_frostmanPot (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (frostmanPot Q) (discMeasure z r) := by
  have := isProbabilityMeasure_discMeasure z hr
  have h := (integrable_log_equilibriumMeasure_prod_discMeasure hQ hg z hr).integral_prod_right
  exact ((h.congr (ae_of_all _ fun x => by simp only [norm_sub_rev])).const_mul 2).add
    (integrable_const _)

/-- (F8) The mean of the potential over the disc `B(z, r)` is `CS.Edge.frostmanMean Q r z`. -/
theorem integral_frostmanPot (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ x, frostmanPot Q x ∂(discMeasure z r) = frostmanMean Q r z := by
  have := isProbabilityMeasure_discMeasure z hr
  have h0 := integrable_log_equilibriumMeasure_prod_discMeasure hQ hg z hr
  have h1 : Integrable (fun x => ∫ w, Real.log ‖x - w‖ ∂(equilibriumMeasure Q : Measure ℂ))
      (discMeasure z r) := by
    refine h0.integral_prod_right.congr (ae_of_all _ fun x => ?_)
    simp only [norm_sub_rev]
  have h2 : ∫ x, ∫ w, Real.log ‖x - w‖ ∂(equilibriumMeasure Q : Measure ℂ) ∂(discMeasure z r) =
      ∫ w, ∫ x, Real.log ‖w - x‖ ∂(discMeasure z r) ∂(equilibriumMeasure Q : Measure ℂ) := by
    rw [integral_integral_swap (f := fun w x : ℂ => Real.log ‖w - x‖) h0]
    simp only [norm_sub_rev]
  simp only [frostmanPot]
  rw [integral_add (h1.const_mul 2) (integrable_const _), integral_const_mul, h2,
    ← integral_const_mul]
  simp only [two_mul_integral_log_discMeasure z _ hr]
  rw [integral_add (integrable_equilibriumMeasure_of_continuousOn hQ hg
    (continuous_ginibreQc_affine z r).continuousOn) (integrable_const _), integral_const,
    integral_const, probReal_univ, probReal_univ, one_smul, one_smul, frostmanMean]
  ring

/-- (F9) The potential is `log|z|² + O(1)` at `∞`. -/
theorem exists_abs_frostmanPot_sub_le :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → |frostmanPot Q z - Real.log (‖z‖ ^ 2)| ≤ C := by
  obtain ⟨S, hS⟩ := (isCompact_droplet hQ.lowerSemicontinuous hg).isBounded.exists_norm_le
  refine ⟨2 * Real.log 2 + |frostmanConst Q|, 2 * max S 0 + 1, fun z hz => ?_⟩
  have hS0 : 0 ≤ max S 0 := le_max_right _ _
  have hz0 : 0 < ‖z‖ := by linarith
  have hS1 : ∀ w ∈ droplet Q, ‖w‖ ≤ ‖z‖ / 2 := fun w hw => by
    linarith [(hS w hw).trans (le_max_left S 0)]
  have hzS : z ∉ droplet Q := fun h => by linarith [hS1 z h]
  have hi := integrable_log_of_notMem hQ hg hzS
  have h1 : |∫ w, (Real.log ‖z - w‖ - Real.log ‖z‖) ∂(equilibriumMeasure Q : Measure ℂ)| ≤
      Real.log 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Real.log 2) ?_).trans (by simp)
    filter_upwards [mem_ae_iff.2 (equilibriumMeasure_compl_droplet Q)] with w hw
    have h3 := hS1 w hw
    have h4 := norm_sub_norm_le z w
    have h5 := norm_sub_le z w
    have h6 : 0 < ‖z - w‖ := by linarith
    rw [Real.norm_eq_abs, ← Real.log_div h6.ne' hz0.ne', abs_le, ← Real.log_inv]
    constructor
    · refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hz0]; linarith
    · refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hz0]; linarith
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at h1
  have h2 : frostmanPot Q z - Real.log (‖z‖ ^ 2) =
      2 * (∫ w, Real.log ‖z - w‖ ∂(equilibriumMeasure Q : Measure ℂ) - Real.log ‖z‖) +
        frostmanConst Q := by
    rw [frostmanPot, Real.log_pow]; push_cast; ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  gcongr

end

end Edge
end CS
