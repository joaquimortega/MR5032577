/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Basic
import CountingStatistics.Ginibre.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Power
import CountingStatistics.Equilibrium.Existence

/-!
# The equilibrium measure of the Ginibre potential (module M16, part 6)

For `Q(z) = |z|²` the equilibrium measure is the normalised area measure of the closed unit disc,
`σ = 𝟙_𝔻 dA` (`dA = dx dy / π`, total mass `1`), and the droplet is the closed unit disc
(`CS.equilibriumMeasure_ginibreQ`, `CS.droplet_ginibreQ`); this is the formula
`dσ_Q = ΔQ 𝟙_{S_Q} dA` of p. 11 with `ΔQ = 1`.

Route: the logarithmic potential `p_σ(z) = ∫ log |z - w| dσ(w)` is computed in polar coordinates
from the circle averages `⨍_{|w| = r} log |z - w| = log max(r, |z|)`:
`p_σ(z) = (|z|² - 1)/2` for `|z| ≤ 1` and `log |z|` for `|z| ≥ 1`
(`CS.logarithmicPotential_ginibreDisc`).  Hence `Q - 2 p_σ = 1` on the disc and
`= |z|² - log |z|² ≥ 1` outside, and the sufficient condition
`CS.isMinOn_weightedEnergy_of_le_potential` shows that `σ` minimizes `I_Q`.  Moreover
`I_Q(σ) = 3/4`, and `Q̌ - 2 p_σ = 1` everywhere for the obstacle function `Q̌ = CS.ginibreQc`
(the identity `Q̌ + 2 U_Q = c_Q` of p. 11, with `c_Q = 1`).
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real

namespace CS

/-- `dA` has no atoms (the instance is not found by `inferInstance`, since `dA` is a `def`). -/
instance : NullSingletonClass dA := by
  unfold dA
  infer_instance

/-- `dA` charges every nonempty open set. -/
instance : dA.IsOpenPosMeasure := by
  unfold dA
  exact Measure.isOpenPosMeasure_smul _ (by simp)

/-- `dA(𝔻̄) = 1`. -/
theorem dA_closedBall_zero_one : dA (closedBall (0 : ℂ) 1) = 1 := by
  rw [dA, smul_apply, Complex.volume_closedBall, smul_eq_mul, ENNReal.ofReal_one, one_pow,
    one_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

instance isProbabilityMeasure_dA_restrict_closedBall :
    IsProbabilityMeasure (dA.restrict (closedBall (0 : ℂ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, dA_closedBall_zero_one]⟩

/-- The normalised area measure `𝟙_𝔻 dA` of the closed unit disc, a probability measure. -/
def ginibreDisc : ProbabilityMeasure ℂ :=
  ⟨dA.restrict (closedBall (0 : ℂ) 1), inferInstance⟩

@[simp]
theorem coe_ginibreDisc : (ginibreDisc : Measure ℂ) = dA.restrict (closedBall (0 : ℂ) 1) := rfl

/-! ## The logarithmic potential of the disc -/

/-- Circle averages of the logarithmic kernel: `⨍_{|w| = r} log |z - w| = log max(r, |z|)`. -/
theorem circleAverage_log_norm_sub_eq (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun w => Real.log ‖z - w‖) 0 r = Real.log (max r ‖z‖) := by
  have h := TauCeti.circleAverage_log_norm_sub_const_eq_log_max (a := z) (c := 0) (R := r)
  simp only [norm_sub_rev z, zero_sub, norm_neg, abs_of_pos hr] at h ⊢
  exact h

/-- `∫₀¹ r log max(r, t) dr = (t² - 1)/4` for `0 ≤ t ≤ 1` and `log t / 2` for `t > 1`. -/
theorem integral_mul_log_max {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..1, r * Real.log (max r t) =
      if t ≤ 1 then (t ^ 2 - 1) / 4 else Real.log t / 2 := by
  split_ifs with h1
  · have h₁ : Set.EqOn (fun r => r * Real.log (max r t)) (fun r => r * Real.log t)
        (Set.uIcc 0 t) := by
      intro r hr
      rw [Set.uIcc_of_le ht] at hr
      simp only [max_eq_right hr.2]
    have h₂ : Set.EqOn (fun r => r * Real.log (max r t)) (fun r => r * Real.log r)
        (Set.uIcc t 1) := by
      intro r hr
      rw [Set.uIcc_of_le h1] at hr
      simp only [max_eq_left hr.1]
    have hi₁ : IntervalIntegrable (fun r => r * Real.log (max r t)) volume 0 t :=
      (intervalIntegrable_congr (h₁.mono Set.uIoc_subset_uIcc)).2
        ((continuous_id.mul continuous_const).intervalIntegrable 0 t)
    have hi₂ : IntervalIntegrable (fun r => r * Real.log (max r t)) volume t 1 :=
      (intervalIntegrable_congr (h₂.mono Set.uIoc_subset_uIcc)).2
        (Real.continuous_mul_log.intervalIntegrable t 1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂,
      intervalIntegral.integral_mul_const, integral_id, TauCeti.integral_mul_log]
    simp only [Real.log_one]
    ring
  · have h₁ : Set.EqOn (fun r => r * Real.log (max r t)) (fun r => r * Real.log t)
        (Set.uIcc 0 1) := by
      intro r hr
      rw [Set.uIcc_of_le zero_le_one] at hr
      simp only [max_eq_right (hr.2.trans (not_le.mp h1).le)]
    rw [intervalIntegral.integral_congr h₁, intervalIntegral.integral_mul_const, integral_id]
    ring

/-- `∫_{|w| ≤ 1} log |z - w| dx dy = π (|z|² - 1)/2` for `|z| ≤ 1` and `π log |z|` otherwise. -/
theorem setIntegral_closedBall_log_norm_sub (z : ℂ) :
    ∫ w in closedBall (0 : ℂ) 1, Real.log ‖z - w‖ =
      π * (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖) := by
  have hset : {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1} = closedBall (0 : ℂ) 1 := by
    ext w
    simp
  have hcl : IntegrableOn (fun w => Real.log ‖z - w‖)
      {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1} :=
    hset ▸ (TauCeti.locallyIntegrable_log_norm_sub z).integrableOn_isCompact
      (isCompact_closedBall 0 1)
  have hpolar : ∫ w in closedBall (0 : ℂ) 1, Real.log ‖z - w‖ =
      2 * π * ∫ ρ in (0 : ℝ)..1, ρ * Real.log (max ρ ‖z‖) := by
    rw [← hset, TauCeti.integral_annulus_eq_integral_circleMap le_rfl zero_le_one hcl,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    have havg := TauCeti.circleAverage_log_norm_sub_const_eq_log_max (a := z) (c := 0) (R := ρ)
    rw [TauCeti.circleAverage_eq_integral_neg_pi_pi, inv_smul_eq_iff₀ (by positivity),
      abs_of_nonneg (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hρ).1] at havg
    simp_rw [norm_sub_rev z, havg, smul_eq_mul]
    simp only [zero_sub, norm_neg]
    ring
  rw [hpolar, integral_mul_log_max (norm_nonneg z)]
  split_ifs <;> ring

/-- **The potential of the disc**: `p_σ(z) = (|z|² - 1)/2` on `𝔻̄` and `log |z|` outside. -/
theorem logarithmicPotential_ginibreDisc (z : ℂ) :
    (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z =
      if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖ := by
  rw [Measure.logarithmicPotential_def, dA, Measure.restrict_smul, integral_smul_measure,
    setIntegral_closedBall_log_norm_sub, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le, ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]

/-- `Q - 2 p_σ = 1` on `𝔻̄` and `|z|² - log |z|²` outside. -/
theorem ginibreQ_sub_two_mul_logarithmicPotential (z : ℂ) :
    ginibreQ z - 2 * (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z =
      if ‖z‖ ≤ 1 then 1 else ‖z‖ ^ 2 - Real.log (‖z‖ ^ 2) := by
  rw [logarithmicPotential_ginibreDisc, ginibreQ]
  split_ifs
  · ring
  · rw [Real.log_pow]
    push_cast
    ring

/-- **Frostman inequality for the disc**: `Q - 2 p_σ ≥ 1` everywhere. -/
theorem one_le_ginibreQ_sub_two_mul_logarithmicPotential (z : ℂ) :
    1 ≤ ginibreQ z - 2 * (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z := by
  rw [ginibreQ_sub_two_mul_logarithmicPotential]
  split_ifs with h
  · exact le_rfl
  · have ht : 0 < ‖z‖ ^ 2 := pow_pos (lt_trans one_pos (not_le.mp h)) 2
    linarith [Real.log_le_sub_one_of_pos ht]

/-! ## Energy and minimality -/

/-- The Ginibre potential is lower semicontinuous (it is continuous). -/
theorem lowerSemicontinuous_ginibreQ : LowerSemicontinuous ginibreQ :=
  ginibre_bulkPotential.contDiff.continuous.lowerSemicontinuous

/-- `∫ |z|² 𝟙_𝔻 dA = 1/2`. -/
theorem integral_ginibreQ_ginibreDisc :
    ∫ z, ginibreQ z ∂(dA.restrict (closedBall (0 : ℂ) 1)) = 1 / 2 := by
  have hset : {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1} = closedBall (0 : ℂ) 1 := by
    ext w
    simp
  have hcl : IntegrableOn (fun w : ℂ => ‖w‖ ^ 2) {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1} :=
    hset ▸ (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  rw [dA, Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  simp only [ginibreQ]
  rw [← hset, TauCeti.integral_annulus_eq_integral_circleMap le_rfl zero_le_one hcl]
  have : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1, ρ • ∫ θ in (-π)..π, ‖circleMap 0 ρ θ‖ ^ 2 =
      2 * π * ρ ^ 3 := by
    intro ρ hρ
    rw [Set.uIcc_of_le zero_le_one] at hρ
    simp only [norm_circleMap_zero, abs_of_nonneg hρ.1, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  norm_num

/-- The pair logarithm is integrable for `σ ⊗ σ`. -/
theorem integrable_log_norm_sub_ginibreDisc :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((dA.restrict (closedBall (0 : ℂ) 1)).prod (dA.restrict (closedBall (0 : ℂ) 1))) := by
  have hc : (ENNReal.ofReal π)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [Real.pi_pos])
  rw [dA, Measure.restrict_smul, Measure.prod_smul_left, Measure.prod_smul_right]
  exact ((integrable_log_norm_sub_restrict_closedBall_prod 1).smul_measure hc).smul_measure hc

/-- `I_Q(σ) = 1/2 + 1/4 = 3/4` for the Ginibre potential. -/
theorem weightedEnergy_ginibreDisc :
    weightedEnergy ginibreQ ginibreDisc = ((3 / 4 : ℝ) : EReal) := by
  have hnull : NullSingletonClass (ginibreDisc : Measure ℂ) := by
    rw [coe_ginibreDisc]
    infer_instance
  have hQ' : Integrable (fun z : ℂ => ‖z‖ ^ 2) (dA.restrict (closedBall (0 : ℂ) 1)) := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : ‖z‖ ≤ 1 := by simpa using hz
    exact pow_le_one₀ (norm_nonneg _) this
  have hQ : Integrable ginibreQ (ginibreDisc : Measure ℂ) := by
    rw [coe_ginibreDisc]
    exact hQ'
  have hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      (ginibreDisc.prod ginibreDisc).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_prod, coe_ginibreDisc]
    exact integrable_log_norm_sub_ginibreDisc
  have hI : ∫ z : ℂ, (‖z‖ ^ 2 - 1) / 2 ∂(dA.restrict (closedBall (0 : ℂ) 1)) = -1 / 4 := by
    have e : ∫ z : ℂ, ‖z‖ ^ 2 ∂(dA.restrict (closedBall (0 : ℂ) 1)) = 1 / 2 :=
      integral_ginibreQ_ginibreDisc
    rw [integral_div, integral_sub hQ' (integrable_const 1), integral_const, e, probReal_univ]
    norm_num
  have hpot : ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂(ginibreDisc.prod ginibreDisc).toMeasure =
      -1 / 4 := by
    rw [ProbabilityMeasure.toMeasure_prod, coe_ginibreDisc,
      ← integral_logarithmicPotential integrable_log_norm_sub_ginibreDisc, ← hI]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    have h1 : ‖z‖ ≤ 1 := by simpa using hz
    rw [logarithmicPotential_ginibreDisc]
    simp only [h1, ↓reduceIte]
  rw [weightedEnergy_eq_integral_sub ginibreDisc hQ hlog
    (ProbabilityMeasure.ae_fst_ne_snd_prod _ _), EReal.coe_eq_coe_iff, hpot]
  have e : ∫ z, ginibreQ z ∂(ginibreDisc : Measure ℂ) = 1 / 2 := integral_ginibreQ_ginibreDisc
  rw [e]
  norm_num

/-- The disc measure minimizes the Ginibre energy. -/
theorem isMinOn_weightedEnergy_ginibreDisc :
    IsMinOn (weightedEnergy ginibreQ) univ ginibreDisc := by
  refine isMinOn_weightedEnergy_of_le_potential lowerSemicontinuous_ginibreQ
    ginibre_bulkPotential.growth (by rw [weightedEnergy_ginibreDisc]; exact EReal.coe_ne_top _)
    (F := 1) one_le_ginibreQ_sub_two_mul_logarithmicPotential ?_
  rw [coe_ginibreDisc]
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  rw [ginibreQ_sub_two_mul_logarithmicPotential]
  have h1 : ‖z‖ ≤ 1 := by simpa using hz
  simp only [h1, ↓reduceIte, le_refl]

/-! ## The Ginibre equilibrium measure and droplet -/

/-- **The Ginibre equilibrium measure** is `σ = 𝟙_𝔻 dA` (p. 11: `ΔQ 𝟙_{S_Q} dA` with `ΔQ = 1`). -/
theorem equilibriumMeasure_ginibreQ :
    (equilibriumMeasure ginibreQ : Measure ℂ) = dA.restrict (closedBall (0 : ℂ) 1) := by
  rw [← eq_equilibriumMeasure_of_isMinOn lowerSemicontinuous_ginibreQ
    ginibre_bulkPotential.growth isMinOn_weightedEnergy_ginibreDisc]
  rfl

/-- The support of `𝟙_𝔻 dA` is the closed unit disc. -/
theorem support_dA_restrict_closedBall :
    (dA.restrict (closedBall (0 : ℂ) 1)).support = closedBall 0 1 := by
  refine subset_antisymm (fun x hx => ?_) ?_
  · have := (Measure.support_restrict_subset hx).1
    rwa [isClosed_closedBall.closure_eq] at this
  have hball : ball (0 : ℂ) 1 ⊆ (dA.restrict (closedBall (0 : ℂ) 1)).support := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact fun x hx => Measure.interior_inter_support ⟨hx, by simp [Measure.support_eq_univ]⟩
  have := closure_minimal hball Measure.isClosed_support
  rwa [closure_ball _ one_ne_zero] at this

/-- **The Ginibre droplet** is the closed unit disc. -/
theorem droplet_ginibreQ : droplet ginibreQ = closedBall 0 1 := by
  rw [droplet, equilibriumMeasure_ginibreQ, support_dA_restrict_closedBall]

/-- The bulk of the Ginibre droplet is the open unit disc, the set `U` of
`CS.ginibre_bulkPotential`. -/
theorem interior_droplet_ginibreQ : interior (droplet ginibreQ) = ball 0 1 := by
  rw [droplet_ginibreQ, interior_closedBall _ one_ne_zero]

/-- `CS.BulkPotential` holds for the Ginibre potential with `U = interior (droplet ginibreQ)`. -/
theorem ginibre_bulkPotential_droplet :
    BulkPotential ginibreQ ginibreQc (interior (droplet ginibreQ)) := by
  rw [interior_droplet_ginibreQ]
  exact ginibre_bulkPotential

/-- The minimal Ginibre energy: `I_Q(σ_Q) = 3/4`. -/
theorem weightedEnergy_equilibriumMeasure_ginibreQ :
    weightedEnergy ginibreQ (equilibriumMeasure ginibreQ) = ((3 / 4 : ℝ) : EReal) := by
  rw [(eq_equilibriumMeasure_of_isMinOn lowerSemicontinuous_ginibreQ
    ginibre_bulkPotential.growth isMinOn_weightedEnergy_ginibreDisc).symm]
  exact weightedEnergy_ginibreDisc

/-- `Q̌ + 2 U_Q = c_Q` (p. 11) for the Ginibre potential, with `c_Q = 1` and
`U_Q = -p_{σ_Q}`: `Q̌ - 2 p_{σ_Q} = 1` everywhere. -/
theorem ginibreQc_sub_two_mul_logarithmicPotential (z : ℂ) :
    ginibreQc z - 2 * (equilibriumMeasure ginibreQ : Measure ℂ).logarithmicPotential z = 1 := by
  rw [equilibriumMeasure_ginibreQ, logarithmicPotential_ginibreDisc, ginibreQc]
  split_ifs
  · ring
  · rw [Real.log_pow]
    push_cast
    ring

end CS
