/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Basic
import CountingStatistics.Ginibre.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Integral.Circle.Average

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
  sorry

/-- `∫₀¹ r log max(r, t) dr = (t² - 1)/4` for `0 ≤ t ≤ 1` and `log t / 2` for `t > 1`. -/
theorem integral_mul_log_max {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..1, r * Real.log (max r t) =
      if t ≤ 1 then (t ^ 2 - 1) / 4 else Real.log t / 2 := by
  sorry

/-- `∫_{|w| ≤ 1} log |z - w| dx dy = π (|z|² - 1)/2` for `|z| ≤ 1` and `π log |z|` otherwise. -/
theorem setIntegral_closedBall_log_norm_sub (z : ℂ) :
    ∫ w in closedBall (0 : ℂ) 1, Real.log ‖z - w‖ =
      π * (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖) := by
  sorry

/-- **The potential of the disc**: `p_σ(z) = (|z|² - 1)/2` on `𝔻̄` and `log |z|` outside. -/
theorem logarithmicPotential_ginibreDisc (z : ℂ) :
    (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z =
      if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖ := by
  sorry

/-- `Q - 2 p_σ = 1` on `𝔻̄` and `|z|² - log |z|²` outside. -/
theorem ginibreQ_sub_two_mul_logarithmicPotential (z : ℂ) :
    ginibreQ z - 2 * (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z =
      if ‖z‖ ≤ 1 then 1 else ‖z‖ ^ 2 - Real.log (‖z‖ ^ 2) := by
  sorry

/-- **Frostman inequality for the disc**: `Q - 2 p_σ ≥ 1` everywhere. -/
theorem one_le_ginibreQ_sub_two_mul_logarithmicPotential (z : ℂ) :
    1 ≤ ginibreQ z - 2 * (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z := by
  sorry

/-! ## Energy and minimality -/

/-- `∫ |z|² 𝟙_𝔻 dA = 1/2`. -/
theorem integral_ginibreQ_ginibreDisc :
    ∫ z, ginibreQ z ∂(dA.restrict (closedBall (0 : ℂ) 1)) = 1 / 2 := by
  sorry

/-- The pair logarithm is integrable for `σ ⊗ σ`. -/
theorem integrable_log_norm_sub_ginibreDisc :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((dA.restrict (closedBall (0 : ℂ) 1)).prod (dA.restrict (closedBall (0 : ℂ) 1))) := by
  sorry

/-- `I_Q(σ) = 1/2 + 1/4 = 3/4` for the Ginibre potential. -/
theorem weightedEnergy_ginibreDisc :
    weightedEnergy ginibreQ ginibreDisc = ((3 / 4 : ℝ) : EReal) := by
  sorry

/-- The disc measure minimizes the Ginibre energy. -/
theorem isMinOn_weightedEnergy_ginibreDisc :
    IsMinOn (weightedEnergy ginibreQ) univ ginibreDisc := by
  sorry

/-! ## The Ginibre equilibrium measure and droplet -/

/-- **The Ginibre equilibrium measure** is `σ = 𝟙_𝔻 dA` (p. 11: `ΔQ 𝟙_{S_Q} dA` with `ΔQ = 1`). -/
theorem equilibriumMeasure_ginibreQ :
    (equilibriumMeasure ginibreQ : Measure ℂ) = dA.restrict (closedBall (0 : ℂ) 1) := by
  sorry

/-- The support of `𝟙_𝔻 dA` is the closed unit disc. -/
theorem support_dA_restrict_closedBall :
    (dA.restrict (closedBall (0 : ℂ) 1)).support = closedBall 0 1 := by
  sorry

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
  sorry

/-- `Q̌ + 2 U_Q = c_Q` (p. 11) for the Ginibre potential, with `c_Q = 1` and
`U_Q = -p_{σ_Q}`: `Q̌ - 2 p_{σ_Q} = 1` everywhere. -/
theorem ginibreQc_sub_two_mul_logarithmicPotential (z : ℂ) :
    ginibreQc z - 2 * (equilibriumMeasure ginibreQ : Measure ℂ).logarithmicPotential z = 1 := by
  sorry

end CS
