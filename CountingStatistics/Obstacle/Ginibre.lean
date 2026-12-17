/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Obstacle.Basic
import CountingStatistics.Ginibre

/-!
# The obstacle function of the Ginibre potential (module M15)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 4, 11.
Blueprint: `blueprint/M15_Obstacle.md`.

For `Q(z) = |z|²` the obstacle function is `CS.ginibreQc` (`|z|²` on the closed unit disc,
`1 + log|z|²` outside) and the predroplet is the closed unit disc:

* `≥`: `CS.ginibreQc` is admissible; it is subharmonic as the supremum of the subharmonic
  "tangent" minorants `a log⁺(e|z|²/a)`, `0 < a ≤ 1` (`CS.isSubharmonicOn_ginibreQc`);
* `≤`: inside the disc `Q̌ ≤ Q = |z|²`; outside, the growth estimate
  `CS.IsObstacleAdmissible.le_log_add` with `R = 1`, `m = 1` gives `Q̌ ≤ 1 + log|z|²`.

Consequently the hypotheses of Theorem 1.1 hold for the Ginibre ensemble with the true obstacle
function (`CS.ginibre_bulkPotential_obstacle`, `CS.ginibre_kernelEstimates_obstacle`).
-/

open MeasureTheory Metric Set Filter Topology InnerProductSpace

namespace CS

/-- `ginibreQc = min(|z|², 1 + log max(1, |z|²))`. -/
theorem ginibreQc_eq_min (z : ℂ) :
    ginibreQc z = min (‖z‖ ^ 2) (1 + Real.log (max 1 (‖z‖ ^ 2))) := by
  sorry

/-- `ginibreQc` is continuous. -/
theorem continuous_ginibreQc : Continuous ginibreQc := by
  sorry

/-- `ginibreQc ≥ 0`. -/
theorem ginibreQc_nonneg (z : ℂ) : 0 ≤ ginibreQc z := by
  sorry

/-- The tangent minorants: `a log⁺(e|w|²/a) ≤ ginibreQc w` for `0 < a ≤ 1` (in the variable
`log|w|²`, the left side is the tangent of the convex function `ginibreQc` at `log a`, cut at
`0`). -/
theorem mul_posLog_le_ginibreQc {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (w : ℂ) :
    a * Real.posLog (‖w‖ ^ 2 / (a / Real.exp 1)) ≤ ginibreQc w := by
  sorry

/-- The tangent minorant with `a = min(|w|², 1)` touches `ginibreQc` at `w` (both sides are `0`
at `w = 0`). -/
theorem mul_posLog_eq_ginibreQc (w : ℂ) :
    min (‖w‖ ^ 2) 1 * Real.posLog (‖w‖ ^ 2 / (min (‖w‖ ^ 2) 1 / Real.exp 1)) = ginibreQc w := by
  sorry

/-- `ginibreQc` is subharmonic on `ℂ` (criterion `CS.isSubharmonicOn_of_forall_lt` with the
tangent minorants `CS.isSubharmonicOn_posLog`). -/
theorem isSubharmonicOn_ginibreQc :
    IsSubharmonicOn (fun z => ((ginibreQc z : ℝ) : EReal)) univ := by
  sorry

/-- `ginibreQc` is admissible for the Ginibre potential. -/
theorem isObstacleAdmissible_ginibreQc :
    IsObstacleAdmissible ginibreQ (fun z => ((ginibreQc z : ℝ) : EReal)) where
  isSubharmonicOn := isSubharmonicOn_ginibreQc
  le z := EReal.coe_le_coe_iff.2 (ginibreQc_le z)
  growth := ⟨1, 1, fun _ hz => EReal.coe_le_coe_iff.2 (by
    have h := ginibreQc_le_log_add_one hz
    linarith)⟩

/-- `Q̌ ≤ ginibreQc` for the Ginibre potential: `Q̌ ≤ |z|²` in the disc, and
`Q̌ ≤ 1 + log|z|²` outside (`CS.IsObstacleAdmissible.le_log_add` with `R = m = 1`). -/
theorem obstacleSup_ginibreQ_le (z : ℂ) :
    obstacleSup ginibreQ z ≤ ((ginibreQc z : ℝ) : EReal) := by
  refine iSup₂_le fun s hs => ?_
  by_cases hz : ‖z‖ ≤ 1
  · have h := hs.le z
    simpa [ginibreQc, ginibreQ, hz] using h
  · have hm : ∀ w : ℂ, ‖w‖ = 1 → ginibreQ w ≤ Real.log (1 ^ 2) + 1 := fun w hw => by
      simp [ginibreQ, hw]
    have h := hs.le_log_add one_pos hm (not_le.1 hz).le
    simpa [ginibreQc, hz, add_comm] using h

/-- **The obstacle function of the Ginibre potential** is `ginibreQc`. -/
theorem obstacle_ginibreQ : obstacle ginibreQ = ginibreQc := by
  funext z
  have h := le_antisymm (obstacleSup_ginibreQ_le z)
    (le_obstacleSup isObstacleAdmissible_ginibreQc z)
  rw [obstacle, h, EReal.toReal_coe]

/-- The predroplet of the Ginibre potential is the closed unit disc (`1 + log t < t` for
`t > 1`). -/
theorem predroplet_ginibreQ : predroplet ginibreQ = closedBall 0 1 := by
  sorry

/-- The Ginibre potential satisfies the hypotheses of Theorem 1.1 with the true obstacle
function. -/
theorem ginibre_bulkPotential_obstacle :
    BulkPotential ginibreQ (obstacle ginibreQ) (ball 0 1) :=
  obstacle_ginibreQ ▸ ginibre_bulkPotential

/-- The kernel estimates (14), (15), (17) of the Ginibre ensemble hold with the true obstacle
function. -/
theorem ginibre_kernelEstimates_obstacle :
    KernelEstimates ginibreQ (obstacle ginibreQ) (ball 0 1)
      (fun n => corrKernel ginibreQ n (ginibrePoly n)) :=
  obstacle_ginibreQ ▸ ginibre_kernelEstimates

end CS
