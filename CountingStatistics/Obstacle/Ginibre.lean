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
  unfold ginibreQc
  split_ifs with h
  · rw [max_eq_left (pow_le_one₀ (norm_nonneg _) h), Real.log_one, add_zero]
    exact (min_eq_left (pow_le_one₀ (norm_nonneg _) h)).symm
  · have h1 : 1 < ‖z‖ := not_le.1 h
    have h2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ h1.le
    rw [max_eq_right h2]
    have := Real.log_le_sub_one_of_pos (show 0 < ‖z‖ ^ 2 by positivity)
    exact (min_eq_right (by linarith)).symm

/-- `ginibreQc` is continuous. -/
theorem continuous_ginibreQc : Continuous ginibreQc := by
  rw [show ginibreQc = fun z => min (‖z‖ ^ 2) (1 + Real.log (max 1 (‖z‖ ^ 2))) from
    funext ginibreQc_eq_min]
  exact (continuous_norm.pow 2).min (continuous_const.add
    ((continuous_const.max (continuous_norm.pow 2)).log
      fun z => (one_pos.trans_le (le_max_left _ _)).ne'))

/-- `ginibreQc ≥ 0`. -/
theorem ginibreQc_nonneg (z : ℂ) : 0 ≤ ginibreQc z := by
  unfold ginibreQc
  split_ifs with h
  · positivity
  · have h1 : 1 < ‖z‖ := not_le.1 h
    have := Real.log_nonneg (one_le_pow₀ h1.le (n := 2))
    linarith

/-- The tangent minorants: `a log⁺(e|w|²/a) ≤ ginibreQc w` for `0 < a ≤ 1` (in the variable
`log|w|²`, the left side is the tangent of the convex function `ginibreQc` at `log a`, cut at
`0`). -/
theorem mul_posLog_le_ginibreQc {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (w : ℂ) :
    a * Real.posLog (‖w‖ ^ 2 / (a / Real.exp 1)) ≤ ginibreQc w := by
  set t := ‖w‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hQc0 : 0 ≤ ginibreQc w := ginibreQc_nonneg w
  set x := t / (a / Real.exp 1) with hx
  have hx0 : 0 ≤ x := by positivity
  by_cases hx1 : x ≤ 1
  · rw [(Real.posLog_eq_zero_iff x).2 (by rw [abs_of_nonneg hx0]; exact hx1), mul_zero]
    exact hQc0
  · have hx1' : 1 < x := not_le.1 hx1
    have htpos : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [hx, ← h, zero_div] at hx1'; linarith
    have hlogx : Real.log x = 1 + Real.log t - Real.log a := by
      rw [hx, Real.log_div htpos.ne' (by positivity), Real.log_div ha0.ne' (Real.exp_pos 1).ne',
        Real.log_exp]; ring
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg hx0]; exact hx1'.le), hlogx]
    unfold ginibreQc
    split_ifs with hw
    · have := Real.log_le_sub_one_of_pos (div_pos htpos ha0)
      rw [Real.log_div htpos.ne' ha0.ne'] at this
      have h2 : a * (Real.log t - Real.log a) ≤ a * (t / a - 1) :=
        mul_le_mul_of_nonneg_left this ha0.le
      have h3 : a * (t / a - 1) = t - a := by field_simp
      rw [h3] at h2
      rw [← ht]; nlinarith
    · have ht1 : 1 < t := by nlinarith [norm_nonneg w, not_le.1 hw]
      have hlt : 0 < Real.log t := Real.log_pos ht1
      have h1a := Real.log_le_sub_one_of_pos (inv_pos.2 ha0)
      rw [Real.log_inv] at h1a
      have h3 : a * (-Real.log a) ≤ a * (a⁻¹ - 1) := mul_le_mul_of_nonneg_left h1a ha0.le
      rw [mul_sub, mul_inv_cancel₀ ha0.ne'] at h3
      nlinarith

/-- The tangent minorant with `a = min(|w|², 1)` touches `ginibreQc` at `w` (both sides are `0`
at `w = 0`). -/
theorem mul_posLog_eq_ginibreQc (w : ℂ) :
    min (‖w‖ ^ 2) 1 * Real.posLog (‖w‖ ^ 2 / (min (‖w‖ ^ 2) 1 / Real.exp 1)) = ginibreQc w := by
  by_cases hw0 : w = 0
  · simp [hw0, ginibreQc]
  have ht : 0 < ‖w‖ ^ 2 := by positivity
  have he : 1 ≤ |Real.exp 1| := by
    rw [abs_of_pos (Real.exp_pos 1)]; exact Real.one_le_exp zero_le_one
  unfold ginibreQc
  split_ifs with hw
  · have hm : min (‖w‖ ^ 2) 1 = ‖w‖ ^ 2 := min_eq_left (pow_le_one₀ (norm_nonneg _) hw)
    rw [hm, div_div_cancel₀ ht.ne', Real.posLog_eq_log he, Real.log_exp, mul_one]
  · have h1 : 1 < ‖w‖ := not_le.1 hw
    have hm : min (‖w‖ ^ 2) 1 = 1 := min_eq_right (one_le_pow₀ h1.le)
    have hge : 1 ≤ |‖w‖ ^ 2 / (1 / Real.exp 1)| := by
      rw [div_div_eq_mul_div, div_one, abs_of_pos (by positivity)]
      nlinarith [Real.one_le_exp zero_le_one, one_le_pow₀ (M₀ := ℝ) h1.le (n := 2)]
    rw [hm, one_mul, Real.posLog_eq_log hge, div_div_eq_mul_div, div_one,
      Real.log_mul ht.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring

/-- `ginibreQc` is subharmonic on `ℂ` (criterion `CS.isSubharmonicOn_of_forall_lt` with the
tangent minorants `CS.isSubharmonicOn_posLog`). -/
theorem isSubharmonicOn_ginibreQc :
    IsSubharmonicOn (fun z => ((ginibreQc z : ℝ) : EReal)) univ := by
  refine isSubharmonicOn_of_forall_lt
    ((continuous_coe_real_ereal.comp continuous_ginibreQc).upperSemicontinuous.upperSemicontinuousOn
      _)
    (fun _ _ => EReal.coe_ne_top _)
    (fun x _ => ⟨x, mem_connectedComponentIn (mem_univ x), EReal.coe_ne_bot _⟩) ?_
  intro x _ b hb
  by_cases hx : x = 0
  · subst hx
    refine ⟨fun z => ((0 * Real.log (‖z‖ ^ 2 + 1) + 0 : ℝ) : EReal),
      isSubharmonicOn_log_normSq_add le_rfl 0 one_pos,
      fun y _ => EReal.coe_le_coe_iff.2 (by simpa using ginibreQc_nonneg y), ?_⟩
    have h0 : ginibreQc 0 = 0 := by simp [ginibreQc]
    rw [h0, EReal.coe_lt_coe_iff] at hb
    exact EReal.coe_lt_coe_iff.2 (by simpa using hb)
  · have ha0 : 0 < min (‖x‖ ^ 2) 1 := lt_min (by positivity) one_pos
    refine ⟨fun z => ((min (‖x‖ ^ 2) 1 *
        Real.posLog (‖z‖ ^ 2 / (min (‖x‖ ^ 2) 1 / Real.exp 1)) : ℝ) : EReal),
      isSubharmonicOn_posLog ha0.le (div_pos ha0 (Real.exp_pos 1)),
      fun y _ => EReal.coe_le_coe_iff.2 (mul_posLog_le_ginibreQc ha0 (min_le_right _ _) y), ?_⟩
    exact lt_of_lt_of_eq hb
      (congrArg (fun r : ℝ => (r : EReal)) (mul_posLog_eq_ginibreQc x).symm)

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
  ext z
  change obstacle ginibreQ z = ginibreQ z ↔ z ∈ closedBall 0 1
  rw [obstacle_ginibreQ, mem_closedBall, dist_zero_right]
  unfold ginibreQc ginibreQ
  constructor
  · intro h
    by_contra hz
    simp only [hz, ↓reduceIte] at h
    have h1 : 1 < ‖z‖ := not_le.1 hz
    have h2 : 1 < ‖z‖ ^ 2 := one_lt_pow₀ h1 two_ne_zero
    have := Real.log_lt_sub_one_of_pos (by linarith : 0 < ‖z‖ ^ 2) h2.ne'
    linarith
  · intro h
    simp only [h, ↓reduceIte]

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
