/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Obstacle.Subharmonic

/-!
# The obstacle function `Q̌` and the predroplet (module M15)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 11 (after (17)) and
p. 14.  Blueprint: `blueprint/M15_Obstacle.md`.

The paper (p. 11): "`Q̌` denotes the obstacle function, that is, the maximal subharmonic function
that satisfies both `Q̌ ≤ Q` and `Q̌(z) = log|z|² + O(1)` as `|z| → ∞`.  The predroplet is defined
as the coincidence set `Q̌ = Q`."

* `CS.IsObstacleAdmissible Q s`: `s` is subharmonic on `ℂ`, `s ≤ Q`, and
  `s(z) ≤ log|z|² + O(1)` as `|z| → ∞`.
* `CS.obstacleSup Q z = sup {s z : s admissible}` (in `EReal`) and
  `CS.obstacle Q = (CS.obstacleSup Q ·).toReal`, the obstacle function `Q̌`.
* `CS.predroplet Q = {Q̌ = Q}`.

For `Q` continuous with `Q(z) ≥ log|z|² - C` near `∞`:

* the class is nonempty and `Q̌` is finite, `log|z|² - C ≤ Q̌ ≤ Q`
  (`CS.log_sub_le_obstacle`, `CS.obstacle_le`), and `Q̌(z) ≤ log|z|² + C` for `|z| ≥ 1`
  with a uniform constant (`CS.obstacle_growth`, from the comparison principle on annuli,
  `CS.IsObstacleAdmissible.le_log_add`);
* `Q̌` is itself admissible, hence the greatest admissible function, also in the two-sided class
  of the paper (`CS.isGreatest_obstacle`, `CS.isGreatest_obstacle_twoSided`): the envelope
  theorem `CS.isSubharmonicOn_neg_lscRegularization_iInf`;
* the predroplet is closed, and compact under the growth (2) (`CS.isCompact_predroplet`);
* `CS.bulkPotential_obstacle`: the hypotheses of Theorem 1.1 hold with `Qc = Q̌`.
-/

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace CS

/-! ## The admissible class and the obstacle function -/

/-- The admissible class of the obstacle problem (p. 11): `s` is subharmonic on `ℂ`, `s ≤ Q`, and
`s(z) ≤ log|z|² + O(1)` as `|z| → ∞`. -/
structure IsObstacleAdmissible (Q : ℂ → ℝ) (s : ℂ → EReal) : Prop where
  isSubharmonicOn : IsSubharmonicOn s univ
  le : ∀ z, s z ≤ ((Q z : ℝ) : EReal)
  growth : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)

/-- The upper envelope `sup {s z : s admissible}` of the admissible class, in `EReal` (`⊥` if
the class is empty). -/
noncomputable def obstacleSup (Q : ℂ → ℝ) (z : ℂ) : EReal :=
  ⨆ (s : ℂ → EReal) (_ : IsObstacleAdmissible Q s), s z

/-- The obstacle function `Q̌` (p. 11): the upper envelope of the admissible class.  It is finite
when `Q` is continuous with `Q(z) ≥ log|z|² - C` near `∞` (`CS.coe_obstacle`); otherwise the
junk value is `0` (empty class) . -/
noncomputable def obstacle (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  (obstacleSup Q z).toReal

/-- The predroplet (p. 11): the coincidence set `{Q̌ = Q}`. -/
def predroplet (Q : ℂ → ℝ) : Set ℂ :=
  {z | obstacle Q z = Q z}

/-- Every admissible function lies below the envelope. -/
theorem le_obstacleSup {Q : ℂ → ℝ} {s : ℂ → EReal} (hs : IsObstacleAdmissible Q s) (z : ℂ) :
    s z ≤ obstacleSup Q z :=
  le_iSup₂ (f := fun (s : ℂ → EReal) (_ : IsObstacleAdmissible Q s) => s z) s hs

/-- The envelope lies below `Q`. -/
theorem obstacleSup_le (Q : ℂ → ℝ) (z : ℂ) : obstacleSup Q z ≤ ((Q z : ℝ) : EReal) :=
  iSup₂_le fun _ hs => hs.le z

/-- The envelope is never `+∞`. -/
theorem obstacleSup_ne_top (Q : ℂ → ℝ) (z : ℂ) : obstacleSup Q z ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (obstacleSup_le Q z)

/-! ## Growth of admissible functions: the comparison principle on annuli -/

/-- The closure of the annulus `{R < |w| < R'}` lies in `{R ≤ |w| ≤ R'}`. -/
theorem closure_annulus_subset (R R' : ℝ) :
    closure {w : ℂ | R < ‖w‖ ∧ ‖w‖ < R'} ⊆ {w : ℂ | R ≤ ‖w‖ ∧ ‖w‖ ≤ R'} := by
  sorry

/-- The frontier of the annulus `{R < |w| < R'}` lies on the two circles. -/
theorem frontier_annulus_subset (R R' : ℝ) :
    frontier {w : ℂ | R < ‖w‖ ∧ ‖w‖ < R'} ⊆ {w : ℂ | ‖w‖ = R ∨ ‖w‖ = R'} := by
  sorry

/-- The choice of the outer radius in the `ε`-step: `R' > r₀`, `R' ≥ R₀` and
`c ≤ ε (log R'² - log R²)`. -/
theorem exists_radius_le_mul_log_sub {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (r₀ R₀ c : ℝ) :
    ∃ R' : ℝ, r₀ < R' ∧ R₀ ≤ R' ∧ c ≤ ε * (Real.log (R' ^ 2) - Real.log (R ^ 2)) := by
  sorry

/-- The `ε`-step of the growth estimate: for `ε > 0` and `|z| > R`,
`s(z) ≤ (1 + ε) log|z|² - ε log R² + m` (comparison principle on an annulus `R < |w| < R'`
with `R'` large). -/
theorem IsObstacleAdmissible.le_log_add_mul {Q : ℂ → ℝ} {s : ℂ → EReal}
    (hs : IsObstacleAdmissible Q s) {R m : ℝ} (hR : 0 < R)
    (hm : ∀ w : ℂ, ‖w‖ = R → Q w ≤ Real.log (R ^ 2) + m) {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : R < ‖z‖) :
    s z ≤ (((1 + ε) * Real.log (‖z‖ ^ 2) - ε * Real.log (R ^ 2) + m : ℝ) : EReal) := by
  sorry

/-- **Uniform growth of admissible functions.** If `Q ≤ log R² + m` on the circle `|w| = R`
(`R > 0`), every admissible `s` satisfies `s(z) ≤ log|z|² + m` for `|z| ≥ R`. -/
theorem IsObstacleAdmissible.le_log_add {Q : ℂ → ℝ} {s : ℂ → EReal}
    (hs : IsObstacleAdmissible Q s) {R m : ℝ} (hR : 0 < R)
    (hm : ∀ w : ℂ, ‖w‖ = R → Q w ≤ Real.log (R ^ 2) + m) {z : ℂ} (hz : R ≤ ‖z‖) :
    s z ≤ ((Real.log (‖z‖ ^ 2) + m : ℝ) : EReal) := by
  sorry

/-- The uniform constant: for continuous `Q`, every admissible `s` satisfies
`s(z) ≤ log|z|² + C` for `|z| ≥ 1`, with `C = max_{|w|=1} Q`. -/
theorem exists_forall_isObstacleAdmissible_le {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ s : ℂ → EReal, IsObstacleAdmissible Q s →
      ∀ z : ℂ, 1 ≤ ‖z‖ → s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal) := by
  sorry

/-- A global continuous majorant of the envelope: `Q̌(z) ≤ log⁺|z|² + C`. -/
theorem exists_obstacleSup_le_posLog {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ z : ℂ, obstacleSup Q z ≤ ((Real.posLog (‖z‖ ^ 2) + C : ℝ) : EReal) := by
  sorry

/-! ## Nonemptiness and finiteness -/

/-- `log(t + 1) ≤ log 2 + log t` for `t ≥ 1`. -/
theorem log_add_one_le_log_two_add {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + 1) ≤ Real.log 2 + Real.log t := by
  sorry

/-- **The class is nonempty**: for continuous `Q` with `Q(z) ≥ log|z|² - C` near `∞`, the smooth
subharmonic function `log(|z|² + 1) - C₀` is admissible for some `C₀`. -/
theorem exists_isObstacleAdmissible_log {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    ∃ C₀ : ℝ, IsObstacleAdmissible Q (fun z => ((Real.log (‖z‖ ^ 2 + 1) - C₀ : ℝ) : EReal)) := by
  sorry

/-- The envelope is never `-∞` (under the hypotheses making the class nonempty). -/
theorem obstacleSup_ne_bot {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacleSup Q z ≠ ⊥ := by
  obtain ⟨C₀, h⟩ := exists_isObstacleAdmissible_log hQ hQg
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_obstacleSup h z)

/-- **`Q̌` is finite**: the real obstacle function is the envelope. -/
theorem coe_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    ((obstacle Q z : ℝ) : EReal) = obstacleSup Q z :=
  EReal.coe_toReal (obstacleSup_ne_top Q z) (obstacleSup_ne_bot hQ hQg z)

/-- `Q̌ ≤ Q` (field `obstacle_le` of `CS.BulkPotential`). -/
theorem obstacle_le {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacle Q z ≤ Q z := by
  have h := obstacleSup_le Q z
  rwa [← coe_obstacle hQ hQg z, EReal.coe_le_coe_iff] at h

/-- The lower bound `log|z|² - C ≤ Q̌(z)` (the `O(1)` of p. 11 from below). -/
theorem log_sub_le_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    ∃ C : ℝ, ∀ z : ℂ, Real.log (‖z‖ ^ 2) - C ≤ obstacle Q z := by
  sorry

/-- `Q̌(z) ≤ log|z|² + C` for `|z| ≥ 1` (field `obstacle_growth` of `CS.BulkPotential`). -/
theorem obstacle_growth {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → obstacle Q z ≤ Real.log (‖z‖ ^ 2) + C := by
  sorry

/-! ## The envelope is admissible: `Q̌` is the greatest admissible function -/

/-- The upper semicontinuous regularization of the envelope is admissible: subharmonic by the
envelope theorem, below `Q` (`Q` is continuous) and below `log⁺|z|² + C`
(`CS.exists_obstacleSup_le_posLog`). -/
theorem isObstacleAdmissible_neg_lscRegularization {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsObstacleAdmissible Q (fun z => -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z) := by
  sorry

/-- The envelope is its own upper semicontinuous regularization. -/
theorem obstacleSup_eq_neg_lscRegularization {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacleSup Q z = -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z := by
  sorry

/-- **The envelope is admissible** (envelope theorem): `Q̌` is subharmonic, `Q̌ ≤ Q`, and
`Q̌(z) ≤ log|z|² + O(1)`. -/
theorem isObstacleAdmissible_obstacleSup {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsObstacleAdmissible Q (obstacleSup Q) := by
  sorry

/-- **`Q̌` is the greatest admissible function** ("the maximal subharmonic function that
satisfies `Q̌ ≤ Q` and `Q̌ = log|z|² + O(1)`", p. 11). -/
theorem isGreatest_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s | IsObstacleAdmissible Q s} (fun z => ((obstacle Q z : ℝ) : EReal)) := by
  sorry

/-- **The paper's literal definition** (p. 11): `Q̌` is also the greatest element of the class of
subharmonic `s ≤ Q` with the two-sided bound `s(z) = log|z|² + O(1)`. -/
theorem isGreatest_obstacle_twoSided {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s : ℂ → EReal | IsSubharmonicOn s univ ∧ (∀ z, s z ≤ ((Q z : ℝ) : EReal)) ∧
        ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ((Real.log (‖z‖ ^ 2) - C : ℝ) : EReal) ≤ s z ∧
          s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)}
      (fun z => ((obstacle Q z : ℝ) : EReal)) := by
  sorry

/-- `Q̌` is subharmonic on `ℂ`. -/
theorem isSubharmonicOn_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsSubharmonicOn (fun z => ((obstacle Q z : ℝ) : EReal)) univ :=
  (isGreatest_obstacle hQ hQg).1.isSubharmonicOn

/-- `Q̌` is upper semicontinuous. -/
theorem upperSemicontinuous_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    UpperSemicontinuous (obstacle Q) := by
  sorry

/-! ## The predroplet -/

/-- The predroplet `{Q̌ = Q} = {Q - Q̌ ≤ 0}` is closed (`Q - Q̌` is lower semicontinuous). -/
theorem isClosed_predroplet {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsClosed (predroplet Q) := by
  sorry

/-- Under the growth condition (2) the predroplet is compact (`Q - Q̌ ≥ η log|z|² - C > 0` for
`|z|` large). -/
theorem isCompact_predroplet {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsCompact (predroplet Q) := by
  sorry

/-! ## The hypotheses of Theorem 1.1 with the true obstacle function -/

/-- The growth condition (2) implies `Q(z) ≥ log|z|² - C` near `∞` (with `C = 0`). -/
theorem log_sub_le_of_growth {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z := by
  obtain ⟨η, hη, R, hR⟩ := hgrowth
  refine ⟨0, max R 1, fun z hz => ?_⟩
  have h1 : 0 ≤ Real.log (‖z‖ ^ 2) :=
    Real.log_nonneg (one_le_pow₀ ((le_max_right R 1).trans hz))
  have h2 := hR z ((le_max_left R 1).trans hz)
  nlinarith

/-- **Bridge to Theorem 1.1**: a potential satisfying the hypotheses of Theorem 1.1 satisfies
`CS.BulkPotential` with `Qc` the true obstacle function `Q̌`. -/
theorem bulkPotential_obstacle {Q : ℂ → ℝ} {U : Set ℂ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (hU : IsOpen U) (han : AnalyticOnNhd ℝ Q U) (hpos : ∀ z ∈ U, 0 < qLap Q z) :
    BulkPotential Q (obstacle Q) U where
  contDiff := hQ
  growth := hgrowth
  isOpen := hU
  analyticOnNhd := han
  qLap_pos := hpos
  obstacle_le := obstacle_le hQ.continuous (log_sub_le_of_growth hgrowth)
  obstacle_growth := obstacle_growth hQ.continuous

end CS
