/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Obstacle.Defs
import CountingStatistics.Obstacle.Subharmonic

/-!
# The obstacle function `Q̌` and the predroplet (module M15)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 11 (after (17)) and
p. 14.  Blueprint: `blueprint/M15_Obstacle.md`.

The paper (p. 11): "`Q̌` denotes the obstacle function, that is, the maximal subharmonic function
that satisfies both `Q̌ ≤ Q` and `Q̌(z) = log|z|² + O(1)` as `|z| → ∞`.  The predroplet is defined
as the coincidence set `Q̌ = Q`."

* `CS.IsObstacleAdmissible Q s` (defined in `Obstacle/Defs.lean`): `s` is subharmonic on `ℂ`,
  `s ≤ Q`, and `s(z) ≤ log|z|² + O(1)` as `|z| → ∞`.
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
  exact closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

/-- The frontier of the annulus `{R < |w| < R'}` lies on the two circles. -/
theorem frontier_annulus_subset (R R' : ℝ) :
    frontier {w : ℂ | R < ‖w‖ ∧ ‖w‖ < R'} ⊆ {w : ℂ | ‖w‖ = R ∨ ‖w‖ = R'} := by
  have hopen : IsOpen {w : ℂ | R < ‖w‖ ∧ ‖w‖ < R'} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  intro w hw
  rw [hopen.frontier_eq] at hw
  obtain ⟨h1, h2⟩ := closure_annulus_subset R R' hw.1
  by_cases hR : R < ‖w‖
  · right
    have : ¬ ‖w‖ < R' := fun h => hw.2 ⟨hR, h⟩
    exact le_antisymm h2 (not_lt.1 this)
  · left
    exact le_antisymm (not_lt.1 hR) h1

/-- The choice of the outer radius in the `ε`-step: `R' > r₀`, `R' ≥ R₀` and
`c ≤ ε (log R'² - log R²)`. -/
theorem exists_radius_le_mul_log_sub {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (r₀ R₀ c : ℝ) :
    ∃ R' : ℝ, r₀ < R' ∧ R₀ ≤ R' ∧ c ≤ ε * (Real.log (R' ^ 2) - Real.log (R ^ 2)) := by
  have hRe : 0 < R * Real.exp (c / (2 * ε)) := by positivity
  refine ⟨max (max (r₀ + 1) R₀) (R * Real.exp (c / (2 * ε))), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_right (r₀ + 1) R₀).trans (le_max_left _ _)
  · set R' := max (max (r₀ + 1) R₀) (R * Real.exp (c / (2 * ε)))
    have hle : R * Real.exp (c / (2 * ε)) ≤ R' := le_max_right _ _
    have h1 : Real.log R + c / (2 * ε) ≤ Real.log R' := by
      have := Real.log_le_log hRe hle
      rwa [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [Real.log_pow, Real.log_pow]
    push_cast
    have h2 : c = (2 * ε) * (c / (2 * ε)) := by field_simp
    have h3 : (2 * ε) * (c / (2 * ε)) ≤ (2 * ε) * (Real.log R' - Real.log R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- The `ε`-step of the growth estimate: for `ε > 0` and `|z| > R`,
`s(z) ≤ (1 + ε) log|z|² - ε log R² + m` (comparison principle on an annulus `R < |w| < R'`
with `R'` large). -/
theorem IsObstacleAdmissible.le_log_add_mul {Q : ℂ → ℝ} {s : ℂ → EReal}
    (hs : IsObstacleAdmissible Q s) {R m : ℝ} (hR : 0 < R)
    (hm : ∀ w : ℂ, ‖w‖ = R → Q w ≤ Real.log (R ^ 2) + m) {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : R < ‖z‖) :
    s z ≤ (((1 + ε) * Real.log (‖z‖ ^ 2) - ε * Real.log (R ^ 2) + m : ℝ) : EReal) := by
  obtain ⟨C, R₀, hC⟩ := hs.growth
  obtain ⟨R', hR'1, hR'2, hR'3⟩ := exists_radius_le_mul_log_sub hR hε ‖z‖ R₀ (C - m)
  set Ω : Set ℂ := {w | R < ‖w‖ ∧ ‖w‖ < R'}
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΩb : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := R')).subset fun w hw => by simpa using hw.2
  have hcl : closure Ω ⊆ {0}ᶜ := fun w hw h0 => by
    have := (closure_annulus_subset R R' hw).1
    rw [mem_singleton_iff] at h0
    rw [h0, norm_zero] at this
    linarith
  have hfun : (fun w : ℂ => (1 + ε) * Real.log (‖w‖ ^ 2) - ε * Real.log (R ^ 2) + m) =
      fun w => (1 + ε) * Real.log (‖w‖ ^ 2) + (m - ε * Real.log (R ^ 2)) := by
    funext w; ring
  have hh : HarmonicOnNhd (fun w : ℂ => (1 + ε) * Real.log (‖w‖ ^ 2) - ε * Real.log (R ^ 2) + m)
      (closure Ω) := by
    rw [hfun]
    exact (harmonicOnNhd_log_normSq_affine (1 + ε) (m - ε * Real.log (R ^ 2))).mono hcl
  have hfr : ∀ w ∈ frontier Ω,
      s w ≤ (((1 + ε) * Real.log (‖w‖ ^ 2) - ε * Real.log (R ^ 2) + m : ℝ) : EReal) := by
    intro w hw
    rcases frontier_annulus_subset R R' hw with hwR | hwR'
    · refine (hs.le w).trans (EReal.coe_le_coe_iff.2 ?_)
      have := hm w hwR
      rw [hwR]
      linarith
    · refine (hC w (hwR' ▸ hR'2)).trans (EReal.coe_le_coe_iff.2 ?_)
      rw [hwR']
      nlinarith
  exact hs.isSubharmonicOn.le_of_le_frontier hΩ hΩb (subset_univ _) hh hfr z ⟨hz, hR'1⟩

/-- **Uniform growth of admissible functions.** If `Q ≤ log R² + m` on the circle `|w| = R`
(`R > 0`), every admissible `s` satisfies `s(z) ≤ log|z|² + m` for `|z| ≥ R`. -/
theorem IsObstacleAdmissible.le_log_add {Q : ℂ → ℝ} {s : ℂ → EReal}
    (hs : IsObstacleAdmissible Q s) {R m : ℝ} (hR : 0 < R)
    (hm : ∀ w : ℂ, ‖w‖ = R → Q w ≤ Real.log (R ^ 2) + m) {z : ℂ} (hz : R ≤ ‖z‖) :
    s z ≤ ((Real.log (‖z‖ ^ 2) + m : ℝ) : EReal) := by
  rcases hz.eq_or_lt with h | h
  · refine (hs.le z).trans (EReal.coe_le_coe_iff.2 ?_)
    have := hm z h.symm
    rw [← h]
    exact this
  · have hL : 0 < Real.log (‖z‖ ^ 2) - Real.log (R ^ 2) := by
      have := Real.log_lt_log (by positivity) (pow_lt_pow_left₀ h hR.le two_ne_zero)
      linarith
    have hne := hs.isSubharmonicOn.ne_top (mem_univ z)
    by_cases hb : s z = ⊥
    · rw [hb]; exact bot_le
    · have ht : s z = (((s z).toReal : ℝ) : EReal) := (EReal.coe_toReal hne hb).symm
      rw [ht, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε' hε' => ?_
      have h1 := hs.le_log_add_mul hR hm (div_pos hε' hL) h
      rw [ht, EReal.coe_le_coe_iff] at h1
      have h2 : (ε' / (Real.log (‖z‖ ^ 2) - Real.log (R ^ 2))) *
          (Real.log (‖z‖ ^ 2) - Real.log (R ^ 2)) = ε' := div_mul_cancel₀ _ hL.ne'
      nlinarith

/-- The uniform constant: for continuous `Q`, every admissible `s` satisfies
`s(z) ≤ log|z|² + C` for `|z| ≥ 1`, with `C = max_{|w|=1} Q`. -/
theorem exists_forall_isObstacleAdmissible_le {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ s : ℂ → EReal, IsObstacleAdmissible Q s →
      ∀ z : ℂ, 1 ≤ ‖z‖ → s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal) := by
  obtain ⟨w₀, -, hw₀⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hQ.continuousOn
  refine ⟨Q w₀, fun s hs z hz => ?_⟩
  refine hs.le_log_add one_pos (fun w hw => ?_) hz
  have := isMaxOn_iff.1 hw₀ w (by simpa using hw)
  rw [one_pow, Real.log_one, zero_add]
  exact this

/-- A global continuous majorant of the envelope: `Q̌(z) ≤ log⁺|z|² + C`. -/
theorem exists_obstacleSup_le_posLog {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ z : ℂ, obstacleSup Q z ≤ ((Real.posLog (‖z‖ ^ 2) + C : ℝ) : EReal) := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_isObstacleAdmissible_le hQ
  obtain ⟨w₁, -, hw₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) hQ.continuousOn
  refine ⟨max C₁ (Q w₁), fun z => iSup₂_le fun s hs => ?_⟩
  by_cases hz : 1 ≤ ‖z‖
  · have h1 := hC₁ s hs z hz
    have h2 : Real.posLog (‖z‖ ^ 2) = Real.log (‖z‖ ^ 2) :=
      Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact one_le_pow₀ hz)
    rw [h2]
    exact h1.trans (EReal.coe_le_coe_iff.2 (by linarith [le_max_left C₁ (Q w₁)]))
  · have hzb : z ∈ closedBall (0 : ℂ) 1 := by simpa using (not_le.1 hz).le
    refine (hs.le z).trans (EReal.coe_le_coe_iff.2 ?_)
    have := isMaxOn_iff.1 hw₁ z hzb
    linarith [Real.posLog_nonneg (x := ‖z‖ ^ 2), le_max_right C₁ (Q w₁)]

/-! ## Nonemptiness and finiteness -/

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

/-- `log(t + 1) ≤ log 2 + log t` for `t ≥ 1`. -/
theorem log_add_one_le_log_two_add {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + 1) ≤ Real.log 2 + Real.log t := by
  have h0 : 0 < t := by linarith
  rw [← Real.log_mul two_ne_zero h0.ne']
  exact Real.log_le_log (by linarith) (by linarith)

/-- **The class is nonempty**: for continuous `Q` with `Q(z) ≥ log|z|² - C` near `∞`, the smooth
subharmonic function `log(|z|² + 1) - C₀` is admissible for some `C₀`. -/
theorem exists_isObstacleAdmissible_log {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    ∃ C₀ : ℝ, IsObstacleAdmissible Q (fun z => ((Real.log (‖z‖ ^ 2 + 1) - C₀ : ℝ) : EReal)) := by
  obtain ⟨C, R, hR⟩ := hQg
  obtain ⟨w₁, -, hw₁⟩ := (isCompact_closedBall (0 : ℂ) (max R 1)).exists_isMinOn
    (nonempty_closedBall.2 (le_max_of_le_right zero_le_one)) hQ.continuousOn
  obtain ⟨C₀, hC₀1, hC₀2⟩ : ∃ C₀ : ℝ, C + Real.log 2 ≤ C₀ ∧
      Real.log (max R 1 ^ 2 + 1) - Q w₁ ≤ C₀ :=
    ⟨max (C + Real.log 2) (Real.log (max R 1 ^ 2 + 1) - Q w₁), le_max_left _ _, le_max_right _ _⟩
  refine ⟨C₀, ?_, fun z => EReal.coe_le_coe_iff.2 ?_,
    ⟨Real.log 2 - C₀, 1, fun z hz => EReal.coe_le_coe_iff.2 ?_⟩⟩
  · have hfun : (fun z : ℂ => ((Real.log (‖z‖ ^ 2 + 1) - C₀ : ℝ) : EReal)) =
        fun z => ((1 * Real.log (‖z‖ ^ 2 + 1) + -C₀ : ℝ) : EReal) := by
      funext z; congr 1; ring
    rw [hfun]
    exact isSubharmonicOn_log_normSq_add zero_le_one (-C₀) one_pos
  · by_cases hz : max R 1 ≤ ‖z‖
    · have h1 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ ((le_max_right R 1).trans hz)
      have h2 := log_add_one_le_log_two_add h1
      have h3 := hR z ((le_max_left R 1).trans hz)
      linarith
    · have hsq : ‖z‖ ^ 2 ≤ max R 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (not_le.1 hz).le 2
      have h1 : Real.log (‖z‖ ^ 2 + 1) ≤ Real.log (max R 1 ^ 2 + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Q w₁ ≤ Q z := isMinOn_iff.1 hw₁ z (by simpa using (not_le.1 hz).le)
      linarith
  · have h1 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
    have h2 := log_add_one_le_log_two_add h1
    linarith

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
  obtain ⟨C₀, h⟩ := exists_isObstacleAdmissible_log hQ hQg
  refine ⟨C₀, fun z => ?_⟩
  have h1 : ((Real.log (‖z‖ ^ 2 + 1) - C₀ : ℝ) : EReal) ≤ obstacleSup Q z := le_obstacleSup h z
  rw [← coe_obstacle hQ hQg z, EReal.coe_le_coe_iff] at h1
  have h2 : Real.log (‖z‖ ^ 2) ≤ Real.log (‖z‖ ^ 2 + 1) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact Real.log_le_log (by positivity) (by linarith)
  linarith

/-- `Q̌(z) ≤ log|z|² + C` for `|z| ≥ 1` (field `obstacle_growth` of `CS.BulkPotential`). -/
theorem obstacle_growth {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → obstacle Q z ≤ Real.log (‖z‖ ^ 2) + C := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_isObstacleAdmissible_le hQ
  refine ⟨max C₁ 0, fun z hz => ?_⟩
  have h : obstacleSup Q z ≤ ((Real.log (‖z‖ ^ 2) + C₁ : ℝ) : EReal) :=
    iSup₂_le fun s hs => hC₁ s hs z hz
  have hlog : 0 ≤ Real.log (‖z‖ ^ 2) := Real.log_nonneg (one_le_pow₀ hz)
  by_cases hb : obstacleSup Q z = ⊥
  · simp only [obstacle, hb, EReal.toReal_bot]; linarith [le_max_right C₁ 0]
  · have := EReal.toReal_le_toReal h hb (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at this
    simp only [obstacle]; linarith [le_max_left C₁ 0]

/-! ## The envelope is admissible: `Q̌` is the greatest admissible function -/

/-- A continuous real majorant `g` of all admissible functions bounds the upper semicontinuous
regularization `-lscRegularization (⨅ s, -s)` of the envelope. -/
theorem neg_lscRegularization_le {Q : ℂ → ℝ} {g : ℂ → ℝ} (hg : Continuous g)
    (hgi : ∀ (s : {s : ℂ → EReal // IsObstacleAdmissible Q s}) (y : ℂ),
      s.val y ≤ ((g y : ℝ) : EReal)) (z : ℂ) :
    -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z ≤
      ((g z : ℝ) : EReal) := by
  rw [EReal.neg_le, ← EReal.coe_neg]
  refine (show LowerSemicontinuousAt (fun y => ((-g y : ℝ) : EReal)) z from
    ((continuous_coe_real_ereal.comp hg.neg).lowerSemicontinuous z)
    ).le_lscRegularization (Filter.Eventually.of_forall fun y => le_iInf fun i => ?_)
  change ((-g y : ℝ) : EReal) ≤ -i.val y
  rw [EReal.coe_neg]
  exact EReal.neg_le_neg_iff.2 (hgi i y)

/-- The upper semicontinuous regularization of the envelope is admissible: subharmonic by the
envelope theorem, below `Q` (`Q` is continuous) and below `log⁺|z|² + C`
(`CS.exists_obstacleSup_le_posLog`). -/
theorem isObstacleAdmissible_neg_lscRegularization {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsObstacleAdmissible Q (fun z => -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z) := by
  obtain ⟨C₀, h₀⟩ := exists_isObstacleAdmissible_log hQ hQg
  have : Nonempty {s : ℂ → EReal // IsObstacleAdmissible Q s} := ⟨⟨_, h₀⟩⟩
  obtain ⟨C, hC⟩ := exists_obstacleSup_le_posLog hQ
  have hsub : IsSubharmonicOn (fun z => -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z) univ := by
    refine isSubharmonicOn_neg_lscRegularization_iInf
      (F := fun i : {s : ℂ → EReal // IsObstacleAdmissible Q s} => i.val)
      (fun i => i.property.isSubharmonicOn) fun x => ⟨Q x + 1, ?_⟩
    exact (hQ.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono fun y hy i =>
      (i.property.le y).trans (EReal.coe_le_coe_iff.2 hy.le)
  have hle : ∀ z, -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z ≤
      ((Q z : ℝ) : EReal) := fun z =>
    neg_lscRegularization_le (Q := Q) hQ (fun s y => s.property.le y) z
  have hgrowth : ∀ z : ℂ, 1 ≤ ‖z‖ → -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z ≤
      ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal) := fun z hz => by
    have hg : Continuous fun y : ℂ => Real.posLog (‖y‖ ^ 2) + C :=
      (Real.continuous_posLog.comp (continuous_norm.pow 2)).add continuous_const
    have := neg_lscRegularization_le (Q := Q) hg
      (fun s y => (le_obstacleSup s.property y).trans (hC y)) z
    rwa [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact one_le_pow₀ hz)] at this
  exact ⟨hsub, hle, C, 1, hgrowth⟩

/-- The envelope is its own upper semicontinuous regularization. -/
theorem obstacleSup_eq_neg_lscRegularization {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacleSup Q z = -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z := by
  refine le_antisymm (iSup₂_le fun s hs => ?_)
    (le_obstacleSup (isObstacleAdmissible_neg_lscRegularization hQ hQg) z)
  rw [EReal.le_neg]
  exact (TauCeti.lscRegularization_le _ z).trans
    (iInf_le (fun i : {s : ℂ → EReal // IsObstacleAdmissible Q s} => -i.val z) ⟨s, hs⟩)

/-- **The envelope is admissible** (envelope theorem): `Q̌` is subharmonic, `Q̌ ≤ Q`, and
`Q̌(z) ≤ log|z|² + O(1)`. -/
theorem isObstacleAdmissible_obstacleSup {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsObstacleAdmissible Q (obstacleSup Q) := by
  have h := isObstacleAdmissible_neg_lscRegularization hQ hQg
  have hfun : obstacleSup Q = fun z => -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z :=
    funext (obstacleSup_eq_neg_lscRegularization hQ hQg)
  rwa [hfun]

/-- **`Q̌` is the greatest admissible function** ("the maximal subharmonic function that
satisfies `Q̌ ≤ Q` and `Q̌ = log|z|² + O(1)`", p. 11). -/
theorem isGreatest_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s | IsObstacleAdmissible Q s} (fun z => ((obstacle Q z : ℝ) : EReal)) := by
  have hfun : (fun z => ((obstacle Q z : ℝ) : EReal)) = obstacleSup Q :=
    funext (coe_obstacle hQ hQg)
  rw [hfun]
  exact ⟨isObstacleAdmissible_obstacleSup hQ hQg, fun s hs z => le_obstacleSup hs z⟩

/-- **The paper's literal definition** (p. 11): `Q̌` is also the greatest element of the class of
subharmonic `s ≤ Q` with the two-sided bound `s(z) = log|z|² + O(1)`. -/
theorem isGreatest_obstacle_twoSided {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s : ℂ → EReal | IsSubharmonicOn s univ ∧ (∀ z, s z ≤ ((Q z : ℝ) : EReal)) ∧
        ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ((Real.log (‖z‖ ^ 2) - C : ℝ) : EReal) ≤ s z ∧
          s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)}
      (fun z => ((obstacle Q z : ℝ) : EReal)) := by
  obtain ⟨C₁, hC₁⟩ := log_sub_le_obstacle hQ hQg
  obtain ⟨C₂, hC₂⟩ := obstacle_growth hQ
  have hG := isGreatest_obstacle hQ hQg
  refine ⟨⟨hG.1.isSubharmonicOn, hG.1.le, max C₁ C₂, 1, fun z hz => ⟨?_, ?_⟩⟩,
    fun s hs => hG.2 ⟨hs.1, hs.2.1, ?_⟩⟩
  · exact EReal.coe_le_coe_iff.2 (by linarith [hC₁ z, le_max_left C₁ C₂])
  · exact EReal.coe_le_coe_iff.2 (by linarith [hC₂ z hz, le_max_right C₁ C₂])
  · obtain ⟨C, R, hCR⟩ := hs.2.2
    exact ⟨C, R, fun z hz => (hCR z hz).2⟩

/-- `Q̌` is subharmonic on `ℂ`. -/
theorem isSubharmonicOn_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsSubharmonicOn (fun z => ((obstacle Q z : ℝ) : EReal)) univ :=
  (isGreatest_obstacle hQ hQg).1.isSubharmonicOn

/-- `Q̌` is upper semicontinuous. -/
theorem upperSemicontinuous_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    UpperSemicontinuous (obstacle Q) := by
  have hsh := (isSubharmonicOn_obstacle hQ hQg).upperSemicontinuousOn
  rw [upperSemicontinuousOn_univ_iff] at hsh
  intro z y hy
  have := hsh z (y : EReal) (EReal.coe_lt_coe_iff.2 hy)
  exact this.mono fun z' h => EReal.coe_lt_coe_iff.1 h

/-! ## The predroplet -/

/-- The predroplet `{Q̌ = Q} = {Q - Q̌ ≤ 0}` is closed (`Q - Q̌` is lower semicontinuous). -/
theorem isClosed_predroplet {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsClosed (predroplet Q) := by
  have hlsc : LowerSemicontinuous fun z => Q z - obstacle Q z := by
    simpa [sub_eq_add_neg] using
      hQ.lowerSemicontinuous.add (upperSemicontinuous_obstacle hQ hQg).neg
  have : predroplet Q = (fun z => Q z - obstacle Q z) ⁻¹' Iic 0 := by
    ext z
    have := obstacle_le hQ hQg z
    simp only [predroplet, mem_ofPred_eq, mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [this]
  exact hlsc.isClosed_preimage 0

/-- Under the growth condition (2) the predroplet is compact (`Q - Q̌ ≥ η log|z|² - C > 0` for
`|z|` large). -/
theorem isCompact_predroplet {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsCompact (predroplet Q) := by
  have hQg := log_sub_le_of_growth hgrowth
  obtain ⟨η, hη, R, hR⟩ := hgrowth
  obtain ⟨C, hC⟩ := obstacle_growth hQ
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_predroplet hQ hQg) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := max (max R 1) (Real.exp (C / η)))).subset fun z hz => ?_
  rw [mem_closedBall, dist_zero_right]
  by_contra hcon
  push Not at hcon
  have h1 : 1 ≤ ‖z‖ := ((le_max_right R 1).trans (le_max_left _ _)).trans hcon.le
  have hRz : R ≤ ‖z‖ := ((le_max_left R 1).trans (le_max_left _ _)).trans hcon.le
  have hexp : Real.exp (C / η) < ‖z‖ := (le_max_right _ _).trans_lt hcon
  have h2 := hR z hRz
  have h3 := hC z h1
  have h4 : obstacle Q z = Q z := hz
  have hL : Real.log (‖z‖ ^ 2) ≤ C / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have h5 : Real.log ‖z‖ ≤ Real.log (‖z‖ ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h6 : ‖z‖ ≤ Real.exp (C / η) :=
    (Real.log_le_iff_le_exp (by positivity)).1 (by linarith)
  linarith

/-! ## The hypotheses of Theorem 1.1 with the true obstacle function -/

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
