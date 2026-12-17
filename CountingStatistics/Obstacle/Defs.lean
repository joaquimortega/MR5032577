/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Statement-level definitions of the obstacle problem (module M15)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 11 (after (17)).
Blueprint: `blueprint/M15_Obstacle.md`.

This file depends on `CountingStatistics.Defs` only (hence on `Mathlib` only), so that its body can
be moved verbatim into `Defs.lean`: subharmonic functions `u : ℂ → [-∞, ∞)`
(`CS.IsSubharmonicOn`), the admissible class of the obstacle problem, the obstacle function `Q̌`
(`CS.obstacle`) and the predroplet (`CS.predroplet`).

The paper (p. 11): "`Q̌` denotes the obstacle function, that is, the maximal subharmonic function
that satisfies both `Q̌ ≤ Q` and `Q̌(z) = log|z|² + O(1)` as `|z| → ∞`.  The predroplet is defined
as the coincidence set `Q̌ = Q`."
-/

noncomputable section

open MeasureTheory Metric Set Filter Polynomial
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate ComplexOrder Real

namespace CS

/-- A function `u : ℂ → [-∞, ∞]` is **subharmonic** on `Ω` if it is upper semicontinuous on `Ω`,
`< +∞` there, satisfies `u x ≤ ⨍_{B(x,r)} φ` for every closed disc `closedBall x r ⊆ Ω`
(`r > 0`) and every continuous majorant `φ` of `u` on that disc (for `u` usc this is the area
sub-mean-value inequality `u x ≤ ⨍_{B(x,r)} u`), and is not identically `-∞` on any connected
component of `Ω`. -/
def IsSubharmonicOn (u : ℂ → EReal) (Ω : Set ℂ) : Prop :=
  UpperSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, u x ≠ ⊤) ∧
    (∀ ⦃x : ℂ⦄ ⦃r : ℝ⦄, 0 < r → closedBall x r ⊆ Ω → ∀ φ : C(ℂ, ℝ),
      (∀ y ∈ closedBall x r, u y ≤ (φ y : EReal)) →
        u x ≤ ((⨍ y in ball x r, φ y : ℝ) : EReal)) ∧
    ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥

/-- The admissible class of the obstacle problem (p. 11): `s` is subharmonic on `ℂ`, `s ≤ Q`, and
`s(z) ≤ log|z|² + O(1)` as `|z| → ∞`. -/
structure IsObstacleAdmissible (Q : ℂ → ℝ) (s : ℂ → EReal) : Prop where
  isSubharmonicOn : IsSubharmonicOn s univ
  le : ∀ z, s z ≤ ((Q z : ℝ) : EReal)
  growth : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)

/-- The upper envelope `sup {s z : s admissible}` of the admissible class, in `EReal`.  It is `⊥`
if every admissible `s` has `s z = ⊥` (in particular if the class is empty); it is never `⊤`
(`CS.obstacleSup_ne_top`). -/
def obstacleSup (Q : ℂ → ℝ) (z : ℂ) : EReal :=
  ⨆ (s : ℂ → EReal) (_ : IsObstacleAdmissible Q s), s z

/-- The obstacle function `Q̌` (p. 11): the upper envelope of the admissible class.  It is finite
when `Q` is continuous with `Q(z) ≥ log|z|² - C` near `∞` (`CS.coe_obstacle`).  Wherever the
envelope is `-∞` (for instance when the class is empty) the junk value is `0`. -/
def obstacle (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  (obstacleSup Q z).toReal

/-- The predroplet (p. 11): the coincidence set `{Q̌ = Q}`. -/
def predroplet (Q : ℂ → ℝ) : Set ℂ :=
  {z | obstacle Q z = Q z}

end CS

end
