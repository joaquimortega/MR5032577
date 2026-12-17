/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Obstacle.Defs
import CountingStatistics.Obstacle.Subharmonic
import CountingStatistics.Obstacle.Basic
import CountingStatistics.Obstacle.Ginibre

/-!
# The obstacle function `Q̌` (module M15)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 11 (after (17)).
Blueprint: `blueprint/M15_Obstacle.md`.

The main theorems take the obstacle function as a parameter `Qc` constrained by
`Qc ≤ Q` and `Qc ≤ log|z|² + O(1)` (`CS.BulkPotential`).  This module defines the true obstacle
function `CS.obstacle Q` (the upper envelope of the subharmonic functions `s ≤ Q` with
`s ≤ log|z|² + O(1)`), proves that it is the greatest such function, and that it can be used as
`Qc` (`CS.bulkPotential_obstacle`).

* `CountingStatistics/Obstacle/Defs.lean` (imports `CountingStatistics.Defs` only, so that it can
  be moved into `Defs.lean`): `CS.IsSubharmonicOn` (`[-∞, ∞)`-valued, upper semicontinuous,
  sub-mean-value inequality on discs), `CS.IsObstacleAdmissible`, `CS.obstacleSup`,
  `CS.obstacle`, `CS.predroplet`.
* `CountingStatistics/Obstacle/Subharmonic.lean`: the bridge to Tau Ceti's
  `TauCeti.IsSuperharmonicOn` (`CS.isSubharmonicOn_iff_isSuperharmonicOn`), criteria, the
  comparison principle, radial examples.
* `CountingStatistics/Obstacle/Basic.lean`: growth, envelope theorem, `CS.obstacle` is the
  greatest admissible function, the predroplet, `CS.bulkPotential_obstacle`.
* `CountingStatistics/Obstacle/Ginibre.lean`: `CS.obstacle_ginibreQ : obstacle ginibreQ =
  ginibreQc`, `CS.predroplet_ginibreQ`.
-/
