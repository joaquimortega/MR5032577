/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Curve
import CountingStatistics.Ginibre

/-!
# The geometric hypotheses for the dilated Ginibre ensembles (non-vacuity check)

`blueprint/M12_EdgeTheorem.md` §9. For `Q_R(z) = |z|²/R²` the droplet is `D̄(0, R)`, the outward
normal is `ν(z) = z/R`, the arc-length parametrisation is `γ(s) = R e^{is/R}` (length `2πR`), the
exterior conformal map is `φ(z) = z/R`, with boundary angle `τ(s) = s/R`. The geometric hypotheses
(iv) of the corrected Theorem 1.2 hold (`edgeGeometry_disc`, `isBoundaryAngle_disc`); this checks
the sign conventions (orientation, outward normal, side of `S`). The analytic hypotheses (i)–(iii)
are discussed in the blueprint (they are not formalized here; `GinibreEdge.lean` proves the
conclusion for this family directly).
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The Laplacian of the dilated Ginibre potential: `ΔQ_R = 1/R²` (also for `R = 0`, where both
sides are `0`). -/
theorem qLap_ginibre_dilate (R : ℝ) (z : ℂ) :
    qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z = 1 / R ^ 2 := by
  sorry

/-- (iv) for `Q_R = |z|²/R²`: `S = D̄(0, R)`, `ν(z) = z/R`, `γ(s) = R e^{is/R}`, `L = 2πR`. -/
theorem edgeGeometry_disc {R : ℝ} (hR : 0 < R) :
    EdgeGeometry (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R)
      (fun s => (R : ℂ) * cexp ((s / R : ℝ) * I)) (2 * π * R) := by
  sorry

/-- The boundary angle of `φ(z) = z/R` along `γ(s) = R e^{is/R}` is `τ(s) = s/R`. -/
theorem isBoundaryAngle_disc {R : ℝ} (hR : 0 < R) :
    IsBoundaryAngle (fun z => z / R) (fun s => (R : ℂ) * cexp ((s / R : ℝ) * I)) (2 * π * R)
      (fun s => s / R) := by
  sorry

end CS
