/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeIntegrals
import CountingStatistics.Printed

/-!
# Theorem 1.2 (corrected) for the dilated Ginibre ensembles

For `Q_R(z) = |z|²/R²` the droplet is the closed disc `S_Q = D̄(0, R)`, the outward normal is
`ν(z) = z/R`, and `A_n(δ)` is a concentric disc. By rotation invariance the Gram matrix of the
counting statistic is diagonal, so `Var N_{A_n(δ)} = Σ_j g_j (1 - g_j)` with Poisson/Gamma tail
probabilities `g_j`; a normal approximation and a Riemann sum give the limit
`f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹ = f(δ)/√π` (NOTEBOOK N-08: arc length, not the harmonic measure).

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint author
of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- **Theorem 1.2, corrected** (p. 7; NOTEBOOK N-08), for the dilated Ginibre ensemble
`Q_R(z) = |z|²/R²`: `n^{-1/2} Var N_{A_n(δ)} → f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`. -/
theorem theorem12_ginibre {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
          (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1])) :=
  sorry

end CS
