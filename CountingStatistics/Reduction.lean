/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel
import CountingStatistics.Gaussian
import CountingStatistics.Polarization

/-!
# Reduction to the Gaussian model

Lemmas 5.2 and 5.3 of the paper: the pair energy is the Gaussian energy up to small errors.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem exists_pairEnergy_gaussEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤ gaussEnergy (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ ∧
        gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤ pairEnergy (K n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ := sorry


end CS
