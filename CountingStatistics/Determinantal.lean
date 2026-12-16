/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel

/-!
# The eigenvalues form a determinantal point process: identities (8) and (9)

The law (3) of the eigenvalues, written with an orthonormal polynomial system `p`, is
`det [𝒦_n(z_i, z_j)] / n!` (Vandermonde, Andreief).  This file proves the variance formula (8)
for bounded linear statistics and its special case (9) for counting statistics.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- **(8)**: the variance of a bounded linear statistic is
`Var 𝔛_n(f) = ½ ∫∫ |f(z) - f(w)|² |𝒦_n(z,w)|² dA(z) dA(w)`. -/
theorem variance_linearStatistic {Q : ℂ → ℝ} (hQ : Continuous Q) {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) :
    ProbabilityTheory.variance (linearStatistic f) (eigenvalueLaw Q n) =
      1 / 2 * ∫ z, ∫ w, (f z - f w) ^ 2 * ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA := sorry

/-- **(9)**: `Var N_A^{(n)} = ∫_A ∫_{Aᶜ} |𝒦_n(z,w)|² dA(w) dA(z)`. -/
theorem numberVariance_eq_kernelVariance {Q : ℂ → ℝ} (hQ : Continuous Q) {n : ℕ}
    {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) {A : Set ℂ} (hA : MeasurableSet A) :
    numberVariance Q n A = kernelVariance (corrKernel Q n p) A := sorry

end CS
