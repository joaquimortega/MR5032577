/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# The correlation kernel

The correlation kernel (5) of an orthonormal polynomial system is a reproducing family (p. 10); the
number variance (9) and the pair energy of an indicator.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem isReproducingFamily_corrKernel {Q : ℂ → ℝ} (hQ : Continuous Q) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    IsReproducingFamily (fun n => corrKernel Q n (p n)) := sorry


/-- `pairEnergy` of an indicator is twice the variance (9): `∫∫ |𝟙_A(z) - 𝟙_A(w)| |K|² =
2 ∫_A ∫_{Aᶜ} |K|²`, by the symmetry `|K(z,w)| = |K(w,z)|`. -/
theorem pairEnergy_indicator_eq {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    pairEnergy (K n) (A.indicator fun _ => 1) = 2 * kernelVariance (K n) A := sorry

/-- `Var N_A ≤ ∫_A K(z,z) dA(z)`, from the reproducing property. -/
theorem kernelVariance_le_lintegral_diag {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) (A : Set ℂ) :
    kernelVariance (K n) A ≤ ∫⁻ z in A, ‖K n z z‖ₑ ∂dA := sorry

end CS
