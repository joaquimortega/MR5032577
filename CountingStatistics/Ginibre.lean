/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel

/-!
# The Ginibre ensemble

The Ginibre ensemble `Q = |z|²`: orthonormal polynomials, the kernel, and the estimates of Section 2
(non-vacuity of the hypotheses).

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem ginibre_isOrthonormalPolys (n : ℕ) : IsOrthonormalPolys ginibreQ n (ginibrePoly n) :=
  sorry

theorem corrKernel_ginibre (n : ℕ) (z w : ℂ) :
    corrKernel ginibreQ n (ginibrePoly n) z w =
      (n : ℂ) * (Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) : ℂ) *
        ∑ j ∈ Finset.range n, ((n : ℂ) * z * conj w) ^ j / (j.factorial : ℂ) := sorry

theorem norm_corrKernel_ginibre_le (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤ n := sorry

theorem qLap_ginibreQ (z : ℂ) : qLap ginibreQ z = 1 := sorry

theorem ginibre_bulkPotential : BulkPotential ginibreQ ginibreQc (ball 0 1) := sorry

theorem ginibre_kernelEstimates :
    KernelEstimates ginibreQ ginibreQc (ball 0 1)
      (fun n => corrKernel ginibreQ n (ginibrePoly n)) :=
  sorry


end CS
