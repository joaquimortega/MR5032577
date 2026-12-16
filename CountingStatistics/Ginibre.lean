/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Ginibre.TruncExp
import CountingStatistics.Ginibre.Basic
import CountingStatistics.Ginibre.Estimates

/-!
# The Ginibre ensemble (module M07)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 4, 10–12.

The Ginibre ensemble `Q(z) = |z|²`: its orthonormal polynomials and correlation kernel, and the
proof that it satisfies the hypotheses of Theorem 1.1 (`CS.BulkPotential`, `CS.KernelEstimates`)
with `U = 𝔻` and the obstacle function `Q̌ = CS.ginibreQc` (non-vacuity of the hypotheses).

* `CountingStatistics/Ginibre/TruncExp.lean`: estimates on the truncated exponential.
* `CountingStatistics/Ginibre/Basic.lean`: `CS.ginibre_isOrthonormalPolys`,
  `CS.corrKernel_ginibre`, `CS.norm_corrKernel_ginibre_le`, `CS.qLap_ginibreQ`,
  `CS.ginibre_bulkPotential`.
* `CountingStatistics/Ginibre/Estimates.lean`: `CS.ginibre_kernelEstimates`.
-/
