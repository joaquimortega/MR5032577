/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# The Gaussian model energy (Section 5)

In the bulk, `|𝒦_n(z,w)|² ≈ n² ΔQ(w)² e^{-n ΔQ(w) |z-w|²}` for `|z - w| ≲ log n / √n`
(from (14), (15); cf. (16), (21)).  This file defines the corresponding model kernel and the
*Gaussian energy* `∫∫_{|z-w|<r} |f(z) - f(w)| n² a(w)² e^{-n a(w)|z-w|²} dA(z) dA(w)`, which is the
interface between the reduction of the pair energy to the model (`Reduction.lean`, Lemmas 5.2,
5.3), the smooth case (`Smooth.lean`, Lemmas 5.4, 5.6) and the assembly (`Bulk.lean`).
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- The model kernel `n² a(w)² e^{-n a(w) |z-w|²}` (with `a = ΔQ`, the quarter Laplacian). -/
noncomputable def modelKernel (a : ℂ → ℝ) (n : ℕ) (w z : ℂ) : ℝ :=
  (n : ℝ) ^ 2 * a w ^ 2 * Real.exp (-((n : ℝ) * a w * ‖z - w‖ ^ 2))

/-- The Gaussian energy `∫ ∫_{B(w,r)} |f(z) - f(w)| n² a(w)² e^{-n a(w)|z-w|²} dA(z) dA(w)`. -/
noncomputable def gaussEnergy (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA ∂dA

/-- The Gaussian energy with the extra relative error weight `|z-w| + n |z-w|³ + 1/n` (from (14),
(15), cf. (21) and NOTEBOOK). -/
noncomputable def gaussEnergy3 (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ z in ball w r,
    ‖f z - f w‖ₑ * ENNReal.ofReal ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)
      ∂dA ∂dA

end CS
