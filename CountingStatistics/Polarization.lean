/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.GaussEnergy

/-!
# Consequences of the first-order approximation (14)–(15)

From the first-order approximation of the kernel near the diagonal (the field
`KernelEstimates.firstOrder`) and a Taylor expansion of the polarization `Q(z, w̄)`:
`B₀(w, w̄) = ΔQ(w)` and `Re (Q(z, w̄) - Q(z)/2 - Q(w)/2) = -ΔQ(w)|z - w|²/2 + O(|z - w|³)`.
This gives the diagonal asymptotics (16) on compact sets and a corrected form of the Berezin
asymptotics (21) (with a relative error `O(|z - w|)` that (21) omits; NOTEBOOK).

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- (16) on compact sets: `K_n(w,w) = n ΔQ(w) + O(1)`, from (14)–(15). -/
theorem norm_diag_sub_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, |‖K n w w‖ - n * qLap Q w| ≤ C := sorry

/-- The Berezin asymptotics (21), in the form used in Section 5 and with the relative error
`O(|z-w|)` included: `|K_n(z,w)|² = (1 + O(|z-w| + n|z-w|³ + 1/n)) n² ΔQ(w)² e^{-nΔQ(w)|z-w|²}
+ O(e^{-c n |z-w|²}) + O(n⁻²)` for `w ∈ L`, `|z - w| ≤ M log n / √n`. -/
theorem norm_sq_sub_modelKernel_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) (M : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ M * Real.log n / √n →
      |‖K n z w‖ ^ 2 - modelKernel (qLap Q) n w z| ≤
        C * (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z
          + C * Real.exp (-(c * n * ‖z - w‖ ^ 2)) + C / n ^ 2 := sorry

end CS
