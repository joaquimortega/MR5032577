/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Ginibre
import CountingStatistics.Erfc

/-!
# Printed statements that are false

Lemmas 1.3 and 1.4 as printed are false (Ginibre counterexamples); the integral of the proof of
Lemma 6.3.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem lemma13_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ‖z₀ - w₀‖ ≤ √(Real.log n / n) → ∀ ξ η : ℂ, ‖ξ‖ ≤ √(Real.log n) → ‖η‖ ≤ √(Real.log n) →
        |‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / n
            - 1 / 2 * (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖)| ≤
          C * Real.log n ^ 3 / √n *
            (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖) := sorry

theorem lemma14_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ∀ ξ η : ℂ, ‖ξ‖ ≤ 2 * √(Real.log n) → ‖η‖ ≤ 2 * √(Real.log n) →
        ‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / √n ≤
          C * ‖(1 / (2 * π) : ℂ) /
              ((z₀ + z₀ * ξ / √n) * conj (w₀ + w₀ * η / √n) - 1)‖ *
            Real.exp (-ξ.re ^ 2 - η.re ^ 2) := sorry

theorem lemma63_integral {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    ∫ θ₁ in -π..π, ∫ θ₂ in -π..π,
        {u : ℝ × ℝ | r ≤ |Complex.arg (cexp ((u.1 - u.2) * I))|}.indicator
          (fun u => 1 / ‖cexp ((u.1 - u.2) * I) - 1‖ ^ 2) (θ₁, θ₂) =
      2 * π * Real.cot (r / 2) := sorry


end CS
