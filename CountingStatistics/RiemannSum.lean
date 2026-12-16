/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Lemma 4.2

The trapezoid rule and Lemma 4.2 (corrected uniformity; the printed uniformity is false).

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem lemma42 {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ, -(γ / 2 * Real.log n) ≤ a →
      -(γ / 2 * Real.log n) ≤ b →
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n := sorry

theorem lemma42_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ,
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n := sorry


end CS
