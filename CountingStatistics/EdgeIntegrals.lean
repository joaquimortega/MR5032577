/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Erfc

/-!
# The edge integrals of Section 6

Identity (32), Lemma 6.2, the function `f(δ)` of Theorem 1.2 and the constant of its proof.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem integral_exp_mul_norm_erfc_sq (s : ℝ) :
    ∫ θ : ℝ, Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2 = 2 * √π * (erfc s).re := sorry

theorem lemma62 (δ c : ℝ) (hc : 0 < c) (ε : ℕ → ℝ) (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n : ℕ => ∫ η in -ε n..δ, ∫ ξ in δ..ε n,
        ∫ θ in -(c * √(Real.log n))..(c * √(Real.log n)),
          Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) atTop
      (𝓝 (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re)) := sorry

theorem edgeProfile_zero : edgeProfile 0 = 1 / 2 := sorry

theorem tendsto_edgeProfile_atBot : Tendsto edgeProfile atBot (𝓝 1) := sorry

theorem tendsto_edgeProfile_atTop : Tendsto edgeProfile atTop (𝓝 0) := sorry

theorem edge_constant (δ : ℝ) :
    1 / π ^ 2 * (1 / 4) * (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re) =
      edgeProfile (√2 * δ) / (2 * π * √π) := sorry


end CS
