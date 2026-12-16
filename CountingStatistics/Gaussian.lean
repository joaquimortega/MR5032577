/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.GaussEnergy

/-!
# Gaussian moments

Gaussian moments in the plane with respect to `dA`, and elementary properties of the Gaussian
energy.

Stub with the statements pinned in `blueprint/README.md` §4 (proofs `sorry`); the blueprint
author of this module completes the scaffold.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
theorem gaussEnergy3_le (a : ℂ → ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f ≤ ENNReal.ofReal (r + n * r ^ 3 + 1 / n) * gaussEnergy a n r f := sorry

/-- Radial Gaussian moments: `∫ |h|^k e^{-b|h|²} dA(h) = Γ(k/2 + 1) / b^{k/2+1}`. -/
theorem lintegral_norm_rpow_mul_exp_dA {k : ℝ} (hk : 0 ≤ k) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (Real.Gamma (k / 2 + 1) / b ^ (k / 2 + 1)) := sorry

/-- Directional Gaussian moment: `∫ |ℓ(h)| e^{-b|h|²} dA(h) = ‖ℓ‖ / (√π b^{3/2})` for a real
linear functional `ℓ` (this is where `∫_0^{2π} |cos θ| dθ = 4` enters, p. 25). -/
theorem lintegral_abs_clm_mul_exp_dA (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (‖ℓ‖ / (√π * b ^ (3 / 2 : ℝ))) := sorry

end CS
