/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Gaussian
import CountingStatistics.Reduction
import CountingStatistics.BV

/-!
# Elementary properties of the pair energy and of the Gaussian energy

The area measure `dA` versus `volume` (see also `lintegral_dA`, `integrable_dA_iff` in
`Kernel.lean`; the reduction to measurable `f` is M04's `Reduction.exists_measurable_ae_eq`,
`Reduction.pairEnergy_congr_ae`); the triangle inequality and
the diagonal bound `F(h) ≤ 2 ∫ |h(z)| K(z,z) dA(z)` for the pair energy (reproducing property);
finiteness of the Gaussian energy; comparison with the Gaussian energy of a constant coefficient
(frozen exponent, for the case `[f] = ∞`), its translation structure, and the fact that
mollification does not increase it.  See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-! ### `dA` and `volume` -/

theorem ae_dA : ae dA = ae (volume : Measure ℂ) := by
  unfold dA
  exact Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) volume

/-! ### Reduction to measurable functions -/

/-! ### The pair energy -/

/-- Triangle inequality: `F(f) ≤ F(g) + F(f - g)`. -/
theorem pairEnergy_le_add {K : ℂ → ℂ → ℂ} (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2)
    (f : ℂ → ℝ) {g : ℂ → ℝ} (hg : Measurable g) :
    pairEnergy K f ≤ pairEnergy K g + pairEnergy K (f - g) := sorry

/-- `F_n(h) ≤ 2 ∫ |h(z)| |K_n(z,z)| dA(z)` (symmetry and reproducing property). -/
theorem pairEnergy_le_diag {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {h : ℂ → ℝ} (hh : Measurable h) :
    pairEnergy (K n) h ≤ 2 * ∫⁻ z, ‖h z‖ₑ * ‖K n z z‖ₑ ∂dA := sorry

/-- `F_n(h) ≤ 2 B ∫ |h| dA` if `h` is supported in a set where `|K_n(z,z)| ≤ B`. -/
theorem pairEnergy_le_of_support_subset {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) {h : ℂ → ℝ} (hh : Measurable h) {S : Set ℂ} (hhS : Function.support h ⊆ S) {B : ℝ}
    (hB : ∀ z ∈ S, ‖K n z z‖ ≤ B) :
    pairEnergy (K n) h ≤ 2 * ENNReal.ofReal B * ∫⁻ z, ‖h z‖ₑ ∂dA := sorry

/-! ### The Gaussian energy -/

/-- The Gaussian energy of an integrable function supported in `S` is finite if
`0 < a₀ ≤ a ≤ a₁` on `thickening r S` (from M03's `gaussEnergy_le_lintegral` and
`gaussEnergy_congr`; needed to absorb the `G³_n` term, review rv1). -/
theorem gaussEnergy_lt_top {a : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ} (hfi : Integrable f)
    (hfS : Function.support f ⊆ S) {r a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ w ∈ thickening r S, a₀ ≤ a w ∧ a w ≤ a₁) (n : ℕ) : gaussEnergy a n r f < ⊤ := sorry

/-- Frozen exponent: if `a₀ ≤ a ≤ a₁` on `thickening r S`, then
`(a₀/a₁)² G^{a₁}(f) ≤ G^a(f)` for `f` supported in `S`. -/
theorem ofReal_mul_gaussEnergy_const_le {a : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ}
    (hfS : Function.support f ⊆ S) {r a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ w ∈ thickening r S, a₀ ≤ a w ∧ a w ≤ a₁) (n : ℕ) :
    ENNReal.ofReal ((a₀ / a₁) ^ 2) * gaussEnergy (fun _ => a₁) n r f ≤ gaussEnergy a n r f :=
  sorry

/-- For a constant coefficient the Gaussian energy is an average of translation moduli. -/
theorem gaussEnergy_const_eq (b : ℝ) (n : ℕ) (r : ℝ) {f : ℂ → ℝ} (hf : Measurable f) :
    gaussEnergy (fun _ => b) n r f =
      ∫⁻ h in ball 0 r, ENNReal.ofReal (modelKernel (fun _ => b) n 0 h) *
        ∫⁻ w, ‖f (w + h) - f w‖ₑ ∂dA ∂dA := sorry

/-- Mollification does not increase the Gaussian energy with constant coefficient. -/
theorem gaussEnergy_const_mollify_le (b : ℝ) (n : ℕ) (r : ℝ) {f : ℂ → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ)) :
    gaussEnergy (fun _ => b) n r (mollify φ f) ≤ gaussEnergy (fun _ => b) n r f := sorry

end CS
