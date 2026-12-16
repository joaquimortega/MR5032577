/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk.Energy
import CountingStatistics.Gaussian

/-!
# Mollification and the Gaussian energy (Lemma 5.9)

For `f` supported in `L`, a mollifier of radius `φ.rOut`, and a coefficient `a` with
`a₀ ≤ a ≤ a₁` near `L` and oscillation `≤ m` at scale `φ.rOut`:
`G_n(f_φ) ≤ (1 + m/a₀)² (G_n(f) + m T √n [f]^1)` (`gaussEnergy_mollify_le`), where the error
term comes from `e^{nm|h|²} ≤ 1 + nm|h|² e^{nm|h|²}` and the translation estimate (B7).
This is the corrected form of Lemma 5.9 (p. 27).  See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- The constant `T(a₀, a₁) = a₁² Γ(5/2) (2/a₀)^{5/2} / π` of the error term of Lemma 5.9. -/
noncomputable def transCst (a₀ a₁ : ℝ) : ℝ :=
  a₁ ^ 2 * Real.Gamma (5 / 2) * (2 / a₀) ^ (5 / 2 : ℝ) / π

/-- Pointwise comparison of the model kernels at `v` and at a nearby point `v'`:
`n² a(v')² e^{-n a(v') s²} ≤ (1 + m/a₀)² (n² a(v)² e^{-n a(v) s²} + n³ m a₁² s² e^{-n a₀ s²/2})`
for `s = |z - v| = |z' - v'|`, `a₀ ≤ a(v) ≤ a₁`, `|a(v') - a(v)| ≤ m ≤ a₀/2`. -/
theorem modelKernel_shift_le {a : ℂ → ℝ} {a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m)
    (hm' : m ≤ a₀ / 2) {v v' : ℂ} (hv : a₀ ≤ a v ∧ a v ≤ a₁) (hvv : |a v' - a v| ≤ m)
    (n : ℕ) {z z' : ℂ} (hzz : ‖z' - v'‖ = ‖z - v‖) :
    modelKernel a n v' z' ≤ (1 + m / a₀) ^ 2 *
      (modelKernel a n v z +
        (n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2))) :=
  sorry

/-- Steps 1–4 of the proof of `gaussEnergy_mollify_le`: Minkowski's inequality, Tonelli and the
translation invariance of `dA`. -/
theorem gaussEnergy_mollify_le_lintegral {a : ℂ → ℝ} (ha : Measurable a) {f : ℂ → ℝ}
    (hf : Measurable f) (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ)) (n : ℕ) (r : ℝ) :
    gaussEnergy a n r (mollify φ f) ≤ ∫⁻ t, ENNReal.ofReal (φ.normed volume t) *
      ∫⁻ v, ∫⁻ z in ball v r,
        ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n (v + t) (z + t)) ∂dA ∂dA := sorry

/-- The error term of Lemma 5.9, bounded with the translation estimate (B7) and the Gaussian
moment of order `3`. -/
theorem lintegral_gaussError_le {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f) {n : ℕ}
    (hn : 0 < n) {r a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m) :
    ∫⁻ v, ∫⁻ z in ball v r, ‖f z - f v‖ₑ * ENNReal.ofReal
        ((n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))
          ∂dA ∂dA ≤
      ENNReal.ofReal (m * transCst a₀ a₁ * √n) * weightedVariation (fun _ => 1) f := sorry

/-- Lemma 5.9, corrected: mollification increases the Gaussian energy at most by the factor
`(1 + m/a₀)²` and the additive error `m T √n [f]^1`. -/
theorem gaussEnergy_mollify_le {a : ℂ → ℝ} (ha : Measurable a) {L : Set ℂ} {f : ℂ → ℝ}
    (hf : Measurable f) (hfi : Integrable f) (hfL : Function.support f ⊆ L)
    (φ : ContDiffBump (0 : ℂ)) (n : ℕ) {r a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m)
    (hm' : m ≤ a₀ / 2) (hbd : ∀ v ∈ thickening r L, a₀ ≤ a v ∧ a v ≤ a₁)
    (hmod : ∀ v ∈ thickening r L, ∀ u : ℂ, ‖u‖ < φ.rOut → |a (v + u) - a v| ≤ m) :
    gaussEnergy a n r (mollify φ f) ≤ ENNReal.ofReal ((1 + m / a₀) ^ 2) *
      (gaussEnergy a n r f +
        ENNReal.ofReal (m * transCst a₀ a₁ * √n) * weightedVariation (fun _ => 1) f) := sorry

end CS
