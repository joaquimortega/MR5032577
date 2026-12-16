/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Curve

/-!
# The corrected Lemma 1.4 with the Szegő kernel (optional bridge)

`blueprint/M12_EdgeTheorem.md` §8. The corrected Lemma 1.4 of the paper (p. 9; NOTEBOOK N-07)
bounds `n^{-1/2} |𝒦_n(z, w)|` by `C_Q |𝒮(z, w)| (e^{-q(0)} + ∫_0^∞ t e^{-q})`, with the Szegő
kernel `𝒮(z, w) = (2π)⁻¹ √φ'(z) conj √φ'(w) / (φ(z) conj φ(w) - 1)` evaluated at the points
`z, w` off the boundary (`φ` continued analytically across `∂S`). `EdgeSzegoBound` states it
literally (for real `ξ, η`, and away from the singular set `φ(z) conj φ(w) = 1`, where Lean's
`x / 0 = 0` would make it false). The "second fact" of the proof of Lemma 6.3 (p. 33),
`|φ(z) conj φ(w) - 1| ≳ |φ(z₀) conj φ(w₀) - 1|` when the latter is `≥ A √(log n / n)`, turns it
into the base-point form `EdgeOffDiagonalBound` used by `theorem12_corrected`
(`edgeOffDiagonalBound_of_szego`); it needs `φ` holomorphic on a neighbourhood of `∂S`.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- The modulus of the Szegő kernel of `∂S` (p. 9):
`|𝒮(z, w)| = |φ'(z)|^{1/2} |φ'(w)|^{1/2} / (2π |φ(z) conj φ(w) - 1|)`. -/
noncomputable def szegoNorm (φ : ℂ → ℂ) (z w : ℂ) : ℝ :=
  √‖deriv φ z‖ * √‖deriv φ w‖ / (2 * π * ‖φ z * conj (φ w) - 1‖)

/-- **The corrected Lemma 1.4** (p. 9; NOTEBOOK N-07), literally, for real `ξ, η`:
`n^{-1/2} |𝒦_n(z, w)| ≤ C |𝒮(z, w)| (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)`, uniformly for
`z₀, w₀ ∈ ∂S` and `ξ, η = O(√(log n))`, at the points where `φ(z) conj φ(w) ≠ 1`. -/
def EdgeSzegoBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S, ∀ ξ η : ℝ,
    |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
      φ (edgePoint Q ν n z₀ ξ) * conj (φ (edgePoint Q ν n w₀ η)) ≠ 1 →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / √n ≤
          C * szegoNorm φ (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η) *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀)))
              ξ η

/-- `φ'(γ s) ν(γ s) = τ'(s) φ(γ s)`: the outward normal is mapped to the outward radial
direction (used in the second fact, p. 33). -/
theorem IsBoundaryAngle.deriv_mul_normal (hφ : IsBoundaryAngle φ γ L τ)
    (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    deriv φ (γ s) * ν (γ s) = ((deriv τ s : ℝ) : ℂ) * φ (γ s) := by
  sorry

/-- Taylor bound for `φ` near `∂S`: `|φ(z₀ + h) - φ(z₀) - φ'(z₀) h| ≤ C |h|²` and `|φ'| ≤ C` for
`z₀ ∈ ∂S`, `|h| ≤ r`. -/
theorem exists_taylor_bound_of_differentiableOn (hγ : IsEdgeParam S ν γ L) {V : Set ℂ}
    (hV : IsOpen V) (hSV : frontier S ⊆ V) (hφV : DifferentiableOn ℂ φ V) :
    ∃ r C : ℝ, 0 < r ∧ ∀ z₀ ∈ frontier S, ∀ h : ℂ, ‖h‖ ≤ r →
      ‖φ (z₀ + h) - φ z₀ - deriv φ z₀ * h‖ ≤ C * ‖h‖ ^ 2 ∧ ‖deriv φ (z₀ + h)‖ ≤ C := by
  sorry

/-- `|u t - 1| ≥ √t |u - 1|` for `|u| = 1`, `t ≥ 0`. -/
theorem norm_mul_ofReal_sub_one_ge {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    √t * ‖u - 1‖ ≤ ‖u * t - 1‖ := by
  sorry

/-- **The second fact** of the proof of Lemma 6.3 (p. 33): for `|ξ|, |η| ≤ B √(log n)` and
`|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)`, `|φ(z) conj φ(w) - 1| ≥ ¼ |φ(z₀) conj φ(w₀) - 1|`. -/
theorem norm_mul_conj_sub_one_ge (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V) (hφV : DifferentiableOn ℂ φ V)
    {A B : ℝ} (hA : 0 < A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
      A * √(Real.log n / n) ≤ ‖φ z₀ * conj (φ w₀) - 1‖ → ∀ ξ η : ℝ,
        |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
          ‖φ z₀ * conj (φ w₀) - 1‖ / 4 ≤
            ‖φ (edgePoint Q ν n z₀ ξ) * conj (φ (edgePoint Q ν n w₀ η)) - 1‖ := by
  sorry

/-- The literal corrected Lemma 1.4 implies its base-point form on the range of Lemma 6.3. -/
theorem edgeOffDiagonalBound_of_szego (hS : EdgeGeometry Q S ν γ L)
    (hφ : IsBoundaryAngle φ γ L τ) {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V)
    (hφV : DifferentiableOn ℂ φ V) (h : EdgeSzegoBound Q S ν φ K) :
    EdgeOffDiagonalBound Q S ν φ K := by
  sorry

end CS
