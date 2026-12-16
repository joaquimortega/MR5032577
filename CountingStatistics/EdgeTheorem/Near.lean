/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Tube
import CountingStatistics.Kernel

/-!
# The near-edge part of the variance in the coordinates of Section 6

`blueprint/M12_EdgeTheorem.md` §5.

* `edgeNear K n A N = ∫_{A ∩ N} ∫_{Aᶜ ∩ N} |K_n|² dA dA`, the part of the variance (9) where both
  points lie in the near-edge region `N = S^{√2 ε_n}_{Q,n}` (`|ξ|, |η| < ε_n`).
* `edgeIntegrand`: `(nΔQ(γ s))^{-1/2} (nΔQ(γ s'))^{-1/2} |K_n(z, w)|²` with
  `z = γ s + n⃗ ξ/√(nΔQ(γ s))`, `w = γ s' + n⃗ η/√(nΔQ(γ s'))` — the integrand of `I_n` and `Ĩ_n`
  (p. 29–32) together with the Jacobian `(nΔQ)^{-1/2}` of `ρ = ξ/√(nΔQ)`.
* `edgeX` = `∫_0^L ∫_{-ε}^{δ'} ∫_0^L ∫_{δ'}^{ε} edgeIntegrand`; `edgeNear_bounds`:
  `(1 - κ_n)² edgeX ≤ π² edgeNear ≤ (1 + κ_n)² edgeX` (the curvature factor of the Jacobian,
  p. 30, `κ_n = K ε_n / √(n a₀)`).
* The split of the `s'`-integral at the angular distance `|τ(s) - τ(s')| = √(log n / n)`:
  `edgeClose` (the region of `I_n`, Lemma 6.1) and `edgeFar` (the region of `Ĩ_n`, Lemma 6.3),
  `edgeX_eq`.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- The part of the variance integral where both points lie in `N`. -/
noncomputable def edgeNear (K : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (A N : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in A ∩ N, ∫⁻ w in Aᶜ ∩ N, ‖K n z w‖ₑ ^ 2 ∂dA ∂dA

/-- The integrand of `I_n`, `Ĩ_n` in the coordinates `(s, ξ, s', η)`, including the Jacobians
`(nΔQ)^{-1/2}` of the scalings `ρ = ξ / √(nΔQ(γ s))`, `ρ' = η / √(nΔQ(γ s'))`. -/
noncomputable def edgeIntegrand (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (K : ℕ → ℂ → ℂ → ℂ)
    (n : ℕ) (s ξ s' η : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / √(n * qLap Q (γ s))) * ENNReal.ofReal (1 / √(n * qLap Q (γ s'))) *
    ‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ₑ ^ 2

/-- `∫_0^L ∫_{-ε}^{δ'} ∫_0^L ∫_{δ'}^{ε} edgeIntegrand dη ds' dξ ds`. -/
noncomputable def edgeX (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (K : ℕ → ℂ → ℂ → ℂ)
    (n : ℕ) (ε δ' : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ico 0 L, ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo δ' ε,
    edgeIntegrand Q ν γ K n s ξ s' η

/-- The parameters `s'` at angular distance `|τ(s') - τ(s)| ≤ r` from `s`, i.e.
`d(γ s, γ s') = |log(φ(γ s) conj φ(γ s'))| ≤ r` (p. 30). -/
def angleNear (τ : ℝ → ℝ) (s r : ℝ) : Set ℝ :=
  τ ⁻¹' Icc (τ s - r) (τ s + r)

/-- The region of `I_n` (Lemma 6.1): `d(z₀, w₀) ≤ r`. -/
noncomputable def edgeClose (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (K : ℕ → ℂ → ℂ → ℂ)
    (τ : ℝ → ℝ) (n : ℕ) (ε δ' r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in angleNear τ s r,
    edgeIntegrand Q ν γ K n s ξ s' η

/-- The region of `Ĩ_n` (Lemma 6.3): `d(z₀, w₀) > r`, `s'` in the window `(s - L/2, s + L/2]`. -/
noncomputable def edgeFar (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (K : ℕ → ℂ → ℂ → ℂ)
    (τ : ℝ → ℝ) (n : ℕ) (ε δ' r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
    edgeIntegrand Q ν γ K n s ξ s' η

theorem measurable_edgeIntegrand (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (n : ℕ) :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ => edgeIntegrand Q ν γ K n p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  sorry

theorem edgeIntegrand_periodic (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (s ξ η : ℝ) :
    Periodic (fun s' => edgeIntegrand Q ν γ K n s ξ s' η) L := by
  sorry

/-- `|τ(s') - τ(s)| ≤ r` forces `|s' - s| ≤ r / m`. -/
theorem abs_sub_le_of_mem_angleNear (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) {s r s' : ℝ} (hs' : s' ∈ angleNear τ s r) :
    |s' - s| ≤ r / m := by
  sorry

theorem measurableSet_angleNear (hφ : IsBoundaryAngle φ γ L τ) (s r : ℝ) :
    MeasurableSet (angleNear τ s r) :=
  measurableSet_Icc.preimage hφ.contDiff.continuous.measurable

/-- **The near part in coordinates**, with the curvature factor of the Jacobian:
`(1 - κ)² edgeX ≤ π² edgeNear ≤ (1 + κ)² edgeX`, `κ = K ε / √(n a₀)`, for `A = A_n(δ)` and
`N = S^{√2 ε}_{Q,n}`. -/
theorem edgeNear_bounds (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {Kc : ℝ}
    (hKc : ∀ s, ‖deriv (deriv γ) s‖ ≤ Kc) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε / √(n * a₀) ≤ r) (hκ : Kc * (ε / √(n * a₀)) ≤ 1) {δ : ℝ} (hδε : |δ| / √2 < ε)
    (hδr : |δ| / √(2 * n * a₀) ≤ r) :
    ENNReal.ofReal ((1 - Kc * (ε / √(n * a₀))) ^ 2) * edgeX Q ν γ L K n ε (δ / √2) ≤
        ENNReal.ofReal π ^ 2 *
          edgeNear K n (edgeDilation Q S ν n δ) (edgeTube Q S ν n (√2 * ε)) ∧
      ENNReal.ofReal π ^ 2 * edgeNear K n (edgeDilation Q S ν n δ) (edgeTube Q S ν n (√2 * ε)) ≤
        ENNReal.ofReal ((1 + Kc * (ε / √(n * a₀))) ^ 2) * edgeX Q ν γ L K n ε (δ / √2) := by
  sorry

/-- **The split of `edgeX`** into the regions of `I_n` and `Ĩ_n` (p. 30, 32; with the threshold
`√(log n / n)` on both sides, NOTEBOOK N-10). -/
theorem edgeX_eq (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) (n : ℕ) {ε δ' r : ℝ} (hr : r / m < L / 2) :
    edgeX Q ν γ L K n ε δ' =
      ∫⁻ s in Ico 0 L, (edgeClose Q ν γ K τ n ε δ' r s + edgeFar Q ν γ L K τ n ε δ' r s) := by
  sorry

end CS
