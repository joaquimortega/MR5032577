/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Near
import CountingStatistics.EdgeTheorem.Profile

/-!
# Lemma 6.1 (corrected): the region `d(z₀, w₀) ≤ √(log n / n)`

`blueprint/M12_EdgeTheorem.md` §6. In the region of `I_n` the corrected Lemma 1.3 replaces
`|𝒦_n|² / (n √(ΔQ(z₀)ΔQ(w₀)))` by `n √(ΔQ(z₀)ΔQ(w₀)) (P + e)²`, `|e| ≤ C log³ n / √n`
(NOTEBOOK N-17), and the substitution `θ = √(nΔQ(z₀)) (τ(s) - τ(s'))/τ'(s)` (which is
`√(nΔQ(z₀))` times the arc length from `w₀` to `z₀` up to `1 + o(1)`, NOTEBOOK N-08) turns the
`s'`-integral into `(nΔQ(z₀))^{-1/2} ∫_{|θ| ≤ c√(log n)} … dθ`, `c = √ΔQ(γ s)/τ'(s)`:

`n^{-1/2} I_n(s) = (√ΔQ(γ s) / 4) · edgeTriple(c √(log n), ε_n, δ') + o(1)`,

uniformly in `s` and in `δ'` on compact sets. The additive error of Lemma 1.3 is handled
pointwise (`P ≤ 1`), without the Cauchy–Schwarz step of p. 31.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- The corrected Lemma 1.3 in the coordinates of Section 6: for `s'` in the region of `I_n`,
`|K_n(z, w)| / (n √(ΔQ(γ s) ΔQ(γ s'))) = P(ξ, η, θ) + O(log³ n / √n)` with
`θ = √(n ΔQ(γ s)) (τ(s) - τ(s')) / τ'(s)`. -/
theorem lemma13_coord (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) {m : ℝ} (hm : 0 < m) (hτm : ∀ s, m ≤ deriv τ s)
    (B : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s s' : ℝ, |τ s - τ s'| ≤ √(Real.log n / n) →
      ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
        |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
              (n * √(qLap Q (γ s) * qLap Q (γ s')))
            - edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤
          C * Real.log n ^ 3 / √n := by
  sorry

/-- Pointwise two-sided bound for the integrand of `I_n`:
`n√(aa') (P² - 2E) ≤ edgeIntegrand ≤ n√(aa') (P² + 2E + E²)` when `|‖K‖/(n√(aa')) - P| ≤ E`. -/
theorem edgeIntegrand_mem_of_abs_sub_le (hS : EdgeGeometry Q S ν γ L) {n : ℕ} (hn : 0 < n)
    {s ξ s' η P E : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hE : 0 ≤ E)
    (h : |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
        (n * √(qLap Q (γ s) * qLap Q (γ s'))) - P| ≤ E) :
    ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 - 2 * E)) ≤
        edgeIntegrand Q ν γ K n s ξ s' η ∧
      edgeIntegrand Q ν γ K n s ξ s' η ≤
        ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 + 2 * E + E ^ 2)) := by
  sorry

/-- The substitution `θ = √(nΔQ(γ s)) (τ(s) - τ(s'))/τ'(s)` on `angleNear τ s r`
(one-dimensional change of variables): for every `H ≥ 0`, with `T = √(nΔQ(γ s)) r / τ'(s)`,
`∫_{[-T, T]} H = ∫_{angleNear} √(nΔQ(γ s)) τ'(s')/τ'(s) · H(θ(s')) ds'`. -/
theorem lintegral_angleNear_subst (hφ : IsBoundaryAngle φ γ L τ) {s r b : ℝ} (hb : 0 < b)
    (H : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Icc (-(b * r / deriv τ s)) (b * r / deriv τ s), H θ =
      ∫⁻ s' in angleNear τ s r,
        ENNReal.ofReal (b * deriv τ s' / deriv τ s) * H (b * (τ s - τ s') / deriv τ s) := by
  sorry

/-- **Lemma 6.1** (p. 30, corrected: arc length, additive error; NOTEBOOK N-08, N-17), in the
normalised form: uniformly in `s` and in `|δ'| ≤ D`,
`n^{-1/2} I_n(s) = (√ΔQ(γ s)/4) · edgeTriple(c(s) √(log n), ε_n, δ') + o(1)`, with
`ε_n = E √(log n)` and `c(s) = √ΔQ(γ s) / τ'(s) = √ΔQ(z₀)/|φ'(z₀)|`. -/
theorem lemma61 (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) {E : ℝ} (hE : 0 < E) (D : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s δ' : ℝ, |δ'| ≤ D →
      (ENNReal.ofReal √n)⁻¹ *
            edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s ≤
          ENNReal.ofReal (√(qLap Q (γ s)) / 4) *
              edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' +
            ENNReal.ofReal e ∧
        ENNReal.ofReal (√(qLap Q (γ s)) / 4) *
            edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' ≤
          (ENNReal.ofReal √n)⁻¹ *
              edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s +
            ENNReal.ofReal e := by
  sorry

end CS
