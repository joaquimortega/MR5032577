/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Near
import CountingStatistics.EdgeTheorem.Profile

/-!
# Lemma 6.3 (corrected): the region `d(z₀, w₀) > √(log n / n)`

`blueprint/M12_EdgeTheorem.md` §7. With the corrected Lemma 1.4 (NOTEBOOK N-07, N-18) in the
form `EdgeOffDiagonalBound`, the integrand of `Ĩ_n` is at most
`C |e^{i(τ s - τ s')} - 1|⁻² (e^{-q(0)} + ∫_0^∞ t e^{-q})²`; the `(ξ, η)`-integral of the second
factor is bounded (`lintegral_edgeDecay_sq_le`), and
`|e^{i(τ s - τ s')} - 1| ≥ (2/π) max(√(log n/n), m|s - s'|)` on the region (the threshold
`√(log n / n)` of NOTEBOOK N-10), whose `s'`-integral is `≤ 4π²/(4 m √(log n/n))`. Hence
`n^{-1/2} Ĩ_n(s) = O(1/√(log n))`, uniformly in `s` and in `δ'` on compact sets. The exact value
`2π cot(r/2)` of the integral of p. 33 (`lemma63_integral`) is not needed.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- `∫_ℝ max(r, m|x|)⁻² dx = 4/(m r)`; we only need `≤`. -/
theorem lintegral_inv_max_sq_le {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (s : ℝ) :
    ∫⁻ s' : ℝ, ENNReal.ofReal ((max r (m * |s - s'|))⁻¹ ^ 2) ≤ ENNReal.ofReal (4 / (m * r)) := by
  sorry

/-- On the region of `Ĩ_n` (and in the window `|s - s'| ≤ L/2`):
`|φ(γ s) conj φ(γ s') - 1| ≥ (2/π) max(r, m |s - s'|)` when `r ≤ m L / 2`. -/
theorem norm_exp_sub_one_ge_max (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) {r : ℝ} (hrL : r ≤ m * L / 2) {s s' : ℝ}
    (hs' : s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r) :
    2 / π * max r (m * |s - s'|) ≤ ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖ := by
  sorry

/-- The corrected Lemma 1.4 in the coordinates of Section 6, on the region of `Ĩ_n`:
`edgeIntegrand ≤ C max(r_n, m|s - s'|)⁻² edgeDecay(g(s), g(s'), ξ, η)²`, with
`g(s) = τ'(s) / (2√ΔQ(γ s)) ∈ [g₀, G]`. -/
theorem edgeIntegrand_le_far (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) {m : ℝ} (hm : 0 < m) (hτm : ∀ s, m ≤ deriv τ s)
    (B : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s s' : ℝ,
      s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s (√(Real.log n / n)) →
      ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
        edgeIntegrand Q ν γ K n s ξ s' η ≤
          ENNReal.ofReal (C * (max (√(Real.log n / n)) (m * |s - s'|))⁻¹ ^ 2 *
            edgeDecay (deriv τ s / (2 * √(qLap Q (γ s))))
              (deriv τ s' / (2 * √(qLap Q (γ s')))) ξ η ^ 2) := by
  sorry

/-- **Lemma 6.3** (p. 32–33, corrected: Lemma 1.4 in its corrected form and the threshold
`√(log n / n)`; NOTEBOOK N-07, N-10, N-18): `n^{-1/2} Ĩ_n(s) = O(1/√(log n))`, uniformly in `s`
and in `|δ'| ≤ D`. -/
theorem lemma63 (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) (E D : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s δ' : ℝ, |δ'| ≤ D →
      (ENNReal.ofReal √n)⁻¹ *
          edgeFar Q ν γ L K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s ≤
        ENNReal.ofReal (C / √(Real.log n)) := by
  sorry

end CS
