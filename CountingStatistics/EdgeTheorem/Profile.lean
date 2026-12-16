/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Defs
import CountingStatistics.EdgeIntegrals

/-!
# The one-dimensional analysis of Section 6 (Theorem 1.2, corrected)

`blueprint/M12_EdgeTheorem.md` §4.

* `edgeKernelProfile ξ η θ = ½ e^{-(ξ-η)²/2 - θ²/2} |erfc((ξ+η+iθ)/√2)|`, the main term of the
  corrected Lemma 1.3 after the substitution of Lemma 6.1; `0 ≤ · ≤ 1`, and its square is a
  quarter of the integrand of Lemma 6.2.
* `edgeTriple T ε δ`, the triple integral of Lemma 6.2 as a lower integral; it increases with
  `T`, is bounded by `edgeLimit δ = (π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt`, is Lipschitz in `δ`
  uniformly in `T, ε`, and tends to `edgeLimit δ₀` along `T = c√(log n)`, `ε_n → ∞`,
  `δ_n → δ₀` (`tendsto_edgeTriple`, from the pinned `lemma62`).
* `lintegral_edgeDecay_sq_le`: the "first fact" of the proof of Lemma 6.3 (p. 33): the square of
  the decay factor of the corrected Lemma 1.4 is integrable over `ξ < δ < η`, uniformly for
  `γ(z₀), γ(w₀)` in a compact subset of `(0, ∞)` and `δ` in a compact set.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## A sandwich lemma in `ℝ≥0∞` -/

/-- If `a_n ≤ b_n + e_n`, `b_n ≤ a_n + e_n` eventually, `b_n → B` and `e_n → 0`, then
`a_n → B`. -/
theorem tendsto_of_le_add_of_le_add {a b e : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hb : Tendsto b atTop (𝓝 B))
    (he : Tendsto e atTop (𝓝 0)) (h₁ : ∀ᶠ n in atTop, a n ≤ b n + e n)
    (h₂ : ∀ᶠ n in atTop, b n ≤ a n + e n) : Tendsto a atTop (𝓝 B) := by
  sorry

/-! ## The main term of Lemma 1.3 -/

/-- `P(ξ, η, θ) = ½ e^{-(ξ-η)²/2 - θ²/2} |erfc((ξ + η + iθ)/√2)|`. -/
noncomputable def edgeKernelProfile (ξ η θ : ℝ) : ℝ :=
  1 / 2 * Real.exp (-(ξ - η) ^ 2 / 2 - θ ^ 2 / 2) * ‖erfc ((ξ + η + θ * I) / √2)‖

/-- The main term of `EdgeKernelAsymptotics` with `𝓛 / |φ'(z₀)| = i θ / √(n ΔQ(z₀))` is
`edgeKernelProfile ξ η θ`. -/
theorem edgeKernelProfile_eq (ξ η θ : ℝ) :
    1 / 2 * Real.exp (-‖((ξ - η : ℝ) : ℂ) + (θ : ℂ) * I‖ ^ 2 / 2) *
        ‖erfc (((ξ + η) / √2 : ℝ) + (θ : ℂ) * I / (√2 : ℂ))‖ = edgeKernelProfile ξ η θ := by
  sorry

theorem edgeKernelProfile_nonneg (ξ η θ : ℝ) : 0 ≤ edgeKernelProfile ξ η θ := by
  unfold edgeKernelProfile; positivity

/-- `P ≤ 1`, from `|erfc ζ| ≤ e^{(Im ζ)²} erfc(Re ζ) ≤ 2 e^{(Im ζ)²}` (`norm_erfc_le`). -/
theorem edgeKernelProfile_le_one (ξ η θ : ℝ) : edgeKernelProfile ξ η θ ≤ 1 := by
  sorry

/-- `P² = ¼ e^{-(ξ-η)² - θ²} |erfc((ξ+η+iθ)/√2)|²`. -/
theorem edgeKernelProfile_sq (ξ η θ : ℝ) :
    edgeKernelProfile ξ η θ ^ 2 =
      1 / 4 * (Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) := by
  sorry

theorem continuous_edgeKernelProfile :
    Continuous fun p : ℝ × ℝ × ℝ => edgeKernelProfile p.1 p.2.1 p.2.2 := by
  sorry

/-! ## The triple integral of Lemma 6.2 -/

/-- The integrand of Lemma 6.2, `e^{-(ξ-η)² - θ²} |erfc((ξ+η+iθ)/√2)|²`. -/
noncomputable def edgeIntegrand62 (ξ η θ : ℝ) : ℝ :=
  Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2

/-- The triple integral of Lemma 6.2 over `ξ ∈ (-ε, δ)`, `η ∈ (δ, ε)`, `θ ∈ [-T, T]`, as a lower
integral. -/
noncomputable def edgeTriple (T ε δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioo δ ε, ∫⁻ θ in Icc (-T) T, ENNReal.ofReal (edgeIntegrand62 ξ η θ)

/-- The limit in Lemma 6.2: `(π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt`. -/
noncomputable def edgeLimit (δ : ℝ) : ℝ :=
  π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re

theorem edgeLimit_nonneg (δ : ℝ) : 0 ≤ edgeLimit δ := by
  sorry

/-- `δ ↦ edgeLimit δ` is antitone. -/
theorem edgeLimit_antitone : Antitone edgeLimit := by
  sorry

theorem edgeTriple_mono {T T' ε : ℝ} (h : T ≤ T') (δ : ℝ) :
    edgeTriple T ε δ ≤ edgeTriple T' ε δ := by
  sorry

/-- `edgeTriple T ε δ ≤ edgeLimit δ` (the full integral over `ξ < δ < η`, `θ ∈ ℝ`; by (31) and
`lintegral_edgeInner`). -/
theorem edgeTriple_le_edgeLimit (T ε δ : ℝ) : edgeTriple T ε δ ≤ ENNReal.ofReal (edgeLimit δ) := by
  sorry

/-- Lipschitz bound in `δ`, uniform in `T, ε`: moving `δ` changes the region by two strips of
width `|δ - δ'|`, on each of which the integral is at most `4π |δ - δ'|`. -/
theorem edgeTriple_le_add (T ε δ δ' : ℝ) :
    edgeTriple T ε δ ≤ edgeTriple T ε δ' + ENNReal.ofReal (8 * π * |δ - δ'|) := by
  sorry

/-- `edgeTriple` is the expression of the pinned `lemma62` (variables renamed). -/
theorem edgeTriple_eq_ofReal {T ε δ : ℝ} (hT : 0 ≤ T) (hδ : -ε ≤ δ) (hδ' : δ ≤ ε) :
    edgeTriple T ε δ = ENNReal.ofReal (∫ η in -ε..δ, ∫ ξ in δ..ε, ∫ θ in -T..T,
      Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) := by
  sorry

/-- **Lemma 6.2, sequential form** (uniformity in `δ` on compact sets, p. 7 and p. 32). -/
theorem tendsto_edgeTriple {c : ℝ} (hc : 0 < c) {ε : ℕ → ℝ} (hε : Tendsto ε atTop atTop)
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => edgeTriple (c * √(Real.log n)) (ε n) (δ n)) atTop
      (𝓝 (ENNReal.ofReal (edgeLimit δ₀))) := by
  sorry

/-! ## The decay factor of Lemma 1.4 -/

/-- Pointwise bound for the decay factor on `ξ < δ < η`: exponential decay in `δ - ξ` and
`η - δ`, uniformly for `g₁, g₂ ∈ [g₀, G]` and `|δ| ≤ D`. -/
theorem edgeDecay_sq_le {g₀ G D : ℝ} (hg₀ : 0 < g₀) :
    ∃ C c : ℝ, 0 < c ∧ ∀ g₁ g₂ : ℝ, g₀ ≤ g₁ → g₁ ≤ G → g₀ ≤ g₂ → g₂ ≤ G → ∀ δ : ℝ, |δ| ≤ D →
      ∀ ξ η : ℝ, ξ < δ → δ < η →
        edgeDecay g₁ g₂ ξ η ^ 2 ≤ C * Real.exp (-(c * (δ - ξ))) * Real.exp (-(c * (η - δ))) := by
  sorry

/-- **First fact of the proof of Lemma 6.3** (p. 33): `∫_{ξ<δ<η} (e^{-q(0)} + ∫_0^∞ t e^{-q})² ≤ C`
uniformly for `γ(z₀), γ(w₀) ∈ [g₀, G]` and `|δ| ≤ D`. -/
theorem lintegral_edgeDecay_sq_le {g₀ G D : ℝ} (hg₀ : 0 < g₀) :
    ∃ C : ℝ, ∀ g₁ g₂ : ℝ, g₀ ≤ g₁ → g₁ ≤ G → g₀ ≤ g₂ → g₂ ≤ G → ∀ δ : ℝ, |δ| ≤ D →
      ∫⁻ ξ in Iio δ, ∫⁻ η in Ioi δ, ENNReal.ofReal (edgeDecay g₁ g₂ ξ η ^ 2) ≤
        ENNReal.ofReal C := by
  sorry

end CS
