/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Chart.Main
import CountingStatistics.Edge.Main

/-!
# Theorem 1.2 with the hypotheses of the paper

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, Theorem 1.2, p. 7.
Blueprint: `blueprint/M19_EdgeKernel.md` and `blueprint/M20_ExteriorChart.md`.

The hypothesis "simply connected with smooth boundary" is here that the boundary of the droplet is
a closed simple `C²` curve with the droplet on its inner side (`CS.IsEdgeParam`). The exterior
conformal map does not appear in the statements: that it extends beyond the boundary is proved in
`CS.exists_isExteriorChart`.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped ENNReal Topology Real ComplexConjugate

namespace CS

/-- For a potential as in the paper, a `C²` boundary of the droplet is the same as an exterior
conformal map that extends beyond the unit circle. -/
theorem smoothEdgePotential_iff {Q : ℂ → ℝ} {ν : ℂ → ℂ} :
    SmoothEdgePotential Q ν ↔ ∃ (ψ : ℂ → ℂ) (ρ₀ : ℝ), EdgePotential Q ν ψ ρ₀ := by
  constructor
  · intro h
    obtain ⟨γ, L, hγ⟩ := h.boundary
    have hS : IsCompact (droplet Q) :=
      isCompact_droplet h.contDiff.continuous.lowerSemicontinuous h.growth
    obtain ⟨ψ, ρ₀, hψ⟩ := exists_isExteriorChart h.contDiff h.growth h.analytic
      (fun z hz => h.qLap_pos z (hS.isClosed.frontier_subset hz)) hγ
    exact ⟨ψ, ρ₀, h.contDiff, h.growth, h.analytic, h.qLap_pos, h.predroplet_eq, hψ⟩
  · rintro ⟨ψ, ρ₀, h⟩
    exact ⟨h.contDiff, h.growth, h.analytic, h.qLap_pos, h.predroplet_eq,
      h.chart.exists_isEdgeParam⟩

/-- The Ginibre potential `|z|²` satisfies the conditions of Theorem 1.2. -/
theorem smoothEdgePotential_ginibre : SmoothEdgePotential ginibreQ id :=
  smoothEdgePotential_iff.2 ⟨id, 1 / 2, edgePotential_ginibre⟩

/-- **The microscopic limit of the kernel** at the points of the boundary of the droplet, in
absolute value: the leading term of Lemma 1.3 (p. 8) for `z₀ = w₀`, with no rate and no
uniformity. -/
theorem SmoothEdgePotential.tendsto_norm_corrKernel_edge {Q : ℂ → ℝ} {ν : ℂ → ℂ}
    (h : SmoothEdgePotential Q ν) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    {z₀ : ℂ} (hz₀ : z₀ ∈ frontier (droplet Q)) (ξ η : ℂ) :
    Tendsto (fun n : ℕ => ‖corrKernel Q n (p n) (edgePointC Q ν n z₀ ξ)
      (edgePointC Q ν n z₀ η)‖ / (n * qLap Q z₀)) atTop
      (𝓝 (1 / 2 * Real.exp (-‖ξ - η‖ ^ 2 / 2) * ‖erfc ((ξ + conj η) / (√2 : ℂ))‖)) := by
  obtain ⟨ψ, ρ₀, h'⟩ := smoothEdgePotential_iff.1 h
  exact h'.tendsto_norm_corrKernel_edge hp hz₀ ξ η

variable {Q : ℂ → ℝ} {ν : ℂ → ℂ}

/-- **Theorem 1.2** (p. 7, corrected: the limit has the arc length of `∂S_Q`), with the hypotheses
of the paper on `Q` and its droplet, for dilations `δ_n → δ₀`. -/
theorem theorem12_uniform (h : SmoothEdgePotential Q ν) {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q (droplet Q) ν n (δ n))) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  obtain ⟨ψ, ρ₀, h'⟩ := smoothEdgePotential_iff.1 h
  exact theorem12_droplet_uniform h' hδ

/-- **Theorem 1.2** (p. 7, corrected: the limit has the arc length of `∂S_Q`), with the hypotheses
of the paper on `Q` and its droplet ("strictly subharmonic" is read as `ΔQ > 0`, "smooth" as `C²`):
`n^{-1/2} Var N_{A_n(δ)} → f(δ) / (2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`. -/
theorem theorem12 (h : SmoothEdgePotential Q ν) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q (droplet Q) ν n δ)) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1])) :=
  theorem12_uniform h tendsto_const_nhds

/-- **Theorem 1.2** (p. 7, corrected), with the hypotheses of the paper on `Q` and its droplet,
uniformly for `δ` in compact sets. -/
theorem theorem12_tendstoUniformlyOn (h : SmoothEdgePotential Q ν) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) =>
        (numberVariance Q n (edgeDilation Q (droplet Q) ν n δ)).toReal / √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1]).toReal) atTop K := by
  obtain ⟨ψ, ρ₀, h'⟩ := smoothEdgePotential_iff.1 h
  exact theorem12_droplet_tendstoUniformlyOn h' hK

end CS
