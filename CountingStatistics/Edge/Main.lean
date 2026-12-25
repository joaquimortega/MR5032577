/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem
import CountingStatistics.Edge.Decay
import CountingStatistics.Edge.Geometry
import CountingStatistics.Edge.Kernel
import CountingStatistics.Edge.Limit
import CountingStatistics.Final

/-!
# Theorem 1.2 for general potentials

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, Theorem 1.2, p. 7.
Blueprint: `blueprint/M19_EdgeKernel.md`.

The theorem is proved here with conditions on `Q` and on its droplet only (`CS.EdgePotential`): no
hypothesis on the correlation kernel is left.  In `CountingStatistics/Edge/Chart/Theorem12.lean` the
conformal map is replaced by the hypothesis of the paper, a smooth boundary (`CS.theorem12`).
It is the corrected form of the theorem: the printed one has the harmonic measure of `∂S_Q` in the
limit, the correct limit has the arc length (see NOTEBOOK.md, and `CS.theorem12_corrected` for the
version conditional on the asymptotics of the kernel in Lemmas 1.3 and 1.4 of the paper).

The proof does not go through Lemmas 1.3 and 1.4. It uses two weaker facts on the kernel: the
microscopic limit at the points of `∂S` (`CS.EdgePotential.tendsto_norm_corrKernel_edge`) and the
decay in `L²` inside the droplet (`CS.exists_setIntegral_norm_sq_corrKernel_le`).
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped ENNReal Topology Real

namespace CS

variable {Q : ℂ → ℝ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ}

theorem EdgePotential.isCompact_droplet (h : EdgePotential Q ν ψ ρ₀) : IsCompact (droplet Q) :=
  CS.isCompact_droplet h.contDiff.continuous.lowerSemicontinuous h.growth

/-- **Theorem 1.2** (p. 7, corrected: the limit has the arc length of `∂S_Q`), for a potential `Q`
as in the paper, with conditions only on `Q` and its droplet, for dilations `δ_n → δ₀`. -/
theorem theorem12_droplet_uniform (h : EdgePotential Q ν ψ ρ₀) {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q (droplet Q) ν n (δ n))) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  obtain ⟨γ, L, hS⟩ := h.exists_edgeGeometry
  have hp : ∀ n, IsOrthonormalPolys Q n (orthoPolys Q n) := fun n =>
    isOrthonormalPolys_orthoPolys h.contDiff.continuous h.growth n
  exact tendsto_numberVariance_edgeDilation h.contDiff h.isCompact_droplet hS hp
    (fun z₀ hz₀ ξ η => h.tendsto_norm_corrKernel_edge hp hz₀ ξ η)
    (exists_setIntegral_norm_sq_corrKernel_le h.contDiff h.growth h.isCompact_droplet
      h.predroplet_eq.ge h.qLap_pos hp) hδ

/-- **Theorem 1.2** (p. 7, corrected: the limit has the arc length of `∂S_Q`), for a potential `Q`
as in the paper, with conditions only on `Q` and its droplet:
`n^{-1/2} Var N_{A_n(δ)} → f(δ) / (2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`. -/
theorem theorem12_droplet (h : EdgePotential Q ν ψ ρ₀) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q (droplet Q) ν n δ)) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1])) :=
  theorem12_droplet_uniform h tendsto_const_nhds

/-- **Theorem 1.2** (p. 7, corrected), uniformly for `δ` in compact sets. -/
theorem theorem12_droplet_tendstoUniformlyOn (h : EdgePotential Q ν ψ ρ₀) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) =>
        (numberVariance Q n (edgeDilation Q (droplet Q) ν n δ)).toReal / √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1]).toReal) atTop K := by
  obtain ⟨γ, L, hS⟩ := h.exists_edgeGeometry
  have hI := (hS.lintegral_frontier_lt_top).ne
  refine tendstoUniformlyOn_of_tendsto_comp
    ((continuous_edgeProfile.div_const _).mul continuous_const) (fun δ δ₀ hδ => ?_) hK
  have h := theorem12_droplet_uniform h hδ
  have hfin : ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
      ∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1] ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI
  convert (ENNReal.tendsto_toReal hfin).comp h using 1
  · funext n
    simp only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    ring
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (edgeProfile_nonneg δ₀)
      (by positivity))]
    rfl

end CS
