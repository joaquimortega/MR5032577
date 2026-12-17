/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Printed
import CountingStatistics.GinibreEdge.Variance
import CountingStatistics.GinibreEdge.Asymptotics
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Theorem 1.2 (corrected) for the dilated Ginibre ensembles (module M13)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 6–7.

For `Q_R(z) = |z|²/R²` the droplet is the closed disc `S_Q = D̄(0, R)`, the outward normal is
`ν(z) = z/R`, and `A_n(δ)` is a concentric disc of radius `R(1 + δ/√(2n))`
(`CS.edgeDilation_dilatedGinibre`). By rotation invariance the Gram matrix of the counting
statistic is diagonal, so `Var N_{A_n(δ)} = Σ_{j<n} G_j(x_n)(1 - G_j(x_n))` with the Poisson
distribution function `G_j` at `x_n = n(1 + δ/√(2n))²`
(`CS.numberVariance_edgeDilation_dilatedGinibre`); a normal approximation of `G_j` and a Riemann
sum give `n^{-1/2} Var N_{A_n(δ)} → f(δ)/√π` uniformly for `δ` in compact sets
(`CS.tendstoUniformlyOn_edgeSum`), and `f(δ)/(2π√π) ∫_{|z|=R} √ΔQ dℋ¹ = f(δ)/√π`
(`CS.lintegral_sphere_sqrt_qLap_dilatedGinibre`; NOTEBOOK N-08: arc length, not the harmonic
measure).

## Main results

* `CS.theorem12_ginibre` (pinned): Theorem 1.2 (corrected) for `Q_R`.
* `CS.theorem12_ginibre_uniform`: the same, uniformly for `δ` in compact sets (as claimed on
  p. 7), with the target written as `f(δ)/√π`.
* `CS.theorem12_ginibre_uniform_arcLength`: the same, with the target written as
  `f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`, as in Theorem 1.2.

See `blueprint/M13_GinibreEdge.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- The right side of Theorem 1.2 for `Q_R`: `∫_{|z|=R} √ΔQ_R dℋ¹ = R⁻¹ ℋ¹(∂D(0,R)) = 2π`. -/
theorem lintegral_sphere_sqrt_qLap_dilatedGinibre {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1] =
      ENNReal.ofReal (2 * π) := by
  simp_rw [qLap_dilatedGinibre, one_div, Real.sqrt_inv, Real.sqrt_sq hR.le]
  rw [setLIntegral_const, ← Measure.euclideanHausdorffMeasure_one,
    Complex.euclideanHausdorffMeasure_sphere, ← ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
  congr 1
  field_simp

/-- **Theorem 1.2, corrected** (p. 7; NOTEBOOK N-08), for the dilated Ginibre ensemble
`Q_R(z) = |z|²/R²`: `n^{-1/2} Var N_{A_n(δ)} → f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`.

Here the droplet is `S_Q = D̄(0, R)` (the equilibrium measure is `ΔQ_R dA = R⁻² dA`, of mass 1
on it), `∂S_Q = sphere 0 R = frontier (closedBall 0 R)`, and `ν(z) = z/R` is the outward normal.
The right side equals `f(δ)/√π` (`CS.lintegral_sphere_sqrt_qLap_dilatedGinibre`). -/
theorem theorem12_ginibre {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
          (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1])) := by
  have hrhs : ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
      ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1] =
        ENNReal.ofReal (edgeProfile δ / √π) := by
    rw [lintegral_sphere_sqrt_qLap_dilatedGinibre hR,
      ← ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ 2 * π)]
    congr 1
    field_simp
  rw [hrhs]
  have hδ : δ ∈ Icc (-|δ|) |δ| := ⟨neg_abs_le δ, le_abs_self δ⟩
  refine (ENNReal.tendsto_ofReal ((tendstoUniformlyOn_edgeSum |δ|).tendsto_at hδ)).congr' ?_
  filter_upwards [eventually_one_add_div_sqrt_pos |δ|] with n hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn.1))
  rw [numberVariance_edgeDilation_dilatedGinibre hR hn.1 (hn.2 δ hδ).le,
    ← ENNReal.ofReal_inv_of_pos hsn, ← ENNReal.ofReal_mul (inv_nonneg.2 hsn.le), inv_mul_eq_div]

/-- **Theorem 1.2, corrected, uniformly for `δ` in compact sets** (as claimed on p. 7), for the
dilated Ginibre ensemble: `n^{-1/2} Var N_{A_n(δ)} → f(δ)/√π` uniformly on compact `K ⊆ ℝ`. -/
theorem theorem12_ginibre_uniform {R : ℝ} (hR : 0 < R) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => (numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
        (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ)).toReal /
          √n)
      (fun δ => edgeProfile δ / √π) atTop K := by
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hD
  refine ((tendstoUniformlyOn_edgeSum D).mono hD).congr ?_
  filter_upwards [eventually_one_add_div_sqrt_pos D] with n hn δ hδ
  have hδ' := hn.2 δ (hD hδ)
  simp only
  rw [numberVariance_edgeDilation_dilatedGinibre hR hn.1 hδ'.le,
    ENNReal.toReal_ofReal (edgeSum_nonneg (by positivity) n)]

/-- **Theorem 1.2, corrected, uniformly for `δ` in compact sets**, with the right side written as
in Theorem 1.2: `f(δ)/(2π√π) ∫_{|z|=R} √ΔQ dℋ¹` (equal to `f(δ)/√π` by
`CS.lintegral_sphere_sqrt_qLap_dilatedGinibre`). -/
theorem theorem12_ginibre_uniform_arcLength {R : ℝ} (hR : 0 < R) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => (numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
        (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ)).toReal /
          √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z)
          ∂μH[1]).toReal) atTop K := by
  have e : (fun δ : ℝ => edgeProfile δ / (2 * π * √π) *
      (∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z)
        ∂μH[1]).toReal) = fun δ => edgeProfile δ / √π := by
    funext δ
    rw [lintegral_sphere_sqrt_qLap_dilatedGinibre hR,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π)]
    field_simp
  rw [e]
  exact theorem12_ginibre_uniform hR hK

end CS
