/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Existence
import CountingStatistics.Equilibrium.LogKernel
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic

/-!
# Uniqueness of the minimizer and a sufficient condition for minimality (module M16, part 4)

* Uniqueness (`CS.eq_of_isMinOn_weightedEnergy`, `CS.existsUnique_isMinOn_weightedEnergy`): the
  planar version of Tau Ceti's `BetaGas/EquilibriumUniqueness.lean`.  Two minimizers `μ ≠ ν` of
  finite energy, both integrating `Q`, would give the midpoint `ρ = (μ + ν)/2` a strictly smaller
  energy, by the strict concavity of `ρ ↦ ∬ log |z - w| dρ dρ`
  (`CS.strictConcaveOn_integral_log_norm_sub_prod`) and the linearity of `ρ ↦ ∫ Q dρ`.
* Sufficiency (`CS.isMinOn_weightedEnergy_of_le_potential`): if `μ` has finite energy and, for a
  constant `F`, `Q - 2 p_μ ≥ F` everywhere and `Q - 2 p_μ ≤ F` `μ`-almost everywhere, where
  `p_μ(z) = ∫ log |z - w| dμ(w)` is Tau Ceti's `MeasureTheory.Measure.logarithmicPotential`
  (so that `-p_μ` is the paper's `U_μ`, p. 11), then `μ` minimizes `I_Q`.  This is the energy
  identity `I_Q(ν) - I_Q(μ) = E(ν - μ) + ∫ (Q - 2 p_μ) d(ν - μ)` with `E(ν - μ) ≥ 0`
  (`CS.integral_log_norm_sub_add_le`).  It is used for the Ginibre potential
  (`Equilibrium/Ginibre.lean`).
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace CS

/-! ## Uniqueness -/

/-- **Uniqueness of the minimizer.** If the kernel of `Q` has a real floor, two minimizers of
finite energy under which `Q` is integrable are equal. -/
theorem eq_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) {μ ν : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) (hν : IsMinOn (weightedEnergy Q) univ ν)
    (hfin : weightedEnergy Q μ ≠ ⊤) (hQμ : Integrable Q μ.toMeasure)
    (hQν : Integrable Q ν.toMeasure) : μ = ν := by
  sorry

/-- **Existence and uniqueness of the equilibrium measure** (Saff–Totik, Thm I.1.3, with
`Q_ST = Q / 2`).  For a lower semicontinuous `Q` with the growth condition (2), the energy `I_Q`
has exactly one minimizer among the probability measures on `ℂ`. -/
theorem existsUnique_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃! μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ := by
  sorry

/-! ## A sufficient condition for minimality -/

/-- The logarithmic potential of `μ` integrated against `ν` is the pair logarithm against
`ν ⊗ μ` (Fubini). -/
theorem integral_logarithmicPotential {μ ν : Measure ℂ} [SFinite μ] [SFinite ν]
    (h : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ)) :
    ∫ z, μ.logarithmicPotential z ∂ν = ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂ν.prod μ := by
  sorry

theorem integrable_logarithmicPotential {μ ν : Measure ℂ} [SFinite μ]
    (h : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ)) :
    Integrable μ.logarithmicPotential ν := by
  sorry

/-- **The energy inequality behind the Frostman criterion.** Let `Q` be lower semicontinuous
with the growth condition (2), and `μ` of finite energy with `F ≤ Q - 2 p_μ` everywhere and
`Q - 2 p_μ ≤ F` `μ`-almost everywhere (`p_μ = μ.logarithmicPotential`, the paper's `-U_μ`).
Then `I_Q(μ) ≤ I_Q(ν)` for every probability measure `ν`. -/
theorem weightedEnergy_le_of_le_potential {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμ : weightedEnergy Q μ ≠ ⊤) {F : ℝ}
    (hge : ∀ z, F ≤ Q z - 2 * (μ : Measure ℂ).logarithmicPotential z)
    (hle : ∀ᵐ z ∂(μ : Measure ℂ), Q z - 2 * (μ : Measure ℂ).logarithmicPotential z ≤ F)
    (ν : ProbabilityMeasure ℂ) :
    weightedEnergy Q μ ≤ weightedEnergy Q ν := by
  sorry

/-- **Sufficient condition for minimality** (the converse half of Frostman's theorem, cf.
Saff–Totik, Ch. I.3): under the hypotheses of `CS.weightedEnergy_le_of_le_potential`, `μ`
minimizes the energy. -/
theorem isMinOn_weightedEnergy_of_le_potential {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμ : weightedEnergy Q μ ≠ ⊤) {F : ℝ}
    (hge : ∀ z, F ≤ Q z - 2 * (μ : Measure ℂ).logarithmicPotential z)
    (hle : ∀ᵐ z ∂(μ : Measure ℂ), Q z - 2 * (μ : Measure ℂ).logarithmicPotential z ≤ F) :
    IsMinOn (weightedEnergy Q) univ μ :=
  isMinOn_iff.mpr fun ν _ => weightedEnergy_le_of_le_potential hQ hgrowth hμ hge hle ν

end CS
