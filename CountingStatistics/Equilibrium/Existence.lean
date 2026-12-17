/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Energy
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Probability.ConditionalProbability

/-!
# Existence and compact support of energy minimizers (module M16, part 3)

The planar version of Tau Ceti's `TauCeti.Probability.exists_isMinOn_logarithmicEnergy`
(`BetaGas/LogarithmicEnergy.lean`) and of `BetaGas/MinimizerSupport.lean`.

* A finite-energy competitor: the normalised Lebesgue measure on a set
  `closedBall 0 1 ∩ {|Q| ≤ n}` of positive area (`CS.exists_weightedEnergy_lt_top`).
* Existence: the energy is weakly lower semicontinuous with compact sublevel sets
  (`CS.isCompact_sublevel_weightedEnergy`), so it attains its minimum
  (`CS.exists_isMinOn_weightedEnergy`).
* Compact support: a minimizer `μ` satisfies `f(z) + b ≤ I_Q(μ)` for `μ`-a.e. `z`, `f` the
  confinement term and `b` a floor of it (comparison of `μ` with its conditioning on a sublevel
  set of `f`); hence its support lies in a closed sublevel set of `f`, which is compact
  (`CS.isCompact_support_of_isMinOn_weightedEnergy`).
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace CS

/-! ## A finite-energy competitor -/

/-- The pair logarithm is integrable on `closedBall 0 r × closedBall 0 r` for Lebesgue measure. -/
theorem integrable_log_norm_sub_restrict_closedBall_prod (r : ℝ) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((volume.restrict (closedBall (0 : ℂ) r)).prod (volume.restrict (closedBall (0 : ℂ) r))) := by
  sorry

/-- Every measurable potential admits a probability measure of finite energy. -/
theorem exists_weightedEnergy_lt_top {Q : ℂ → ℝ} (hQ : Measurable Q) :
    ∃ μ : ProbabilityMeasure ℂ, weightedEnergy Q μ < ⊤ := by
  sorry

/-- A global minimizer of the energy of a measurable potential has finite energy. -/
theorem weightedEnergy_lt_top_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    weightedEnergy Q μ < ⊤ := by
  obtain ⟨ν, hν⟩ := exists_weightedEnergy_lt_top hQ
  exact (isMinOn_iff.mp hμ ν (mem_univ ν)).trans_lt hν

/-! ## Existence -/

/-- **Existence of a minimizer.** For a lower semicontinuous potential whose confinement term
tends to infinity, the energy attains a finite minimum over all probability measures on `ℂ`. -/
theorem exists_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) :
    ∃ μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ ∧ weightedEnergy Q μ < ⊤ := by
  sorry

/-! ## Compact support -/

/-- Minimality against the conditioning `μ[|A]`: the shifted energy integral of a minimizer over
`A × A` is at least `μ(A)²` times the full shifted energy integral. -/
theorem mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) (A : Set ℂ) :
    μ.toMeasure A * μ.toMeasure A *
        ∫⁻ z, (weightedEnergyKernel Q z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure ≤
      ∫⁻ z in A ×ˢ A,
        (weightedEnergyKernel Q z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
  sorry

/-- Off the square of `A = {f ≤ M}` the kernel shifted by `2 b` is at least `M - b`. -/
theorem ofReal_mul_le_setLIntegral_compl_prod {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (μ : ProbabilityMeasure ℂ) (M : ℝ) :
    ENNReal.ofReal (M - b) * (1 - μ.toMeasure {x | energyConfinement Q x ≤ M} *
        μ.toMeasure {x | energyConfinement Q x ≤ M}) ≤
      ∫⁻ z in ({x | energyConfinement Q x ≤ M} ×ˢ {x | energyConfinement Q x ≤ M})ᶜ,
        (weightedEnergyKernel Q z - ((2 * b : ℝ) : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
  sorry

/-- A minimizer gives no mass to `{f > M}` as soon as its energy is below `M + b`. -/
theorem measure_lt_energyConfinement_eq_zero_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) {M : ℝ}
    (hM : weightedEnergy Q μ < ((M + b : ℝ) : EReal)) :
    μ.toMeasure {x | M < energyConfinement Q x} = 0 := by
  sorry

/-- **Confinement bound for minimizers**: `f(z) + b ≤ I_Q(μ)` for `μ`-almost every `z`. -/
theorem ae_coe_energyConfinement_add_le_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    ∀ᵐ x ∂μ.toMeasure, ((energyConfinement Q x + b : ℝ) : EReal) ≤ weightedEnergy Q μ := by
  sorry

/-- The support of a minimizer lies in the closed sublevel set `{f + b ≤ I_Q(μ)}`. -/
theorem support_subset_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    μ.toMeasure.support ⊆
      {x | ((energyConfinement Q x + b : ℝ) : EReal) ≤ weightedEnergy Q μ} := by
  sorry

/-- **Minimizers have compact support.** -/
theorem isCompact_support_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    IsCompact μ.toMeasure.support := by
  sorry

end CS
