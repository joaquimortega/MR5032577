/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Uniqueness

/-!
# The equilibrium measure `σ_Q` and the droplet `S_Q` (module M16, part 5)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 11.

The equilibrium measure `σ_Q` is the minimizer of the weighted energy
`I_Q(μ) = ∬ log (1 / |z - w|) dμ dμ + ∫ Q dμ` (`CS.weightedEnergy`), and the droplet is its
support `S_Q = supp σ_Q`.  For a lower semicontinuous `Q` with the growth condition (2) (the field
`CS.BulkPotential.growth`), the minimizer over all Borel probability measures exists, is unique,
has finite energy and compact support, and it is also the unique minimizer over the compactly
supported probability measures, the class of p. 11
(`CS.eq_equilibriumMeasure_of_isMinOn_compactSupport`).

The definitions are total: without a minimizer, `CS.equilibriumMeasure Q` is the junk value
`δ₀` (and `CS.droplet Q = {0}`); no theorem below uses that value.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace CS

open Classical in
/-- The equilibrium measure `σ_Q` (p. 11): the minimizer of the weighted logarithmic energy
`CS.weightedEnergy Q` over the Borel probability measures on `ℂ` (it exists and is unique under
lower semicontinuity and the growth condition (2), `CS.isMinOn_equilibriumMeasure`,
`CS.eq_equilibriumMeasure_of_isMinOn`); the Dirac mass at `0` if there is no minimizer. -/
def equilibriumMeasure (Q : ℂ → ℝ) : ProbabilityMeasure ℂ :=
  if h : ∃ μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ then h.choose
  else diracProba 0

/-- The droplet `S_Q = supp σ_Q` (pp. 3, 11): the support of the equilibrium measure.  It is
compact and nonempty (`CS.isCompact_droplet`, `CS.droplet_nonempty`); its interior is the bulk
`S̊_Q` of Theorem 1.1. -/
def droplet (Q : ℂ → ℝ) : Set ℂ :=
  (equilibriumMeasure Q : Measure ℂ).support

/-- `σ_Q` minimizes the weighted energy. -/
theorem isMinOn_equilibriumMeasure {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsMinOn (weightedEnergy Q) univ (equilibriumMeasure Q) := by
  have h : ∃ μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ :=
    (existsUnique_isMinOn_weightedEnergy hQ hgrowth).exists
  rw [equilibriumMeasure, dite_eq_left h]
  exact h.choose_spec

/-- **Uniqueness**: every minimizer of the weighted energy is `σ_Q`. -/
theorem eq_equilibriumMeasure_of_isMinOn {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    μ = equilibriumMeasure Q :=
  (existsUnique_isMinOn_weightedEnergy hQ hgrowth).unique hμ
    (isMinOn_equilibriumMeasure hQ hgrowth)

/-- The minimal energy `I_Q(σ_Q)` is finite: `< ⊤` ... -/
theorem weightedEnergy_equilibriumMeasure_lt_top {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    weightedEnergy Q (equilibriumMeasure Q) < ⊤ :=
  weightedEnergy_lt_top_of_isMinOn hQ.measurable (isMinOn_equilibriumMeasure hQ hgrowth)

/-- ... and `≠ ⊥`. -/
theorem weightedEnergy_equilibriumMeasure_ne_bot {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    weightedEnergy Q (equilibriumMeasure Q) ≠ ⊥ := by
  obtain ⟨b, hb⟩ := exists_le_energyConfinement hQ hgrowth
  exact weightedEnergy_ne_bot (coe_two_mul_le_weightedEnergyKernel hb) _

/-- The droplet is compact. -/
theorem isCompact_droplet {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsCompact (droplet Q) :=
  isCompact_support_of_isMinOn_weightedEnergy hQ (tendsto_energyConfinement hgrowth)
    (isMinOn_equilibriumMeasure hQ hgrowth)

/-- The droplet is nonempty (the support of a probability measure on `ℂ`; no hypothesis on `Q`). -/
theorem droplet_nonempty (Q : ℂ → ℝ) : (droplet Q).Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)

/-- `σ_Q` is carried by the droplet. -/
theorem equilibriumMeasure_compl_droplet (Q : ℂ → ℝ) :
    (equilibriumMeasure Q : Measure ℂ) (droplet Q)ᶜ = 0 :=
  Measure.measure_compl_support

/-- The droplet lies in a sublevel set `{Q ≤ c}` of the potential. -/
theorem exists_droplet_subset_setOf_le {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ c : ℝ, droplet Q ⊆ {z | Q z ≤ c} := by
  sorry

/-- `σ_Q` minimizes the energy over the compactly supported probability measures, the class of
p. 11, to which it belongs (`CS.isCompact_droplet`). -/
theorem isMinOn_equilibriumMeasure_compactSupport {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsMinOn (weightedEnergy Q) {μ : ProbabilityMeasure ℂ | IsCompact (μ : Measure ℂ).support}
      (equilibriumMeasure Q) :=
  (isMinOn_equilibriumMeasure hQ hgrowth).of_subset (subset_univ _)

/-- **Uniqueness in the class of p. 11**: a probability measure minimizing the energy over the
compactly supported probability measures is `σ_Q` (in particular it is compactly supported; the
hypothesis `μ ∈` the class is not needed, since `σ_Q` belongs to it). -/
theorem eq_equilibriumMeasure_of_isMinOn_compactSupport {Q : ℂ → ℝ}
    (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) {ν : ProbabilityMeasure ℂ | IsCompact (ν : Measure ℂ).support}
      μ) :
    μ = equilibriumMeasure Q := by
  refine eq_equilibriumMeasure_of_isMinOn hQ hgrowth (isMinOn_iff.mpr fun ν _ => ?_)
  exact (isMinOn_iff.mp hμ _ (isCompact_droplet hQ hgrowth)).trans
    (isMinOn_iff.mp (isMinOn_equilibriumMeasure hQ hgrowth) ν (mem_univ ν))

/-- For continuous `Q`, `I_Q(σ_Q) = ∬ log (1 / |z - w|) dσ_Q dσ_Q + ∫ Q dσ_Q`, the first term
being Tau Ceti's `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. -/
theorem weightedEnergy_equilibriumMeasure_eq_logarithmicEnergy_add {Q : ℂ → ℝ}
    (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    weightedEnergy Q (equilibriumMeasure Q) = (equilibriumMeasure Q).logarithmicEnergy +
      ((∫ z, Q z ∂(equilibriumMeasure Q : Measure ℂ) : ℝ) : EReal) :=
  weightedEnergy_eq_logarithmicEnergy_add hQ (isCompact_droplet hQ.lowerSemicontinuous hgrowth)

end CS
