/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.MeasureTheory.Integral.ERealTruncation
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Capacity
import TauCeti.Topology.Instances.EReal
import TauCeti.Data.EReal.Operations

/-!
# The weighted logarithmic energy on the plane (module M16, part 1)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 11.

For a potential `Q : ℂ → ℝ` the weighted logarithmic energy of a probability measure `μ` is

`I_Q(μ) = ∬ log (1 / |z - w|) dμ(z) dμ(w) + ∫ Q dμ = ∬ k_Q(z, w) dμ(z) dμ(w)`,

with the symmetric kernel `k_Q(z, w) = (Q z + Q w) / 2 - log |z - w|` (`+∞` on the diagonal).
The kernel need not be bounded below, so, as for Tau Ceti's unweighted
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy`, the energy is the infimum over real levels
`a` of `∫⁻ (k_Q - a)⁺ d(μ ⊗ μ) + a`: the extended integral of `k_Q`, with the convention
`∞ - ∞ = +∞`.  Under the growth condition (2) the kernel is bounded below by `2 b`, `b` a floor of
the confinement term `Q z / 2 - log (1 + |z|)`, and the energy is the shifted lower integral
(`CS.weightedEnergy_eq_lintegral_sub_add`), as in Tau Ceti's real-line beta gas
(`TauCeti.Probability.logarithmicEnergy`, of which this file is the planar version).

## Main results

* `CS.weightedEnergy`: the energy `I_Q`.
* `CS.lowerSemicontinuous_weightedEnergy`: weak lower semicontinuity.
* `CS.isCompact_sublevel_weightedEnergy`: weak compactness of the sublevel sets (Prokhorov).
* `CS.weightedEnergy_eq_integral_sub`: `I_Q(μ) = ∫ Q dμ - ∬ log |z - w|` for finite energy.
* `CS.integrable_of_weightedEnergy_ne_top`: finite energy integrates `Q`.
* `CS.weightedEnergy_eq_logarithmicEnergy_add`: for compactly supported `μ` and continuous `Q`,
  `I_Q(μ) = μ.logarithmicEnergy + ∫ Q dμ` (the definition of p. 11 with Tau Ceti's energy).
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace CS

/-! ## The kernel and the confinement term -/

/-- The weighted logarithmic kernel `k_Q(z, w) = (Q z + Q w) / 2 + log (1 / |z - w|)` of the
energy `I_Q` (p. 11), as an extended real; it is `+∞` on the diagonal. -/
def weightedEnergyKernel (Q : ℂ → ℝ) (z : ℂ × ℂ) : EReal :=
  ((Q z.1 + Q z.2) / 2 : ℝ) - ENNReal.log (edist z.1 z.2)

@[simp]
theorem weightedEnergyKernel_diag (Q : ℂ → ℝ) (x : ℂ) :
    weightedEnergyKernel Q (x, x) = ⊤ := by
  simp [weightedEnergyKernel]

/-- Off the diagonal the kernel is the real number `(Q x + Q y) / 2 - log |x - y|`. -/
theorem weightedEnergyKernel_of_ne (Q : ℂ → ℝ) {x y : ℂ} (h : x ≠ y) :
    weightedEnergyKernel Q (x, y) = (((Q x + Q y) / 2 - Real.log ‖x - y‖ : ℝ) : EReal) := by
  rw [weightedEnergyKernel, edist_dist, dist_eq_norm,
    ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  exact (EReal.coe_sub _ _).symm

theorem weightedEnergyKernel_swap (Q : ℂ → ℝ) (z : ℂ × ℂ) :
    weightedEnergyKernel Q z.swap = weightedEnergyKernel Q z := by
  simp [weightedEnergyKernel, add_comm, edist_comm]

@[simp]
theorem weightedEnergyKernel_ne_bot (Q : ℂ → ℝ) (z : ℂ × ℂ) :
    weightedEnergyKernel Q z ≠ ⊥ := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · simp [h]
  · rw [weightedEnergyKernel_of_ne Q h]
    exact EReal.coe_ne_bot _

/-- A lower semicontinuous potential gives a lower semicontinuous kernel. -/
theorem lowerSemicontinuous_weightedEnergyKernel {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) :
    LowerSemicontinuous (weightedEnergyKernel Q) := by
  sorry

/-- A measurable potential gives a measurable kernel. -/
theorem measurable_weightedEnergyKernel {Q : ℂ → ℝ} (hQ : Measurable Q) :
    Measurable (weightedEnergyKernel Q) := by
  sorry

/-- The confinement term `Q z / 2 - log (1 + |z|)`; the kernel dominates the sum of its values at
the two points (`CS.coe_energyConfinement_add_le_kernel`). -/
def energyConfinement (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  Q z / 2 - Real.log (1 + ‖z‖)

theorem lowerSemicontinuous_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) :
    LowerSemicontinuous (energyConfinement Q) := by
  sorry

theorem measurable_energyConfinement {Q : ℂ → ℝ} (hQ : Measurable Q) :
    Measurable (energyConfinement Q) := by
  sorry

/-- `|z - w| ≤ (1 + |z|)(1 + |w|)` gives `k_Q(z, w) ≥ f(z) + f(w)` for the confinement term `f`. -/
theorem coe_energyConfinement_add_le_kernel (Q : ℂ → ℝ) (z : ℂ × ℂ) :
    ((energyConfinement Q z.1 + energyConfinement Q z.2 : ℝ) : EReal) ≤
      weightedEnergyKernel Q z := by
  sorry

/-- A floor `b` of the confinement term gives the kernel floor `2 b`. -/
theorem coe_two_mul_le_weightedEnergyKernel {Q : ℂ → ℝ} {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (z : ℂ × ℂ) :
    ((2 * b : ℝ) : EReal) ≤ weightedEnergyKernel Q z := by
  refine le_trans ?_ (coe_energyConfinement_add_le_kernel Q z)
  rw [EReal.coe_le_coe_iff, two_mul]
  exact add_le_add (hb z.1) (hb z.2)

/-- **Confinement from the growth condition (2).** If `(1 + η) log |z|² ≤ Q z` for `|z| ≥ R`, the
confinement term tends to `+∞` at infinity: it is `≥ η log |z| - log 2` for `|z| ≥ max R 1`. -/
theorem tendsto_energyConfinement {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    Tendsto (energyConfinement Q) (cocompact ℂ) atTop := by
  sorry

/-- A lower semicontinuous confinement term tending to infinity is bounded below. -/
theorem bddBelow_range_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) :
    BddBelow (range (energyConfinement Q)) := by
  sorry

/-- Under lower semicontinuity and the growth condition (2) the confinement term has a real
floor. -/
theorem exists_le_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ b : ℝ, ∀ z, b ≤ energyConfinement Q z := by
  obtain ⟨b, hb⟩ := bddBelow_range_energyConfinement hQ (tendsto_energyConfinement hgrowth)
  exact ⟨b, fun z => hb (mem_range_self z)⟩

/-! ## The energy -/

/-- The weighted logarithmic energy (p. 11)
`I_Q(μ) = ∬ log (1 / |z - w|) dμ(z) dμ(w) + ∫ Q dμ`, as the extended integral of the kernel
`CS.weightedEnergyKernel Q` against `μ ⊗ μ`: the infimum over real levels `a` of
`∫⁻ (k_Q - a)⁺ d(μ ⊗ μ) + a`.  This is `∫ k_Q` when `k_Q⁺` is integrable (possibly `⊥`), and `⊤`
otherwise.  Under the growth condition (2) the kernel is bounded below and the infimum is attained
at any floor (`CS.weightedEnergy_eq_lintegral_sub_add`). -/
def weightedEnergy (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) : EReal :=
  ⨅ a : ℝ, (((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) :
    EReal) + a)

/-- When the kernel is almost surely at least `a`, the energy is the shifted lower integral. -/
theorem weightedEnergy_eq_lintegral_sub_add {Q : ℂ → ℝ} (μ : ProbabilityMeasure ℂ) {a : ℝ}
    (ha : ∀ᵐ z ∂(μ.prod μ).toMeasure, (a : EReal) ≤ weightedEnergyKernel Q z) :
    weightedEnergy Q μ =
      ((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        a := by
  sorry

/-- Every level bounds the energy from above. -/
theorem weightedEnergy_le_lintegral_sub_add (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) (a : ℝ) :
    weightedEnergy Q μ ≤
      ((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        a :=
  iInf_le (fun a : ℝ => (((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal
    ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a)) a

/-- A kernel floor `a` bounds the energy from below. -/
theorem coe_le_weightedEnergy {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) (μ : ProbabilityMeasure ℂ) :
    (a : EReal) ≤ weightedEnergy Q μ := by
  sorry

/-- Under a kernel floor the energy is never `⊥`. -/
theorem weightedEnergy_ne_bot {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) (μ : ProbabilityMeasure ℂ) :
    weightedEnergy Q μ ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) (coe_le_weightedEnergy ha μ)

/-- **Lower semicontinuity.** For a lower semicontinuous `Q` whose kernel has a real floor, the
energy is weakly lower semicontinuous on the probability measures. -/
theorem lowerSemicontinuous_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) :
    LowerSemicontinuous (weightedEnergy Q) := by
  sorry

/-- The confinement moment above a floor `b` is controlled by the energy. -/
theorem lintegral_energyConfinement_le_weightedEnergy {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (μ : ProbabilityMeasure ℂ) :
    ((∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂μ.toMeasure : ℝ≥0∞) : EReal) +
      ((2 * b : ℝ) : EReal) ≤ weightedEnergy Q μ := by
  sorry

/-- **Tightness (Prokhorov).** The probability measures with confinement moment at most a finite
`B` form a weakly compact set. -/
theorem isCompact_setOf_lintegral_energyConfinement_le {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) (b : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) :
    IsCompact {μ : ProbabilityMeasure ℂ |
      ∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂(μ : Measure ℂ) ≤ B} := by
  sorry

/-- The sublevel sets of the energy are weakly compact. -/
theorem isCompact_sublevel_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) (c : ℝ) :
    IsCompact {μ | weightedEnergy Q μ ≤ (c : EReal)} := by
  sorry

/-! ## Finite energy -/

/-- A probability measure with an atom has infinite energy. -/
theorem weightedEnergy_eq_top_of_atom (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) {x : ℂ}
    (hx : μ.toMeasure {x} ≠ 0) :
    weightedEnergy Q μ = ⊤ := by
  sorry

theorem nullSingletonClass_of_weightedEnergy_ne_top {Q : ℂ → ℝ} {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : NullSingletonClass μ.toMeasure :=
  ⟨fun _ => by_contra fun hx => hμ (weightedEnergy_eq_top_of_atom Q μ hx)⟩

/-- Under a measure of finite energy the diagonal is `μ ⊗ μ`-null. -/
theorem ae_fst_ne_snd_of_weightedEnergy_ne_top {Q : ℂ → ℝ} {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := by
  have := nullSingletonClass_of_weightedEnergy_ne_top hμ
  exact ProbabilityMeasure.ae_fst_ne_snd_prod _ _

/-- Off the diagonal the kernel is the real function `(Q z + Q w)/2 - log |z - w|`; when the
diagonal is null this function is a.e. above the floor `a`, and the energy is the lower integral
of its excess over `a`, plus `a`. -/
theorem ae_nonneg_and_weightedEnergy_eq_lintegral_ofReal_add {Q : ℂ → ℝ}
    (μ : ProbabilityMeasure ℂ) {a : ℝ} (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z)
    (hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2) :
    (0 ≤ᵐ[(μ.prod μ).toMeasure]
        fun z : ℂ × ℂ => (Q z.1 + Q z.2) / 2 - Real.log ‖z.1 - z.2‖ - a) ∧
      weightedEnergy Q μ =
        ((∫⁻ z, ENNReal.ofReal ((Q z.1 + Q z.2) / 2 - Real.log ‖z.1 - z.2‖ - a)
          ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + (a : EReal) := by
  sorry

/-- With `Q` and the pair logarithm integrable and the diagonal null, the energy is the real
number `∫ Q dμ - ∬ log |z - w| dμ dμ` (no floor is needed: the kernel is then a.e. equal to an
integrable real function, `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_integral`). -/
theorem weightedEnergy_eq_integral_sub {Q : ℂ → ℝ} (μ : ProbabilityMeasure ℂ)
    (hQ : Integrable Q μ.toMeasure)
    (hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ).toMeasure)
    (hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2) :
    weightedEnergy Q μ =
      (((∫ x, Q x ∂μ.toMeasure) -
        ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂(μ.prod μ).toMeasure : ℝ) : EReal) := by
  sorry

/-- Finite energy makes the confinement term integrable, when it has a floor. -/
theorem integrable_energyConfinement_of_weightedEnergy_ne_top {Q : ℂ → ℝ} (hQ : Measurable Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : Integrable (energyConfinement Q) μ.toMeasure := by
  sorry

/-- Under the growth condition (2), `log (1 + |z|)` is bounded by an affine function of the
confinement term above its floor `b`: `log (1 + |z|) ≤ c (f(z) - b) + M` with `c > 0`. -/
theorem exists_log_one_add_norm_le {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) :
    ∃ c M : ℝ, 0 < c ∧ ∀ x, Real.log (1 + ‖x‖) ≤ c * (energyConfinement Q x - b) + M := by
  sorry

/-- **Integrability of the potential.** Under the growth condition (2), every probability
measure of finite energy integrates `Q`. -/
theorem integrable_of_weightedEnergy_ne_top {Q : ℂ → ℝ} (hQ : Measurable Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : Integrable Q μ.toMeasure := by
  sorry

/-- A measure of finite energy integrating `Q` has an integrable pair logarithm. -/
theorem integrable_log_norm_sub_of_weightedEnergy_ne_top {Q : ℂ → ℝ} {μ : ProbabilityMeasure ℂ}
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) (hQ : Integrable Q μ.toMeasure)
    (hμ : weightedEnergy Q μ ≠ ⊤) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ).toMeasure := by
  sorry

/-- For a continuous `Q` and a compactly supported `μ` of infinite unweighted logarithmic energy,
the weighted energy is infinite too (`Q` is bounded on the support). -/
theorem weightedEnergy_eq_top_of_logarithmicEnergy_eq_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsCompact (μ : Measure ℂ).support)
    (htop : μ.logarithmicEnergy = ⊤) : weightedEnergy Q μ = ⊤ := by
  sorry

/-- **Compatibility with the unweighted energy of Tau Ceti.** For a continuous `Q` and a
compactly supported `μ`, `I_Q(μ) = ∬ log (1 / |z - w|) dμ dμ + ∫ Q dμ` with the first term
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy μ` (in `(-∞, ∞]`): the energy of p. 11. -/
theorem weightedEnergy_eq_logarithmicEnergy_add {Q : ℂ → ℝ} (hQ : Continuous Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsCompact (μ : Measure ℂ).support) :
    weightedEnergy Q μ = μ.logarithmicEnergy + ((∫ z, Q z ∂(μ : Measure ℂ) : ℝ) : EReal) := by
  sorry

end CS
