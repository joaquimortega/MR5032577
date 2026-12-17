/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Defs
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

theorem continuous_log_edist :
    Continuous (fun z : ℂ × ℂ => ENNReal.log (edist z.1 z.2)) :=
  ENNReal.continuous_log.comp continuous_edist

/-- A lower semicontinuous potential gives a lower semicontinuous kernel. -/
theorem lowerSemicontinuous_weightedEnergyKernel {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) :
    LowerSemicontinuous (weightedEnergyKernel Q) := by
  have hsum := (hQ.comp continuous_fst).add (hQ.comp continuous_snd)
  have hhalf : LowerSemicontinuous (fun z : ℂ × ℂ => (Q z.1 + Q z.2) / 2) :=
    (continuous_id.div_const 2).comp_lowerSemicontinuous hsum
      (fun _ _ h => div_le_div_of_nonneg_right h (by norm_num))
  exact (continuous_coe_real_ereal.comp_lowerSemicontinuous hhalf
    EReal.coe_strictMono.monotone).ereal_add continuous_log_edist.neg.lowerSemicontinuous

/-- A measurable potential gives a measurable kernel. -/
theorem measurable_weightedEnergyKernel {Q : ℂ → ℝ} (hQ : Measurable Q) :
    Measurable (weightedEnergyKernel Q) :=
  (((hQ.comp measurable_fst).add (hQ.comp measurable_snd)).div_const 2).coe_real_ereal.add
    continuous_log_edist.neg.measurable

/-- The confinement term `Q z / 2 - log (1 + |z|)`; the kernel dominates the sum of its values at
the two points (`CS.coe_energyConfinement_add_le_kernel`). -/
def energyConfinement (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  Q z / 2 - Real.log (1 + ‖z‖)

theorem continuous_log_one_add_norm : Continuous fun z : ℂ => Real.log (1 + ‖z‖) :=
  (continuous_const.add continuous_norm).log fun z => (by positivity : (0 : ℝ) < 1 + ‖z‖).ne'

theorem lowerSemicontinuous_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) :
    LowerSemicontinuous (energyConfinement Q) := by
  have hhalf : LowerSemicontinuous (fun x => Q x / 2) :=
    (continuous_id.div_const 2).comp_lowerSemicontinuous hQ (monotone_id.div_const (by norm_num))
  exact hhalf.add continuous_log_one_add_norm.neg.lowerSemicontinuous

theorem measurable_energyConfinement {Q : ℂ → ℝ} (hQ : Measurable Q) :
    Measurable (energyConfinement Q) :=
  (hQ.div_const 2).sub continuous_log_one_add_norm.measurable

/-- `|z - w| ≤ (1 + |z|)(1 + |w|)` gives `k_Q(z, w) ≥ f(z) + f(w)` for the confinement term `f`. -/
theorem coe_energyConfinement_add_le_kernel (Q : ℂ → ℝ) (z : ℂ × ℂ) :
    ((energyConfinement Q z.1 + energyConfinement Q z.2 : ℝ) : EReal) ≤
      weightedEnergyKernel Q z := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · simp [h]
  rw [weightedEnergyKernel_of_ne Q h, EReal.coe_le_coe_iff]
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hdist : ‖x - y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
    have hprod := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    linarith [norm_sub_le x y]
  have hlog := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr h)) hdist
  rw [Real.log_mul hx.ne' hy.ne'] at hlog
  simp only [energyConfinement]
  linarith

/-- A floor `b` of the confinement term gives the kernel floor `2 b`. -/
theorem coe_two_mul_le_weightedEnergyKernel {Q : ℂ → ℝ} {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (z : ℂ × ℂ) :
    ((2 * b : ℝ) : EReal) ≤ weightedEnergyKernel Q z := by
  refine le_trans ?_ (coe_energyConfinement_add_le_kernel Q z)
  rw [EReal.coe_le_coe_iff, two_mul]
  exact add_le_add (hb z.1) (hb z.2)

theorem eta_log_le_energyConfinement {Q : ℂ → ℝ} {η : ℝ} {z : ℂ}
    (hQ : (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (hz : 1 ≤ ‖z‖) :
    η * Real.log ‖z‖ - Real.log 2 ≤ energyConfinement Q z := by
  have hpos : 0 < ‖z‖ := by linarith
  have hlog : Real.log (1 + ‖z‖) ≤ Real.log 2 + Real.log ‖z‖ := by
    rw [← Real.log_mul two_ne_zero hpos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_pow] at hQ
  simp only [energyConfinement]
  push_cast at hQ
  linarith

/-- **Confinement from the growth condition (2).** If `(1 + η) log |z|² ≤ Q z` for `|z| ≥ R`, the
confinement term tends to `+∞` at infinity: it is `≥ η log |z| - log 2` for `|z| ≥ max R 1`. -/
theorem tendsto_energyConfinement {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    Tendsto (energyConfinement Q) (cocompact ℂ) atTop := by
  obtain ⟨η, hη, R, hR⟩ := hgrowth
  have hlow : Tendsto (fun z : ℂ => η * Real.log ‖z‖ - Real.log 2) (cocompact ℂ) atTop :=
    (((Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop).const_mul_atTop hη).atTop_add
      (tendsto_const_nhds (x := -Real.log 2))).congr fun z => by
      simp only [Function.comp_apply]; ring
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max R 1)] with z hz
  exact eta_log_le_energyConfinement (hR z ((le_max_left _ _).trans hz))
    ((le_max_right _ _).trans hz)

/-- A lower semicontinuous confinement term tending to infinity is bounded below. -/
theorem bddBelow_range_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) :
    BddBelow (range (energyConfinement Q)) := by
  obtain ⟨K, hK, hle⟩ := mem_cocompact.mp (hconf.eventually_ge_atTop (energyConfinement Q 0))
  obtain ⟨x, _, hx⟩ := LowerSemicontinuousOn.exists_isMinOn (insert_nonempty 0 K)
    (hK.insert 0) ((lowerSemicontinuous_energyConfinement hQ).lowerSemicontinuousOn _)
  refine ⟨energyConfinement Q x, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ K
  · exact hx (mem_insert_of_mem 0 hy)
  · exact (hx (mem_insert 0 K)).trans (hle hy)

/-- Under lower semicontinuity and the growth condition (2) the confinement term has a real
floor. -/
theorem exists_le_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ b : ℝ, ∀ z, b ≤ energyConfinement Q z := by
  obtain ⟨b, hb⟩ := bddBelow_range_energyConfinement hQ (tendsto_energyConfinement hgrowth)
  exact ⟨b, fun z => hb (mem_range_self z)⟩

/-! ## The energy -/

/-- When the kernel is almost surely at least `a`, the energy is the shifted lower integral. -/
theorem weightedEnergy_eq_lintegral_sub_add {Q : ℂ → ℝ} (μ : ProbabilityMeasure ℂ) {a : ℝ}
    (ha : ∀ᵐ z ∂(μ.prod μ).toMeasure, (a : EReal) ≤ weightedEnergyKernel Q z) :
    weightedEnergy Q μ =
      ((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        a := by
  refine le_antisymm (iInf_le _ a) (le_iInf fun c => ?_)
  rcases le_total c a with hca | hac
  · exact (coe_lintegral_toENNReal_sub_add_eq_of_ae_le (μ := (μ.prod μ).toMeasure) hca ha).ge
  · exact monotone_coe_lintegral_toENNReal_sub_add _ _ hac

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
  refine le_iInf fun c => ?_
  rcases le_or_gt (a : EReal) c with hca | hac
  · exact hca.trans (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _))
  · have hca : 0 ≤ (a : EReal) - c :=
      (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr hac.le
    have hint : ((a : EReal) - c).toENNReal ≤
        ∫⁻ z, (weightedEnergyKernel Q z - c).toENNReal ∂(μ.prod μ).toMeasure := by
      calc
        ((a : EReal) - c).toENNReal =
            ∫⁻ _, ((a : EReal) - c).toENNReal ∂(μ.prod μ).toMeasure := by simp
        _ ≤ _ := lintegral_mono fun z =>
          EReal.toENNReal_le_toENNReal (EReal.sub_le_sub (ha z) le_rfl)
    calc
      (a : EReal) = (((a : EReal) - c).toENNReal : EReal) + c := by
        rw [EReal.coe_toENNReal hca, EReal.sub_add_cancel]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hint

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
  have hprod : Continuous (fun μ : ProbabilityMeasure ℂ => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hint : LowerSemicontinuous
      (fun z => (weightedEnergyKernel Q z - (a : EReal)).toENNReal) := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.continuous_toENNReal.comp_lowerSemicontinuous
      ((lowerSemicontinuous_weightedEnergyKernel hQ).ereal_add lowerSemicontinuous_const)
      (fun _ _ h => EReal.toENNReal_le_toENNReal h)
  have hlin := (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hint).comp hprod
  have hfun : weightedEnergy Q = fun μ => ((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal
      ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a :=
    funext fun μ => weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ ha)
  rw [hfun]
  exact (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlin
    EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const

/-- The confinement moment above a floor `b` is controlled by the energy. -/
theorem lintegral_energyConfinement_le_weightedEnergy {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (μ : ProbabilityMeasure ℂ) :
    ((∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂μ.toMeasure : ℝ≥0∞) : EReal) +
      ((2 * b : ℝ) : EReal) ≤ weightedEnergy Q μ := by
  rw [weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ (coe_two_mul_le_weightedEnergyKernel hb))]
  have hm : Measurable (fun x => ENNReal.ofReal (energyConfinement Q x - b)) :=
    ((measurable_energyConfinement hQ).sub measurable_const).ennreal_ofReal
  rw [ProbabilityMeasure.toMeasure_prod,
    ← (measurePreserving_fst (ν := μ.toMeasure)).lintegral_comp hm]
  gcongr
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  refine lintegral_mono fun z => ?_
  rw [← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_le_toENNReal
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
  refine le_trans ?_ (coe_energyConfinement_add_le_kernel Q z)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hb z.2]

/-- **Tightness (Prokhorov).** The probability measures with confinement moment at most a finite
`B` form a weakly compact set. -/
theorem isCompact_setOf_lintegral_energyConfinement_le {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) (b : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) :
    IsCompact {μ : ProbabilityMeasure ℂ |
      ∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂(μ : Measure ℂ) ≤ B} := by
  let S := {μ : ProbabilityMeasure ℂ |
      ∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂(μ : Measure ℂ) ≤ B}
  have hclosed : IsClosed S := TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure
    (ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      ((lowerSemicontinuous_energyConfinement hQ).add lowerSemicontinuous_const)
      fun _ _ h => ENNReal.ofReal_le_ofReal h) B
  refine (isCompact_closure_of_isTightMeasureSet (S := S) ?_).of_isClosed_subset
    hclosed subset_closure
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  by_cases ht : ε = ∞
  · exact ⟨∅, isCompact_empty, by simp [ht]⟩
  let T := (B + 1) / ε
  have hTtop : T ≠ ∞ := ENNReal.div_ne_top (by simp [hB]) hε.ne'
  have hT0 : T ≠ 0 := by simp [T, ht]
  obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp (hconf.eventually_ge_atTop (b + T.toReal))
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨μ, hbound, rfl⟩
  have htail : T * μ.toMeasure Kᶜ ≤ B := by
    refine le_trans (mul_le_mul_right (measure_mono ?_) _) <| le_trans
      (mul_meas_ge_le_lintegral (((measurable_energyConfinement hQ.measurable).sub
        measurable_const).ennreal_ofReal) T) hbound
    intro x hx
    simp only [mem_ofPred_eq, Pi.sub_apply]
    rw [← ENNReal.ofReal_toReal hTtop]
    have hxK : b + T.toReal ≤ energyConfinement Q x := hK' hx
    exact ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.mpr (add_comm b T.toReal ▸ hxK))
  calc
    μ.toMeasure Kᶜ ≤ B / T := (ENNReal.le_div_iff_mul_le (.inl hT0) (.inl hTtop)).mpr
      (by simpa only [mul_comm T] using htail)
    _ ≤ ε := (ENNReal.div_le_iff hT0 hTtop).mpr (by
      dsimp only [T]
      rw [ENNReal.mul_div_cancel hε.ne' ht]
      exact le_self_add)

/-- The sublevel sets of the energy are weakly compact. -/
theorem isCompact_sublevel_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) (c : ℝ) :
    IsCompact {μ | weightedEnergy Q μ ≤ (c : EReal)} := by
  obtain ⟨b, hb⟩ := bddBelow_range_energyConfinement hQ hconf
  have hb' (x : ℂ) : b ≤ energyConfinement Q x := hb (mem_range_self x)
  have hfloor := coe_two_mul_le_weightedEnergyKernel hb'
  refine (isCompact_setOf_lintegral_energyConfinement_le hQ hconf b
    ENNReal.ofReal_ne_top (B := ENNReal.ofReal (c - 2 * b))).of_isClosed_subset
    ((lowerSemicontinuous_weightedEnergy hQ hfloor).isClosed_preimage _) fun μ hμ => ?_
  have hmoment :=
    (lintegral_energyConfinement_le_weightedEnergy hQ.measurable hb' μ).trans hμ
  simpa only [mem_ofPred_eq, EReal.toENNReal_coe, ← EReal.coe_sub, EReal.real_coe_toENNReal] using
    EReal.toENNReal_le_toENNReal ((EReal.le_sub_iff_add_le
      (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr hmoment)

/-! ## Finite energy -/

/-- A probability measure with an atom has infinite energy. -/
theorem weightedEnergy_eq_top_of_atom (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) {x : ℂ}
    (hx : μ.toMeasure {x} ≠ 0) :
    weightedEnergy Q μ = ⊤ := by
  let ν := (μ.prod μ).toMeasure
  let A : Set (ℂ × ℂ) := ({x} : Set ℂ) ×ˢ {x}
  have hA : MeasurableSet A := (measurableSet_singleton x).prod (measurableSet_singleton x)
  have hμA : ν A ≠ 0 := by
    dsimp only [ν, A]
    rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
    exact mul_ne_zero hx hx
  refine iInf_eq_top.mpr fun a => ?_
  have hint : ∫⁻ z, (weightedEnergyKernel Q z - (a : EReal)).toENNReal ∂ν = ∞ := by
    apply top_unique
    calc
      ∞ = ∫⁻ z, A.indicator (fun _ => ∞) z ∂ν := by
        rw [lintegral_indicator_const hA, ENNReal.top_mul]
        simp [hμA]
      _ ≤ _ := by
        apply lintegral_mono
        rintro ⟨p, q⟩
        by_cases hz : (p, q) ∈ A
        · obtain ⟨hp, hq⟩ := hz
          simp only [mem_singleton_iff] at hp hq
          simp [hp, hq]
        · simp [indicator_of_notMem hz]
  rw [hint, EReal.coe_ennreal_top, EReal.top_add_coe]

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
  have heq : ∀ᵐ z ∂(μ.prod μ).toMeasure, weightedEnergyKernel Q z =
      (((Q z.1 + Q z.2) / 2 - Real.log ‖z.1 - z.2‖ : ℝ) : EReal) :=
    hne.mono fun ⟨x, y⟩ h => weightedEnergyKernel_of_ne Q h
  refine ⟨heq.mono fun z hz => sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (hz ▸ ha z)), ?_⟩
  rw [weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ ha), lintegral_congr_ae (heq.mono
    fun z hz => by rw [hz, ← EReal.coe_sub, EReal.real_coe_toENNReal])]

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
  let ν := (μ.prod μ).toMeasure
  let g (z : ℂ × ℂ) : ℝ := (Q z.1 + Q z.2) / 2 - Real.log ‖z.1 - z.2‖
  have hi₁ : Integrable (fun z : ℂ × ℂ => Q z.1) ν := by
    simpa only [ν, ProbabilityMeasure.toMeasure_prod] using hQ.comp_fst μ.toMeasure
  have hi₂ : Integrable (fun z : ℂ × ℂ => Q z.2) ν := by
    simpa only [ν, ProbabilityMeasure.toMeasure_prod] using hQ.comp_snd μ.toMeasure
  have hhalf : Integrable (fun z : ℂ × ℂ => (Q z.1 + Q z.2) / 2) ν := (hi₁.add hi₂).div_const 2
  have hg : Integrable g ν := hhalf.sub hlog
  have hk : ∀ᵐ z ∂ν, weightedEnergyKernel Q z = (g z : EReal) :=
    hne.mono fun ⟨x, y⟩ h => weightedEnergyKernel_of_ne Q h
  rw [weightedEnergy, iInf_coe_lintegral_toENNReal_sub_add_eq_integral hg hk]
  congr 1
  simp only [g]
  rw [integral_sub hhalf hlog, integral_div, integral_add hi₁ hi₂]
  simp only [ν, ProbabilityMeasure.toMeasure_prod, integral_fun_fst, integral_fun_snd,
    probReal_univ, one_smul]
  ring

/-- Finite energy makes the confinement term integrable, when it has a floor. -/
theorem integrable_energyConfinement_of_weightedEnergy_ne_top {Q : ℂ → ℝ} (hQ : Measurable Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : Integrable (energyConfinement Q) μ.toMeasure := by
  have hm : Measurable fun x => ENNReal.ofReal (energyConfinement Q x - b) :=
    ((measurable_energyConfinement hQ).sub measurable_const).ennreal_ofReal
  have hfin : ∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂μ.toMeasure ≠ ∞ := by
    intro htop
    have h := lintegral_energyConfinement_le_weightedEnergy hQ hb μ
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h
    exact hμ (top_le_iff.mp h)
  refine ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).add
    (integrable_const b)).congr (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (sub_nonneg.2 (hb x))]

/-- Under the growth condition (2), `log (1 + |z|)` is bounded by an affine function of the
confinement term above its floor `b`: `log (1 + |z|) ≤ c (f(z) - b) + M` with `c > 0`. -/
theorem exists_log_one_add_norm_le {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) :
    ∃ c M : ℝ, 0 < c ∧ ∀ x, Real.log (1 + ‖x‖) ≤ c * (energyConfinement Q x - b) + M := by
  obtain ⟨η, hη, R, hR⟩ := hgrowth
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hM₁ : 0 ≤ Real.log (1 + max R 1) :=
    Real.log_nonneg (by linarith [le_max_right R 1])
  refine ⟨η⁻¹, Real.log (1 + max R 1) + Real.log 2 + |b + Real.log 2| / η, inv_pos.mpr hη,
    fun x => ?_⟩
  have hq : 0 ≤ η⁻¹ * (energyConfinement Q x - b) :=
    mul_nonneg (inv_nonneg.mpr hη.le) (sub_nonneg.mpr (hb x))
  have habs : 0 ≤ |b + Real.log 2| / η := div_nonneg (abs_nonneg _) hη.le
  by_cases hx : max R 1 ≤ ‖x‖
  · have h1 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hf := eta_log_le_energyConfinement (hR x ((le_max_left _ _).trans hx)) h1
    have hlog : Real.log (1 + ‖x‖) ≤ Real.log 2 + Real.log ‖x‖ := by
      rw [← Real.log_mul two_ne_zero (by linarith : (0 : ℝ) < ‖x‖).ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have hlx : Real.log ‖x‖ ≤ (energyConfinement Q x + Real.log 2) / η := by
      rw [le_div_iff₀ hη]; linarith
    have hsplit : (energyConfinement Q x + Real.log 2) / η =
        η⁻¹ * (energyConfinement Q x - b) + (b + Real.log 2) / η := by
      field_simp; ring
    have hbl : (b + Real.log 2) / η ≤ |b + Real.log 2| / η :=
      div_le_div_of_nonneg_right (le_abs_self _) hη.le
    linarith
  · have := Real.log_le_log (by positivity)
      (add_le_add_right (lt_of_not_ge hx).le 1 : 1 + ‖x‖ ≤ 1 + max R 1)
    linarith

/-- **Integrability of the potential.** Under the growth condition (2), every probability
measure of finite energy integrates `Q`. -/
theorem integrable_of_weightedEnergy_ne_top {Q : ℂ → ℝ} (hQ : Measurable Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : Integrable Q μ.toMeasure := by
  have hconf := integrable_energyConfinement_of_weightedEnergy_ne_top hQ hb hμ
  obtain ⟨c, M, -, hbound⟩ := exists_log_one_add_norm_le hgrowth hb
  have hlog : Integrable (fun x : ℂ => Real.log (1 + ‖x‖)) μ.toMeasure := by
    refine (((hconf.sub (integrable_const b)).const_mul c).add (integrable_const M)).mono'
      continuous_log_one_add_norm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg x]))]
    exact hbound x
  refine ((hconf.add hlog).const_mul 2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, energyConfinement]
  ring

/-- A measure of finite energy integrating `Q` has an integrable pair logarithm. -/
theorem integrable_log_norm_sub_of_weightedEnergy_ne_top {Q : ℂ → ℝ} {μ : ProbabilityMeasure ℂ}
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) (hQ : Integrable Q μ.toMeasure)
    (hμ : weightedEnergy Q μ ≠ ⊤) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ).toMeasure := by
  obtain ⟨hnonneg, hE⟩ := ae_nonneg_and_weightedEnergy_eq_lintegral_ofReal_add μ ha
    (ae_fst_ne_snd_of_weightedEnergy_ne_top hμ)
  rw [ProbabilityMeasure.toMeasure_prod] at hnonneg hE ⊢
  have hhalf : Integrable (fun z : ℂ × ℂ => (Q z.1 + Q z.2) / 2)
      (μ.toMeasure.prod μ.toMeasure) :=
    ((hQ.comp_fst μ.toMeasure).add (hQ.comp_snd μ.toMeasure)).div_const 2
  have hshift : Integrable (fun z : ℂ × ℂ => (Q z.1 + Q z.2) / 2 - Real.log ‖z.1 - z.2‖ - a)
      (μ.toMeasure.prod μ.toMeasure) := by
    refine ⟨(hhalf.aestronglyMeasurable.sub (by fun_prop : Measurable fun z : ℂ × ℂ =>
      Real.log ‖z.1 - z.2‖).aestronglyMeasurable).sub aestronglyMeasurable_const, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, lt_top_iff_ne_top]
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hE
    exact hμ hE
  refine (hhalf.sub (hshift.add (integrable_const a))).congr (Eventually.of_forall fun z => ?_)
  simp

/-- For a lower semicontinuous `Q` and a compactly supported `μ` of infinite unweighted
logarithmic energy, the weighted energy is infinite too (`Q` is bounded below on the support). -/
theorem weightedEnergy_eq_top_of_logarithmicEnergy_eq_top {Q : ℂ → ℝ}
    (hQ : LowerSemicontinuous Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsCompact (μ : Measure ℂ).support)
    (htop : μ.logarithmicEnergy = ⊤) : weightedEnergy Q μ = ⊤ := by
  obtain ⟨x₀, -, hx₀⟩ := LowerSemicontinuousOn.exists_isMinOn
    (Measure.nonempty_support (μ := (μ : Measure ℂ)) (IsProbabilityMeasure.ne_zero _)) hμ
    (hQ.lowerSemicontinuousOn _)
  have hKae : ∀ᵐ x ∂(μ : Measure ℂ), x ∈ (μ : Measure ℂ).support :=
    Measure.measure_compl_support
  have hpair : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ∈ (μ : Measure ℂ).support ∧
      z.2 ∈ (μ : Measure ℂ).support := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae hKae).and
      (Measure.quasiMeasurePreserving_snd.ae hKae)
  refine iInf_eq_top.mpr fun a => ?_
  have h1 : ∫⁻ z, (-ENNReal.log (edist z.1 z.2) - ((a - Q x₀ : ℝ) : EReal)).toENNReal
      ∂(μ.prod μ).toMeasure = ∞ := by
    by_contra hne
    rw [MeasureTheory.ProbabilityMeasure.logarithmicEnergy_def] at htop
    have := iInf_eq_top.mp htop (a - Q x₀)
    exact (EReal.add_lt_top (EReal.coe_ennreal_eq_top_iff.not.mpr hne)
      (EReal.coe_ne_top _)).ne this
  have h2 : ∫⁻ z, (-ENNReal.log (edist z.1 z.2) - ((a - Q x₀ : ℝ) : EReal)).toENNReal
      ∂(μ.prod μ).toMeasure ≤
      ∫⁻ z, (weightedEnergyKernel Q z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
    refine lintegral_mono_ae (hpair.mono fun z ⟨h₁, h₂⟩ => ?_)
    obtain ⟨x, y⟩ := z
    by_cases h : x = y
    · subst h
      simp only [edist_self, ENNReal.log_zero, EReal.neg_bot, weightedEnergyKernel_diag,
        EReal.top_sub_coe, le_refl]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    simp only at h₁ h₂
    rw [weightedEnergyKernel_of_ne Q h, edist_dist, dist_eq_norm,
      ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have e₁ : Q x₀ ≤ Q x := hx₀ h₁
    have e₂ : Q x₀ ≤ Q y := hx₀ h₂
    linarith
  rw [h1] at h2
  rw [top_le_iff.mp h2, EReal.coe_ennreal_top, EReal.top_add_coe]

/-- **Compatibility with the unweighted energy of Tau Ceti.** For a continuous `Q` and a
compactly supported `μ`, `I_Q(μ) = ∬ log (1 / |z - w|) dμ dμ + ∫ Q dμ` with the first term
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy μ` (in `(-∞, ∞]`): the energy of p. 11. -/
theorem weightedEnergy_eq_logarithmicEnergy_add {Q : ℂ → ℝ} (hQ : Continuous Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsCompact (μ : Measure ℂ).support) :
    weightedEnergy Q μ = μ.logarithmicEnergy + ((∫ z, Q z ∂(μ : Measure ℂ) : ℝ) : EReal) := by
  by_cases htop : μ.logarithmicEnergy = ⊤
  · rw [weightedEnergy_eq_top_of_logarithmicEnergy_eq_top hQ.lowerSemicontinuous hμ htop, htop,
      EReal.top_add_coe]
  have hKae : ∀ᵐ x ∂μ.toMeasure, x ∈ (μ : Measure ℂ).support := Measure.measure_compl_support
  have : NullSingletonClass μ.toMeasure :=
    ProbabilityMeasure.nullSingletonClass_of_logarithmicEnergy_ne_top μ htop
  obtain ⟨C, hC⟩ := hμ.exists_bound_of_continuousOn hQ.continuousOn
  have hQint : Integrable Q μ.toMeasure :=
    (integrable_const C).mono' hQ.aestronglyMeasurable (hKae.mono fun x hx => hC x hx)
  have hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ).toMeasure := by
    simpa only [dist_eq_norm] using
      ProbabilityMeasure.integrable_log_dist_of_logarithmicEnergy_ne_top μ hμ.isBounded hKae htop
  have hne := ProbabilityMeasure.ae_fst_ne_snd_prod μ μ
  rw [weightedEnergy_eq_integral_sub μ hQint hlog hne,
    ProbabilityMeasure.logarithmicEnergy_eq_integral μ
      (by simpa only [dist_eq_norm] using hlog)
      (hne.mono fun z hz => by simpa [dist_eq_norm, sub_eq_zero] using hz),
    ← EReal.coe_add]
  congr 1
  simp only [dist_eq_norm, integral_neg]
  ring

end CS
