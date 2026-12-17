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
  let ν : Measure ℂ := volume.restrict (closedBall (0 : ℂ) r)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let g := (closedBall (0 : ℂ) (2 * r)).indicator (fun x : ℂ => Real.log ‖x‖)
  have hgOn : IntegrableOn (fun x : ℂ => Real.log ‖x‖) (closedBall (0 : ℂ) (2 * r)) volume :=
    (TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)).integrableOn_isCompact
      (isCompact_closedBall 0 (2 * r))
  have hg : Integrable g volume := hgOn.integrable_indicator measurableSet_closedBall
  have hprod : Integrable (fun z : ℂ × ℂ => g z.2) (ν.prod volume) := hg.comp_snd ν
  have hsub : Integrable (fun z : ℂ × ℂ => g (z.1 - z.2)) (volume.prod ν) :=
    ((measurePreserving_prod_sub_swap volume ν).integrable_comp hprod.aestronglyMeasurable).mpr
      hprod
  refine (hsub.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_closedBall)]
    with z hz
  obtain ⟨hx, hy⟩ := hz
  have hz' : z.1 - z.2 ∈ closedBall (0 : ℂ) (2 * r) := by
    rw [mem_closedBall, dist_zero_right] at hx hy ⊢
    calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  simp only [g, Set.indicator_of_mem hz']

/-- Every measurable potential admits a probability measure of finite energy. -/
theorem exists_weightedEnergy_lt_top {Q : ℂ → ℝ} (hQ : Measurable Q) :
    ∃ μ : ProbabilityMeasure ℂ, weightedEnergy Q μ < ⊤ := by
  have hcover : ⋃ n : ℕ, {y | |Q y| ≤ n} = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr ⟨⌈|Q y|⌉₊, Nat.le_ceil |Q y|⟩
  obtain ⟨n, hvol⟩ : ∃ n : ℕ, volume (closedBall (0 : ℂ) 1 ∩ {y | |Q y| ≤ n}) ≠ 0 := by
    by_contra! h
    have h0 := measure_iUnion_null h
    rw [← inter_iUnion, hcover, inter_univ] at h0
    have := Complex.volume_closedBall (0 : ℂ) 1
    rw [h0] at this
    simp only [ENNReal.ofReal_one, one_pow, one_mul, eq_comm (a := (0 : ℝ≥0∞)),
      ENNReal.coe_eq_zero] at this
    exact NNReal.pi_pos.ne' this
  set A := closedBall (0 : ℂ) 1 ∩ {y | |Q y| ≤ n}
  have hA : MeasurableSet A :=
    measurableSet_closedBall.inter
      (measurableSet_le (continuous_abs.measurable.comp hQ) measurable_const)
  have hAfin : volume A ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  let μ : ProbabilityMeasure ℂ := ⟨ProbabilityTheory.cond volume A,
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hvol hAfin⟩
  refine ⟨μ, ?_⟩
  have hP : (μ.prod μ).toMeasure =
      (volume A)⁻¹ • (volume A)⁻¹ • (volume.restrict A).prod (volume.restrict A) := by
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.coe_mk,
      ProbabilityTheory.cond_prod_cond]
  have hinv : (volume A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hvol
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hle : (volume.restrict A).prod (volume.restrict A) ≤
      (volume.restrict (closedBall (0 : ℂ) 1)).prod (volume.restrict (closedBall (0 : ℂ) 1)) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono inter_subset_left inter_subset_left) le_rfl
  have hQae : ∀ᵐ z ∂(volume.restrict A).prod (volume.restrict A), z ∈ A ×ˢ A ∧ z.1 ≠ z.2 := by
    refine .and ?_ (Measure.ae_fst_ne_snd_prod _ _)
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hA.prod hA)
  have hae : ∀ᵐ z ∂(μ.prod μ).toMeasure, z ∈ A ×ˢ A ∧ z.1 ≠ z.2 := by
    rw [hP]
    exact Measure.ae_smul_measure (Measure.ae_smul_measure hQae _) _
  have hint : Integrable (fun z : ℂ × ℂ => (n : ℝ) + |Real.log ‖z.1 - z.2‖|)
      (μ.prod μ).toMeasure := by
    rw [hP]
    exact ((((integrable_const _).add
      (integrable_log_norm_sub_restrict_closedBall_prod 1).abs).mono_measure
        hle).smul_measure hinv).smul_measure hinv
  refine lt_of_le_of_lt (weightedEnergy_le_lintegral_sub_add Q μ 0)
    (EReal.add_lt_top (EReal.coe_ennreal_eq_top_iff.not.mpr ?_) (EReal.coe_ne_top _))
  refine (lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top).ne
  filter_upwards [hae] with ⟨y, w⟩ ⟨⟨hy, hw⟩, hne⟩
  have hQy : Q y ≤ n := (le_abs_self _).trans hy.2
  have hQw : Q w ≤ n := (le_abs_self _).trans hw.2
  rw [weightedEnergyKernel_of_ne Q hne, ← EReal.coe_sub,
    EReal.real_coe_toENNReal]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [neg_abs_le (Real.log ‖y - w‖)]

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
  obtain ⟨μ₀, hfin⟩ := exists_weightedEnergy_lt_top hQ.measurable
  obtain ⟨a, ha, -⟩ := EReal.exists_between_coe_real hfin
  let S := {μ | weightedEnergy Q μ ≤ (a : EReal)}
  have hμ₀ : μ₀ ∈ S := ha.le
  obtain ⟨b, hb⟩ := bddBelow_range_energyConfinement hQ hconf
  have hfloor :=
    coe_two_mul_le_weightedEnergyKernel (Q := Q) (b := b) fun x => hb (mem_range_self x)
  obtain ⟨μ, hμ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨μ₀, hμ₀⟩
    (isCompact_sublevel_weightedEnergy hQ hconf a)
    ((lowerSemicontinuous_weightedEnergy hQ hfloor).lowerSemicontinuousOn S)
  refine ⟨μ, ?_, (hmin hμ₀).trans_lt hfin⟩
  intro η _
  by_cases hη : η ∈ S
  · exact hmin hη
  · have hn : ¬ weightedEnergy Q η ≤ (a : EReal) := hη
    exact hμ.trans (le_of_not_ge hn)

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
  set p := μ.toMeasure A
  set g : ℂ × ℂ → ℝ≥0∞ := fun z => (weightedEnergyKernel Q z - (a : EReal)).toENNReal
  rcases eq_or_ne p 0 with hp0 | hp0
  · simp [hp0]
  let ν : ProbabilityMeasure ℂ := ⟨μ.toMeasure[|A], cond_isProbabilityMeasure hp0⟩
  have hle : ∫⁻ z, g z ∂(μ.prod μ).toMeasure ≤ ∫⁻ z, g z ∂(ν.prod ν).toMeasure := by
    have h := isMinOn_iff.mp hμ ν (mem_univ ν)
    rw [weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ ha),
      weightedEnergy_eq_lintegral_sub_add ν (ae_of_all _ ha)] at h
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp
      ((EReal.addLECancellable_coe _).add_le_add_iff_right.mp h)
  have hprod : (ν.prod ν).toMeasure = p⁻¹ • p⁻¹ • (μ.prod μ).toMeasure.restrict (A ×ˢ A) := by
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.coe_mk, cond_prod_cond, Measure.prod_restrict]
  rw [hprod, lintegral_smul_measure, lintegral_smul_measure] at hle
  calc p * p * ∫⁻ z, g z ∂(μ.prod μ).toMeasure
      ≤ p * p * (p⁻¹ * (p⁻¹ * ∫⁻ z in A ×ˢ A, g z ∂(μ.prod μ).toMeasure)) := by
        gcongr
        simpa only [smul_eq_mul] using hle
    _ = (p * p⁻¹) * ((p * p⁻¹) * ∫⁻ z in A ×ˢ A, g z ∂(μ.prod μ).toMeasure) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hp0 (measure_ne_top _ _), one_mul, one_mul]

/-- Off the square of `A = {f ≤ M}` the kernel shifted by `2 b` is at least `M - b`. -/
theorem ofReal_mul_le_setLIntegral_compl_prod {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (μ : ProbabilityMeasure ℂ) (M : ℝ) :
    ENNReal.ofReal (M - b) * (1 - μ.toMeasure {x | energyConfinement Q x ≤ M} *
        μ.toMeasure {x | energyConfinement Q x ≤ M}) ≤
      ∫⁻ z in ({x | energyConfinement Q x ≤ M} ×ˢ {x | energyConfinement Q x ≤ M})ᶜ,
        (weightedEnergyKernel Q z - ((2 * b : ℝ) : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
  set A := {x | energyConfinement Q x ≤ M}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_energyConfinement hQ) measurable_const
  have hmeas : (μ.prod μ).toMeasure (A ×ˢ A)ᶜ = 1 - μ.toMeasure A * μ.toMeasure A := by
    rw [prob_compl_eq_one_sub (hA.prod hA), ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
  rw [← hmeas, ← setLIntegral_const]
  refine setLIntegral_mono' (hA.prod hA).compl fun ⟨x, y⟩ hz => ?_
  simp only [mem_compl_iff, mem_prod, A, mem_ofPred_eq, not_and_or, not_le] at hz
  rw [← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_le_toENNReal
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
  refine le_trans ?_ (coe_energyConfinement_add_le_kernel Q (x, y))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rcases hz with hx | hy
  · linarith [hb y]
  · linarith [hb x]

/-- A minimizer gives no mass to `{f > M}` as soon as its energy is below `M + b`. -/
theorem measure_lt_energyConfinement_eq_zero_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) {M : ℝ}
    (hM : weightedEnergy Q μ < ((M + b : ℝ) : EReal)) :
    μ.toMeasure {x | M < energyConfinement Q x} = 0 := by
  set A := {x | energyConfinement Q x ≤ M}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_energyConfinement hQ) measurable_const
  have hcompl : {x | M < energyConfinement Q x} = Aᶜ := by
    ext x
    simp [A]
  rw [hcompl]
  by_contra hne
  set p := μ.toMeasure A
  have hp1 : p < 1 := lt_of_le_of_ne prob_le_one fun h => hne ((prob_compl_eq_zero_iff hA).2 h)
  have ha := coe_two_mul_le_weightedEnergyKernel (Q := Q) hb
  set g : ℂ × ℂ → ℝ≥0∞ :=
    fun z => (weightedEnergyKernel Q z - ((2 * b : ℝ) : EReal)).toENNReal
  set I := ∫⁻ z, g z ∂(μ.prod μ).toMeasure
  have hIm : ENNReal.ofReal (M - b) ≤ I := by
    by_contra! hlt
    have hpp : p * p ≤ 1 := mul_le_one prob_le_one prob_le_one
    have hq : 1 - p * p ≠ 0 :=
      (tsub_pos_of_lt ((mul_le_of_le_one_right' prob_le_one).trans_lt hp1)).ne'
    have h1 : I = p * p * I + I * (1 - p * p) := by
      rw [mul_comm I, ← add_mul, add_tsub_cancel_of_le hpp, one_mul]
    have h2 : I * (1 - p * p) < ENNReal.ofReal (M - b) * (1 - p * p) :=
      ENNReal.mul_lt_mul_left hq (ENNReal.sub_ne_top ENNReal.one_ne_top) hlt
    have h3 : p * p * I + ENNReal.ofReal (M - b) * (1 - p * p) ≤ I :=
      (add_le_add (mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn ha hμ A)
        (ofReal_mul_le_setLIntegral_compl_prod hQ hb μ M)).trans
        (lintegral_add_compl g (hA.prod hA)).le
    have hptop : p ≠ ⊤ := measure_ne_top _ _
    have h4 := ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hptop hptop) hlt.ne_top) h2
    rw [← h1] at h4
    exact (h4.trans_le h3).false
  apply hM.not_ge
  rw [weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ ha)]
  calc ((M + b : ℝ) : EReal) = ((M - b : ℝ) : EReal) + ((2 * b : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
    _ ≤ (ENNReal.ofReal (M - b) : EReal) + ((2 * b : ℝ) : EReal) := by
        gcongr
        rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]
        exact le_max_left _ _
    _ ≤ (I : EReal) + ((2 * b : ℝ) : EReal) := by
        gcongr
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hIm

/-- **Confinement bound for minimizers**: `f(z) + b ≤ I_Q(μ)` for `μ`-almost every `z`. -/
theorem ae_coe_energyConfinement_add_le_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    ∀ᵐ x ∂μ.toMeasure, ((energyConfinement Q x + b : ℝ) : EReal) ≤ weightedEnergy Q μ := by
  by_cases htop : weightedEnergy Q μ = ⊤
  · exact .of_forall fun _ => htop ▸ le_top
  set c := (weightedEnergy Q μ).toReal
  have hc : (c : EReal) = weightedEnergy Q μ :=
    EReal.coe_toReal htop (weightedEnergy_ne_bot (coe_two_mul_le_weightedEnergyKernel hb) μ)
  have hle : ∀ᵐ x ∂μ.toMeasure, energyConfinement Q x ≤ c - b := by
    refine eventually_le_const_iff_forall_gt_eventually_lt_const.mpr fun d hd => ?_
    have hM : weightedEnergy Q μ < (((c - b + d) / 2 + b : ℝ) : EReal) := by
      rw [← hc, EReal.coe_lt_coe_iff]
      linarith
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (measure_lt_energyConfinement_eq_zero_of_isMinOn hQ hb hμ hM)] with x hx
    simp only [not_lt] at hx
    linarith
  filter_upwards [hle] with x hx
  rw [← hc, EReal.coe_le_coe_iff]
  linarith

/-- The support of a minimizer lies in the closed sublevel set `{f + b ≤ I_Q(μ)}`. -/
theorem support_subset_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    μ.toMeasure.support ⊆
      {x | ((energyConfinement Q x + b : ℝ) : EReal) ≤ weightedEnergy Q μ} := by
  have hlsc : LowerSemicontinuous fun x => ((energyConfinement Q x + b : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      ((lowerSemicontinuous_energyConfinement hQ).add lowerSemicontinuous_const)
      EReal.coe_strictMono.monotone
  exact Measure.support_subset_of_isClosed (hlsc.isClosed_preimage _)
    (ae_coe_energyConfinement_add_le_of_isMinOn hQ.measurable hb hμ)

/-- **Minimizers have compact support.** -/
theorem isCompact_support_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    IsCompact μ.toMeasure.support := by
  obtain ⟨b, hb⟩ := bddBelow_range_energyConfinement hQ hconf
  have hb' (x : ℂ) : b ≤ energyConfinement Q x := hb (mem_range_self x)
  set c := (weightedEnergy Q μ).toReal
  have hc : (c : EReal) = weightedEnergy Q μ :=
    EReal.coe_toReal (weightedEnergy_lt_top_of_isMinOn hQ.measurable hμ).ne
      (weightedEnergy_ne_bot (coe_two_mul_le_weightedEnergyKernel hb') μ)
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (hconf.eventually_gt_atTop (c - b))
  refine hK.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hK.isClosed ?_)
  filter_upwards [ae_coe_energyConfinement_add_le_of_isMinOn hQ.measurable hb' hμ] with x hx
  by_contra hxK
  have hlt : c - b < energyConfinement Q x := hKs hxK
  rw [← hc, EReal.coe_le_coe_iff] at hx
  linarith

end CS
