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
  by_contra hne
  have hfin' : weightedEnergy Q ν ≠ ⊤ := ne_top_of_le_ne_top hfin (hν (mem_univ μ))
  have := nullSingletonClass_of_weightedEnergy_ne_top hfin
  have := nullSingletonClass_of_weightedEnergy_ne_top hfin'
  have hμμ := integrable_log_norm_sub_of_weightedEnergy_ne_top ha hQμ hfin
  have hνν := integrable_log_norm_sub_of_weightedEnergy_ne_top ha hQν hfin'
  have hEμ := weightedEnergy_eq_integral_sub μ hQμ hμμ
    (ae_fst_ne_snd_of_weightedEnergy_ne_top hfin)
  have hEν := weightedEnergy_eq_integral_sub ν hQν hνν
    (ae_fst_ne_snd_of_weightedEnergy_ne_top hfin')
  rw [ProbabilityMeasure.toMeasure_prod] at hμμ hνν hEμ hEν
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure ℂ,
      ρ.toMeasure = (2⁻¹ : ℝ≥0) • μ.toMeasure + (2⁻¹ : ℝ≥0) • ν.toMeasure := by
    refine ⟨⟨_, ⟨?_⟩⟩, rfl⟩
    simp [ENNReal.coe_inv, ENNReal.inv_two_add_inv_two]
  have hQρ : Integrable Q ρ.toMeasure := by
    rw [hρ]
    exact hQμ.smul_measure_nnreal.add_measure hQν.smul_measure_nnreal
  have hρρ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ρ.prod ρ).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_prod, hρ]
    exact integrable_log_norm_sub_smul_add_smul_prod hμμ hνν
      (integrable_log_norm_sub_prod hμμ hνν) _ _
  have : NullSingletonClass ρ.toMeasure := by
    rw [hρ]
    infer_instance
  have hEρ := weightedEnergy_eq_integral_sub ρ hQρ hρρ
    (ProbabilityMeasure.ae_fst_ne_snd_prod _ _)
  rw [ProbabilityMeasure.toMeasure_prod, hρ,
    integral_add_measure hQμ.smul_measure_nnreal hQν.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hEρ
  have hlt := (strictConcaveOn_integral_log_norm_sub_prod 1).2
    ⟨inferInstance, inferInstance, measure_univ, hμμ⟩
    ⟨inferInstance, inferInstance, measure_univ, hνν⟩
    (fun h => hne (ProbabilityMeasure.toMeasure_injective h))
    (show (0 : ℝ≥0) < 2⁻¹ by norm_num) (show (0 : ℝ≥0) < 2⁻¹ by norm_num) (by norm_num)
  have h₁ : weightedEnergy Q μ ≤ weightedEnergy Q ρ := hμ (mem_univ ρ)
  have h₂ : weightedEnergy Q μ ≤ weightedEnergy Q ν := hμ (mem_univ ν)
  have h₃ : weightedEnergy Q ν ≤ weightedEnergy Q μ := hν (mem_univ μ)
  rw [hEμ, hEρ, EReal.coe_le_coe_iff] at h₁
  rw [hEμ, hEν, EReal.coe_le_coe_iff] at h₂ h₃
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat] at h₁ hlt
  linarith

/-- **Existence and uniqueness of the equilibrium measure** (Saff–Totik, Thm I.1.3, with
`Q_ST = Q / 2`).  For a lower semicontinuous `Q` with the growth condition (2), the energy `I_Q`
has exactly one minimizer among the probability measures on `ℂ`. -/
theorem existsUnique_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃! μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ := by
  have hconf := tendsto_energyConfinement hgrowth
  obtain ⟨b, hb⟩ := bddBelow_range_energyConfinement hQ hconf
  have hb' (x : ℂ) : b ≤ energyConfinement Q x := hb (mem_range_self x)
  obtain ⟨μ, hμ, hfin⟩ := exists_isMinOn_weightedEnergy hQ hconf
  refine ⟨μ, hμ, fun ν hν => ?_⟩
  have hfin' : weightedEnergy Q ν ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (hν (mem_univ μ))
  exact (eq_of_isMinOn_weightedEnergy (coe_two_mul_le_weightedEnergyKernel hb') hμ hν
    hfin.ne (integrable_of_weightedEnergy_ne_top hQ.measurable hgrowth hb' hfin.ne)
    (integrable_of_weightedEnergy_ne_top hQ.measurable hgrowth hb' hfin')).symm

/-! ## A sufficient condition for minimality -/

/-- The logarithmic potential of `μ` integrated against `ν` is the pair logarithm against
`ν ⊗ μ` (Fubini). -/
theorem integral_logarithmicPotential {μ ν : Measure ℂ} [SFinite μ] [SFinite ν]
    (h : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ)) :
    ∫ z, μ.logarithmicPotential z ∂ν = ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂ν.prod μ := by
  simp only [Measure.logarithmicPotential_def]
  exact (integral_prod _ h).symm

theorem integrable_logarithmicPotential {μ ν : Measure ℂ} [SFinite μ]
    (h : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ)) :
    Integrable μ.logarithmicPotential ν :=
  h.integral_prod_left

/-- **The real-number core of the energy inequality**: with `F ≤ Q - 2 p_μ` everywhere and
`Q - 2 p_μ ≤ F` `μ`-almost everywhere, `∫ Q dμ - L(μ, μ) ≤ ∫ Q dν - L(ν, ν)`, where
`L(α, β) = ∬ log |z - w| dα dβ`; the proof uses conditional positive definiteness. -/
theorem integral_sub_le_of_le_potential {μ ν : Measure ℂ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] {Q : ℂ → ℝ}
    (hQμ : Integrable Q μ) (hQν : Integrable Q ν)
    (hμμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hνν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) {F : ℝ}
    (hge : ∀ z, F ≤ Q z - 2 * μ.logarithmicPotential z)
    (hle : ∀ᵐ z ∂μ, Q z - 2 * μ.logarithmicPotential z ≤ F) :
    (∫ x, Q x ∂μ) - ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ ≤
      (∫ x, Q x ∂ν) - ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν := by
  have hμν := integrable_log_norm_sub_prod hμμ hνν
  have hνμ := integrable_log_norm_sub_prod_swap_iff.2 hμν
  have hpd := integral_log_norm_sub_add_le (μ := μ) (ν := ν) (by simp) hμμ hνν
  have hpν := integrable_logarithmicPotential hνμ
  have hpμ := integrable_logarithmicPotential hμμ
  have e₁ : ∫ z, μ.logarithmicPotential z ∂ν = ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂μ.prod ν := by
    rw [integral_logarithmicPotential hνμ, integral_log_norm_sub_prod_swap]
  have e₂ : ∫ z, μ.logarithmicPotential z ∂μ = ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂μ.prod μ :=
    integral_logarithmicPotential hμμ
  have h₁ : F ≤ (∫ x, Q x ∂ν) - 2 * ∫ z, μ.logarithmicPotential z ∂ν := by
    have hint : Integrable (fun z => Q z - 2 * μ.logarithmicPotential z) ν :=
      hQν.sub (hpν.const_mul 2)
    have := integral_mono (integrable_const F) hint hge
    rwa [integral_const, integral_sub hQν (hpν.const_mul 2), integral_const_mul,
      probReal_univ, one_smul] at this
  have h₂ : (∫ x, Q x ∂μ) - 2 * ∫ z, μ.logarithmicPotential z ∂μ ≤ F := by
    have hint : Integrable (fun z => Q z - 2 * μ.logarithmicPotential z) μ :=
      hQμ.sub (hpμ.const_mul 2)
    have := integral_mono_ae hint (integrable_const F) hle
    rwa [integral_const, integral_sub hQμ (hpμ.const_mul 2), integral_const_mul,
      probReal_univ, one_smul] at this
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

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
  by_cases hν : weightedEnergy Q ν = ⊤
  · rw [hν]; exact le_top
  obtain ⟨b, hb⟩ := exists_le_energyConfinement hQ hgrowth
  have ha := coe_two_mul_le_weightedEnergyKernel hb
  have := nullSingletonClass_of_weightedEnergy_ne_top hμ
  have := nullSingletonClass_of_weightedEnergy_ne_top hν
  have hQμ := integrable_of_weightedEnergy_ne_top hQ.measurable hgrowth hb hμ
  have hQν := integrable_of_weightedEnergy_ne_top hQ.measurable hgrowth hb hν
  have hμμ := integrable_log_norm_sub_of_weightedEnergy_ne_top ha hQμ hμ
  have hνν := integrable_log_norm_sub_of_weightedEnergy_ne_top ha hQν hν
  rw [weightedEnergy_eq_integral_sub μ hQμ hμμ (ae_fst_ne_snd_of_weightedEnergy_ne_top hμ),
    weightedEnergy_eq_integral_sub ν hQν hνν (ae_fst_ne_snd_of_weightedEnergy_ne_top hν),
    EReal.coe_le_coe_iff]
  rw [ProbabilityMeasure.toMeasure_prod] at hμμ hνν ⊢
  exact integral_sub_le_of_le_potential hQμ hQν hμμ hνν hge hle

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
