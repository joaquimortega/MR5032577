/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.SubMeanUsc
import CountingStatistics.Equilibrium
import CountingStatistics.Obstacle.Ginibre

/-!
# The droplet lies in the coincidence set

Blueprint: `blueprint/M18_BulkKernel.md`, §1. The minimality of the equilibrium measure `σ` is
tested against the normalised area of a disc `B(z, r)`; the disc averages of `2 p_σ + c` are
continuous, subharmonic and `≤ Q + o(1)`, hence below the obstacle function.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal Real Pointwise

namespace CS

variable {Q : ℂ → ℝ}

/-- The first variation of the energy at a minimiser `σ` in the direction of `ν`. -/
theorem integral_sub_le_of_isMinOn {σ ν : ProbabilityMeasure ℂ}
    (hmin : IsMinOn (weightedEnergy Q) univ σ) [NullSingletonClass (σ : Measure ℂ)]
    [NullSingletonClass (ν : Measure ℂ)] (hQσ : Integrable Q (σ : Measure ℂ))
    (hQν : Integrable Q (ν : Measure ℂ))
    (hσσ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((σ : Measure ℂ).prod (σ : Measure ℂ)))
    (hνν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((ν : Measure ℂ).prod (ν : Measure ℂ))) :
    (∫ x, Q x ∂(σ : Measure ℂ)) -
        2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂(σ : Measure ℂ).prod (σ : Measure ℂ) ≤
      (∫ x, Q x ∂(ν : Measure ℂ)) -
        2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂(σ : Measure ℂ).prod (ν : Measure ℂ) := by
  have hσν := integrable_log_norm_sub_prod hσσ hνν
  set A := ∫ x, Q x ∂(σ : Measure ℂ)
  set B := ∫ x, Q x ∂(ν : Measure ℂ)
  set a := ∫ z, Real.log ‖z.1 - z.2‖ ∂(σ : Measure ℂ).prod (σ : Measure ℂ)
  set m := ∫ z, Real.log ‖z.1 - z.2‖ ∂(σ : Measure ℂ).prod (ν : Measure ℂ)
  set b := ∫ z, Real.log ‖z.1 - z.2‖ ∂(ν : Measure ℂ).prod (ν : Measure ℂ)
  -- the energy along the segment
  have key : ∀ t : ℝ, 0 < t → t < 1 →
      A - a ≤ (1 - t) * A + t * B - ((1 - t) ^ 2 * a + 2 * (1 - t) * t * m + t ^ 2 * b) := by
    intro t ht0 ht1
    obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, (u : ℝ) = 1 - t := ⟨⟨1 - t, by linarith⟩, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = t := ⟨⟨t, ht0.le⟩, rfl⟩
    have huv : u + v = 1 := NNReal.coe_injective (by
      rw [NNReal.coe_add, hu, hv, NNReal.coe_one]; ring)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure ℂ,
        ρ.toMeasure = u • (σ : Measure ℂ) + v • (ν : Measure ℂ) := by
      refine ⟨⟨_, ⟨?_⟩⟩, rfl⟩
      have h : ((u + v : ℝ≥0) : ℝ≥0∞) = 1 := by rw [huv, ENNReal.coe_one]
      simpa using h
    have hQρ : Integrable Q ρ.toMeasure := by
      rw [hρ]; exact hQσ.smul_measure_nnreal.add_measure hQν.smul_measure_nnreal
    have hρρ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ρ.prod ρ).toMeasure := by
      rw [ProbabilityMeasure.toMeasure_prod, hρ]
      exact integrable_log_norm_sub_smul_add_smul_prod hσσ hνν hσν _ _
    have : NullSingletonClass ρ.toMeasure := by rw [hρ]; infer_instance
    have hEρ := weightedEnergy_eq_integral_sub ρ hQρ hρρ
      (ProbabilityMeasure.ae_fst_ne_snd_prod _ _)
    have hEσ := weightedEnergy_eq_integral_sub σ hQσ
      (by rw [ProbabilityMeasure.toMeasure_prod]; exact hσσ)
      (ProbabilityMeasure.ae_fst_ne_snd_prod _ _)
    rw [ProbabilityMeasure.toMeasure_prod, hρ,
      integral_add_measure hQσ.smul_measure_nnreal hQν.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_log_norm_sub_smul_add_smul_prod hσσ hνν hσν] at hEρ
    rw [ProbabilityMeasure.toMeasure_prod] at hEσ
    have h1 : weightedEnergy Q σ ≤ weightedEnergy Q ρ := hmin (mem_univ ρ)
    rw [hEσ, hEρ, EReal.coe_le_coe_iff] at h1
    simp only [NNReal.smul_def, smul_eq_mul, hu, hv] at h1
    exact h1
  by_contra hcon
  push Not at hcon
  set X := (A - 2 * a) - (B - 2 * m)
  have hX0 : 0 < X := by linarith
  set k := a - 2 * m + b
  set t := min (1 / 2) (X / (2 * (|k| + 1)))
  have ht0 : 0 < t := by positivity
  have h1 := key t ht0 ((min_le_left _ _).trans_lt (by norm_num))
  have h2 : t * X ≤ t * (t * (-k)) := by nlinarith
  have h3 : X ≤ t * (-k) := le_of_mul_le_mul_left h2 ht0
  have h4 : t * (-k) ≤ X / 2 := by
    calc t * (-k) ≤ t * (|k| + 1) := by gcongr; linarith [neg_abs_le k]
      _ ≤ X / (2 * (|k| + 1)) * (|k| + 1) := by gcongr; exact min_le_right _ _
      _ = X / 2 := by field_simp
  linarith

/-! ## The normalised disc -/

/-- The normalised area of the closed disc `B̄(z, r)`. -/
noncomputable def discMeasure (z : ℂ) (r : ℝ) : Measure ℂ :=
  (dA.restrict (closedBall (0 : ℂ) 1)).map fun y => z + r * y

theorem measurableEmbedding_affine (z : ℂ) {r : ℝ} (hr : 0 < r) :
    MeasurableEmbedding fun y : ℂ => z + r * y := by
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact ((Homeomorph.mulLeft₀ (r : ℂ) h).trans (Homeomorph.addLeft z)).measurableEmbedding

theorem isProbabilityMeasure_discMeasure (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (discMeasure z r) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurableEmbedding_affine z hr).measurable.aemeasurable).2
      isProbabilityMeasure_dA_restrict_closedBall

theorem nullSingletonClass_discMeasure (z : ℂ) {r : ℝ} (hr : 0 < r) :
    NullSingletonClass (discMeasure z r) := by
  refine ⟨fun x => ?_⟩
  rw [discMeasure, (measurableEmbedding_affine z hr).map_apply]
  refine Set.Subsingleton.measure_zero (fun u hu v hv => ?_) _
  exact (measurableEmbedding_affine z hr).injective (hu.trans hv.symm)

theorem log_norm_affine_sub {r : ℝ} (hr : 0 < r) {z w y : ℂ} (h : (w - z) / r ≠ y) :
    Real.log ‖w - (z + r * y)‖ = Real.log ‖(w - z) / r - y‖ + Real.log r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : w - (z + r * y) = ((w - z) / r - y) * r := by field_simp; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 h)) hr.ne']

theorem integrable_log_discMeasure (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℂ × ℂ => Real.log ‖x.1 - x.2‖)
      ((discMeasure z r).prod (discMeasure z r)) := by
  set D := dA.restrict (closedBall (0 : ℂ) 1)
  have hem := measurableEmbedding_affine z hr
  have hD1 : IsProbabilityMeasure D := isProbabilityMeasure_dA_restrict_closedBall
  rw [discMeasure, Measure.map_prod_map _ _ hem.measurable hem.measurable,
    (hem.prodMap hem).integrable_map_iff]
  refine (integrable_log_norm_sub_ginibreDisc.add (integrable_const (Real.log r))).congr ?_
  have hne : ∀ᵐ x : ℂ × ℂ ∂D.prod D, x.1 ≠ x.2 := by
    have : NullSingletonClass (ginibreDisc : Measure ℂ) := by
      rw [coe_ginibreDisc]; infer_instance
    have h := ProbabilityMeasure.ae_fst_ne_snd_prod ginibreDisc ginibreDisc
    rwa [ProbabilityMeasure.toMeasure_prod, coe_ginibreDisc] at h
  filter_upwards [hne] with x hx
  simp only [Pi.add_apply, Function.comp_apply, Prod.map_fst, Prod.map_snd]
  have e : z + r * x.1 - (z + r * x.2) = (x.1 - x.2) * r := by ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hx)) hr.ne']

/-- The potential of the normalised disc:
`2 ∫ log|w - y| dν(y) = ginibreQc((w - z)/r) - 1 + log r²`. -/
theorem two_mul_integral_log_discMeasure (z w : ℂ) {r : ℝ} (hr : 0 < r) :
    2 * ∫ y, Real.log ‖w - y‖ ∂(discMeasure z r) =
      ginibreQc ((w - z) / r) + (Real.log (r ^ 2) - 1) := by
  have hem := measurableEmbedding_affine z hr
  set D := dA.restrict (closedBall (0 : ℂ) 1) with hD
  have hD1 : IsProbabilityMeasure D := isProbabilityMeasure_dA_restrict_closedBall
  have hloc : Integrable (fun y => Real.log ‖(w - z) / r - y‖) D := by
    have h3 := ((TauCeti.locallyIntegrable_log_norm_sub (μ := (volume : Measure ℂ))
      ((w - z) / (r : ℂ))).integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) 1)).smul_measure
      (c := (ENNReal.ofReal π)⁻¹) (ENNReal.inv_ne_top.mpr (by simp [Real.pi_pos]))
    rw [hD, dA, Measure.restrict_smul]
    exact h3
  have hns : NullSingletonClass D := by rw [hD]; infer_instance
  rw [discMeasure, hem.integral_map]
  have h1 : ∫ y, Real.log ‖w - (z + r * y)‖ ∂D =
      ∫ y, (Real.log ‖(w - z) / r - y‖ + Real.log r) ∂D := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton ((w - z) / (r : ℂ)))] with y hy
    exact log_norm_affine_sub hr fun h => hy h.symm
  have h2 := logarithmicPotential_ginibreDisc ((w - z) / r)
  rw [Measure.logarithmicPotential_def] at h2
  rw [h1, integral_add hloc (integrable_const _), h2, integral_const, probReal_univ, one_smul,
    ginibreQc, Real.log_pow, Real.log_pow]
  split_ifs <;> push_cast <;> ring

/-! ## Subharmonicity of the averaged potential -/

/-- `z ↦ ginibreQc((w - z)/r)` has the sub-mean value property. -/
theorem subMean_ginibreQc_affine (w : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    SubMean (fun z => ginibreQc ((w - z) / r)) 0 x ρ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set x' := (w - x) / r with hx'
  obtain ⟨K, hK⟩ := (isCompact_closedBall x' (ρ / r)).exists_bound_of_continuousOn
    continuous_ginibreQc.continuousOn
  have h := subMean_zero_of_isSubharmonicOn isSubharmonicOn_ginibreQc
    continuous_ginibreQc.upperSemicontinuous (x := x') (div_pos hρ hr) hK
  rw [SubMean] at h ⊢
  have hcv := Measure.setIntegral_comp_smul (volume : Measure ℂ)
    (fun u => ginibreQc (x' + u) - ginibreQc x' - 0 * ‖u‖ ^ 2) (s := ball (0 : ℂ) ρ)
    (R := -r⁻¹) (by simpa using hr.ne')
  have hball : (-r⁻¹) • ball (0 : ℂ) ρ = ball (0 : ℂ) (ρ / r) := by
    rw [smul_ball (by simpa using hr.ne'), smul_zero, norm_neg, norm_inv,
      Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  rw [hball] at hcv
  have e : ∀ y : ℂ, ginibreQc ((w - (x + y)) / r) - ginibreQc ((w - x) / r) - 0 * ‖y‖ ^ 2 =
      ginibreQc (x' + (-r⁻¹) • y) - ginibreQc x' - 0 * ‖(-r⁻¹) • y‖ ^ 2 := fun y => by
    have : (w - (x + y)) / r = x' + (-r⁻¹) • y := by
      rw [hx', Complex.real_smul]; push_cast; field_simp; ring
    rw [this, zero_mul, zero_mul]
  simp only [e]
  rw [hcv]
  exact smul_nonneg (by positivity) h

/-- Integrals of continuous families with the sub-mean value property are subharmonic. -/
theorem isSubharmonicOn_integral {σ : Measure ℂ} [IsFiniteMeasure σ] {K : Set ℂ}
    (hK : IsCompact K) (hσ : σ Kᶜ = 0) {G : ℂ → ℂ → ℝ} (hG : Continuous (Function.uncurry G))
    (hS : ∀ w x ρ, 0 < ρ → SubMean (fun z => G z w) 0 x ρ) (C : ℝ) :
    IsSubharmonicOn (fun z => ((∫ w, G z w ∂σ + C : ℝ) : EReal)) univ := by
  have hres : σ.restrict K = σ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσ)
  have hcont : Continuous fun z => ∫ w, G z w ∂σ := by
    have := continuous_parametric_integral_of_continuous (μ := σ) hG hK
    rwa [hres] at this
  set s : ℂ → ℝ := fun z => ∫ w, G z w ∂σ + C with hs
  have hsc : Continuous s := hcont.add continuous_const
  have hGi : ∀ z, Integrable (G z) σ := fun z => by
    rw [← hres]
    exact ((hG.comp (Continuous.prodMk_right z)).continuousOn).integrableOn_compact hK
  refine ⟨(continuous_coe_real_ereal.comp hsc).upperSemicontinuous.upperSemicontinuousOn _,
    fun x _ => EReal.coe_ne_top _, fun x ρ hρ _ φ hφ => ?_,
    fun x hx => ⟨x, mem_connectedComponentIn hx, EReal.coe_ne_bot _⟩⟩
  rw [EReal.coe_le_coe_iff]
  -- the sub-mean value property of `s`
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hsub : 0 ≤ ∫ y in ball (0 : ℂ) ρ, (s (x + y) - s x) := by
    have e : ∀ y, s (x + y) - s x = ∫ w, (G (x + y) w - G x w) ∂σ := fun y => by
      rw [integral_sub (hGi _) (hGi _)]; simp only [hs]; ring
    simp only [e]
    have hc : Continuous fun p : ℂ × ℂ => G (x + p.1) p.2 - G x p.2 :=
      (hG.comp (f := fun p : ℂ × ℂ => (x + p.1, p.2)) (by fun_prop)).sub
        (hG.comp (f := fun p : ℂ × ℂ => (x, p.2)) (by fun_prop))
    have hint : Integrable (fun p : ℂ × ℂ => G (x + p.1) p.2 - G x p.2)
        ((volume.restrict (ball (0 : ℂ) ρ)).prod σ) := by
      rw [← hres, Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : ℂ) ρ).prod hK)).mono_set
          (prod_mono ball_subset_closedBall subset_rfl)
    rw [integral_integral_swap (f := fun y w => G (x + y) w - G x w) hint]
    refine integral_nonneg fun w => ?_
    have := hS w x ρ hρ
    rw [SubMean] at this
    simp only [zero_mul, sub_zero] at this
    exact this
  have hi : ∀ F : ℂ → ℝ, Continuous F → IntegrableOn F (ball x ρ) := fun F hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall x ρ)).mono_set
      ball_subset_closedBall
  have hv : 0 < volume.real (ball x ρ) := measureReal_ball_pos volume x hρ
  rw [setIntegral_ball_add (fun y => s y - s x), integral_sub (hi _ hsc)
    (integrableOn_const measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul] at hsub
  have hle : ∫ y in ball x ρ, s y ≤ ∫ y in ball x ρ, φ y :=
    setIntegral_mono_on (hi _ hsc) (hi _ φ.continuous) measurableSet_ball fun y hy =>
      EReal.coe_le_coe_iff.1 (hφ y (ball_subset_closedBall hy))
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hv]
  change volume.real (ball x ρ) * s x ≤ _
  linarith

/-- `log|z|² + C ≤ Q(z)` for `|z|` large. -/
theorem exists_radius_log_add_le
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (C : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) + C ≤ Q z := by
  obtain ⟨η, hη, R₀, hR₀⟩ := hg
  refine ⟨max (max R₀ 1) (Real.exp (C / η)), (le_max_right _ _).trans (le_max_left _ _),
    fun z hz => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hz
  have h1 := hR₀ z (((le_max_left _ _).trans (le_max_left _ _)).trans hz)
  have h2 : C / η ≤ Real.log ‖z‖ :=
    (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hz)
  have h3 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1
  rw [div_le_iff₀ hη] at h2
  rw [Real.log_pow] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem ginibreQc_le_log {x : ℂ} {t : ℝ} (ht : 1 ≤ t) (hx : ‖x‖ ≤ t) :
    ginibreQc x ≤ 1 + Real.log (t ^ 2) := by
  rw [ginibreQc_eq_min]
  refine (min_le_right _ _).trans ?_
  gcongr
  exact max_le (one_le_pow₀ ht) (by gcongr)

theorem one_add_log_le_ginibreQc {x : ℂ} (hx : x ≠ 0) :
    1 + Real.log (‖x‖ ^ 2) ≤ ginibreQc x := by
  rw [ginibreQc]
  split_ifs
  · have := Real.log_le_sub_one_of_pos (show 0 < ‖x‖ ^ 2 by have := norm_pos_iff.2 hx; positivity)
    linarith
  · exact le_rfl

namespace Edge

/-- The Frostman constant `∫ Q dσ - 2 ∬ log|z - w| dσ dσ` of the equilibrium measure `σ`. -/
noncomputable def frostmanConst (Q : ℂ → ℝ) : ℝ :=
  (∫ x, Q x ∂(equilibriumMeasure Q : Measure ℂ)) -
    2 * ∫ z, Real.log ‖z.1 - z.2‖
      ∂(equilibriumMeasure Q : Measure ℂ).prod (equilibriumMeasure Q : Measure ℂ)

/-- The mean of `CS.Edge.frostmanPot Q` over the disc `B(z, r)` (`CS.Edge.integral_frostmanPot`). -/
noncomputable def frostmanMean (Q : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  ∫ w, ginibreQc ((w - z) / r) ∂(equilibriumMeasure Q : Measure ℂ) +
    (Real.log (r ^ 2) - 1 + frostmanConst Q)

section

variable (hQ : Continuous Q)
  (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)

include hQ hg

/-- The equilibrium measure has no atoms. -/
theorem nullSingletonClass_equilibriumMeasure :
    NullSingletonClass (equilibriumMeasure Q : Measure ℂ) :=
  nullSingletonClass_of_weightedEnergy_ne_top
    (weightedEnergy_equilibriumMeasure_lt_top hQ.lowerSemicontinuous hg).ne

/-- `Q` is integrable for the equilibrium measure. -/
theorem integrable_equilibriumMeasure : Integrable Q (equilibriumMeasure Q : Measure ℂ) := by
  obtain ⟨b, hb⟩ := exists_le_energyConfinement hQ.lowerSemicontinuous hg
  exact integrable_of_weightedEnergy_ne_top hQ.measurable hg hb
    (weightedEnergy_equilibriumMeasure_lt_top hQ.lowerSemicontinuous hg).ne

/-- The equilibrium measure has finite logarithmic energy. -/
theorem integrable_log_equilibriumMeasure_prod :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((equilibriumMeasure Q : Measure ℂ).prod (equilibriumMeasure Q : Measure ℂ)) := by
  obtain ⟨b, hb⟩ := exists_le_energyConfinement hQ.lowerSemicontinuous hg
  have h := integrable_log_norm_sub_of_weightedEnergy_ne_top
    (coe_two_mul_le_weightedEnergyKernel hb) (integrable_equilibriumMeasure hQ hg)
    (weightedEnergy_equilibriumMeasure_lt_top hQ.lowerSemicontinuous hg).ne
  rwa [ProbabilityMeasure.toMeasure_prod] at h

/-- (F1) The disc means of the potential are at most the obstacle function, up to `e`. -/
theorem exists_frostmanMean_sub_le_obstacle {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, frostmanMean Q r z - e ≤ obstacle Q z := by
  have hQg := log_sub_le_of_growth hg
  have hQl := hQ.lowerSemicontinuous
  have hQσ := integrable_equilibriumMeasure hQ hg
  have hσσ := integrable_log_equilibriumMeasure_prod hQ hg
  have hnσ := nullSingletonClass_equilibriumMeasure hQ hg
  have hmin : IsMinOn (weightedEnergy Q) univ (equilibriumMeasure Q) :=
    isMinOn_equilibriumMeasure hQl hg
  simp only [frostmanMean]
  set c := frostmanConst Q with hc
  rw [frostmanConst] at hc
  set σ := equilibriumMeasure Q
  have hK : IsCompact (droplet Q) := isCompact_droplet hQl hg
  have hσK : (σ : Measure ℂ) (droplet Q)ᶜ = 0 := equilibriumMeasure_compl_droplet Q
  obtain ⟨S, hS⟩ := hK.isBounded.exists_norm_le
  set S' := max S 0
  have hS0 : 0 ≤ S' := le_max_right _ _
  have hS1 : ∀ w ∈ droplet Q, ‖w‖ ≤ S' := fun w hw => (hS w hw).trans (le_max_left _ _)
  have hae : ∀ᵐ w ∂(σ : Measure ℂ), w ∈ droplet Q := mem_ae_iff.2 hσK
  obtain ⟨R, hR1, hR⟩ := exists_radius_log_add_le hg (Real.log ((S' + 1) ^ 2) + c)
  -- uniform continuity
  obtain ⟨r₀, hr₀, hunif⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous
      hQ.continuousOn) e he
  set r := min r₀ 1
  have hr0 : 0 < r := lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set G : ℂ → ℂ → ℝ := fun z w => ginibreQc ((w - z) / r)
  have hGc : Continuous (Function.uncurry G) :=
    continuous_ginibreQc.comp ((continuous_snd.sub continuous_fst).div_const _)
  have hGi : ∀ z, Integrable (G z) (σ : Measure ℂ) := fun z => by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact ((hGc.comp (Continuous.prodMk_right z)).continuousOn).integrableOn_compact hK
  set s : ℂ → ℝ := fun z => ∫ w, G z w ∂(σ : Measure ℂ) + (Real.log (r ^ 2) - 1 + c - e)
    with hs
  have hsgr : ∀ z : ℂ, 1 ≤ ‖z‖ →
      s z ≤ Real.log (‖z‖ ^ 2) + (Real.log ((S' + 1) ^ 2) + c - e) := fun z hz => by
    set t := (S' + 1) * ‖z‖ / r with ht
    have ht1 : 1 ≤ t := by
      rw [ht, le_div_iff₀ hr0]
      nlinarith
    have h1 : ∫ w, G z w ∂(σ : Measure ℂ) ≤ 1 + Real.log (t ^ 2) := by
      have h2 : ∫ w, G z w ∂(σ : Measure ℂ) ≤ ∫ _, (1 + Real.log (t ^ 2)) ∂(σ : Measure ℂ) := by
        refine integral_mono_ae (hGi z) (integrable_const _) ?_
        filter_upwards [hae] with w hw
        refine ginibreQc_le_log ht1 ?_
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, ht]
        gcongr
        have := norm_sub_le w z
        nlinarith [hS1 w hw]
      simpa using h2
    have h3 : Real.log (t ^ 2) =
        Real.log ((S' + 1) ^ 2) + Real.log (‖z‖ ^ 2) - Real.log (r ^ 2) := by
      rw [ht, div_pow, mul_pow, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    simp only [hs]
    linarith
  have hadm : IsObstacleAdmissible Q (fun z => (s z : EReal)) := by
    refine ⟨isSubharmonicOn_integral hK hσK hGc
      (fun w x ρ hρ => subMean_ginibreQc_affine w hr0 x hρ) _, fun z => ?_,
      ⟨_, 1, fun z hz => EReal.coe_le_coe_iff.2 (hsgr z hz)⟩⟩
    rw [EReal.coe_le_coe_iff]
    rcases le_or_gt R ‖z‖ with hz | hz
    · have h1 := hsgr z (hR1.trans hz)
      have h2 := hR z hz
      linarith
    · -- minimality against the disc `B(z, r)`
      have hem := measurableEmbedding_affine z hr0
      have hpr := isProbabilityMeasure_discMeasure z hr0
      have hnν := nullSingletonClass_discMeasure z hr0
      set ν : ProbabilityMeasure ℂ := ⟨discMeasure z r, hpr⟩
      have hνν := integrable_log_discMeasure z hr0
      have hQle : ∀ y ∈ closedBall (0 : ℂ) 1, |Q (z + r * y) - Q z| ≤ e := fun y hy => by
        have hy1 : ‖y‖ ≤ 1 := by simpa using hy
        have h1 : ‖(r : ℂ) * y‖ ≤ r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact mul_le_of_le_one_right hr0.le hy1
        have := hunif (z + r * y) (by
          rw [mem_closedBall, dist_zero_right]
          exact (norm_add_le _ _).trans (by linarith)) z (by
          rw [mem_closedBall, dist_zero_right]; linarith) (by
          rw [dist_eq_norm, add_sub_cancel_left]; exact h1.trans (min_le_left _ _))
        rwa [Real.dist_eq] at this
      have hae1 : ∀ᵐ y ∂(dA.restrict (closedBall (0 : ℂ) 1)), y ∈ closedBall (0 : ℂ) 1 :=
        ae_restrict_mem measurableSet_closedBall
      have hD1 : IsProbabilityMeasure (dA.restrict (closedBall (0 : ℂ) 1)) :=
        isProbabilityMeasure_dA_restrict_closedBall
      have hQi : Integrable (fun y => Q (z + r * y)) (dA.restrict (closedBall (0 : ℂ) 1)) := by
        refine Integrable.of_bound (C := |Q z| + e) (by fun_prop) ?_
        filter_upwards [hae1] with y hy
        have := hQle y hy
        rw [Real.norm_eq_abs]
        have h2 := abs_add_le (Q (z + r * y) - Q z) (Q z)
        rw [sub_add_cancel] at h2
        linarith
      have hQν : Integrable Q (ν : Measure ℂ) := by
        change Integrable Q (discMeasure z r)
        rw [discMeasure, hem.integrable_map_iff]
        exact hQi
      have hnν' : NullSingletonClass (ν : Measure ℂ) := hnν
      have hvar := integral_sub_le_of_isMinOn hmin hQσ hQν hσσ hνν
      have hσν : Integrable (fun x : ℂ × ℂ => Real.log ‖x.1 - x.2‖)
          ((σ : Measure ℂ).prod (ν : Measure ℂ)) := integrable_log_norm_sub_prod hσσ hνν
      have h1 : ∫ x, Q x ∂(ν : Measure ℂ) ≤ Q z + e := by
        change ∫ x, Q x ∂(discMeasure z r) ≤ _
        rw [discMeasure, hem.integral_map]
        have : ∫ y, Q (z + r * y) ∂(dA.restrict (closedBall (0 : ℂ) 1)) ≤
            ∫ _, (Q z + e) ∂(dA.restrict (closedBall (0 : ℂ) 1)) := by
          refine integral_mono_ae hQi (integrable_const _) ?_
          filter_upwards [hae1] with y hy
          have := (abs_le.1 (hQle y hy)).2
          linarith
        simpa using this
      have h2 : 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂(σ : Measure ℂ).prod (ν : Measure ℂ) =
          ∫ w, G z w ∂(σ : Measure ℂ) + (Real.log (r ^ 2) - 1) := by
        rw [integral_prod _ hσν, ← integral_const_mul]
        have : ∀ w, 2 * ∫ y, Real.log ‖w - y‖ ∂(ν : Measure ℂ) =
            G z w + (Real.log (r ^ 2) - 1) := fun w =>
          two_mul_integral_log_discMeasure z w hr0
        simp only [this]
        rw [integral_add (hGi z) (integrable_const _)]
        simp
      simp only [hs]
      rw [h2] at hvar
      linarith
  refine ⟨r, hr0, fun z => ?_⟩
  have := le_obstacleSup hadm z
  rw [← coe_obstacle hQ hQg z, EReal.coe_le_coe_iff] at this
  simp only [hs, G] at this
  linarith

end

end Edge

/-- **The droplet lies in the coincidence set** (blueprint M18, 1.1). -/
theorem droplet_subset_predroplet (hQ : Continuous Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    droplet Q ⊆ predroplet Q := by
  have hQg := log_sub_le_of_growth hg
  have hQl := hQ.lowerSemicontinuous
  set σ := equilibriumMeasure Q
  have hfin : weightedEnergy Q σ ≠ ⊤ := (weightedEnergy_equilibriumMeasure_lt_top hQl hg).ne
  obtain ⟨b, hb⟩ := exists_le_energyConfinement hQl hg
  have hnσ := nullSingletonClass_of_weightedEnergy_ne_top hfin
  have hQσ := integrable_of_weightedEnergy_ne_top hQ.measurable hg hb hfin
  have hσσ := integrable_log_norm_sub_of_weightedEnergy_ne_top
    (coe_two_mul_le_weightedEnergyKernel hb) hQσ hfin
  rw [ProbabilityMeasure.toMeasure_prod] at hσσ
  have hK : IsCompact (droplet Q) := isCompact_droplet hQl hg
  have hσK : (σ : Measure ℂ) (droplet Q)ᶜ = 0 := equilibriumMeasure_compl_droplet Q
  set a := ∫ z, Real.log ‖z.1 - z.2‖ ∂(σ : Measure ℂ).prod (σ : Measure ℂ)
  set c := (∫ x, Q x ∂(σ : Measure ℂ)) - 2 * a with hc
  set p : ℂ → ℝ := fun z => ∫ w, Real.log ‖z - w‖ ∂(σ : Measure ℂ) with hp
  have hae : ∀ᵐ w ∂(σ : Measure ℂ), w ∈ droplet Q := mem_ae_iff.2 hσK
  -- the competitor at scale `r`
  have hcomp : ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧ ∀ z,
      ∫ w, ginibreQc ((w - z) / r) ∂(σ : Measure ℂ) + (Real.log (r ^ 2) - 1 + c - e) ≤
        obstacle Q z := by
    intro e he
    obtain ⟨r, hr, h⟩ := Edge.exists_frostmanMean_sub_le_obstacle hQ hg he
    refine ⟨r, hr, fun z => ?_⟩
    have := h z
    simp only [Edge.frostmanMean, Edge.frostmanConst] at this
    linarith
  -- comparison with the potential, almost everywhere
  have hle : ∀ᵐ z ∂(σ : Measure ℂ), 2 * p z + c ≤ obstacle Q z := by
    filter_upwards [hσσ.prod_right_ae] with z hz
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨r, hr0, h⟩ := hcomp e he
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have h1 : 2 * p z ≤ ∫ w, (ginibreQc ((w - z) / r) + (Real.log (r ^ 2) - 1))
        ∂(σ : Measure ℂ) := by
      rw [hp, ← integral_const_mul]
      refine integral_mono_ae (hz.const_mul 2) ?_ ?_
      · refine Integrable.add ?_ (integrable_const _)
        rw [← Measure.restrict_eq_self_of_ae_mem hae]
        exact ((continuous_ginibreQc.comp (by fun_prop : Continuous fun w : ℂ =>
          (w - z) / r)).continuousOn).integrableOn_compact hK
      · filter_upwards [compl_mem_ae_iff.2 (measure_singleton z)] with w hw
        have hwz : w - z ≠ 0 := sub_ne_zero.2 hw
        have h2 := one_add_log_le_ginibreQc (div_ne_zero hwz hrc)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_pow,
          Real.log_div (by have := norm_pos_iff.2 hwz; positivity) (by positivity),
          Real.log_pow, norm_sub_rev] at h2
        push_cast at h2
        linarith
    have h3 : Integrable (fun w => ginibreQc ((w - z) / r)) (σ : Measure ℂ) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact ((continuous_ginibreQc.comp (by fun_prop : Continuous fun w : ℂ =>
        (w - z) / r)).continuousOn).integrableOn_compact hK
    rw [integral_add h3 (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith [h z]
  have hpi : Integrable p (σ : Measure ℂ) := hσσ.integral_prod_left
  have hpa : ∫ z, p z ∂(σ : Measure ℂ) = a := (integral_prod _ hσσ).symm
  have h2pi : Integrable (fun z => 2 * p z + c) (σ : Measure ℂ) :=
    (hpi.const_mul 2).add (integrable_const c)
  have hzero : ∫ z, (Q z - (2 * p z + c)) ∂(σ : Measure ℂ) = 0 := by
    rw [integral_sub hQσ h2pi, integral_add (hpi.const_mul 2) (integrable_const c),
      integral_const_mul, hpa, integral_const, probReal_univ, one_smul, hc]
    ring
  have hnn : 0 ≤ᵐ[(σ : Measure ℂ)] fun z => Q z - (2 * p z + c) := by
    filter_upwards [hle] with z hz
    exact sub_nonneg.2 (hz.trans (obstacle_le hQ hQg z))
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnn (hQσ.sub h2pi)).1 hzero
  refine Measure.support_subset_of_isClosed (isClosed_predroplet hQ hQg) ?_
  filter_upwards [heq, hle] with z h1 h2
  have h3 : Q z = 2 * p z + c := sub_eq_zero.1 h1
  exact le_antisymm (obstacle_le hQ hQg z) (h3.le.trans h2)

end CS
