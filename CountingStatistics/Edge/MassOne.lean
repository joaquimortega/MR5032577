/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel
import CountingStatistics.EdgeTheorem.Profile

/-!
# The square of the edge kernel of Theorem 1.2: mass one and the constant

`blueprint/M19_EdgeKernel.md`, §8.3 and the constant of §8.5. For real `ξ` and complex `η` put
`G(ξ, η) = ½ e^{-|ξ-η|²/2} |erfc((ξ + conj η)/√2)|`. Then `∫ G(ξ, ·)² dA = G(ξ, ξ)`
(`CS.Edge.lintegral_edgeSq`), and the integral of `G²` over `ξ < a < Re η` is
`edgeLimit a / (4π)` (`CS.Edge.lintegral_lintegral_edgeSq`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
namespace Edge

/-- The limit kernel `G(ξ, η) = ½ e^{-|ξ-η|²/2} |erfc((ξ + conj η)/√2)|`, `ξ` real. -/
noncomputable def edgeKer (ξ : ℝ) (η : ℂ) : ℝ :=
  1 / 2 * Real.exp (-‖(ξ : ℂ) - η‖ ^ 2 / 2) * ‖erfc (((ξ : ℂ) + conj η) / (√2 : ℂ))‖

/-- `G` is continuous. -/
theorem continuous_edgeKer : Continuous fun q : ℝ × ℂ => edgeKer q.1 q.2 := by
  unfold edgeKer
  have h := continuous_erfc
  have hc : Continuous fun q : ℝ × ℂ => ((q.1 : ℂ) + conj q.2) / (√2 : ℂ) :=
    ((continuous_ofReal.comp continuous_fst).add (continuous_conj.comp continuous_snd)).div_const _
  have := (h.comp hc).norm
  simp only [Function.comp_def] at this
  fun_prop

/-- `G²` as a function with values in `ℝ≥0∞`. -/
noncomputable def edgeSq (ξ : ℝ) (η : ℂ) : ℝ≥0∞ := ENNReal.ofReal (edgeKer ξ η ^ 2)

/-- `G(ξ, x + iy)²` is a quarter of the integrand of Lemma 6.2. -/
theorem edgeSq_mk (ξ x y : ℝ) :
    edgeSq ξ ⟨x, y⟩ = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (edgeIntegrand62 ξ x (-y)) := by
  rw [edgeSq, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have h1 : ‖(ξ : ℂ) - ⟨x, y⟩‖ ^ 2 = (ξ - x) ^ 2 + y ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have h2 : ((ξ : ℂ) + conj (⟨x, y⟩ : ℂ)) = ξ + x + ((-y : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have h3 : Real.exp (-((ξ - x) ^ 2 + y ^ 2) / 2) ^ 2 = Real.exp (-(ξ - x) ^ 2 - (-y) ^ 2) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [edgeKer, h1, h2, edgeIntegrand62, mul_pow, mul_pow, h3]
  ring

/-- Tonelli in the coordinates `x + iy` of `ℂ`. -/
theorem lintegral_complex_eq {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f ⟨x, y⟩ := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp hf
  rw [← h, Measure.volume_eq_prod, lintegral_prod]
  · rfl
  · exact (hf.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable

/-- `G(ξ, ·)²` is measurable. -/
theorem measurable_edgeSq_right (ξ : ℝ) : Measurable (edgeSq ξ) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_edgeKer.comp (continuous_const.prodMk continuous_id)).pow 2).measurable

/-- Tonelli over a vertical strip `Re η ∈ E`. -/
theorem setLIntegral_re_preimage {f : ℂ → ℝ≥0∞} (hf : Measurable f) {E : Set ℝ}
    (hE : MeasurableSet E) :
    ∫⁻ η in re ⁻¹' E, f η ∂dA =
      (ENNReal.ofReal π)⁻¹ * ∫⁻ x : ℝ, ∫⁻ y : ℝ, (re ⁻¹' E).indicator f ⟨x, y⟩ := by
  have hE' : MeasurableSet (re ⁻¹' E) := measurable_re hE
  rw [setLIntegral_dA, ← lintegral_indicator hE', lintegral_complex_eq (hf.indicator hE')]

/-- The integral of `G(ξ, ·)²` over a vertical strip `Re η ∈ E`. -/
theorem setLIntegral_edgeSq_re (ξ : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ η in re ⁻¹' E, edgeSq ξ η ∂dA =
      (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (1 / 4) * ∫⁻ x in E,
        ENNReal.ofReal (Real.exp (-(ξ - x) ^ 2) * (2 * √π * (erfc ((ξ + x : ℝ) : ℂ)).re))) := by
  rw [setLIntegral_re_preimage (measurable_edgeSq_right ξ) hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hE]
  congr 1
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, ← lintegral_edgeIntegrand62,
      ← lintegral_neg_eq_self (fun θ => ENNReal.ofReal (edgeIntegrand62 ξ x θ)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← edgeSq_mk]
    exact indicator_of_mem (show (⟨x, y⟩ : ℂ) ∈ re ⁻¹' E from hx) _
  · rw [indicator_of_notMem hx]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    exact indicator_of_notMem (show (⟨x, y⟩ : ℂ) ∉ re ⁻¹' E from hx) _

/-- The integral of `e^{-(ξ-x)²} 2√π erfc(ξ+x)` over `x ∈ ℝ` is `2π erfc(√2 ξ)`. -/
theorem lintegral_exp_mul_erfc (ξ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(ξ - x) ^ 2) * (2 * √π * (erfc ((ξ + x : ℝ) : ℂ)).re)) =
      ENNReal.ofReal (2 * π * (erfc ((√2 * ξ : ℝ) : ℂ)).re) := by
  have hi : ∀ b : ℝ, Integrable (fun x : ℝ => Real.exp (-2 * (x + b) ^ 2)) := fun b =>
    integrable_exp_neg_mul_add_sq two_pos b
  have h1 : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (-(ξ - x) ^ 2) * (2 * √π * (erfc ((ξ + x : ℝ) : ℂ)).re)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
          (8 * (Real.exp (-2 * (t + ξ) ^ 2) * Real.exp (-2 * (x + t) ^ 2))) := fun x => by
    rw [exp_mul_erfc_eq_integral 0 ξ x, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun t => ?_
      rw [show ξ - 0 + t = t + ξ by ring, show (0 - x - t) ^ 2 = (x + t) ^ 2 by ring]
    · refine (Integrable.mono' ((hi ξ).const_mul 8) (by fun_prop)
        (Eventually.of_forall fun t => ?_)).integrableOn
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : Real.exp (-2 * (0 - x - t) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (0 - x - t)])
      have h3 : (ξ - 0 + t) = t + ξ := by ring
      rw [h3]
      nlinarith [Real.exp_pos (-2 * (t + ξ) ^ 2)]
    · exact Eventually.of_forall fun t => by positivity
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h4 : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal
      (8 * (Real.exp (-2 * (t + ξ) ^ 2) * Real.exp (-2 * (x + t) ^ 2))) =
        ENNReal.ofReal (8 * √(π / 2) * Real.exp (-2 * (t + ξ) ^ 2)) := fun t => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((hi t).const_mul _).const_mul 8) (Eventually.of_forall fun x => by positivity)]
    congr 1
    rw [integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (fun x : ℝ => Real.exp (-2 * x ^ 2)) t, integral_gaussian]
    ring
  simp_rw [h4]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi ξ).const_mul _).integrableOn
    (Eventually.of_forall fun x => by positivity), integral_const_mul,
    integral_Ioi_exp_neg_mul_add_sq two_pos]
  congr 1
  have h5 : √(π / 2) = √π / √2 := Real.sqrt_div Real.pi_pos.le _
  rw [h5, zero_add]
  have h8 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt two_pos.le]
  ring

/-- **Mass one** (M19, 8.3): `∫ G(ξ, η)² dA(η) = G(ξ, ξ)` for real `ξ`. -/
theorem lintegral_edgeSq (ξ : ℝ) : ∫⁻ η, edgeSq ξ η ∂dA = ENNReal.ofReal (edgeKer ξ ξ) := by
  have h := setLIntegral_edgeSq_re ξ MeasurableSet.univ
  rw [preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at h
  have hπ := Real.pi_pos
  rw [h, lintegral_exp_mul_erfc, ← ENNReal.ofReal_inv_of_pos hπ,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : ((ξ : ℂ) + conj (ξ : ℂ)) / (√2 : ℂ) = ((√2 * ξ : ℝ) : ℂ) := by
    rw [conj_ofReal, ← ofReal_add, ← ofReal_div]
    congr 1
    have h7 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt two_pos.le
    rw [div_eq_iff (by positivity)]
    linear_combination -ξ * h7
  have h2 : ‖erfc ((√2 * ξ : ℝ) : ℂ)‖ = (erfc ((√2 * ξ : ℝ) : ℂ)).re := by
    conv_lhs => rw [← ofReal_re_erfc, norm_real, Real.norm_of_nonneg (re_erfc_nonneg _)]
  rw [edgeKer, h1, h2, sub_self, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero]
  field_simp
  ring

/-- `edgeInner` as a lower integral. -/
theorem lintegral_Ioi_eq_edgeInner (a ξ : ℝ) :
    ∫⁻ x in Ioi a, ENNReal.ofReal
      (Real.exp (-(ξ - x) ^ 2) * (2 * √π * (erfc ((ξ + x : ℝ) : ℂ)).re)) =
      ENNReal.ofReal (edgeInner a ξ) := by
  have hnn : ∀ x : ℝ, 0 ≤ Real.exp (-(x - ξ) ^ 2) * (2 * √π * (erfc ((x + ξ : ℝ) : ℂ)).re) :=
    fun x => mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (re_erfc_nonneg _))
  have h := ofReal_integral_eq_lintegral_ofReal
    (integrable_edgeInner_integrand ξ).integrableOn.integrable
    (μ := volume.restrict (Ioi a)) (Eventually.of_forall hnn)
  unfold edgeInner
  rw [h]
  refine lintegral_congr fun x => ?_
  have h1 : (ξ - x) ^ 2 = (x - ξ) ^ 2 := by ring
  rw [h1, add_comm ξ x]

/-- **The constant of Theorem 1.2** (M19, 8.5): the integral of `G(ξ, η)²` over
`ξ < a < Re η` is `edgeLimit a / (4π)`. -/
theorem lintegral_lintegral_edgeSq (a : ℝ) :
    ∫⁻ ξ in Iio a, ∫⁻ η in re ⁻¹' Ioi a, edgeSq ξ η ∂dA =
      (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (edgeLimit a)) := by
  have hπ : (ENNReal.ofReal π)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp [Real.pi_pos])
  have h : ∀ ξ : ℝ, ∫⁻ η in re ⁻¹' Ioi a, edgeSq ξ η ∂dA =
      (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (edgeInner a ξ)) :=
    fun ξ => by rw [setLIntegral_edgeSq_re ξ measurableSet_Ioi, lintegral_Ioi_eq_edgeInner]
  have h2 : ∫⁻ ξ in Iio a, ENNReal.ofReal (edgeInner a ξ) = ENNReal.ofReal (edgeLimit a) := by
    rw [setLIntegral_congr Iio_ae_eq_Iic]
    exact lintegral_edgeInner a
  rw [lintegral_congr h, lintegral_const_mul' _ _ hπ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2]

end Edge
end CS
