/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FrullaniExp
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The planar logarithmic kernel is conditionally strictly positive definite (M16, part 2)

The planar version of Tau Ceti's `TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic` (which
is stated on `ℝ`).  For finite measures `μ`, `ν` on `ℂ` of equal mass, without atoms, with
`log |z - w|` integrable against `μ ⊗ μ` and `ν ⊗ ν`:

`∬ log |z - w| dμ dμ + ∬ log |z - w| dν dν ≤ 2 ∬ log |z - w| dμ dν`, with equality iff `μ = ν`.

The proof is Tau Ceti's: Frullani's integral gives
`-2 log |x| = ∫₀^∞ s⁻¹ (e^{-s|x|²} - e^{-s}) ds` for `x ≠ 0`, and the Gaussian kernel
`e^{-s|z - w|²}` is the characteristic function at `z - w` of the planar Gaussian
`CS.planarGaussian s` (covariance `2s` in each real coordinate), so that the energy defect is
`½ ∫₀^∞ s⁻¹ ∫ |φ_μ - φ_ν|² dγ_s ds ≥ 0`.  If it vanishes, `φ_μ = φ_ν` `γ_s`-almost everywhere for
some `s > 0`, hence everywhere (`γ_s` charges every open set, `CS.isOpenPosMeasure_planarGaussian`),
and `μ = ν` (`MeasureTheory.Measure.ext_of_charFun`).

The only changes with respect to the real line are `|x - y| ↦ ‖z - w‖`, `(x - y)² ↦ ‖z - w‖²`
and `gaussianReal 0 (2 s) ↦ CS.planarGaussian s`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ComplexConjugate

namespace CS

/-! ## The planar Gaussian -/

/-- The centred Gaussian measure on `ℂ ≅ ℝ²` with covariance `2s` in each real coordinate:
the image of the standard Gaussian `stdGaussian ℂ` under `x ↦ √(2s) x`.  Its characteristic
function is `e^{-s|t|²}` (`CS.charFun_planarGaussian`). -/
def planarGaussian (s : ℝ≥0) : Measure ℂ :=
  (stdGaussian ℂ).map (fun x => Real.sqrt (2 * s) • x)

instance isProbabilityMeasure_planarGaussian (s : ℝ≥0) :
    IsProbabilityMeasure (planarGaussian s) := by
  unfold planarGaussian
  infer_instance

/-- `φ_{γ_s}(t) = e^{-s|t|²}`. -/
theorem charFun_planarGaussian (s : ℝ≥0) (t : ℂ) :
    charFun (planarGaussian s) t = Complex.exp ((-(s * ‖t‖ ^ 2) : ℝ) : ℂ) := by
  rw [planarGaussian, charFun_map_smul, charFun_stdGaussian, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- The standard Gaussian on `ℂ` charges every nonempty open set. -/
theorem isOpenPosMeasure_stdGaussian : (stdGaussian ℂ).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  refine Continuous.isOpenPosMeasure_map (by fun_prop) ?_
  intro z
  exact ⟨fun i => Complex.orthonormalBasisOneI.repr z i, by simp⟩

/-- For `s ≠ 0` the planar Gaussian charges every nonempty open set. -/
theorem isOpenPosMeasure_planarGaussian {s : ℝ≥0} (hs : s ≠ 0) :
    (planarGaussian s).IsOpenPosMeasure := by
  have := isOpenPosMeasure_stdGaussian
  have hc : Real.sqrt (2 * s) ≠ 0 := by positivity
  exact Continuous.isOpenPosMeasure_map (continuous_const_smul _)
    (fun y => ⟨(Real.sqrt (2 * s))⁻¹ • y, smul_inv_smul₀ hc y⟩)

/-! ## Gaussian kernels -/

variable {μ ν : Measure ℂ}

/-- The Gaussian kernel `e^{-s|z - w|²}` integrated against `μ ⊗ ν` is the `γ_s`-average of
`φ_μ · conj φ_ν`. -/
theorem integral_exp_neg_mul_norm_sq_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν : ℝ) : ℂ) =
      ∫ t, charFun μ t * conj (charFun ν t) ∂planarGaussian s := by
  sorry

/-- **Gaussian kernel energy of `μ - ν`**:
`∫ |φ_μ - φ_ν|² dγ_s = G_s(μ,μ) + G_s(ν,ν) - 2 G_s(μ,ν)`, `G_s(μ,ν) = ∬ e^{-s|z-w|²} dμ dν`. -/
theorem integral_norm_charFun_sub_sq_planarGaussian [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s =
      (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν := by
  sorry

/-- The Gaussian kernel is integrable against a finite measure on `ℂ × ℂ`. -/
theorem integrable_exp_neg_mul_norm_sq_sub (α : Measure (ℂ × ℂ)) [IsFiniteMeasure α] {s : ℝ}
    (hs : 0 ≤ s) : Integrable (fun z : ℂ × ℂ => Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) α := by
  refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The Frullani superposition of the pair logarithm, with its integrability. -/
theorem integrableOn_and_integral_inv_mul_integral_exp_neg_mul_norm_sq_sub
    {α : Measure (ℂ × ℂ)} [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) α) :
    IntegrableOn (fun s => s⁻¹ *
        ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s))) (Ioi 0) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s)) =
        -2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂α := by
  sorry

/-! ## Mixed integrability -/

/-- `log (1 + t⁻²) ≥ 0`. -/
theorem log_one_add_inv_sq_nonneg (t : ℝ) : 0 ≤ Real.log (1 + (t ^ 2)⁻¹) :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

/-- `|log |a - b|| ≤ log (1 + |a|) + log (1 + |b|) + ½ log (1 + |a - b|⁻²)`. -/
theorem abs_log_norm_sub_le (a b : ℂ) :
    |Real.log ‖a - b‖| ≤
      Real.log (1 + ‖a‖) + Real.log (1 + ‖b‖) + Real.log (1 + (‖a - b‖ ^ 2)⁻¹) / 2 := by
  sorry

/-- A finite measure with integrable pair logarithm integrates `log (1 + |z|)`. -/
theorem integrable_log_one_add_norm_of_integrable_log_norm_sub_prod [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ)) :
    Integrable (fun x : ℂ => Real.log (1 + ‖x‖)) μ := by
  sorry

/-- The singular term `log (1 + |z - w|⁻²)` is integrable when the pair logarithm is. -/
theorem integrable_log_one_add_inv_sq_norm_sub {α : Measure (ℂ × ℂ)} [IsFiniteMeasure α]
    (hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) α) :
    Integrable (fun z : ℂ × ℂ => Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) α := by
  sorry

/-- Frullani superposition of the singular term, as lower integrals. -/
theorem lintegral_ofReal_log_one_add_inv_sq_norm_sub {α : Measure (ℂ × ℂ)} [SFinite α]
    (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂α =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) ∂α := by
  sorry

/-- Superposed positive definiteness of the Gaussian kernels on the singular term. -/
theorem two_mul_lintegral_ofReal_log_one_add_inv_sq_norm_sub_le [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    2 * ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod ν ≤
      ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod μ +
        ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂ν.prod ν := by
  sorry

/-- **Mixed integrability.** For atomless finite measures with integrable pair logarithms, the
pair logarithm is integrable against `μ ⊗ ν`. -/
theorem integrable_log_norm_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν) := by
  sorry

/-! ## Conditional strict positive definiteness -/

/-- The weighted Gaussian energies of `μ - ν` are nonnegative, integrable on `(0, ∞)`, and
integrate to twice the logarithmic energy defect. -/
theorem integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    IntegrableOn (fun s => s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal) (Ioi 0) ∧
      (∀ s ∈ Ioi (0 : ℝ), 0 ≤ s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal =
        2 * (2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) -
          (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) - ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν) := by
  sorry

/-- **Conditional positive definiteness of `-log |z - w|`.** -/
theorem integral_log_norm_sub_add_le [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) + ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν ≤
      2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν := by
  sorry

/-- **Conditional strict positive definiteness of `-log |z - w|`**: equality only for `μ = ν`. -/
theorem integral_log_norm_sub_add_eq_iff [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) + ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν =
      2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν ↔ μ = ν := by
  sorry

/-! ## Combinations of two measures -/

/-- The pair logarithm has the same integral against `ν ⊗ μ` and `μ ⊗ ν`. -/
theorem integral_log_norm_sub_prod_swap [SFinite μ] [SFinite ν] :
    ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂ν.prod μ = ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂μ.prod ν :=
  integral_prod_swap_comp_sub (f := fun t : ℂ => Real.log ‖t‖) (fun t => by rw [norm_neg]) μ ν

theorem integrable_log_norm_sub_prod_swap_iff [SFinite μ] [SFinite ν] :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ) ↔
      Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν) := by
  rw [← integrable_swap_iff]
  refine integrable_congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev]

/-- Integrability of the pair logarithm against the square of `a • μ + b • ν`. -/
theorem integrable_log_norm_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν))
    (hμν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν)) (a b : ℝ≥0) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((a • μ + b • ν).prod (a • μ + b • ν)) := by
  sorry

/-- The self-energy of `a • μ + b • ν` as a quadratic form. -/
theorem integral_log_norm_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν))
    (hμν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν)) (a b : ℝ≥0) :
    ∫ z, Real.log ‖z.1 - z.2‖ ∂(a • μ + b • ν).prod (a • μ + b • ν) =
      a ^ 2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) +
        2 * a * b * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) +
          b ^ 2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν := by
  sorry

/-- **Strict concavity of the planar logarithmic self-energy** at fixed mass `m`. -/
theorem strictConcaveOn_integral_log_norm_sub_prod (m : ℝ≥0∞) :
    StrictConcaveOn ℝ≥0
      {μ : Measure ℂ | IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ μ univ = m ∧
        Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ)}
      fun μ => ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ := by
  sorry

end CS
