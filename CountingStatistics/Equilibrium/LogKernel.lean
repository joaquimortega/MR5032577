/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Equilibrium.Energy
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
  let e : (ℂ × ℂ) → ℂ → ℂ := fun z t =>
    Complex.exp (inner ℝ z.1 t * Complex.I) * Complex.exp (inner ℝ z.2 (-t) * Complex.I)
  have hpt (z : ℂ × ℂ) : (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) : ℂ) =
      ∫ t, e z t ∂planarGaussian s := by
    have hc := charFun_planarGaussian s (z.1 - z.2)
    rw [charFun_apply] at hc
    rw [show (fun t => e z t) = fun t : ℂ =>
        Complex.exp (inner ℝ t (z.1 - z.2) * Complex.I) from
        funext fun t => by
          simp only [e]
          rw [← Complex.exp_add, inner_neg_right, inner_sub_right, real_inner_comm t z.1,
            real_inner_comm t z.2]
          congr 1; push_cast; ring, hc, Complex.ofReal_exp]
  have hint : Integrable (Function.uncurry e) ((μ.prod ν).prod (planarGaussian s)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p => ?_)
    simp [e, Function.uncurry, Complex.norm_exp]
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [e]
  rw [integral_prod_mul (fun x : ℂ => Complex.exp (inner ℝ x t * Complex.I))
    (fun y : ℂ => Complex.exp (inner ℝ y (-t) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_neg]

/-- **Gaussian kernel energy of `μ - ν`**:
`∫ |φ_μ - φ_ν|² dγ_s = G_s(μ,μ) + G_s(ν,ν) - 2 G_s(μ,ν)`, `G_s(μ,ν) = ∬ e^{-s|z-w|²} dμ dν`. -/
theorem integral_norm_charFun_sub_sq_planarGaussian [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s =
      (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν := by
  have hswap : ∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod μ =
      ∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν :=
    integral_prod_swap_comp_sub (f := fun t : ℂ => Real.exp (-(s * ‖t‖ ^ 2)))
      (fun t => by rw [norm_neg]) μ ν
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hpt (t : ℂ) : ((‖charFun μ t - charFun ν t‖ ^ 2 : ℝ) : ℂ) =
      charFun μ t * conj (charFun μ t) + charFun ν t * conj (charFun ν t) -
        (charFun μ t * conj (charFun ν t) + charFun ν t * conj (charFun μ t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  simp_rw [hpt]
  have h (α β : Measure ℂ) :=
    TauCeti.integrable_charFun_mul_conj_charFun α β (planarGaussian s)
  rw [integral_sub, integral_add (h μ μ) (h ν ν), integral_add (h μ ν) (h ν μ),
    ← integral_exp_neg_mul_norm_sq_sub_prod, ← integral_exp_neg_mul_norm_sq_sub_prod,
    ← integral_exp_neg_mul_norm_sq_sub_prod, ← integral_exp_neg_mul_norm_sq_sub_prod, hswap]
  · push_cast
    ring
  · exact (h μ μ).add (h ν ν)
  · exact (h μ ν).add (h ν μ)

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
  let F : (ℂ × ℂ) → ℝ → ℝ := fun z s =>
    s⁻¹ * (Real.exp (-(‖z.1 - z.2‖ ^ 2 * s)) - Real.exp (-(1 * s)))
  have hsec (z : ℂ × ℂ) (hz : z.1 ≠ z.2) : 0 < ‖z.1 - z.2‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) 2
  have hlog_eq (z : ℂ × ℂ) :
      Real.log (1 / ‖z.1 - z.2‖ ^ 2) = -2 * Real.log ‖z.1 - z.2‖ := by
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hFm : Measurable (Function.uncurry F) := by
    simp only [F]
    fun_prop
  have hF : Integrable (Function.uncurry F) (α.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hdiag] with z hz
      have := Real.integrableOn_inv_mul_exp_neg_mul_sub (hsec z hz) one_pos
      exact this
    · refine ((hlog.norm.const_mul 2)).congr ?_
      filter_upwards [hdiag] with z hz
      simp only [Function.uncurry, F, Real.norm_eq_abs]
      rw [Real.integral_Ioi_abs_inv_mul_exp_neg_mul_sub (hsec z hz) one_pos, hlog_eq z,
        abs_mul, abs_neg, abs_two]
  have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫ z, F z s ∂α = s⁻¹ *
      ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s)) := by
    intro s hs
    have hs : 0 < s := hs
    have hexp : Integrable (fun z : ℂ × ℂ => Real.exp (-(‖z.1 - z.2‖ ^ 2 * s))) α := by
      simpa only [mul_comm] using integrable_exp_neg_mul_norm_sq_sub α hs.le
    simp only [F]
    rw [integral_const_mul, integral_sub hexp (integrable_const _), integral_const, smul_eq_mul,
      one_mul]
    simp_rw [mul_comm _ s]
  constructor
  · have hR : IntegrableOn (fun s => ∫ z, F z s ∂α) (Ioi 0) := hF.integral_prod_right
    exact hR.congr_fun hinner measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hinner, ← integral_integral_swap hF,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdiag] with z hz
    simp only [F]
    rw [Real.integral_Ioi_inv_mul_exp_neg_mul_sub (hsec z hz) one_pos, hlog_eq z]

/-! ## Mixed integrability -/

/-- `log (1 + t⁻²) ≥ 0`. -/
theorem log_one_add_inv_sq_nonneg (t : ℝ) : 0 ≤ Real.log (1 + (t ^ 2)⁻¹) :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

/-- `|log |a - b|| ≤ log (1 + |a|) + log (1 + |b|) + ½ log (1 + |a - b|⁻²)`. -/
theorem abs_log_norm_sub_le (a b : ℂ) :
    |Real.log ‖a - b‖| ≤
      Real.log (1 + ‖a‖) + Real.log (1 + ‖b‖) + Real.log (1 + (‖a - b‖ ^ 2)⁻¹) / 2 := by
  have hA := Real.log_nonneg (show 1 ≤ 1 + ‖a‖ by linarith [norm_nonneg a])
  have hB := Real.log_nonneg (show 1 ≤ 1 + ‖b‖ by linarith [norm_nonneg b])
  have hC := log_one_add_inv_sq_nonneg ‖a - b‖
  rcases eq_or_ne a b with rfl | hab
  · simp only [sub_self, norm_zero, Real.log_zero] at hC ⊢
    linarith
  have ht : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hu : 0 < ‖a - b‖ ^ 2 := pow_pos ht 2
  rw [abs_le]
  constructor
  · have he : -Real.log ‖a - b‖ = Real.log (‖a - b‖ ^ 2)⁻¹ / 2 := by
      rw [Real.log_inv, Real.log_pow]
      push_cast
      ring
    have : Real.log (‖a - b‖ ^ 2)⁻¹ ≤ Real.log (1 + (‖a - b‖ ^ 2)⁻¹) :=
      Real.log_le_log (inv_pos.2 hu) (by linarith)
    linarith
  · have hab' : ‖a - b‖ ≤ (1 + ‖a‖) * (1 + ‖b‖) := by
      have := TauCeti.one_add_norm_add_le a (-b)
      rw [← sub_eq_add_neg, norm_neg] at this
      linarith
    have := Real.log_le_log ht hab'
    rw [Real.log_mul (by positivity) (by positivity)] at this
    linarith

/-- A finite measure with integrable pair logarithm integrates `log (1 + |z|)`. -/
theorem integrable_log_one_add_norm_of_integrable_log_norm_sub_prod [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ)) :
    Integrable (fun x : ℂ => Real.log (1 + ‖x‖)) μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact integrable_zero_measure
  have : (ae μ).NeBot := ae_neBot.2 (NeZero.ne μ)
  obtain ⟨x₀, hx₀⟩ := hμ.prod_right_ae.exists
  refine ((integrable_const (Real.log (1 + ‖x₀‖) + Real.log 2)).add hx₀.norm).mono'
    continuous_log_one_add_norm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h₀ : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hw := TauCeti.one_add_norm_add_le x₀ (y - x₀)
  rw [add_sub_cancel, norm_sub_rev] at hw
  have hlog := Real.log_le_log (by linarith) hw
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have h₂ := Real.log_one_add_le_abs_log_add_log_two ‖x₀ - y‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h₀)]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith

/-- The singular term `log (1 + |z - w|⁻²)` is integrable when the pair logarithm is. -/
theorem integrable_log_one_add_inv_sq_norm_sub {α : Measure (ℂ × ℂ)} [IsFiniteMeasure α]
    (hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) α) :
    Integrable (fun z : ℂ × ℂ => Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) α := by
  refine ((integrable_const (Real.log 2)).add (hlog.norm.const_mul 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
  have h₀ := log_one_add_inv_sq_nonneg ‖z.1 - z.2‖
  have h := Real.log_one_add_le_abs_log_add_log_two (‖z.1 - z.2‖ ^ 2)⁻¹
  rw [Real.log_inv, abs_neg, Real.log_pow] at h
  rw [Real.norm_eq_abs, abs_of_nonneg h₀, Pi.add_apply, Real.norm_eq_abs]
  push_cast at h
  rw [abs_mul, abs_two] at h
  linarith

/-- Frullani superposition of the singular term, as lower integrals. -/
theorem lintegral_ofReal_log_one_add_inv_sq_norm_sub {α : Measure (ℂ × ℂ)} [SFinite α]
    (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂α =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) ∂α := by
  have hpt (z : ℂ × ℂ) (hz : z.1 ≠ z.2) :
      ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) =
        ∫⁻ s in Ioi 0, ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
          ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) := by
    set u := ‖z.1 - z.2‖ ^ 2
    have hu : 0 < u := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) 2
    have hcongr : EqOn (fun s => ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
          ENNReal.ofReal (Real.exp (-(s * u))))
        (fun s => ENNReal.ofReal (s⁻¹ * (Real.exp (-(u * s)) - Real.exp (-((u + 1) * s)))))
        (Ioi 0) := by
      intro s hs
      have hs : 0 < s := hs
      have h₁ : 0 ≤ s⁻¹ * (1 - Real.exp (-s)) :=
        mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
      dsimp only
      rw [← ENNReal.ofReal_mul h₁, show -((u + 1) * s) = -(s * u) + -s by ring, Real.exp_add,
        show -(u * s) = -(s * u) by ring]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (Real.integrableOn_inv_mul_exp_neg_mul_sub hu
        (by linarith)), Real.integral_Ioi_inv_mul_exp_neg_mul_sub hu (by linarith),
      add_div, div_self hu.ne', one_div]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hs : 0 < s := hs
      exact mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  rw [lintegral_congr_ae (hdiag.mono fun z hz => hpt z hz), lintegral_lintegral_swap
    (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr fun s => ?_
  exact lintegral_const_mul _ (by fun_prop)

/-- Superposed positive definiteness of the Gaussian kernels on the singular term. -/
theorem two_mul_lintegral_ofReal_log_one_add_inv_sq_norm_sub_le [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    2 * ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod ν ≤
      ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod μ +
        ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂ν.prod ν := by
  have hexp (α : Measure (ℂ × ℂ)) [IsFiniteMeasure α] (s : ℝ) (hs : 0 ≤ s) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) ∂α =
        ENNReal.ofReal (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sq_sub α hs)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  rw [← lintegral_add_measure,
    lintegral_ofReal_log_one_add_inv_sq_norm_sub (Measure.ae_fst_ne_snd_prod μ ν),
    lintegral_ofReal_log_one_add_inv_sq_norm_sub
      (ae_add_measure_iff.2 ⟨Measure.ae_fst_ne_snd_prod μ μ, Measure.ae_fst_ne_snd_prod ν ν⟩),
    ← lintegral_const_mul' 2 _ (by simp)]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun s hs => ?_))
  have hs : 0 < s := hs
  rw [mul_left_comm]
  gcongr
  have hG := integral_norm_charFun_sub_sq_planarGaussian (μ := μ) (ν := ν) s.toNNReal
  rw [Real.coe_toNNReal s hs.le] at hG
  have hD : 0 ≤ ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal :=
    integral_nonneg fun t => sq_nonneg _
  rw [lintegral_add_measure, hexp _ s hs.le, hexp _ s hs.le, hexp _ s hs.le,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Mixed integrability.** For atomless finite measures with integrable pair logarithms, the
pair logarithm is integrable against `μ ⊗ ν`. -/
theorem integrable_log_norm_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν) := by
  set L : ℂ × ℂ → ℝ := fun z => Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹) with hL
  have hL0 (z : ℂ × ℂ) : 0 ≤ L z := log_one_add_inv_sq_nonneg ‖z.1 - z.2‖
  have hself (ρ : Measure ℂ) [IsFiniteMeasure ρ]
      (hρ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ρ.prod ρ)) :
      ∫⁻ z, ENNReal.ofReal (L z) ∂ρ.prod ρ < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL0)).1
      (integrable_log_one_add_inv_sq_norm_sub hρ).2
  have hcross : ∫⁻ z, ENNReal.ofReal (L z) ∂μ.prod ν < ∞ := by
    have h2 := two_mul_lintegral_ofReal_log_one_add_inv_sq_norm_sub_le (μ := μ) (ν := ν)
    rw [two_mul] at h2
    exact (le_add_right le_rfl).trans_lt
      (h2.trans_lt (ENNReal.add_lt_top.2 ⟨hself μ hμ, hself ν hν⟩))
  have hLint : Integrable L (μ.prod ν) :=
    ⟨Measurable.aestronglyMeasurable (by fun_prop),
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL0)).2 hcross⟩
  refine (((integrable_log_one_add_norm_of_integrable_log_norm_sub_prod hμ).comp_fst ν).add
    (((integrable_log_one_add_norm_of_integrable_log_norm_sub_prod hν).comp_snd μ).add
      (hLint.div_const 2))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have := abs_log_norm_sub_le z.1 z.2
  simp only [Pi.add_apply, hL]
  linarith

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
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨i₁, e₁⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_norm_sq_sub
    (Measure.ae_fst_ne_snd_prod μ μ) hμ
  obtain ⟨i₂, e₂⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_norm_sq_sub
    (Measure.ae_fst_ne_snd_prod ν ν) hν
  obtain ⟨i₃, e₃⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_norm_sq_sub
    (Measure.ae_fst_ne_snd_prod μ ν) (integrable_log_norm_sub_prod hμ hν)
  have hm : ν.real univ = μ.real univ := by simp [measureReal_def, hmass]
  have hpm (α β : Measure ℂ) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      (α.prod β).real univ = α.real univ * β.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod]
  rw [hpm, hm] at e₂ e₃ i₂ i₃
  rw [hpm] at e₁ i₁
  have hcongr : EqOn (fun s => s⁻¹ *
      ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal)
      ((fun s => s⁻¹ * ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) -
          μ.real univ * μ.real univ * Real.exp (-s))) +
        (fun s => s⁻¹ * ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          μ.real univ * μ.real univ * Real.exp (-s))) -
        fun s => 2 * (s⁻¹ * ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν) -
          μ.real univ * μ.real univ * Real.exp (-s)))) (Ioi 0) := by
    intro s hs
    have hs : 0 < s := hs
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_norm_charFun_sub_sq_planarGaussian, Real.coe_toNNReal s hs.le]
    ring
  have hint := (i₁.add i₂).sub (i₃.const_mul 2)
  refine ⟨hint.congr_fun hcongr.symm measurableSet_Ioi,
    fun s hs => mul_nonneg (inv_nonneg.2 (le_of_lt hs)) (integral_nonneg fun t => sq_nonneg _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub' (i₁.add i₂) (i₃.const_mul 2),
    integral_add' i₁ i₂, integral_const_mul, e₁, e₂, e₃]
  ring

/-- The energy defect as a superposition of Gaussian kernel energies. -/
theorem two_mul_integral_log_norm_sub_sub_sub [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) - (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) -
        ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν =
      1 / 2 * ∫ s in Ioi 0, s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal := by
  rw [(integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν).2.2]
  ring

/-- **Conditional positive definiteness of `-log |z - w|`.** -/
theorem integral_log_norm_sub_add_le [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) + ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν ≤
      2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν := by
  have h := two_mul_integral_log_norm_sub_sub_sub hmass hμ hν
  have hnonneg : 0 ≤ ∫ s in Ioi 0, s⁻¹ *
      ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal :=
    setIntegral_nonneg measurableSet_Ioi
      (integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν).2.1
  linarith

/-- **Conditional strict positive definiteness of `-log |z - w|`**: equality only for `μ = ν`. -/
theorem integral_log_norm_sub_add_eq_iff [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) + ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν =
      2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν ↔ μ = ν := by
  refine ⟨fun heq => ?_, fun h => by subst h; ring⟩
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  set D : ℝ → ℝ := fun s => ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal
    with hD
  have h := two_mul_integral_log_norm_sub_sub_sub hmass hμ hν
  have hzero : ∫ s in Ioi 0, s⁻¹ * D s = 0 := by simp only [hD]; linarith
  obtain ⟨hDint, hDnn, -⟩ :=
    integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν
  have hae : (fun s => s⁻¹ * D s) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hDnn)) hDint).1 hzero
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
    ae_neBot.2 (by simp [Measure.restrict_eq_zero, Real.volume_Ioi])
  obtain ⟨s, hs0, hs⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
  have hs : (0 : ℝ) < s := hs
  have hDs : D s = 0 := by
    simpa [(inv_pos.2 hs).ne'] using hs0
  have hs' : s.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs).ne'
  have := isOpenPosMeasure_planarGaussian hs'
  have hae' := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t => sq_nonneg _)
    (TauCeti.integrable_norm_charFun_sub_sq μ ν _)).1 hDs
  have hcf : charFun μ = charFun ν :=
    (Continuous.ae_eq_iff_eq (planarGaussian s.toNNReal) (continuous_charFun)
      (continuous_charFun)).1 (hae'.mono fun t ht => by simpa [sub_eq_zero] using ht)
  exact Measure.ext_of_charFun hcf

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
  have hνμ := (integrable_log_norm_sub_prod_swap_iff (μ := μ) (ν := ν)).2 hμν
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right]
  exact ((hμ.smul_measure_nnreal.add_measure
    hνμ.smul_measure_nnreal).smul_measure_nnreal).add_measure
      ((hμν.smul_measure_nnreal.add_measure hν.smul_measure_nnreal).smul_measure_nnreal)

/-- The self-energy of `a • μ + b • ν` as a quadratic form. -/
theorem integral_log_norm_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν))
    (hμν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν)) (a b : ℝ≥0) :
    ∫ z, Real.log ‖z.1 - z.2‖ ∂(a • μ + b • ν).prod (a • μ + b • ν) =
      a ^ 2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) +
        2 * a * b * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) +
          b ^ 2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν := by
  set f : ℂ × ℂ → ℝ := fun z => Real.log ‖z.1 - z.2‖
  have hνμ := (integrable_log_norm_sub_prod_swap_iff (μ := μ) (ν := ν)).2 hμν
  have hprod : (a • μ + b • ν).prod (a • μ + b • ν) =
      a • (a • μ.prod μ + b • ν.prod μ) + b • (a • μ.prod ν + b • ν.prod ν) := by
    simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right]
  have hcomb {κ₁ κ₂ : Measure (ℂ × ℂ)} (h₁ : Integrable f κ₁) (h₂ : Integrable f κ₂)
      (c d : ℝ≥0) : ∫ z, f z ∂(c • κ₁ + d • κ₂) = c * ∫ z, f z ∂κ₁ + d * ∫ z, f z ∂κ₂ := by
    rw [integral_add_measure h₁.smul_measure_nnreal h₂.smul_measure_nnreal]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [hprod, hcomb (hμ.smul_measure_nnreal.add_measure hνμ.smul_measure_nnreal)
      (hμν.smul_measure_nnreal.add_measure hν.smul_measure_nnreal),
    hcomb hμ hνμ, hcomb hμν hν, integral_log_norm_sub_prod_swap (μ := μ) (ν := ν)]
  ring

/-- **Strict concavity of the planar logarithmic self-energy** at fixed mass `m`. -/
theorem strictConcaveOn_integral_log_norm_sub_prod (m : ℝ≥0∞) :
    StrictConcaveOn ℝ≥0
      {μ : Measure ℂ | IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ μ univ = m ∧
        Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ)}
      fun μ => ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ := by
  refine ⟨?_, ?_⟩
  · rintro μ ⟨hfin, hnull, hm, hμ⟩ ν ⟨hfin', hnull', hm', hν⟩ a b - - hab
    refine ⟨inferInstance, ⟨fun x => ?_⟩, ?_, integrable_log_norm_sub_smul_add_smul_prod hμ hν
      (integrable_log_norm_sub_prod hμ hν) a b⟩
    · simp [measure_singleton]
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, hm, hm']
      rw [← add_smul, hab, one_smul]
  · rintro μ ⟨hfin, hnull, hm, hμ⟩ ν ⟨hfin', hnull', hm', hν⟩ hne a b ha hb hab
    have hmass : μ univ = ν univ := hm.trans hm'.symm
    have hlt := lt_of_le_of_ne (integral_log_norm_sub_add_le hmass hμ hν)
      fun h => hne ((integral_log_norm_sub_add_eq_iff hmass hμ hν).1 h)
    have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
    have hpos : (0 : ℝ) < a * b := mul_pos (NNReal.coe_pos.2 ha) (NNReal.coe_pos.2 hb)
    simp only [integral_log_norm_sub_smul_add_smul_prod hμ hν (integrable_log_norm_sub_prod hμ hν),
      NNReal.smul_def, smul_eq_mul]
    set A := ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ
    set B := ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν
    set C := ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν
    have key : (a : ℝ) ^ 2 * A + 2 * a * b * C + b ^ 2 * B - (a * A + b * B) =
        a * b * (2 * C - (A + B)) := by
      linear_combination (a * A + b * B) * hab'
    nlinarith [mul_pos hpos (sub_pos.2 hlt)]

end CS
