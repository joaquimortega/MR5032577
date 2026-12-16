/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# The complementary error function

`CS.erfc ζ = (2/√π) ∫_{t>0} e^{-(ζ+t)²} dt` (`Defs.lean`; the paper's `∫_ζ^∞ e^{-z²} dz` along the
horizontal half-line from `ζ`, p. 8).  Mathlib has no error function; this file is the toolbox
used by `EdgeIntegrals.lean` (Section 6) and `Printed.lean`.

## Main results

* `erfc_ofReal`, `re_erfc_mul_I`: `erfc` of a real number, and `Re erfc(iy) = 1`.
* `erfc_add_erfc_neg`, `erfc_conj`: `erfc ζ + erfc (-ζ) = 2`, `erfc (conj ζ) = conj (erfc ζ)`.
* `continuous_erfc`, `norm_erfc_le`.
* real `erfc`: values in `(0, 2)`, `hasDerivAt_re_erfc`, `strictAnti_re_erfc`, limits at `±∞`,
  `re_erfc_le_exp`, Gaussian integrals over half-lines (`integral_Ioi_exp_neg_mul_add_sq`).
* `integrable_re_erfc_mul_erfc_neg`: `t ↦ erfc(t) erfc(-t)` is integrable on `ℝ`.
* `integral_exp_quadratic_eq_erfc`: the closed form of `∫_0^∞ e^{-(a+t)²-(b+t)²+iβt} dt`, the
  unnumbered display at the bottom of p. 17 of the paper, corrected (NOTEBOOK N-06);
  `integral_exp_quadratic_eq_erfc_printed_false`: the printed form is false.
* `lemma14_integral`, `lemma14_integral_not_isBigO`: the integral in the proof of Lemma 1.4
  (p. 21), which is not `O(e^{-2x²})` as `x → -∞` (NOTEBOOK N-07).

See `blueprint/M08_Erfc.md` for the proofs.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## Gaussian integrals with a complex shift -/

/-- Translation invariance of Lebesgue measure on half-lines:
`∫_{t>a} f(c + t) dt = ∫_{u>c+a} f(u) du`. -/
theorem integral_Ioi_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a c : ℝ) : ∫ t in Ioi a, f (c + t) = ∫ u in Ioi (c + a), f u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (c + a)).indicator f) c]
  congr 1
  ext t
  simp only [indicator, mem_Ioi, add_lt_add_iff_left]

/-- `|e^{-(ζ+t)²}| = e^{(Im ζ)²} e^{-(Re ζ + t)²}` for real `t`. -/
theorem norm_cexp_neg_add_sq (ζ : ℂ) (t : ℝ) :
    ‖cexp (-(ζ + t) ^ 2)‖ = Real.exp (ζ.im ^ 2) * Real.exp (-(ζ.re + t) ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [neg_re, sq, mul_re, add_re, ofReal_re, add_im, ofReal_im, add_zero]
  ring

/-- `t ↦ e^{-(ζ+t)²}` is integrable on `ℝ`. -/
theorem integrable_cexp_neg_add_sq (ζ : ℂ) :
    Integrable (fun t : ℝ => cexp (-(ζ + t) ^ 2)) := by
  have := integrable_cexp_quadratic (b := 1) (by simp) (-2 * ζ) (-ζ ^ 2)
  refine this.congr (Eventually.of_forall fun t => ?_)
  simp only
  congr 1
  ring

/-- `∫_ℝ e^{-(ζ+t)²} dt = √π` for every `ζ ∈ ℂ`. -/
theorem integral_cexp_neg_add_sq (ζ : ℂ) : ∫ t : ℝ, cexp (-(ζ + t) ^ 2) = (√π : ℝ) := by
  have := integral_cexp_quadratic (b := -1) (by simp) (-2 * ζ) (-ζ ^ 2)
  have h2 : ∀ t : ℝ, cexp (-(ζ + t) ^ 2) = cexp (-1 * (t : ℂ) ^ 2 + -2 * ζ * t + -ζ ^ 2) := by
    intro t; congr 1; ring
  simp_rw [h2, this]
  have h3 : -ζ ^ 2 - (-2 * ζ) ^ 2 / (4 * -1) = 0 := by ring
  rw [h3, Complex.exp_zero, mul_one, neg_neg, div_one, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

/-! ## `erfc` on `ℂ` -/

/-- `erfc` of a real number `x` is `(2/√π) ∫_x^∞ e^{-t²} dt` (substitution `s = x + t`), the
usual real complementary error function (definition on p. 8). -/
theorem erfc_ofReal (x : ℝ) :
    erfc x = (((2 / √π) * ∫ t in Ioi x, Real.exp (-t ^ 2) : ℝ) : ℂ) := by
  have h := integral_Ioi_comp_add (fun u : ℝ => cexp (-(u : ℂ) ^ 2)) 0 x
  simp only [add_zero, Complex.ofReal_add] at h
  rw [erfc, h, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 2
  ext u
  push_cast
  rfl

/-- `erfc` of a real number is real. -/
theorem erfc_ofReal_im (x : ℝ) : (erfc x).im = 0 := by
  rw [erfc_ofReal, Complex.ofReal_im]

/-- `erfc` of a real number is the coercion of its real part. -/
theorem ofReal_re_erfc (x : ℝ) : (((erfc x).re : ℝ) : ℂ) = erfc x :=
  Complex.ext (by simp) (by simp [erfc_ofReal_im])

/-- The real part of `erfc x`, `x` real. -/
theorem re_erfc_ofReal (x : ℝ) : (erfc x).re = 2 / √π * ∫ t in Ioi x, Real.exp (-t ^ 2) := by
  rw [erfc_ofReal, Complex.ofReal_re]

/-- `∫_x^∞ e^{-t²} dt = (√π/2) erfc x`. -/
theorem integral_Ioi_exp_neg_sq (x : ℝ) :
    ∫ t in Ioi x, Real.exp (-t ^ 2) = √π / 2 * (erfc x).re := by
  have : (√π : ℝ) ≠ 0 := by positivity
  rw [re_erfc_ofReal]
  field_simp

/-- `erfc x = (2/√π) ∫_0^∞ e^{-(x+t)²} dt` (real form of the definition). -/
theorem re_erfc_eq_integral_add (x : ℝ) :
    (erfc x).re = 2 / √π * ∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2) := by
  have h := integral_Ioi_comp_add (fun u => Real.exp (-u ^ 2)) 0 x
  rw [add_zero] at h
  rw [re_erfc_ofReal, ← h]

/-- `erfc 0 = 1`. -/
theorem erfc_zero : erfc 0 = 1 := by
  have h := erfc_ofReal 0
  rw [Complex.ofReal_zero] at h
  rw [h]
  have := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at this
  rw [this]
  have : (√π : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `erfc (conj ζ) = conj (erfc ζ)`. -/
theorem erfc_conj (ζ : ℂ) : erfc (conj ζ) = conj (erfc ζ) := by
  have h : ∀ t : ℝ, cexp (-(conj ζ + t) ^ 2) = conj (cexp (-(ζ + t) ^ 2)) := by
    intro t
    rw [← Complex.exp_conj, map_neg, map_pow, map_add, Complex.conj_ofReal]
  simp only [erfc, map_mul, Complex.conj_ofReal, h, integral_conj]

/-- `erfc ζ + erfc (-ζ) = 2` for every `ζ ∈ ℂ` (the two half-lines make up `ζ + ℝ`). -/
theorem erfc_add_erfc_neg (ζ : ℂ) : erfc ζ + erfc (-ζ) = 2 := by
  have hneg : ∫ t in Ioi (0 : ℝ), cexp (-(-ζ + t) ^ 2) =
      ∫ t in Iic (0 : ℝ), cexp (-(ζ + t) ^ 2) := by
    have h := integral_comp_neg_Ioi 0 (fun u : ℝ => cexp (-(ζ + (u : ℂ)) ^ 2))
    simp only [neg_zero, Complex.ofReal_neg] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    congr 1
    ring
  rw [erfc, erfc, hneg, ← mul_add, add_comm, intervalIntegral.integral_Iic_add_Ioi
    (integrable_cexp_neg_add_sq ζ).integrableOn (integrable_cexp_neg_add_sq ζ).integrableOn,
    integral_cexp_neg_add_sq, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity)]
  norm_num

/-- `Re erfc(iy) = 1` for real `y` (`erfc` as defined on p. 8): `erfc(-iy) = conj (erfc (iy))` and
the two add up to `2`.  Used to show that the printed closed form of p. 17 is false. -/
theorem re_erfc_mul_I (y : ℝ) : (erfc (y * I)).re = 1 := by
  have h := erfc_add_erfc_neg (y * I)
  have hc : -((y : ℂ) * I) = conj ((y : ℂ) * I) := by simp
  rw [hc, erfc_conj, Complex.add_conj] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_ofNat] at h'
  linarith

/-- `erfc ζ = (2/√π) e^{-ζ²} ∫_0^∞ e^{-2ζt - t²} dt` (expand the square). -/
theorem erfc_eq_exp_mul_integral (ζ : ℂ) :
    erfc ζ = ((2 / √π : ℝ) : ℂ) * cexp (-ζ ^ 2) *
      ∫ t in Ioi (0 : ℝ), cexp (-(2 * ζ * t) - t ^ 2) := by
  have h : ∫ t in Ioi (0 : ℝ), cexp (-(ζ + t) ^ 2) =
      cexp (-ζ ^ 2) * ∫ t in Ioi (0 : ℝ), cexp (-(2 * ζ * t) - t ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [erfc, h, mul_assoc]

/-- `|erfc ζ| ≤ e^{(Im ζ)²} erfc(Re ζ)`. -/
theorem norm_erfc_le (ζ : ℂ) : ‖erfc ζ‖ ≤ Real.exp (ζ.im ^ 2) * (erfc ζ.re).re := by
  rw [erfc, norm_mul, re_erfc_eq_integral_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun t : ℝ => cexp (-(ζ + t) ^ 2))
  simp_rw [norm_cexp_neg_add_sq] at this
  rw [integral_const_mul] at this
  calc 2 / √π * ‖∫ t in Ioi (0 : ℝ), cexp (-(ζ + t) ^ 2)‖
      ≤ 2 / √π * (Real.exp (ζ.im ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-(ζ.re + t) ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- `erfc` is continuous on `ℂ` (dominated convergence, locally uniform Gaussian majorant). -/
theorem continuous_erfc : Continuous erfc := by
  refine continuous_iff_continuousAt.2 fun ζ₀ => ?_
  have hF : ContinuousAt (fun ζ => ∫ t in Ioi (0 : ℝ), cexp (-(ζ + t) ^ 2)) ζ₀ := by
    set M : ℝ := (|ζ₀.im| + 1) ^ 2 + (|ζ₀.re| + 1) ^ 2
    refine continuousAt_of_dominated
      (bound := fun t : ℝ => Real.exp M * Real.exp (-(1 / 2) * t ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ζ => (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [Metric.ball_mem_nhds ζ₀ one_pos] with ζ hζ
      refine Eventually.of_forall fun t => ?_
      rw [norm_cexp_neg_add_sq, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hd : ‖ζ - ζ₀‖ < 1 := by simpa [dist_eq_norm] using hζ
      have h1 : |ζ.im - ζ₀.im| < 1 := by
        rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt hd
      have h2 : |ζ.re - ζ₀.re| < 1 := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans_lt hd
      have h3 : ζ.im ^ 2 ≤ (|ζ₀.im| + 1) ^ 2 := by
        rw [← sq_abs ζ.im]
        have : |ζ.im| ≤ |ζ₀.im| + 1 := by
          have := abs_sub_abs_le_abs_sub ζ.im ζ₀.im; linarith
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h4 : ζ.re ^ 2 ≤ (|ζ₀.re| + 1) ^ 2 := by
        rw [← sq_abs ζ.re]
        have : |ζ.re| ≤ |ζ₀.re| + 1 := by
          have := abs_sub_abs_le_abs_sub ζ.re ζ₀.re; linarith
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith [sq_nonneg (t + 2 * ζ.re)]
    · exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).integrableOn
    · exact Eventually.of_forall fun t => by fun_prop
  exact continuousAt_const.mul hF

/-- `∫_0^∞ e^{-(ζ + k t)²} dt = (√π / (2k)) erfc ζ` for `k > 0` (substitution `u = k t`). -/
theorem integral_cexp_neg_add_mul_sq (ζ : ℂ) {k : ℝ} (hk : 0 < k) :
    ∫ t in Ioi (0 : ℝ), cexp (-(ζ + k * t) ^ 2) = ((√π / (2 * k) : ℝ) : ℂ) * erfc ζ := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => cexp (-(ζ + (u : ℂ)) ^ 2)) 0 hk
  simp only [mul_zero, Complex.ofReal_mul] at h
  rw [h, erfc, ← mul_assoc, Complex.real_smul]
  congr 1
  have : (√π : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ## `erfc` on `ℝ` -/

/-- `erfc x + erfc (-x) = 2` (real parts). -/
theorem re_erfc_add_re_erfc_neg (x : ℝ) : (erfc x).re + (erfc (-x)).re = 2 := by
  have h := congrArg Complex.re (erfc_add_erfc_neg x)
  rw [Complex.add_re, Complex.re_ofNat] at h
  exact h

/-- `erfc x ≥ 0` for real `x`. -/
theorem re_erfc_nonneg (x : ℝ) : 0 ≤ (erfc x).re := by
  rw [re_erfc_ofReal]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity)

/-- `erfc x ≤ 2` for real `x`. -/
theorem re_erfc_le_two (x : ℝ) : (erfc x).re ≤ 2 := by
  have := re_erfc_add_re_erfc_neg x
  have := re_erfc_nonneg (-x)
  rw [Complex.ofReal_neg] at this
  linarith

/-- `erfc x ≤ e^{-x²}` for `x ≥ 0` (from `(x+t)² ≥ x² + t²`). -/
theorem re_erfc_le_exp {x : ℝ} (hx : 0 ≤ x) : (erfc x).re ≤ Real.exp (-x ^ 2) := by
  have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.exp (-1 * t ^ 2) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t ht => ?_
    · have := (integrable_exp_neg_mul_sq one_pos).comp_add_left x
      simp only [neg_mul, one_mul] at this
      exact this.integrableOn
    · exact ((integrable_exp_neg_mul_sq one_pos).const_mul _).integrableOn
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : 0 ≤ x * t := mul_nonneg hx (le_of_lt ht)
      nlinarith
  rw [integral_const_mul, integral_gaussian_Ioi, div_one] at h2
  rw [re_erfc_eq_integral_add]
  calc 2 / √π * ∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2)
      ≤ 2 / √π * (Real.exp (-x ^ 2) * (√π / 2)) := by gcongr
    _ = Real.exp (-x ^ 2) := by field_simp

/-- `erfc x ≤ 1` for `x ≥ 0`. -/
theorem re_erfc_le_one {x : ℝ} (hx : 0 ≤ x) : (erfc x).re ≤ 1 :=
  (re_erfc_le_exp hx).trans (Real.exp_le_one_iff.2 (by nlinarith))

/-- `erfc x ≥ 1` for `x ≤ 0`. -/
theorem one_le_re_erfc {x : ℝ} (hx : x ≤ 0) : 1 ≤ (erfc x).re := by
  have h1 := re_erfc_add_re_erfc_neg x
  have h2 := re_erfc_le_one (neg_nonneg.2 hx)
  rw [Complex.ofReal_neg] at h2
  linarith

/-- `d/dx erfc x = -(2/√π) e^{-x²}`. -/
theorem hasDerivAt_re_erfc (x : ℝ) :
    HasDerivAt (fun y : ℝ => (erfc y).re) (-(2 / √π * Real.exp (-x ^ 2))) x := by
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hf : (fun y : ℝ => (erfc y).re) = fun y => 2 / √π *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2)) - ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2)) := by
    ext y
    rw [re_erfc_ofReal, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := y)
      hint.integrableOn hint.integrableOn, add_sub_cancel_left]
  rw [hf]
  have hd := intervalIntegral.integral_hasDerivAt_right (f := fun t : ℝ => Real.exp (-t ^ 2))
    (a := 0) (b := x) (by apply Continuous.intervalIntegrable; fun_prop)
    (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _) (by fun_prop)
  exact ((hd.const_sub _).const_mul (2 / √π)).congr_deriv (by ring)

/-- `d/dx erfc(-x) = (2/√π) e^{-x²}`. -/
theorem hasDerivAt_re_erfc_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => (erfc (-y)).re) (2 / √π * Real.exp (-x ^ 2)) x := by
  have h := (hasDerivAt_re_erfc (-x)).comp x (hasDerivAt_neg x)
  have e : (fun y : ℝ => (erfc (-y)).re) = (fun y : ℝ => (erfc y).re) ∘ (fun y => -y) := by
    ext y; simp
  rw [e]
  convert h using 1
  simp

/-- The real `erfc` is continuous. -/
theorem continuous_re_erfc : Continuous (fun x : ℝ => (erfc x).re) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_re_erfc x).continuousAt

/-- The real `erfc` is strictly decreasing. -/
theorem strictAnti_re_erfc : StrictAnti (fun x : ℝ => (erfc x).re) := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(hasDerivAt_re_erfc x).deriv]
  have : 0 < 2 / √π * Real.exp (-x ^ 2) := by positivity
  linarith

/-- `erfc x → 0` as `x → +∞`. -/
theorem tendsto_re_erfc_atTop : Tendsto (fun x : ℝ => (erfc x).re) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (n := 2) two_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall re_erfc_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx using re_erfc_le_exp hx

/-- `erfc x → 2` as `x → -∞`. -/
theorem tendsto_re_erfc_atBot : Tendsto (fun x : ℝ => (erfc x).re) atBot (𝓝 2) := by
  have h : ∀ x : ℝ, (erfc x).re = 2 - (erfc (-x : ℝ)).re := by
    intro x
    have := re_erfc_add_re_erfc_neg x
    rw [Complex.ofReal_neg]
    linarith
  have key := (tendsto_re_erfc_atTop.comp tendsto_neg_atBot_atTop).const_sub 2
  rw [sub_zero] at key
  exact key.congr fun x => (h x).symm

/-- `erfc x > 0` for real `x`. -/
theorem re_erfc_pos (x : ℝ) : 0 < (erfc x).re := by
  have h1 := strictAnti_re_erfc (lt_add_one x)
  have h2 := re_erfc_nonneg (x + 1)
  simp only at h1
  push_cast at h1 h2
  linarith

/-! ## Gaussian integrals over half-lines -/

/-- `x ↦ e^{-c(x+b)²}` is integrable on `ℝ` for `c > 0`. -/
theorem integrable_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-c * (x + b) ^ 2)) :=
  (integrable_exp_neg_mul_sq hc).comp_add_right b

/-- `∫_{x>a} e^{-c(x+b)²} dx = (√π/(2√c)) erfc(√c (a+b))` for `c > 0`. -/
theorem integral_Ioi_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ x in Ioi a, Real.exp (-c * (x + b) ^ 2) =
      √π / (2 * √c) * (erfc (√c * (a + b) : ℝ)).re := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have h1 : ∀ x : ℝ, Real.exp (-c * (x + b) ^ 2) = Real.exp (-(√c * (x + b)) ^ 2) := by
    intro x; rw [mul_pow, Real.sq_sqrt hc.le]; ring_nf
  simp_rw [h1]
  have h2 := integral_Ioi_comp_add (fun u => Real.exp (-(√c * u) ^ 2)) a b
  simp only [add_comm b] at h2
  rw [h2]
  have h3 := integral_comp_mul_left_Ioi (fun u => Real.exp (-u ^ 2)) (a + b) hs
  rw [h3, integral_Ioi_exp_neg_sq, smul_eq_mul]
  field_simp

/-- `∫_{x<a} e^{-c(x+b)²} dx = (√π/(2√c)) erfc(-√c (a+b))` for `c > 0`. -/
theorem integral_Iic_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ x in Iic a, Real.exp (-c * (x + b) ^ 2) =
      √π / (2 * √c) * (erfc (-(√c * (a + b)) : ℝ)).re := by
  have h1 := integral_comp_neg_Iic a (fun x => Real.exp (-c * (-x + b) ^ 2))
  simp only [neg_neg] at h1
  rw [h1]
  have h2 : ∀ x : ℝ, Real.exp (-c * (-x + b) ^ 2) = Real.exp (-c * (x + -b) ^ 2) := by
    intro x; ring_nf
  simp_rw [h2]
  rw [integral_Ioi_exp_neg_mul_add_sq hc]
  congr 3
  push_cast; ring

/-! ## The function `t ↦ erfc(t) erfc(-t)` of Theorem 1.2 -/

/-- `Re (erfc t · erfc (-t)) = erfc(t) · erfc(-t)` (both factors are real). -/
theorem re_erfc_mul_erfc_neg (t : ℝ) :
    (erfc t * erfc (-t)).re = (erfc t).re * (erfc (-t)).re := by
  have h := erfc_ofReal_im (-t)
  rw [Complex.ofReal_neg] at h
  rw [Complex.mul_re, erfc_ofReal_im, h, mul_zero, sub_zero]

/-- `erfc(t) erfc(-t) ≥ 0`. -/
theorem re_erfc_mul_erfc_neg_nonneg (t : ℝ) : 0 ≤ (erfc t * erfc (-t)).re := by
  have h := re_erfc_nonneg (-t)
  rw [Complex.ofReal_neg] at h
  rw [re_erfc_mul_erfc_neg]
  exact mul_nonneg (re_erfc_nonneg t) h

/-- `erfc(t) erfc(-t) ≤ 2 e^{-t²}`. -/
theorem re_erfc_mul_erfc_neg_le (t : ℝ) : (erfc t * erfc (-t)).re ≤ 2 * Real.exp (-t ^ 2) := by
  rw [re_erfc_mul_erfc_neg]
  have h0 := re_erfc_nonneg t
  have h0' := re_erfc_nonneg (-t)
  have h2 := re_erfc_le_two t
  have h2' := re_erfc_le_two (-t)
  rw [Complex.ofReal_neg] at h0' h2'
  rcases le_total 0 t with ht | ht
  · have := re_erfc_le_exp ht
    nlinarith
  · have := re_erfc_le_exp (neg_nonneg.2 ht)
    rw [Complex.ofReal_neg, neg_sq] at this
    nlinarith

/-- `t ↦ erfc(t) erfc(-t)` is continuous. -/
theorem continuous_re_erfc_mul_erfc_neg :
    Continuous (fun t : ℝ => (erfc t * erfc (-t)).re) := by
  have h2 : Continuous (fun y : ℝ => (erfc (-y)).re) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_re_erfc_neg x).continuousAt
  simp_rw [re_erfc_mul_erfc_neg]
  exact continuous_re_erfc.mul h2

/-- `t ↦ erfc(t) erfc(-t)` is integrable on `ℝ`. -/
theorem integrable_re_erfc_mul_erfc_neg :
    Integrable (fun t : ℝ => (erfc t * erfc (-t)).re) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul 2)
    continuous_re_erfc_mul_erfc_neg.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (re_erfc_mul_erfc_neg_nonneg t)]
  simpa using re_erfc_mul_erfc_neg_le t

/-! ## The closed form of p. 17 -/

/-- Completing the square: `-(a+t)² - (b+t)² + iβt = K - (ζ + √2 t)²` with
`K = -(a-b)²/2 - iβ(a+b)/2 - β²/8` and `ζ = (a+b)/√2 - iβ/(2√2)`. -/
theorem neg_add_sq_sub_add_sq (a b β t : ℝ) :
    -((a : ℂ) + t) ^ 2 - (b + t) ^ 2 + β * t * I =
      (-(a - b) ^ 2 / 2 - β * (a + b) / 2 * I - β ^ 2 / 8) +
        -(((a + b) / √2 - β / (2 * √2) * I) + (√2 : ℝ) * t) ^ 2 := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have e1 : ((a : ℂ) + b) / (√2 : ℝ) = ((√2 : ℝ) : ℂ) * ((a + b) / 2) := by
    field_simp; rw [h2]
  have e2 : (β : ℂ) / (2 * (√2 : ℝ)) * I = ((√2 : ℝ) : ℂ) * (β / 4 * I) := by
    field_simp; rw [h2]; ring
  rw [e1, e2, ← mul_sub, ← mul_add, mul_pow, h2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The closed form of `∫_0^∞ e^{-(a+t)²-(b+t)²+iβt} dt`, corrected (NOTEBOOK N-06): the
unnumbered display at the bottom of p. 17 (with `a = Re ξ`, `b = Re η`, `β = √n α`), called
The printed exponent `-a²/2 - b²/2 - i(a+b)β/2 + β²/8` must be
`-(a-b)²/2 - iβ(a+b)/2 - β²/8`. -/
theorem integral_exp_quadratic_eq_erfc (a b β : ℝ) :
    ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-(a - b) ^ 2 / 2 - β * (a + b) / 2 * I - β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I) := by
  have hk : (0 : ℝ) < √2 := by positivity
  have h := integral_cexp_neg_add_mul_sq ((a + b) / √2 - β / (2 * √2) * I) hk
  simp_rw [neg_add_sq_sub_add_sq, Complex.exp_add, integral_const_mul, h]
  have : (√π : ℝ) ≠ 0 := by positivity
  have : (√2 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The closed form at the bottom of p. 17 as printed is false (NOTEBOOK N-06): for
`a = b = 0`, `β = 2` it is `e` times the correct value, and `erfc(-i/√2) ≠ 0`. -/
theorem integral_exp_quadratic_eq_erfc_printed_false :
    ¬ ∀ a b β : ℝ, ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-a ^ 2 / 2 - b ^ 2 / 2 - (a + b) * β / 2 * I + β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I) := by
  intro h
  have h1 := (integral_exp_quadratic_eq_erfc 0 0 2).symm.trans (h 0 0 2)
  have harg : ((((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ)) / ((√2 : ℝ) : ℂ) -
      ((2 : ℝ) : ℂ) / (2 * ((√2 : ℝ) : ℂ)) * I) = ((-(1 / √2) : ℝ) : ℂ) * I := by
    push_cast; ring
  have hE : erfc ((-(1 / √2) : ℝ) * I) ≠ 0 := by
    intro h0
    have h1 := re_erfc_mul_I (-(1 / √2))
    rw [h0, Complex.zero_re] at h1
    exact zero_ne_one h1
  rw [harg] at h1
  have h2 := congrArg Complex.re (mul_right_cancel₀ hE h1)
  have e1 : cexp (-((0 : ℝ) - (0 : ℝ) : ℂ) ^ 2 / 2 - ((2 : ℝ) : ℂ) * ((0 : ℝ) + (0 : ℝ)) / 2 * I -
      ((2 : ℝ) : ℂ) ^ 2 / 8) = ((Real.exp (-(1 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  have e2 : cexp (-((0 : ℝ) : ℂ) ^ 2 / 2 - ((0 : ℝ) : ℂ) ^ 2 / 2 -
      (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ)) * ((2 : ℝ) : ℂ) / 2 * I + ((2 : ℝ) : ℂ) ^ 2 / 8) =
      ((Real.exp (1 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re] at h2
  have := Real.exp_lt_exp.2 (show (-(1 / 2) : ℝ) < 1 / 2 by norm_num)
  linarith

/-! ## The integral in the proof of Lemma 1.4 (p. 21) -/

/-- `∫_0^∞ (x+t) e^{-2(x+t)²} dt = e^{-2x²}/4` (antiderivative `-e^{-2(x+t)²}/4`). -/
theorem integral_Ioi_add_mul_exp_neg_two_mul_add_sq (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (x + t) * Real.exp (-2 * (x + t) ^ 2) = Real.exp (-2 * x ^ 2) / 4 := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -Real.exp (-2 * (x + t) ^ 2) / 4)
      ((x + t) * Real.exp (-2 * (x + t) ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -2 * (x + t) ^ 2) (-2 * (2 * (x + t))) t := by
      have := ((hasDerivAt_id t).const_add x).fun_pow 2
      simpa using this.const_mul (-2 : ℝ)
    have := (h1.exp.neg).div_const 4
    convert this using 1
    ring
  have hint : IntegrableOn (fun t => (x + t) * Real.exp (-2 * (x + t) ^ 2)) (Ioi 0) :=
    ((integrable_mul_exp_neg_mul_sq (b := 2) two_pos).comp_add_left x).integrableOn
  have hlim : Tendsto (fun t => -Real.exp (-2 * (x + t) ^ 2) / 4) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 * (x + t) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop two_pos ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_left _ x tendsto_id))
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg.div_const 4
    simpa [neg_mul] using this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hd hint hlim]
  simp
  ring

/-- The integral of the proof of Lemma 1.4 (p. 21):
`∫_0^∞ t e^{-2(x+t)²} dt = e^{-2x²}/4 - (√π/(2√2)) x erfc(√2 x)`. -/
theorem lemma14_integral (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2) =
      Real.exp (-2 * x ^ 2) / 4 - √π / (2 * √2) * x * (erfc (√2 * x)).re := by
  have h1 : ∀ t : ℝ, t * Real.exp (-2 * (x + t) ^ 2) =
      (x + t) * Real.exp (-2 * (x + t) ^ 2) - x * Real.exp (-2 * (t + x) ^ 2) := by
    intro t; rw [add_comm t x]; ring
  have hi1 : IntegrableOn (fun t => (x + t) * Real.exp (-2 * (x + t) ^ 2)) (Ioi 0) :=
    ((integrable_mul_exp_neg_mul_sq (b := 2) two_pos).comp_add_left x).integrableOn
  have hi2 : IntegrableOn (fun t => x * Real.exp (-2 * (t + x) ^ 2)) (Ioi 0) :=
    (((integrable_exp_neg_mul_sq (b := 2) two_pos).comp_add_right x).const_mul x).integrableOn
  simp_rw [h1]
  rw [integral_sub hi1 hi2, integral_Ioi_add_mul_exp_neg_two_mul_add_sq, integral_const_mul,
    integral_Ioi_exp_neg_mul_add_sq two_pos, zero_add]
  push_cast
  ring

/-- For `x ≤ 0` the integral of the proof of Lemma 1.4 is at least `(√π/(2√2)) |x|`. -/
theorem le_lemma14_integral {x : ℝ} (hx : x ≤ 0) :
    √π / (2 * √2) * (-x) ≤ ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2) := by
  rw [lemma14_integral]
  have h1 := one_le_re_erfc (x := √2 * x) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx)
  push_cast at h1
  have h2 : 0 ≤ √π / (2 * √2) * (-x) := mul_nonneg (by positivity) (by linarith)
  have h3 : 0 < Real.exp (-2 * x ^ 2) / 4 := by positivity
  nlinarith

/-- The integral of the proof of Lemma 1.4 is not `O(e^{-2x²})` as `x → -∞`, contrary to the
claim on p. 21 (NOTEBOOK N-07): it is at least `(√π/(2√2)) |x|` for `x ≤ 0`. -/
theorem lemma14_integral_not_isBigO :
    ¬ (fun x : ℝ => ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2)) =O[atBot]
      (fun x => Real.exp (-2 * x ^ 2)) := by
  intro h
  have hg : Tendsto (fun x : ℝ => Real.exp (-2 * x ^ 2)) atBot (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
      have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def, neg_sq] using this
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop two_pos h0)
    simpa [Function.comp_def, neg_mul] using this
  have hf := h.trans_tendsto hg
  have hc : (0 : ℝ) < √π / (2 * √2) := by positivity
  have e1 := hf.eventually (gt_mem_nhds hc)
  have e2 : ∀ᶠ x : ℝ in atBot, x ≤ -1 := eventually_le_atBot (-1)
  obtain ⟨x, hx1, hx2⟩ := (e1.and e2).exists
  have := le_lemma14_integral (x := x) (by linarith)
  nlinarith

end CS
