/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripDefs

/-!
# Almost orthogonality: the contour lemma and the weighted estimate

Blueprint: `blueprint/M19_EdgeKernel.md`, 4.1, 4.2.
-/

open MeasureTheory Metric Set Filter Complex
open scoped Topology Real

namespace CS
namespace Edge

/-- **The contour lemma** (M19, 4.1): `∮ g(s) ds/s = 0` along the closed curve `s = e^{-(h(θ)+iθ)}`,
for `g` holomorphic in a disc with `g(0) = 0`. -/
theorem integral_contour_eq_zero {g : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hg0 : g 0 = 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hper : Function.Periodic h (2 * π))
    (hR : ∀ θ, Real.exp (-h θ) < R) :
    ∫ θ in (0 : ℝ)..2 * π, g (eexp (-h θ) (-θ)) * (((deriv h θ : ℝ) : ℂ) + I) = 0 := by
  have h0 : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hR0
  have hf : DifferentiableOn ℂ (dslope g 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope h0).2 hg
  obtain ⟨P, hP⟩ := hf.isExactOn_ball
  have hgf : ∀ s, g s = s * dslope g 0 s := fun s => by
    have := sub_smul_dslope g 0 s
    rw [hg0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hmem : ∀ θ, eexp (-h θ) (-θ) ∈ ball (0 : ℂ) R := fun θ => by
    rw [mem_ball_zero_iff, eexp, Complex.norm_exp]
    simpa using hR θ
  have hw : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => eexp (-h θ) (-θ))
      (eexp (-h θ) (-θ) * (-((deriv h θ : ℝ) : ℂ) - I)) θ := fun θ => by
    have h1 : HasDerivAt h (deriv h θ) θ := (hh.differentiable one_ne_zero θ).hasDerivAt
    have h2 : HasDerivAt (fun θ : ℝ => (((-h θ : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * I))
        (((-deriv h θ : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I) θ :=
      h1.neg.ofReal_comp.add ((hasDerivAt_neg θ).ofReal_comp.mul_const I)
    have h3 := h2.cexp
    have e : ((-deriv h θ : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I = -((deriv h θ : ℝ) : ℂ) - I := by
      push_cast; ring
    rw [e] at h3
    exact h3
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => -P (eexp (-h θ) (-θ)))
      (g (eexp (-h θ) (-θ)) * (((deriv h θ : ℝ) : ℂ) + I)) θ := fun θ => by
    have h1 := ((hP _ (hmem θ)).scomp θ (hw θ)).neg
    have e : g (eexp (-h θ) (-θ)) * (((deriv h θ : ℝ) : ℂ) + I) =
        -((eexp (-h θ) (-θ) * (-((deriv h θ : ℝ) : ℂ) - I)) •
          dslope g 0 (eexp (-h θ) (-θ))) := by
      rw [hgf, smul_eq_mul]; ring
    rw [e]
    exact h1
  have hcont : Continuous fun θ : ℝ => g (eexp (-h θ) (-θ)) * (((deriv h θ : ℝ) : ℂ) + I) := by
    have h1 : Continuous fun θ : ℝ => eexp (-h θ) (-θ) :=
      continuous_iff_continuousAt.2 fun θ => (hw θ).continuousAt
    exact (hg.continuousOn.comp_continuous h1 hmem).mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hcont.intervalIntegrable _ _)]
  have h2 : eexp (-h (2 * π)) (-(2 * π)) = eexp (-h 0) (-0) := by
    have : h (2 * π) = h 0 := by simpa using hper 0
    rw [this, eexp, eexp, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  rw [h2]
  simp

/-- The form in which the contour lemma is used: the mean of `g` on the curve is controlled by
the derivative of `h`. -/
theorem norm_integral_curve_le {g : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hg0 : g 0 = 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hper : Function.Periodic h (2 * π))
    (hR : ∀ θ, Real.exp (-h θ) < R) {b : ℝ} (hb : ∀ θ, |deriv h θ| ≤ b) :
    ‖∫ θ in (0 : ℝ)..2 * π, g (eexp (-h θ) (-θ))‖ ≤
      b * ∫ θ in (0 : ℝ)..2 * π, ‖g (eexp (-h θ) (-θ))‖ := by
  have hmem : ∀ θ, eexp (-h θ) (-θ) ∈ ball (0 : ℂ) R := fun θ => by
    rw [mem_ball_zero_iff, eexp, Complex.norm_exp]
    simpa using hR θ
  have hc : Continuous fun θ : ℝ => g (eexp (-h θ) (-θ)) := by
    refine hg.continuousOn.comp_continuous ?_ hmem
    have := hh.continuous
    unfold eexp
    fun_prop
  have key := integral_contour_eq_zero hR0 hg hg0 hh hper hR
  have e : ∀ θ : ℝ, g (eexp (-h θ) (-θ)) * (((deriv h θ : ℝ) : ℂ) + I) =
      g (eexp (-h θ) (-θ)) * ((deriv h θ : ℝ) : ℂ) + I * g (eexp (-h θ) (-θ)) := fun θ => by ring
  simp only [e] at key
  have i1 : IntervalIntegrable (fun θ : ℝ => g (eexp (-h θ) (-θ)) * ((deriv h θ : ℝ) : ℂ))
      volume 0 (2 * π) := (hc.mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => I * g (eexp (-h θ) (-θ))) volume 0 (2 * π) :=
    (continuous_const.mul hc).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at key
  have h3 : ‖∫ θ in (0 : ℝ)..2 * π, g (eexp (-h θ) (-θ))‖ =
      ‖∫ θ in (0 : ℝ)..2 * π, g (eexp (-h θ) (-θ)) * ((deriv h θ : ℝ) : ℂ)‖ := by
    rw [eq_neg_of_add_eq_zero_left key, norm_neg, norm_mul, norm_I, one_mul]
  rw [h3, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
  refine intervalIntegral.integral_mono_on (by positivity)
    i1.norm
    ((continuous_const.mul hc.norm).intervalIntegrable _ _) fun θ _ => ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
  gcongr
  exact hb θ

/-- The Gaussian moment of 4.2. -/
theorem integrable_moment :
    Integrable fun u : ℝ => (1 + |u|) ^ 6 * Real.exp (-(1 / 2) * u ^ 2) := by
  have h2 : Integrable fun u : ℝ => u ^ 6 * Real.exp (-(1 / 2) * u ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (6 : ℕ))
      (by norm_num)
    simpa only [Real.rpow_natCast] using this
  have h3 : Integrable fun u : ℝ => Real.exp (-(1 / 2) * u ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine ((h3.add h2).const_mul 32).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  have h1 : (1 + |u|) ^ 6 ≤ 32 * (1 + u ^ 6) := by
    have h4 := add_pow_le (zero_le_one) (abs_nonneg u) 6
    have e : |u| ^ 6 = u ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [e] at h4
    norm_num at h4 ⊢
    exact h4
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 32 * (1 + u ^ 6) * Real.exp (-(1 / 2) * u ^ 2) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring

/-- Cauchy–Schwarz for nonnegative square integrable functions. -/
theorem integral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (Real.HolderConjugate.two_two) (f := f) (g := g) hf0 hg0
    (by rw [h2]; exact (memLp_two_iff_integrable_sq hfm).2 hf)
    (by rw [h2]; exact (memLp_two_iff_integrable_sq hgm).2 hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- Cauchy–Schwarz for nonnegative continuous functions on a compact set. -/
theorem setIntegral_mul_le_sqrt {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {S : Set X} (hS : IsCompact S) {f g : X → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hf0 : ∀ x ∈ S, 0 ≤ f x)
    (hg0 : ∀ x ∈ S, 0 ≤ g x) :
    ∫ x in S, f x * g x ∂μ ≤ √(∫ x in S, f x ^ 2 ∂μ) * √(∫ x in S, g x ^ 2 ∂μ) := by
  have hSm := hS.measurableSet
  exact integral_mul_le_sqrt ((ae_restrict_iff' hSm).2 (ae_of_all _ hf0))
    ((ae_restrict_iff' hSm).2 (ae_of_all _ hg0)) (hf.aestronglyMeasurable_of_isCompact hS hSm)
    (hg.aestronglyMeasurable_of_isCompact hS hSm) ((hf.pow 2).integrableOn_compact hS)
    ((hg.pow 2).integrableOn_compact hS)

/-- Iterated integrals over a rectangle. -/
theorem setIntegral_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ℝ}
    (hU : 0 ≤ U) {f : ℝ × ℝ → E} (hf : ContinuousOn f (Icc (-U) U ×ˢ Icc 0 (2 * π))) :
    ∫ p in Icc (-U) U ×ˢ Icc 0 (2 * π), f p =
      ∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, f (u, θ) := by
  have hi : IntegrableOn f (Icc (-U) U ×ˢ Icc 0 (2 * π)) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]

/-- **The weighted estimate** (M19, 4.2), the heart of the almost orthogonality. -/
theorem exists_norm_integral_mul_le : ∃ A : ℝ, 0 < A ∧ ∀ (F : ℝ → ℝ → ℂ) (w : ℝ → ℝ → ℝ)
    (U ε c : ℝ), 0 ≤ U → 0 ≤ ε → 0 < c →
    ContinuousOn (Function.uncurry F) (Icc (-U) U ×ˢ Icc 0 (2 * π)) →
    ContinuousOn (Function.uncurry w) (Icc (-U) U ×ˢ Icc 0 (2 * π)) →
    (∀ u ∈ Icc (-U) U, ‖∫ θ in (0 : ℝ)..2 * π, F u θ‖ ≤
      ε * (1 + |u|) * ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖) →
    (∀ u ∈ Icc (-U) U, ∀ θ ∈ Icc 0 (2 * π),
      |w u θ - Real.exp (-2 * u ^ 2)| ≤ ε * (1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2)) →
    (∀ u ∈ Icc (-U) U, ∀ θ ∈ Icc 0 (2 * π), c * Real.exp (-(5 / 2) * u ^ 2) ≤ w u θ) →
    ‖∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, F u θ * w u θ‖ ≤
      A / √c * ε * √(∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖ ^ 2 * w u θ) := by
  set m : ℝ → ℝ := fun u => (1 + |u|) ^ 6 * Real.exp (-(1 / 2) * u ^ 2) with hm
  have hm0 : ∀ u, 0 ≤ m u := fun u => by positivity
  set J := ∫ u, m u
  refine ⟨√(8 * π * J) + 1, by positivity, ?_⟩
  intro F w U ε c hU hε hc hF hw h1 h2 h3
  set S := Icc (-U) U ×ˢ Icc 0 (2 * π) with hSdef
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hUU : -U ≤ U := by linarith
  have hw0 : ∀ p ∈ S, 0 < w p.1 p.2 := fun p hp =>
    (by positivity : (0 : ℝ) < c * Real.exp (-(5 / 2) * p.1 ^ 2)).trans_le (h3 _ hp.1 _ hp.2)
  set b : ℝ → ℝ := fun u => 2 * ε * (1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2) with hb
  have hbc : Continuous b := by fun_prop
  have hb0 : ∀ u, 0 ≤ b u := fun u => by positivity
  have hF' : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) S := hF
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) S := hw
  have slice : ∀ {E : Type} [TopologicalSpace E] {f : ℝ → ℝ → E},
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) S → ∀ u ∈ Icc (-U) U,
      ContinuousOn (f u) (uIcc 0 (2 * π)) := fun {E} _ {f} hf u hu => by
    rw [uIcc_of_le (by positivity)]
    exact hf.comp (f := fun θ => (u, θ)) (by fun_prop) fun θ hθ => ⟨hu, hθ⟩
  -- the inner integrals
  have hin : ∀ u ∈ Icc (-U) U, ‖∫ θ in (0 : ℝ)..2 * π, F u θ * w u θ‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖ * b u := fun u hu => by
    have c1 := slice hF' u hu
    have c2 := slice hw' u hu
    set E := Real.exp (-2 * u ^ 2)
    have e : ∀ θ, F u θ * w u θ = F u θ * (E : ℂ) + F u θ * ((w u θ - E : ℝ) : ℂ) :=
      fun θ => by push_cast; ring
    have i1 : IntervalIntegrable (fun θ => F u θ * (E : ℂ)) volume 0 (2 * π) :=
      (c1.mul continuousOn_const).intervalIntegrable
    have c3 : ContinuousOn (fun θ => ((w u θ - E : ℝ) : ℂ)) (uIcc 0 (2 * π)) :=
      continuous_ofReal.comp_continuousOn (c2.sub continuousOn_const)
    have i2 : IntervalIntegrable (fun θ => F u θ * ((w u θ - E : ℝ) : ℂ)) volume 0 (2 * π) :=
      (c1.mul c3).intervalIntegrable
    simp only [e]
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_mul_const]
    refine (norm_add_le _ _).trans ?_
    have hEb : (1 + |u|) * E ≤ (1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2) := by
      have : (1 + |u|) ^ 1 ≤ (1 + |u|) ^ 3 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by norm_num)
      rw [pow_one] at this
      have h5 : E ≤ Real.exp (-(3 / 2) * u ^ 2) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
      gcongr
    have a1 : ‖(∫ θ in (0 : ℝ)..2 * π, F u θ) * (E : ℂ)‖ ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖ * (b u / 2) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        intervalIntegral.integral_mul_const]
      have hI : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖ :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
      calc _ ≤ ε * (1 + |u|) * (∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖) * E := by
            gcongr; exact h1 u hu
        _ = (∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖) * (ε * ((1 + |u|) * E)) := by ring
        _ ≤ (∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖) *
            (ε * ((1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2))) := by gcongr
        _ = _ := by simp only [hb]; ring
    have a2 : ‖∫ θ in (0 : ℝ)..2 * π, F u θ * ((w u θ - E : ℝ) : ℂ)‖ ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖ * (b u / 2) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
      refine intervalIntegral.integral_mono_on (by positivity) i2.norm
        (c1.norm.mul continuousOn_const).intervalIntegrable fun θ hθ => ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      have := h2 u hu θ hθ
      have e3 : b u / 2 = ε * (1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2) := by
        simp only [hb]; ring
      rw [e3]
      gcongr
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    ring
  -- the integral over the rectangle
  have cFw : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 * (w p.1 p.2 : ℂ)) S :=
    hF'.mul (continuous_ofReal.comp_continuousOn hw')
  have cFb : ContinuousOn (fun p : ℝ × ℝ => ‖F p.1 p.2‖ * b p.1) S :=
    hF'.norm.mul (hbc.comp continuous_fst).continuousOn
  have outer : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ → E},
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) S →
      IntervalIntegrable (fun u => ∫ θ in (0 : ℝ)..2 * π, f u θ) volume (-U) U :=
    fun {E} _ _ {f} hf => by
      have hi : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) S := hf.integrableOn_compact hS
      rw [IntegrableOn, Measure.volume_eq_prod, hSdef, ← Measure.prod_restrict] at hi
      have := hi.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hUU]
      refine this.congr (ae_of_all _ fun u => ?_)
      simp only
      rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]
  have s1 : ‖∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, F u θ * w u θ‖ ≤
      ∫ p in S, ‖F p.1 p.2‖ * b p.1 := by
    rw [setIntegral_rect hU cFb]
    refine (intervalIntegral.norm_integral_le_integral_norm hUU).trans ?_
    exact intervalIntegral.integral_mono_on hUU (outer cFw).norm (outer cFb) hin
  -- Cauchy–Schwarz
  have csq : ContinuousOn (fun p : ℝ × ℝ => √(w p.1 p.2)) S :=
    Real.continuous_sqrt.comp_continuousOn hw'
  have hsq0 : ∀ p ∈ S, √(w p.1 p.2) ≠ 0 := fun p hp => (Real.sqrt_pos.2 (hw0 p hp)).ne'
  have cf : ContinuousOn (fun p : ℝ × ℝ => ‖F p.1 p.2‖ * √(w p.1 p.2)) S := hF'.norm.mul csq
  have cg : ContinuousOn (fun p : ℝ × ℝ => b p.1 / √(w p.1 p.2)) S :=
    (hbc.comp continuous_fst).continuousOn.div csq hsq0
  have cF2 : ContinuousOn (fun p : ℝ × ℝ => ‖F p.1 p.2‖ ^ 2 * w p.1 p.2) S :=
    (hF'.norm.pow 2).mul hw'
  have s2 := setIntegral_mul_le_sqrt (μ := volume) hS cf cg
    (fun p _ => by positivity) (fun p _ => div_nonneg (hb0 _) (Real.sqrt_nonneg _))
  have e1 : ∫ p in S, ‖F p.1 p.2‖ * b p.1 =
      ∫ p in S, ‖F p.1 p.2‖ * √(w p.1 p.2) * (b p.1 / √(w p.1 p.2)) :=
    setIntegral_congr_fun hS.measurableSet fun p hp => by
      have := hsq0 p hp
      field_simp
  have e2 : ∫ p in S, (‖F p.1 p.2‖ * √(w p.1 p.2)) ^ 2 =
      ∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π, ‖F u θ‖ ^ 2 * w u θ := by
    rw [← setIntegral_rect hU cF2]
    exact setIntegral_congr_fun hS.measurableSet fun p hp => by
      simp only [mul_pow, Real.sq_sqrt (hw0 p hp).le]
  have cm : Continuous fun p : ℝ × ℝ => 4 * ε ^ 2 / c * m p.1 := by fun_prop
  have e3 : ∫ p in S, (b p.1 / √(w p.1 p.2)) ^ 2 ≤ 4 * ε ^ 2 / c * (2 * π * J) := by
    have i3 : ∫ p in S, (b p.1 / √(w p.1 p.2)) ^ 2 ≤
        ∫ p in S, 4 * ε ^ 2 / c * m p.1 := by
      refine setIntegral_mono_on
        ((cg.pow 2).integrableOn_compact hS)
        (cm.continuousOn.integrableOn_compact hS) hS.measurableSet fun p hp => ?_
      have hwp := h3 _ hp.1 _ hp.2
      rw [div_pow, Real.sq_sqrt (hw0 p hp).le, div_le_iff₀ (hw0 p hp)]
      have e5 : b p.1 ^ 2 = 4 * ε ^ 2 / c * m p.1 * (c * Real.exp (-(5 / 2) * p.1 ^ 2)) := by
        have e6 : Real.exp (-(3 / 2) * p.1 ^ 2) ^ 2 =
            Real.exp (-(1 / 2) * p.1 ^ 2) * Real.exp (-(5 / 2) * p.1 ^ 2) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
        simp only [hb, hm]
        rw [mul_pow, e6]
        field_simp
        ring
      rw [e5]
      have := hm0 p.1
      gcongr
    refine i3.trans ?_
    rw [setIntegral_rect hU cm.continuousOn]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have i4 : ∫ u in -U..U, m u ≤ J := by
      rw [intervalIntegral.integral_of_le hUU]
      exact setIntegral_le_integral integrable_moment (ae_of_all _ hm0)
    calc _ ≤ 2 * π * (4 * ε ^ 2 / c * J) := by gcongr
      _ = _ := by ring
  rw [← e1, e2] at s2
  refine s1.trans (s2.trans ?_)
  have e4 : √(4 * ε ^ 2 / c * (2 * π * J)) = √(8 * π * J) / √c * ε := by
    rw [show 4 * ε ^ 2 / c * (2 * π * J) = 8 * π * J / c * ε ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hε, Real.sqrt_div (by positivity)]
  rw [mul_comm]
  gcongr
  refine (Real.sqrt_le_sqrt e3).trans ?_
  rw [e4]
  gcongr
  linarith

end Edge
end CS
