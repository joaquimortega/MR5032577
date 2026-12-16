/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Erfc
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The edge integrals of Section 6

* `integral_exp_mul_norm_erfc_sq`: the identity `∫ e^{-θ²} |erfc((s+iθ)/√2)|² dθ = 2√π erfc(s)`,
  equation (31) of the paper (p. 31).  The paper's derivation
  ("Fourier inversion" at a jump) is replaced by Plancherel's identity on `L¹ ∩ L²` for a
  one-sided Gaussian (Tau Ceti, `MeasureTheory.Integrable.integral_norm_fourier_sq_eq`).
* `lemma62`: Lemma 6.2 (p. 31).  The limit is obtained by dominated convergence (the integrand
  is nonnegative; the tail estimate (30) is not needed, NOTEBOOK N-14) and the value by Tonelli:
  `e^{-(ξ-η)²} erfc(ξ+η) = (4/√π) ∫_{t>δ} e^{-2(ξ-δ+t)²} e^{-2(δ-η-t)²} dt`, which replaces the
  differentiation under the integral sign of p. 32.
* `edgeProfile_zero`, `tendsto_edgeProfile_atBot`, `tendsto_edgeProfile_atTop`: `f(0) = 1/2`,
  `f(-∞) = 1`, `f(∞) = 0` (p. 7), from the closed form
  `∫_a^∞ erfc(t) erfc(-t) dt = -F(a) + √(2/π) erfc(√2 a)` (`integral_Ioi_re_erfc_mul_erfc_neg`).
* `edge_constant`: the constant in the proof of Theorem 1.2 (p. 33).

See `blueprint/M09_EdgeIntegrals.md` for the proofs.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate FourierTransform

namespace CS

/-! ## Identity (31): `∫ e^{-θ²} |erfc((s+iθ)/√2)|² dθ = 2√π erfc(s)` -/

/-- The one-sided Gaussian `h_s(t) = 𝟙_{t>0} e^{-√2 s t - t²}`, whose Fourier transform at
`θ/(√2π)` is `(√π/2) e^{ζ²} erfc ζ`, `ζ = (s+iθ)/√2` (`fourier_edgeH`). -/
noncomputable def edgeH (s : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun t => ((Real.exp (-(√2 * s * t) - t ^ 2) : ℝ) : ℂ)

/-- `|h_s(t)|² = 𝟙_{t>0} e^{s²} e^{-2(t + s/√2)²}`. -/
theorem norm_sq_edgeH (s t : ℝ) :
    ‖edgeH s t‖ ^ 2 =
      (Ioi (0 : ℝ)).indicator (fun t => Real.exp (s ^ 2) * Real.exp (-2 * (t + s / √2) ^ 2)) t := by
  unfold edgeH
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : √2 ≠ 0 := by positivity
    field_simp
    linear_combination (-(2 * t * s * √2) - s ^ 2) * h2
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]
    norm_num

/-- `h_s` is integrable. -/
theorem integrable_edgeH (s : ℝ) : Integrable (edgeH s) := by
  have h : (fun t : ℝ => ((Real.exp (-(√2 * s * t) - t ^ 2) : ℝ) : ℂ)) =
      fun t => ((Real.exp (s ^ 2 / 2) * Real.exp (-1 * (t + s / √2) ^ 2) : ℝ) : ℂ) := by
    ext t
    congr 1
    rw [← Real.exp_add]
    congr 1
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : √2 ≠ 0 := by positivity
    field_simp
    linear_combination (-(2 * t * s * √2) - s ^ 2) * h2
  unfold edgeH
  rw [h]
  exact ((((integrable_exp_neg_mul_sq one_pos).comp_add_right (s / √2)).const_mul
    (Real.exp (s ^ 2 / 2))).ofReal).indicator measurableSet_Ioi

/-- `|h_s|²` is integrable. -/
theorem integrable_norm_sq_edgeH (s : ℝ) : Integrable (fun t => ‖edgeH s t‖ ^ 2) := by
  simp_rw [norm_sq_edgeH]
  exact ((integrable_exp_neg_mul_add_sq two_pos (s / √2)).const_mul _).indicator measurableSet_Ioi

/-- `h_s ∈ L²`. -/
theorem memLp_edgeH (s : ℝ) : MemLp (edgeH s) 2 :=
  (memLp_two_iff_integrable_sq_norm (integrable_edgeH s).aestronglyMeasurable).2
    (integrable_norm_sq_edgeH s)

/-- `∫ |h_s|² = e^{s²} (√π/(2√2)) erfc(s)`. -/
theorem integral_norm_sq_edgeH (s : ℝ) :
    ∫ t : ℝ, ‖edgeH s t‖ ^ 2 = Real.exp (s ^ 2) * (√π / (2 * √2)) * (erfc s).re := by
  simp_rw [norm_sq_edgeH]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_exp_neg_mul_add_sq two_pos, zero_add, mul_assoc]
  have : √2 * (s / √2) = s := by field_simp
  rw [this]

/-- `𝓕 h_s (θ/(√2π)) = ∫_0^∞ e^{-2ζt - t²} dt` with `ζ = (s+iθ)/√2`. -/
theorem fourier_edgeH (s θ : ℝ) :
    𝓕 (edgeH s) (θ / (√2 * π)) =
      ∫ t in Ioi (0 : ℝ), cexp (-(2 * ((s + θ * I) / √2) * t) - t ^ 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold edgeH
  have hind : ∀ v : ℝ, cexp (↑(-2 * π * v * (θ / (√2 * π))) * I) •
      (Ioi (0 : ℝ)).indicator (fun t => ((Real.exp (-(√2 * s * t) - t ^ 2) : ℝ) : ℂ)) v =
      (Ioi (0 : ℝ)).indicator (fun v => cexp (↑(-2 * π * v * (θ / (√2 * π))) * I) *
        ((Real.exp (-(√2 * s * v) - v ^ 2) : ℝ) : ℂ)) v := by
    intro v
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  have hπ : (π : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; exact Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (-((v : ℂ) * s)) * h2

/-- `e^{-θ²} |erfc((s+iθ)/√2)|² = (4/π) e^{-s²} |𝓕 h_s(θ/(√2π))|²`. -/
theorem exp_mul_norm_erfc_sq_eq (s θ : ℝ) :
    Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2 =
      4 / π * Real.exp (-s ^ 2) * ‖𝓕 (edgeH s) (θ / (√2 * π))‖ ^ 2 := by
  rw [erfc_eq_exp_mul_integral, ← fourier_edgeH, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_exp]
  have hζ : ((s : ℂ) + θ * I) / √2 = ((s / √2 : ℝ) : ℂ) + ((θ / √2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hre : (-(((s : ℂ) + θ * I) / √2) ^ 2).re = (θ ^ 2 - s ^ 2) / 2 := by
    rw [hζ]
    simp only [neg_re, sq, mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, add_im]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : √2 ≠ 0 := by positivity
    field_simp
    ring_nf
    rw [h2]
  rw [hre, Real.norm_of_nonneg (by positivity)]
  have hp : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have : √π ≠ 0 := by positivity
  have key : Real.exp (-θ ^ 2) * Real.exp ((θ ^ 2 - s ^ 2) / 2) ^ 2 = Real.exp (-s ^ 2) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, div_pow, hp, ← key]
  ring

/-- `|𝓕 h_s|²` is integrable (Plancherel on `L¹ ∩ L²`, Tau Ceti). -/
theorem integrable_norm_sq_fourier_edgeH (s : ℝ) :
    Integrable (fun ξ : ℝ => ‖𝓕 (edgeH s) ξ‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm
    (integrable_edgeH s).continuous_fourier.aestronglyMeasurable).1
    ((integrable_edgeH s).memLp_fourier_two (memLp_edgeH s))

/-- `θ ↦ e^{-θ²} |erfc((s+iθ)/√2)|²` is integrable on `ℝ`. -/
theorem integrable_exp_mul_norm_erfc_sq (s : ℝ) :
    Integrable (fun θ : ℝ => Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2) := by
  simp_rw [exp_mul_norm_erfc_sq_eq]
  exact ((integrable_norm_sq_fourier_edgeH s).comp_div
    (by positivity : √2 * π ≠ 0)).const_mul _

/-- Identity (31) of the paper (p. 31):
`∫_ℝ e^{-θ²} |erfc((s+iθ)/√2)|² dθ = 2√π erfc(s)`.  Proved with Plancherel's identity for the
one-sided Gaussian `edgeH s` instead of the paper's Fourier inversion at a jump. -/
theorem integral_exp_mul_norm_erfc_sq (s : ℝ) :
    ∫ θ : ℝ, Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2 = 2 * √π * (erfc s).re := by
  simp_rw [exp_mul_norm_erfc_sq_eq]
  rw [integral_const_mul, Measure.integral_comp_div (fun ξ => ‖𝓕 (edgeH s) ξ‖ ^ 2) (√2 * π),
    (integrable_edgeH s).integral_norm_fourier_sq_eq (memLp_edgeH s), integral_norm_sq_edgeH,
    smul_eq_mul, abs_of_pos (by positivity)]
  have he : Real.exp (-s ^ 2) * Real.exp (s ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have : √2 ≠ 0 := by positivity
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  linear_combination (4 * (erfc s).re) * he

/-! ## Lemma 6.2 -/

/-- The truncated `θ`-integral `Φ_T(s) = ∫_{-T}^{T} e^{-θ²} |erfc((s+iθ)/√2)|² dθ`. -/
noncomputable def edgePhi (T s : ℝ) : ℝ :=
  ∫ θ in -T..T, Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2

/-- `Φ_T` is continuous. -/
theorem continuous_edgePhi (T : ℝ) : Continuous (edgePhi T) := by
  unfold edgePhi
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have : Continuous (fun p : ℝ × ℝ => erfc ((p.1 + p.2 * I) / √2)) :=
    continuous_erfc.comp (by fun_prop)
  exact (Real.continuous_exp.comp (by fun_prop)).mul (this.norm.pow 2)

/-- `Φ_T(s) ≥ 0` for `T ≥ 0`. -/
theorem edgePhi_nonneg {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : 0 ≤ edgePhi T s :=
  intervalIntegral.integral_nonneg (by linarith) fun θ _ => by positivity

/-- `Φ_T(s) ≤ 2√π erfc(s)` for `T ≥ 0`. -/
theorem edgePhi_le {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : edgePhi T s ≤ 2 * √π * (erfc s).re := by
  rw [edgePhi, intervalIntegral.integral_of_le (by linarith), ← integral_exp_mul_norm_erfc_sq s]
  exact setIntegral_le_integral (integrable_exp_mul_norm_erfc_sq s)
    (Eventually.of_forall fun θ => by positivity)

/-- `Φ_{T_n}(s) → 2√π erfc(s)` when `T_n → ∞`. -/
theorem tendsto_edgePhi {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (s : ℝ) :
    Tendsto (fun n => edgePhi (T n) s) atTop (𝓝 (2 * √π * (erfc s).re)) := by
  rw [← integral_exp_mul_norm_erfc_sq s]
  exact intervalIntegral_tendsto_integral (integrable_exp_mul_norm_erfc_sq s)
    (tendsto_neg_atTop_atBot.comp hT) hT

/-- The innermost integral of Lemma 6.2 in terms of `Φ_T`. -/
theorem intervalIntegral_lemma62_theta (T ξ η : ℝ) :
    ∫ θ in -T..T, Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2 =
      Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η) := by
  rw [edgePhi, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [sub_eq_add_neg, Real.exp_add, Complex.ofReal_add]
  ring

/-- The limit of the two inner integrals of Lemma 6.2:
`H_δ(η) = ∫_{ξ>δ} e^{-(ξ-η)²} 2√π erfc(ξ+η) dξ`. -/
noncomputable def edgeInner (δ η : ℝ) : ℝ :=
  ∫ ξ in Ioi δ, Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re)

/-- The integrand of `H_δ(η)` is integrable on `ℝ` (it is at most `4√π e^{-(ξ-η)²}`). -/
theorem integrable_edgeInner_integrand (η : ℝ) :
    Integrable (fun ξ : ℝ => Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re)) := by
  refine Integrable.mono' (((integrable_exp_neg_mul_sq one_pos).comp_sub_right η).const_mul
    (4 * √π)) (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun ξ => ?_)
  · exact (Real.continuous_exp.comp (by fun_prop)).mul (continuous_const.mul
      (continuous_re_erfc.comp (by fun_prop)))
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by positivity) (re_erfc_nonneg _)))]
    have h2 := re_erfc_le_two (ξ + η)
    have hp : 0 ≤ √π := Real.sqrt_nonneg _
    have key : 2 * √π * (erfc (ξ + η : ℝ)).re ≤ 4 * √π := by nlinarith
    simp only [neg_mul, one_mul]
    calc Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re)
        ≤ Real.exp (-(ξ - η) ^ 2) * (4 * √π) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = 4 * √π * Real.exp (-(ξ - η) ^ 2) := by ring

/-- `H_δ(η) ≥ 0`. -/
theorem edgeInner_nonneg (δ η : ℝ) : 0 ≤ edgeInner δ η :=
  setIntegral_nonneg measurableSet_Ioi fun ξ _ =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (re_erfc_nonneg _))

/-- `H_δ` is strongly measurable (a parametric integral of a continuous function). -/
theorem stronglyMeasurable_edgeInner (δ : ℝ) : StronglyMeasurable (edgeInner δ) := by
  have hG : Continuous (fun p : ℝ × ℝ =>
      Real.exp (-(p.2 - p.1) ^ 2) * (2 * √π * (erfc (p.2 + p.1 : ℝ)).re)) :=
    (Real.continuous_exp.comp (by fun_prop)).mul (continuous_const.mul
      (continuous_re_erfc.comp (by fun_prop)))
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi δ)))

/-- For `δ ≤ b` and `T ≥ 0`: `0 ≤ ∫_δ^b e^{-(ξ-η)²} Φ_T(ξ+η) dξ ≤ H_δ(η)`. -/
theorem intervalIntegral_le_edgeInner {δ b T : ℝ} (hδb : δ ≤ b) (hT : 0 ≤ T) (η : ℝ) :
    0 ≤ ∫ ξ in δ..b, Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η) ∧
      ∫ ξ in δ..b, Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η) ≤ edgeInner δ η := by
  have hk : Continuous (fun ξ => Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η)) :=
    (Real.continuous_exp.comp (by fun_prop)).mul ((continuous_edgePhi T).comp (by fun_prop))
  refine ⟨intervalIntegral.integral_nonneg hδb fun ξ _ =>
    mul_nonneg (Real.exp_pos _).le (edgePhi_nonneg hT _), ?_⟩
  rw [intervalIntegral.integral_of_le hδb, edgeInner]
  calc ∫ ξ in Ioc δ b, Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η)
      ≤ ∫ ξ in Ioc δ b, Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re) := by
        refine setIntegral_mono_on (hk.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrable_edgeInner_integrand η).integrableOn measurableSet_Ioc fun ξ _ => ?_
        exact mul_le_mul_of_nonneg_left (edgePhi_le hT _) (Real.exp_pos _).le
    _ ≤ _ := by
        refine setIntegral_mono_set (integrable_edgeInner_integrand η).integrableOn ?_
          (Eventually.of_forall Ioc_subset_Ioi_self)
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ξ _ =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (re_erfc_nonneg _)))

/-- The `ξ`-limit (dominated convergence; `ε_n`, `T_n` need not be monotone). -/
theorem tendsto_lemma62_xi (δ η : ℝ) {T ε : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n => ∫ ξ in δ..ε n, Real.exp (-(ξ - η) ^ 2) * edgePhi (T n) (ξ + η)) atTop
      (𝓝 (edgeInner δ η)) := by
  set k : ℕ → ℝ → ℝ := fun n ξ => Real.exp (-(ξ - η) ^ 2) * edgePhi (T n) (ξ + η)
  set g : ℝ → ℝ := fun ξ => Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re)
  have hkc : ∀ n, Continuous (k n) := fun n =>
    (Real.continuous_exp.comp (by fun_prop)).mul ((continuous_edgePhi (T n)).comp (by fun_prop))
  have hlim : edgeInner δ η = ∫ ξ, (Ioi δ).indicator g ξ := by
    rw [integral_indicator measurableSet_Ioi]; rfl
  rw [hlim]
  have heq : (fun n => ∫ ξ, (Ioc δ (ε n)).indicator (k n) ξ) =ᶠ[atTop]
      fun n => ∫ ξ in δ..ε n, k n ξ := by
    filter_upwards [hε.eventually_ge_atTop δ] with n hn
    rw [intervalIntegral.integral_of_le hn, integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ => 4 * √π * Real.exp (-1 * (ξ - η) ^ 2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n =>
      (hkc n).aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [hT.eventually_ge_atTop 0] with n hn
    refine Eventually.of_forall fun ξ => ?_
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (edgePhi_nonneg hn _))]
    have h1 := edgePhi_le hn (ξ + η)
    have h2 := re_erfc_le_two (ξ + η)
    have h3 : edgePhi (T n) (ξ + η) ≤ 4 * √π := by nlinarith [Real.sqrt_nonneg π]
    simp only [neg_mul, one_mul]
    nlinarith [Real.exp_pos (-(ξ - η) ^ 2)]
  · exact ((integrable_exp_neg_mul_sq one_pos).comp_sub_right η).const_mul _
  · refine Eventually.of_forall fun ξ => ?_
    by_cases hξ : δ < ξ
    · have hev : (fun n => (Ioc δ (ε n)).indicator (k n) ξ) =ᶠ[atTop] fun n => k n ξ := by
        filter_upwards [hε.eventually_ge_atTop ξ] with n hn
        exact Set.indicator_of_mem (show ξ ∈ Ioc δ (ε n) from ⟨hξ, hn⟩) _
      rw [Set.indicator_of_mem (show ξ ∈ Ioi δ from hξ)]
      exact ((tendsto_edgePhi hT (ξ + η)).const_mul _).congr' hev.symm
    · have h1 : ∀ n, (Ioc δ (ε n)).indicator (k n) ξ = 0 := fun n =>
        Set.indicator_of_notMem (show ξ ∉ Ioc δ (ε n) from fun h => hξ h.1) _
      rw [Set.indicator_of_notMem (show ξ ∉ Ioi δ from hξ)]
      simp only [h1]
      exact tendsto_const_nhds

/-- The key identity for Tonelli: for all real `δ, ξ, η`,
`e^{-(ξ-η)²} 2√π erfc(ξ+η) = 8 ∫_{t>δ} e^{-2(ξ-δ+t)²} e^{-2(δ-η-t)²} dt`. -/
theorem exp_mul_erfc_eq_integral (δ ξ η : ℝ) :
    Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re) =
      ∫ t in Ioi δ, 8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2)) := by
  have h1 : ∀ t : ℝ, 8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2)) =
      8 * Real.exp (-(ξ - η) ^ 2) * Real.exp (-4 * (t + ((ξ + η) / 2 - δ)) ^ 2) := by
    intro t
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_Ioi_exp_neg_mul_add_sq (by norm_num : (0 : ℝ) < 4)]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, show 2 * (δ + ((ξ + η) / 2 - δ)) = ξ + η by ring]
  ring

/-- `∫_{ξ>δ} e^{-2(ξ-δ+t)²} dξ = (√π/(2√2)) erfc(√2 t)`. -/
theorem integral_Ioi_exp_xi (δ t : ℝ) :
    ∫ ξ in Ioi δ, Real.exp (-2 * (ξ - δ + t) ^ 2) = √π / (2 * √2) * (erfc (√2 * t : ℝ)).re := by
  have h := integral_Ioi_exp_neg_mul_add_sq two_pos δ (t - δ)
  simp only [add_sub_cancel] at h
  rw [← h]
  congr 1; ext ξ; ring_nf

/-- `∫_{η<δ} e^{-2(δ-η-t)²} dη = (√π/(2√2)) erfc(-√2 t)`. -/
theorem integral_Iic_exp_eta (δ t : ℝ) :
    ∫ η in Iic δ, Real.exp (-2 * (δ - η - t) ^ 2) =
      √π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re := by
  have h := integral_Iic_exp_neg_mul_add_sq two_pos δ (t - δ)
  simp only [add_sub_cancel] at h
  rw [← h]
  congr 1; ext η; ring_nf

/-- After Tonelli: the triple integral factorises. -/
theorem lintegral_triple_edge (δ : ℝ) :
    ∫⁻ η in Iic δ, ∫⁻ ξ in Ioi δ, ∫⁻ t in Ioi δ,
        ENNReal.ofReal (8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2))) =
      ∫⁻ t in Ioi δ, ENNReal.ofReal (8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
        (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re))) := by
  have hA : ∀ t : ℝ, ∫⁻ ξ in Ioi δ, ENNReal.ofReal (Real.exp (-2 * (ξ - δ + t) ^ 2)) =
      ENNReal.ofReal (√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) := by
    intro t
    have hi : Integrable (fun ξ : ℝ => Real.exp (-2 * (ξ - δ + t) ^ 2)) := by
      have := integrable_exp_neg_mul_add_sq two_pos (t - δ)
      refine this.congr (Eventually.of_forall fun ξ => ?_)
      simp only
      ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_Ioi_exp_xi]
  have hB : ∀ t : ℝ, ∫⁻ η in Iic δ, ENNReal.ofReal (Real.exp (-2 * (δ - η - t) ^ 2)) =
      ENNReal.ofReal (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re) := by
    intro t
    have hi : Integrable (fun η : ℝ => Real.exp (-2 * (δ - η - t) ^ 2)) := by
      have := integrable_exp_neg_mul_add_sq two_pos (t - δ)
      refine this.congr (Eventually.of_forall fun η => ?_)
      simp only
      ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_Iic_exp_eta]
  have step1 : ∀ η : ℝ, ∫⁻ ξ in Ioi δ, ∫⁻ t in Ioi δ,
        ENNReal.ofReal (8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2))) =
      ∫⁻ t in Ioi δ, ENNReal.ofReal (8 * Real.exp (-2 * (δ - η - t) ^ 2)) *
        ENNReal.ofReal (√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) := by
    intro η
    have hm : Continuous (fun p : ℝ × ℝ =>
        8 * (Real.exp (-2 * (p.1 - δ + p.2) ^ 2) * Real.exp (-2 * (δ - η - p.2) ^ 2))) := by
      fun_prop
    rw [lintegral_lintegral_swap (f := fun ξ t => ENNReal.ofReal
      (8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2))))
      (ENNReal.measurable_ofReal.comp hm.measurable).aemeasurable]
    refine lintegral_congr fun t => ?_
    rw [← hA t, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [step1]
  have hac : Continuous (fun t : ℝ => √π / (2 * √2) * (erfc (√2 * t : ℝ)).re) :=
    continuous_const.mul (continuous_re_erfc.comp (by fun_prop))
  have hm2 : Continuous (fun p : ℝ × ℝ => 8 * Real.exp (-2 * (δ - p.1 - p.2) ^ 2)) := by
    fun_prop
  rw [lintegral_lintegral_swap (f := fun η t => ENNReal.ofReal
      (8 * Real.exp (-2 * (δ - η - t) ^ 2)) *
      ENNReal.ofReal (√π / (2 * √2) * (erfc (√2 * t : ℝ)).re))
    ((ENNReal.measurable_ofReal.comp hm2.measurable).mul
    (ENNReal.measurable_ofReal.comp (hac.measurable.comp measurable_snd))).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have h8 : ∫⁻ η in Iic δ, ENNReal.ofReal (8 * Real.exp (-2 * (δ - η - t) ^ 2)) =
      ENNReal.ofReal 8 * ENNReal.ofReal (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re) := by
    rw [← hB t, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
  have hb0 : 0 ≤ √π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re :=
    mul_nonneg (by positivity) (re_erfc_nonneg _)
  rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `∫_{t>δ} π erfc(√2t) erfc(-√2t) dt = (π/√2) ∫_{t>√2δ} erfc(t) erfc(-t) dt`. -/
theorem integral_Ioi_erfc_sqrt_two (δ : ℝ) :
    ∫ t in Ioi δ, 8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
        (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re)) =
      π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re := by
  have h1 : ∀ t : ℝ, 8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
      (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re)) =
      (fun u : ℝ => π * (erfc u * erfc (-u)).re) (√2 * t) := by
    intro t
    simp only
    rw [re_erfc_mul_erfc_neg, ← Complex.ofReal_neg]
    have : √2 ≠ 0 := by positivity
    have hp : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hp, h2]
    ring
  simp_rw [h1]
  rw [integral_comp_mul_left_Ioi (fun u : ℝ => π * (erfc u * erfc (-u)).re) δ
    (by positivity : (0 : ℝ) < √2), integral_const_mul, smul_eq_mul]
  field_simp

/-- `8 a(t) b(t) = π E(√2 t)`, with `a(t) = (√π/(2√2)) erfc(√2t)` and
`b(t) = (√π/(2√2)) erfc(-√2t)`. -/
theorem eight_mul_edge_ab (t : ℝ) :
    8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
      (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re)) =
      (fun u : ℝ => π * (erfc u * erfc (-u)).re) (√2 * t) := by
  simp only
  rw [re_erfc_mul_erfc_neg, ← Complex.ofReal_neg]
  have : √2 ≠ 0 := by positivity
  have hp : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hp, h2]
  ring

/-- The value of Lemma 6.2 as a lintegral (Tonelli). -/
theorem lintegral_edgeInner (δ : ℝ) :
    ∫⁻ η in Iic δ, ENNReal.ofReal (edgeInner δ η) =
      ENNReal.ofReal (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re) := by
  have h1 : ∀ η, ENNReal.ofReal (edgeInner δ η) = ∫⁻ ξ in Ioi δ, ∫⁻ t in Ioi δ,
      ENNReal.ofReal (8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2))) := by
    intro η
    rw [edgeInner, ofReal_integral_eq_lintegral_ofReal
      (integrable_edgeInner_integrand η).integrableOn (Eventually.of_forall fun ξ =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (re_erfc_nonneg _)))]
    refine lintegral_congr fun ξ => ?_
    have hi : Integrable (fun t : ℝ =>
        8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2))) := by
      have hA := (integrable_exp_neg_mul_add_sq two_pos (ξ - δ)).const_mul 8
      refine hA.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hB : Real.exp (-2 * (δ - η - t) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (δ - η - t)])
      have he : Real.exp (-2 * (ξ - δ + t) ^ 2) = Real.exp (-2 * (t + (ξ - δ)) ^ 2) := by
        ring_nf
      rw [he]
      nlinarith [Real.exp_pos (-2 * (t + (ξ - δ)) ^ 2)]
    rw [exp_mul_erfc_eq_integral δ ξ η, ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun t => by positivity)]
  simp_rw [h1]
  rw [lintegral_triple_edge]
  have hi2 : IntegrableOn (fun t : ℝ => 8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
      (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re))) (Ioi δ) := by
    simp_rw [eight_mul_edge_ab]
    exact ((integrable_re_erfc_mul_erfc_neg.comp_mul_left' (by positivity : √2 ≠ 0)).const_mul
      π).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun t =>
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (re_erfc_nonneg _))
      (mul_nonneg (by positivity) (re_erfc_nonneg _)))), integral_Ioi_erfc_sqrt_two]

/-- `H_δ` is integrable on `(-∞, δ]`. -/
theorem integrableOn_edgeInner (δ : ℝ) : IntegrableOn (edgeInner δ) (Iic δ) := by
  refine ⟨(stronglyMeasurable_edgeInner δ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (edgeInner_nonneg δ)),
    lintegral_edgeInner]
  exact ENNReal.ofReal_lt_top

/-- `∫_{η<δ} H_δ(η) dη = (π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt`. -/
theorem integral_edgeInner (δ : ℝ) :
    ∫ η in Iic δ, edgeInner δ η = π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (edgeInner_nonneg δ))
    (stronglyMeasurable_edgeInner δ).aestronglyMeasurable, lintegral_edgeInner,
    ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ =>
    re_erfc_mul_erfc_neg_nonneg t)

/-- The `η`-limit (dominated convergence). -/
theorem tendsto_lemma62_eta (δ : ℝ) {T ε : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n => ∫ η in -ε n..δ, ∫ ξ in δ..ε n,
        Real.exp (-(ξ - η) ^ 2) * edgePhi (T n) (ξ + η)) atTop
      (𝓝 (∫ η in Iic δ, edgeInner δ η)) := by
  set H : ℕ → ℝ → ℝ := fun n η => ∫ ξ in δ..ε n, Real.exp (-(ξ - η) ^ 2) * edgePhi (T n) (ξ + η)
  have hHc : ∀ n, Continuous (H n) := fun n => by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (Real.continuous_exp.comp (by fun_prop)).mul
      ((continuous_edgePhi (T n)).comp (by fun_prop))
  rw [← integral_indicator measurableSet_Iic]
  have heq : (fun n => ∫ η, (Ioc (-ε n) δ).indicator (H n) η) =ᶠ[atTop]
      fun n => ∫ η in -ε n..δ, H n η := by
    filter_upwards [hε.eventually_ge_atTop (-δ)] with n hn
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence ((Iic δ).indicator (edgeInner δ)) ?_ ?_
    ((integrableOn_edgeInner δ).integrable_indicator measurableSet_Iic) ?_
  · exact Eventually.of_forall fun n =>
      (hHc n).aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [hT.eventually_ge_atTop 0, hε.eventually_ge_atTop δ] with n hn hn'
    refine Eventually.of_forall fun η => ?_
    by_cases hη : η ∈ Ioc (-ε n) δ
    · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (show η ∈ Iic δ from hη.2)]
      have h := intervalIntegral_le_edgeInner hn' hn η
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    · rw [Set.indicator_of_notMem hη, norm_zero]
      exact Set.indicator_nonneg (fun η _ => edgeInner_nonneg δ η) η
  · refine Eventually.of_forall fun η => ?_
    by_cases hη : η ≤ δ
    · have hev : (fun n => (Ioc (-ε n) δ).indicator (H n) η) =ᶠ[atTop] fun n => H n η := by
        filter_upwards [hε.eventually_gt_atTop (-η)] with n hn
        exact Set.indicator_of_mem (show η ∈ Ioc (-ε n) δ from ⟨by linarith, hη⟩) _
      rw [Set.indicator_of_mem (show η ∈ Iic δ from hη)]
      exact (tendsto_lemma62_xi δ η hT hε).congr' hev.symm
    · have h1 : ∀ n, (Ioc (-ε n) δ).indicator (H n) η = 0 := fun n =>
        Set.indicator_of_notMem (show η ∉ Ioc (-ε n) δ from fun h => hη h.2) _
      rw [Set.indicator_of_notMem (show η ∉ Iic δ from hη)]
      simp only [h1]
      exact tendsto_const_nhds

/-- Lemma 6.2 (p. 31), with `c = √ΔQ(z₀)/|φ'(z₀)|` and `ε_n = M √(log n) → ∞`.  The limit holds by
dominated convergence (NOTEBOOK N-14: the tail estimate (30) is not needed); its value is
computed by Tonelli instead of the differentiation in `t` on p. 32. -/
theorem lemma62 (δ c : ℝ) (hc : 0 < c) (ε : ℕ → ℝ) (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n : ℕ => ∫ η in -ε n..δ, ∫ ξ in δ..ε n,
        ∫ θ in -(c * √(Real.log n))..(c * √(Real.log n)),
          Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) atTop
      (𝓝 (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re)) := by
  have hT : Tendsto (fun n : ℕ => c * √(Real.log n)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul_atTop hc
  simp_rw [intervalIntegral_lemma62_theta]
  rw [← integral_edgeInner δ]
  exact tendsto_lemma62_eta δ hT hε

/-! ## The function `f(δ)` of Theorem 1.2 -/

/-- An antiderivative of `erfc(t) erfc(-t) - (4/π) e^{-2t²}`:
`F(t) = t erfc(t) erfc(-t) - e^{-t²} (erfc(-t) - erfc(t)) / √π`. -/
noncomputable def edgeAntideriv (t : ℝ) : ℝ :=
  t * (erfc t * erfc (-t)).re - Real.exp (-t ^ 2) * ((erfc (-t)).re - (erfc t).re) / √π

/-- `F' = erfc(t) erfc(-t) - (4/π) e^{-2t²}`. -/
theorem hasDerivAt_edgeAntideriv (t : ℝ) :
    HasDerivAt edgeAntideriv ((erfc t * erfc (-t)).re - 4 / π * Real.exp (-2 * t ^ 2)) t := by
  have hF : edgeAntideriv = fun t : ℝ => t * ((erfc t).re * (erfc (-t)).re) -
      Real.exp (-t ^ 2) * ((erfc (-t)).re - (erfc t).re) / √π := by
    ext t; rw [edgeAntideriv, re_erfc_mul_erfc_neg]
  rw [hF, re_erfc_mul_erfc_neg]
  have h1 := hasDerivAt_re_erfc t
  have h2 := hasDerivAt_re_erfc_neg t
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-t ^ 2) * (-(2 * t))) t := by
    have := ((hasDerivAt_id t).fun_pow 2).neg.exp
    simpa using this
  have := ((hasDerivAt_id t).mul (h1.mul h2)).sub ((h3.mul (h2.sub h1)).div_const √π)
  convert this using 1
  · ext y; simp
  · simp only [Pi.mul_apply, Pi.sub_apply, id]
    have hp : (4 : ℝ) / π = 4 / (√π * √π) := by rw [Real.mul_self_sqrt Real.pi_pos.le]
    have : √π ≠ 0 := by positivity
    have he : Real.exp (-2 * t ^ 2) = Real.exp (-t ^ 2) * Real.exp (-t ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [he, hp]
    field_simp
    ring

/-- `|t| e^{-t²} ≤ e^{-t²/2}`. -/
theorem abs_mul_exp_neg_sq_le (t : ℝ) : |t| * Real.exp (-t ^ 2) ≤ Real.exp (-t ^ 2 / 2) := by
  have h1 : |t| ≤ Real.exp (t ^ 2 / 2) := by
    nlinarith [Real.add_one_le_exp (t ^ 2 / 2), sq_abs t, sq_nonneg (|t| - 1)]
  calc |t| * Real.exp (-t ^ 2) ≤ Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) := by gcongr
    _ = Real.exp (-t ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf

/-- `|F(t)| ≤ 4 e^{-t²/2}` (so `F → 0` at `±∞`). -/
theorem abs_edgeAntideriv_le (t : ℝ) : |edgeAntideriv t| ≤ 4 * Real.exp (-t ^ 2 / 2) := by
  have hE0 := re_erfc_mul_erfc_neg_nonneg t
  have hE := re_erfc_mul_erfc_neg_le t
  have ha := abs_mul_exp_neg_sq_le t
  have h0 := re_erfc_nonneg t
  have h0' := re_erfc_nonneg (-t)
  have h2 := re_erfc_le_two t
  have h2' := re_erfc_le_two (-t)
  rw [Complex.ofReal_neg] at h0' h2'
  have hpi : 1 ≤ √π := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have hd : |(erfc (-t)).re - (erfc t).re| ≤ 2 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hexp : Real.exp (-t ^ 2) ≤ Real.exp (-t ^ 2 / 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])
  have hepos := Real.exp_pos (-t ^ 2)
  have t1 : |t * (erfc t * erfc (-t)).re| ≤ 2 * Real.exp (-t ^ 2 / 2) := by
    rw [abs_mul, abs_of_nonneg hE0]
    nlinarith [abs_nonneg t]
  have t2 : |Real.exp (-t ^ 2) * ((erfc (-t)).re - (erfc t).re) / √π| ≤
      2 * Real.exp (-t ^ 2 / 2) := by
    rw [abs_div, abs_mul, abs_of_pos hepos, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos),
      div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
    nlinarith [mul_le_mul_of_nonneg_left hd hepos.le,
      mul_le_mul_of_nonneg_left hpi (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-t ^ 2 / 2))]
  unfold edgeAntideriv
  calc _ ≤ |t * (erfc t * erfc (-t)).re| +
        |Real.exp (-t ^ 2) * ((erfc (-t)).re - (erfc t).re) / √π| := abs_sub _ _
    _ ≤ _ := by linarith

/-- `4 e^{-t²/2} → 0` as `t → +∞`. -/
theorem tendsto_exp_neg_sq_div_two_atTop :
    Tendsto (fun t : ℝ => 4 * Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos)
  have := h.const_mul 4
  simpa [Function.comp_def, neg_div] using this

/-- `4 e^{-t²/2} → 0` as `t → -∞`. -/
theorem tendsto_exp_neg_sq_div_two_atBot :
    Tendsto (fun t : ℝ => 4 * Real.exp (-t ^ 2 / 2)) atBot (𝓝 0) := by
  have := tendsto_exp_neg_sq_div_two_atTop.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, neg_sq] using this

/-- `F(t) → 0` as `t → +∞`. -/
theorem tendsto_edgeAntideriv_atTop : Tendsto edgeAntideriv atTop (𝓝 0) :=
  squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact abs_edgeAntideriv_le t)
    tendsto_exp_neg_sq_div_two_atTop

/-- `F(t) → 0` as `t → -∞`. -/
theorem tendsto_edgeAntideriv_atBot : Tendsto edgeAntideriv atBot (𝓝 0) :=
  squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact abs_edgeAntideriv_le t)
    tendsto_exp_neg_sq_div_two_atBot

/-- Closed form: `∫_a^∞ erfc(t) erfc(-t) dt = -F(a) + √2/√π · erfc(√2 a)`. -/
theorem integral_Ioi_re_erfc_mul_erfc_neg (a : ℝ) :
    ∫ t in Ioi a, (erfc t * erfc (-t)).re = -edgeAntideriv a + √2 / √π * (erfc (√2 * a)).re := by
  have hi1 : Integrable (fun t : ℝ => (erfc t * erfc (-t)).re) := integrable_re_erfc_mul_erfc_neg
  have hi2 : Integrable (fun t : ℝ => 4 / π * Real.exp (-2 * t ^ 2)) :=
    (integrable_exp_neg_mul_sq two_pos).const_mul _
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_edgeAntideriv a).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_edgeAntideriv x) (hi1.sub hi2).integrableOn tendsto_edgeAntideriv_atTop
  rw [integral_sub hi1.integrableOn hi2.integrableOn, integral_const_mul] at hF
  have hG := integral_Ioi_exp_neg_mul_add_sq two_pos a 0
  simp only [add_zero] at hG
  rw [hG] at hF
  have : √2 ≠ 0 := by positivity
  have : √π ≠ 0 := by positivity
  have hc : (4 / π * (√π / (2 * √2))) = √2 / √π := by
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [← mul_assoc, hc] at hF
  push_cast at hF ⊢
  linarith

/-- Closed form of `f(δ) = √(2π) ∫_δ^∞ erfc(t) erfc(-t)/4 dt`. -/
theorem edgeProfile_eq (δ : ℝ) :
    edgeProfile δ = √(2 * π) / 4 * (-edgeAntideriv δ + √2 / √π * (erfc (√2 * δ)).re) := by
  rw [edgeProfile, integral_div, integral_Ioi_re_erfc_mul_erfc_neg]
  ring

/-- `f(0) = 1/2` (p. 7). -/
theorem edgeProfile_zero : edgeProfile 0 = 1 / 2 := by
  rw [edgeProfile_eq]
  have h0 : edgeAntideriv 0 = 0 := by simp [edgeAntideriv]
  rw [h0, Complex.ofReal_zero, mul_zero, erfc_zero, Complex.one_re,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have : (0 : ℝ) < √π := by positivity
  field_simp
  nlinarith [h2]

/-- `f(δ) → 1` as `δ → -∞` (p. 7). -/
theorem tendsto_edgeProfile_atBot : Tendsto edgeProfile atBot (𝓝 1) := by
  have h1 : Tendsto (fun δ : ℝ => (erfc (√2 * δ)).re) atBot (𝓝 2) := by
    have := tendsto_re_erfc_atBot.comp
      (Filter.Tendsto.const_mul_atBot (by positivity : (0 : ℝ) < √2) tendsto_id)
    simpa [Function.comp_def] using this
  have h := ((tendsto_edgeAntideriv_atBot.neg.add (h1.const_mul (√2 / √π))).const_mul
    (√(2 * π) / 4))
  have hv : √(2 * π) / 4 * (-0 + √2 / √π * 2) = 1 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √π ≠ 0 := by positivity
    field_simp
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination 2 * h2
  rw [hv] at h
  exact h.congr fun δ => (edgeProfile_eq δ).symm

/-- `f(δ) → 0` as `δ → +∞` (p. 7). -/
theorem tendsto_edgeProfile_atTop : Tendsto edgeProfile atTop (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => (erfc (√2 * δ)).re) atTop (𝓝 0) := by
    have := tendsto_re_erfc_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < √2) tendsto_id)
    simpa [Function.comp_def] using this
  have h := ((tendsto_edgeAntideriv_atTop.neg.add (h1.const_mul (√2 / √π))).const_mul
    (√(2 * π) / 4))
  simp only [neg_zero, mul_zero, add_zero] at h
  exact h.congr fun δ => (edgeProfile_eq δ).symm

/-- The constant in the proof of Theorem 1.2 (p. 33):
`(1/π²)(1/4)(π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt = f(√2δ)/(2π√π)`. -/
theorem edge_constant (δ : ℝ) :
    1 / π ^ 2 * (1 / 4) * (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re) =
      edgeProfile (√2 * δ) / (2 * π * √π) := by
  rw [edgeProfile, integral_div, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have : (0 : ℝ) < √2 := by positivity
  have : (0 : ℝ) < √π := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end CS
