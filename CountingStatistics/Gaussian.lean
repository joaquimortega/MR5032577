/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.GaussEnergy
import CountingStatistics.Kernel

/-!
# Gaussian moments (module M03)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, Section 5, pp. 22–26.

This file collects the Gaussian computations in the plane used in Section 5 of the paper, all
with respect to the area measure `dA = dx dy / π` (`CS.dA`), and the elementary properties of the
Gaussian model energy `CS.gaussEnergy` of `GaussEnergy.lean`.  See `blueprint/M03_Gaussian.md`
for the detailed proofs.

## Main results

* `CS.lintegral_norm_rpow_mul_exp_dA`: `∫ |h|^k e^{-b|h|²} dA(h) = Γ(k/2+1) / b^{k/2+1}`.
* `CS.lintegral_abs_clm_mul_exp_dA`: `∫ |ℓ(h)| e^{-b|h|²} dA(h) = ‖ℓ‖ / (√π b^{3/2})` for a real
  linear functional `ℓ`; this replaces the computation with `∫_0^{2π} |cos θ| dθ = 4` of the
  paper (p. 26).
* tail bounds over `{|h| ≥ R}` and the truncated directional moment;
* moments of the model kernel `modelKernel a n w (w + h) = n² a(w)² e^{-n a(w) |h|²}`;
* the majorant `majKernel` of the model kernel with a perturbed coefficient (proof of
  Lemma 5.6, p. 25);
* `CS.gaussEnergy3_le` and basic properties of `CS.gaussEnergy`: change of variables `z = w + h`,
  locality in the coefficient `a`, monotonicity in the radius, triangle inequality, finiteness.

## Implementation notes

Inside `open Complex`, the real Gamma integral must be written
`_root_.integral_rpow_mul_exp_neg_mul_rpow` (it is shadowed by `Complex.…`).
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## The area measure `dA`

`CS.sFinite_dA` and `CS.lintegral_dA` are in `Kernel.lean` (module M01). -/

instance isAddLeftInvariant_dA : dA.IsAddLeftInvariant := by unfold dA; infer_instance

instance isAddRightInvariant_dA : dA.IsAddRightInvariant := by unfold dA; infer_instance

/-- `∫_s f dA = π⁻¹ ∫_s f dx dy`. -/
theorem setLIntegral_dA (f : ℂ → ℝ≥0∞) (s : Set ℂ) :
    ∫⁻ z in s, f z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z in s, f z := by
  rw [dA, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- The `dA`-area of a disc of radius `r` is `r²`. -/
theorem dA_ball (w : ℂ) (r : ℝ) : dA (ball w r) = ENNReal.ofReal r ^ 2 := by
  simp only [dA, smul_apply, smul_eq_mul, Complex.volume_ball]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, mul_one]

/-- Compact sets have finite `dA`-area. -/
theorem dA_lt_top {K : Set ℂ} (hK : IsCompact K) : dA K < ∞ := by
  simp only [dA, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by simp [Real.pi_pos])) hK.measure_lt_top

/-- Translation `z = w + h` in a disc integral (translation invariance of `dA`). -/
theorem setLIntegral_ball_eq (F : ℂ → ℝ≥0∞) (w : ℂ) (r : ℝ) :
    ∫⁻ z in ball w r, F z ∂dA = ∫⁻ h in ball (0 : ℂ) r, F (w + h) ∂dA := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left_eq_self _ w]
  congr 1
  ext h
  by_cases hh : h ∈ ball (0 : ℂ) r
  · have : w + h ∈ ball w r := by simpa [dist_eq_norm] using hh
    simp [indicator_of_mem hh, indicator_of_mem this]
  · have : w + h ∉ ball w r := by simpa [dist_eq_norm] using hh
    simp [indicator_of_notMem hh, indicator_of_notMem this]

/-- `w ↦ ∫_{B(w,r)} F(w, z) dA(z)` is measurable for jointly measurable `F`. -/
theorem measurable_setLIntegral_ball {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable fun w => ∫⁻ z in ball w r, F w z ∂dA := by
  have hS : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have : (fun w => ∫⁻ z in ball w r, F w z ∂dA) = fun w => ∫⁻ z,
      {p : ℂ × ℂ | dist p.2 p.1 < r}.indicator (Function.uncurry F) (w, z) ∂dA := by
    funext w
    rw [← lintegral_indicator measurableSet_ball]
    congr 1
  rw [this]
  exact (hF.indicator hS).lintegral_prod_right'

/-- `r_n = M log n / √n → 0`. -/
theorem tendsto_radius (M : ℝ) :
    Tendsto (fun n : ℕ => M * Real.log n / √n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have h2 := (h.comp tendsto_natCast_atTop_atTop).const_mul M
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp [Function.comp, Real.sqrt_eq_rpow, mul_div_assoc]


/-! ## Radial Gaussian moments -/

/-- Radial Gaussian moments (used in the proofs of Lemmas 5.4 and 5.6, pp. 24–26):
`∫ |h|^k e^{-b|h|²} dA(h) = Γ(k/2 + 1) / b^{k/2+1}`. -/
theorem lintegral_norm_rpow_mul_exp_dA {k : ℝ} (hk : 0 ≤ k) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (Real.Gamma (k / 2 + 1) / b ^ (k / 2 + 1)) := by
  have hI := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (by norm_num)
    (by linarith) hb
  have hfun : (fun x : ℂ => ‖x‖ ^ k * Real.exp (-b * ‖x‖ ^ (2 : ℝ))) =
      fun x : ℂ => ‖x‖ ^ k * Real.exp (-(b * ‖x‖ ^ 2)) := by
    ext x; rw [Real.rpow_two, neg_mul]
  rw [hfun] at hI
  have hval : (2 * π / 2) * b ^ (-(k + 2) / 2) * Real.Gamma ((k + 2) / 2) =
      π * (Real.Gamma (k / 2 + 1) / b ^ (k / 2 + 1)) := by
    rw [show (k + 2) / 2 = k / 2 + 1 by ring, show -(k + 2) / 2 = -(k / 2 + 1) by ring,
      Real.rpow_neg hb.le]
    field_simp
  rw [hval] at hI
  have hint : Integrable (fun x : ℂ => ‖x‖ ^ k * Real.exp (-(b * ‖x‖ ^ 2))) := by
    apply Integrable.of_integral_ne_zero
    rw [hI]
    have : 0 < Real.Gamma (k / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  rw [lintegral_dA, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => by positivity), hI, ENNReal.ofReal_mul Real.pi_pos.le,
    ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, one_mul]

/-- `∫ e^{-b|h|²} dA(h) = 1/b`. -/
theorem lintegral_exp_dA {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (Real.exp (-(b * ‖h‖ ^ 2))) ∂dA = ENNReal.ofReal (1 / b) := by
  simpa [Real.Gamma_one] using lintegral_norm_rpow_mul_exp_dA le_rfl hb

/-- `∫ |h|² e^{-b|h|²} dA(h) = 1/b²`. -/
theorem lintegral_norm_sq_mul_exp_dA {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ 2 * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (1 / b ^ 2) := by
  have := lintegral_norm_rpow_mul_exp_dA (k := 2) (by norm_num) hb
  norm_num [Real.rpow_two, Real.Gamma_two] at this
  simpa using this

/-- `∫ |h|⁴ e^{-b|h|²} dA(h) = 2/b³`. -/
theorem lintegral_norm_pow_four_mul_exp_dA {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ 4 * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (2 / b ^ 3) := by
  have := lintegral_norm_rpow_mul_exp_dA (k := 4) (by norm_num) hb
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have e1 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ 4 := fun x => by exact_mod_cast Real.rpow_natCast x 4
  have e3 : b ^ (3 : ℝ) = b ^ 3 := by exact_mod_cast Real.rpow_natCast b 3
  simp only [e1, show (4 : ℝ) / 2 + 1 = 3 by norm_num, h3, e3] at this
  exact this

/-- Tail of the radial moments: `∫_{|h| ≥ R} |h|^k e^{-b|h|²} dA(h) ≤
e^{-bR²/2} Γ(k/2+1) / (b/2)^{k/2+1}`. -/
theorem lintegral_compl_ball_norm_rpow_mul_exp_dA_le {k : ℝ} (hk : 0 ≤ k) {b : ℝ} (hb : 0 < b)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA ≤
      ENNReal.ofReal
        (Real.exp (-(b * R ^ 2 / 2)) * (Real.Gamma (k / 2 + 1) / (b / 2) ^ (k / 2 + 1))) := by
  calc ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA
      ≤ ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-(b * R ^ 2 / 2))) *
          ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b / 2 * ‖h‖ ^ 2))) ∂dA := by
        refine setLIntegral_mono' measurableSet_ball.compl fun h hh => ?_
        have hRh : R ≤ ‖h‖ := by simpa using hh
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_left_comm, ← Real.exp_add]
        gcongr
        nlinarith [pow_le_pow_left₀ hR hRh 2]
    _ ≤ ∫⁻ h, ENNReal.ofReal (Real.exp (-(b * R ^ 2 / 2))) *
          ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b / 2 * ‖h‖ ^ 2))) ∂dA :=
        setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_norm_rpow_mul_exp_dA hk (half_pos hb),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ## Directional Gaussian moments -/

/-- `∫_ℝ |x| e^{-bx²} dx = 1/b`. -/
theorem lintegral_abs_mul_exp_real {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal (|x| * Real.exp (-(b * x ^ 2))) = ENNReal.ofReal (1 / b) := by
  have hI := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num)
    (by norm_num) hb
  have h1 : ∫ x in Ioi (0 : ℝ), x * Real.exp (-(b * x ^ 2)) = 1 / (2 * b) := by
    rw [← show ∫ x in Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) =
        ∫ x in Ioi (0 : ℝ), x * Real.exp (-(b * x ^ 2)) by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp [neg_mul], hI]
    norm_num [Real.Gamma_one, Real.rpow_neg_one]
  have habs : ∫ x : ℝ, |x| * Real.exp (-(b * x ^ 2)) = 1 / b := by
    have := integral_comp_abs (f := fun x : ℝ => x * Real.exp (-(b * x ^ 2)))
    simp only [sq_abs] at this
    rw [this, h1]; field_simp
  have hint : Integrable (fun x : ℝ => |x| * Real.exp (-(b * x ^ 2))) := by
    apply Integrable.of_integral_ne_zero; rw [habs]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity),
    habs]

/-- `∫_ℝ e^{-bx²} dx = √(π/b)`. -/
theorem lintegral_exp_real {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(b * x ^ 2))) = ENNReal.ofReal (√(π / b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (by simpa [neg_mul] using integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall fun x => by positivity)]
  simp [← integral_gaussian, neg_mul]

/-- `∫ |Re h| e^{-b|h|²} dx dy = √π / b^{3/2}` (Lebesgue measure). -/
theorem lintegral_abs_re_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (|h.re| * Real.exp (-(b * ‖h‖ ^ 2))) =
      ENNReal.ofReal (√π / b ^ (3 / 2 : ℝ)) := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have : ∀ p : ℝ × ℝ, ENNReal.ofReal (|(Complex.measurableEquivRealProd.symm p).re| *
      Real.exp (-(b * ‖Complex.measurableEquivRealProd.symm p‖ ^ 2))) =
      ENNReal.ofReal (|p.1| * Real.exp (-(b * p.1 ^ 2))) *
        ENNReal.ofReal (Real.exp (-(b * p.2 ^ 2))) := by
    intro p
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [this]
  rw [Measure.volume_eq_prod,
    lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (|x| * Real.exp (-(b * x ^ 2))))
      (g := fun y : ℝ => ENNReal.ofReal (Real.exp (-(b * y ^ 2)))) (by fun_prop) (by fun_prop),
    lintegral_abs_mul_exp_real hb, lintegral_exp_real hb, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.sqrt_div' _ hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp

/-- Every real linear functional on `ℂ` is, after a rotation, `‖ℓ‖ Re`. -/
theorem exists_norm_eq_one_clm_mul (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ h : ℂ, ℓ (u * h) = ‖ℓ‖ * h.re := by
  set v := (InnerProductSpace.toDual ℝ ℂ).symm ℓ with hv
  have hnorm : ‖v‖ = ‖ℓ‖ := by simp [hv]
  set u := Complex.exp (arg v * I) with hu
  have hu1 : ‖u‖ = 1 := by simp [hu, Complex.norm_exp_ofReal_mul_I]
  have hvu : conj v = (‖v‖ : ℂ) * conj u := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
    rw [map_mul, Complex.conj_ofReal]
  refine ⟨u, hu1, fun h => ?_⟩
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← hv, Complex.inner, ← hnorm]
  have huu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; simp
  calc (u * h * conj v).re = (h * (‖v‖ : ℂ) * (u * conj u)).re := by
        rw [hvu]; ring_nf
    _ = ‖v‖ * h.re := by rw [huu, mul_one, mul_comm]; simp

/-- Lebesgue measure on `ℂ` is invariant under rotations `h ↦ u h`, `|u| = 1`. -/
theorem lintegral_comp_mul_left_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (F : ℂ → ℝ≥0∞) :
    ∫⁻ h, F (u * h) = ∫⁻ h, F h := by
  let c : Circle := ⟨u, by simpa [Submonoid.unitSphere] using hu⟩
  exact (LinearIsometryEquiv.measurePreserving (rotation c)).lintegral_comp_emb
    (rotation c).toHomeomorph.measurableEmbedding F

/-- Directional Gaussian moment: `∫ |ℓ(h)| e^{-b|h|²} dA(h) = ‖ℓ‖ / (√π b^{3/2})` for a real
linear functional `ℓ` (in the paper, `∫_0^{2π} |cos θ| dθ = 4` and `∫_0^∞ r² e^{-r²} dr = √π/4`,
p. 26; the value shows that the constant of Lemmas 5.4, 5.6 is `1/(π√π)`, NOTEBOOK N-01). -/
theorem lintegral_abs_clm_mul_exp_dA (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (‖ℓ‖ / (√π * b ^ (3 / 2 : ℝ))) := by
  obtain ⟨u, hu, hℓ⟩ := exists_norm_eq_one_clm_mul ℓ
  rw [lintegral_dA, ← lintegral_comp_mul_left_of_norm_eq_one hu]
  have : ∀ h : ℂ, ENNReal.ofReal (|ℓ (u * h)| * Real.exp (-(b * ‖u * h‖ ^ 2))) =
      ENNReal.ofReal ‖ℓ‖ * ENNReal.ofReal (|h.re| * Real.exp (-(b * ‖h‖ ^ 2))) := by
    intro h
    rw [hℓ, norm_mul, hu, one_mul, abs_mul, abs_norm, mul_assoc,
      ENNReal.ofReal_mul (norm_nonneg _)]
  simp_rw [this]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_abs_re_mul_exp hb,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hπ : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [show π⁻¹ = (√π)⁻¹ * (√π)⁻¹ by rw [← mul_inv, ← hπ]]
  field_simp

/-- Tail of the directional moment: `∫_{|h| ≥ R} |ℓ(h)| e^{-b|h|²} dA(h) ≤
‖ℓ‖ √(2π) b^{-3/2} e^{-bR²/2}`. -/
theorem lintegral_compl_ball_abs_clm_mul_exp_dA_le (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA ≤
      ENNReal.ofReal (‖ℓ‖ * √(2 * π) / b ^ (3 / 2 : ℝ) * Real.exp (-(b * R ^ 2 / 2))) := by
  have hG : Real.Gamma (1 / 2 + 1) = √π / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  calc ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA
      ≤ ∫⁻ h in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal ‖ℓ‖ *
          ENNReal.ofReal (‖h‖ ^ (1 : ℝ) * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA := by
        refine setLIntegral_mono' measurableSet_ball.compl fun h _ => ?_
        rw [← ENNReal.ofReal_mul (norm_nonneg _), Real.rpow_one, ← mul_assoc]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        simpa [Real.norm_eq_abs] using ℓ.le_opNorm h
    _ = ENNReal.ofReal ‖ℓ‖ * ∫⁻ h in (ball (0 : ℂ) R)ᶜ,
          ENNReal.ofReal (‖h‖ ^ (1 : ℝ) * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ‖ℓ‖ * ENNReal.ofReal (Real.exp (-(b * R ^ 2 / 2)) *
          (Real.Gamma (1 / 2 + 1) / (b / 2) ^ (1 / 2 + 1 : ℝ))) := by
        gcongr; exact lintegral_compl_ball_norm_rpow_mul_exp_dA_le zero_le_one hb hR
    _ = _ := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _)]
        congr 1
        rw [hG, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, Real.div_rpow hb.le two_pos.le, h2,
          Real.sqrt_mul two_pos.le]
        have : 0 < b ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
        field_simp

/-- Truncated directional moment (lower bound, in additive form). -/
theorem ofReal_le_setLIntegral_ball_abs_clm_mul_exp_dA (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b)
    {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (‖ℓ‖ / (√π * b ^ (3 / 2 : ℝ))) ≤
      ∫⁻ h in ball (0 : ℂ) R, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA +
        ENNReal.ofReal (‖ℓ‖ * √(2 * π) / b ^ (3 / 2 : ℝ) * Real.exp (-(b * R ^ 2 / 2))) := by
  rw [← lintegral_abs_clm_mul_exp_dA ℓ hb, ← lintegral_add_compl _ measurableSet_ball]
  gcongr
  exact lintegral_compl_ball_abs_clm_mul_exp_dA_le ℓ hb hR

/-! ## The model kernel -/

/-- The model kernel is nonnegative. -/
theorem modelKernel_nonneg (a : ℂ → ℝ) (n : ℕ) (w z : ℂ) : 0 ≤ modelKernel a n w z := by
  unfold modelKernel; positivity

/-- The model kernel in the variable `h = z - w`. -/
theorem modelKernel_add (a : ℂ → ℝ) (n : ℕ) (w h : ℂ) :
    modelKernel a n w (w + h) =
      (n : ℝ) ^ 2 * a w ^ 2 * Real.exp (-((n : ℝ) * a w * ‖h‖ ^ 2)) := by
  simp [modelKernel]

/-- Joint measurability of the model kernel for a measurable coefficient. -/
theorem measurable_modelKernel {a : ℂ → ℝ} (ha : Measurable a) (n : ℕ) :
    Measurable fun p : ℂ × ℂ => modelKernel a n p.1 p.2 := by
  unfold modelKernel; fun_prop

/-- The model kernel is continuous in `z` (for any coefficient `a`). -/
theorem continuous_modelKernel (a : ℂ → ℝ) (n : ℕ) (w : ℂ) :
    Continuous (modelKernel a n w) := by
  unfold modelKernel; fun_prop

/-- Mass of the model kernel: `∫ n² a(w)² e^{-n a(w)|z-w|²} dA(z) = n a(w)`. -/
theorem lintegral_modelKernel_dA {a : ℂ → ℝ} (n : ℕ) {w : ℂ} (hw : 0 < a w) :
    ∫⁻ z, ENNReal.ofReal (modelKernel a n w z) ∂dA = ENNReal.ofReal (n * a w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [modelKernel]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < (n : ℝ) * a w := by positivity
  rw [← lintegral_add_left_eq_self (fun z => ENNReal.ofReal (modelKernel a n w z)) w]
  simp_rw [modelKernel_add]
  have : ∀ h : ℂ, ENNReal.ofReal ((n : ℝ) ^ 2 * a w ^ 2 * Real.exp (-((n : ℝ) * a w * ‖h‖ ^ 2))) =
      ENNReal.ofReal ((n : ℝ) ^ 2 * a w ^ 2) *
        ENNReal.ofReal (Real.exp (-(((n : ℝ) * a w) * ‖h‖ ^ 2))) := fun h => by
    rw [ENNReal.ofReal_mul (by positivity)]
  simp_rw [this]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_dA hb,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (n : ℝ) ≠ 0 := by positivity
  have : a w ≠ 0 := hw.ne'
  field_simp

/-- Directional moment of the model kernel:
`∫ |ℓ(h)| n² a(w)² e^{-n a(w)|h|²} dA(h) = ‖ℓ‖ √(n a(w)) / √π`. -/
theorem lintegral_enorm_clm_mul_modelKernel_dA (ℓ : ℂ →L[ℝ] ℝ) {a : ℂ → ℝ} (n : ℕ) {w : ℂ}
    (hw : 0 < a w) :
    ∫⁻ h, ‖ℓ h‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA =
      ENNReal.ofReal (‖ℓ‖ * √(n * a w) / √π) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [modelKernel]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < (n : ℝ) * a w := by positivity
  simp_rw [modelKernel_add, Real.eNorm_eq_ofReal_abs]
  have : ∀ h : ℂ, ENNReal.ofReal |ℓ h| *
      ENNReal.ofReal ((n : ℝ) ^ 2 * a w ^ 2 * Real.exp (-((n : ℝ) * a w * ‖h‖ ^ 2))) =
      ENNReal.ofReal ((n : ℝ) ^ 2 * a w ^ 2) *
        ENNReal.ofReal (|ℓ h| * Real.exp (-(((n : ℝ) * a w) * ‖h‖ ^ 2))) := fun h => by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [this]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_abs_clm_mul_exp_dA ℓ hb,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h32 : ((n : ℝ) * a w) ^ (3 / 2 : ℝ) = ((n : ℝ) * a w) * √((n : ℝ) * a w) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have : 0 < √((n : ℝ) * a w) := Real.sqrt_pos.2 hb
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hsq : √((n : ℝ) * a w) ^ 2 = (n : ℝ) * a w := Real.sq_sqrt hb.le
  rw [h32]
  have e : (n : ℝ) ^ 2 * a w ^ 2 = ((n : ℝ) * a w) ^ 2 := by ring
  rw [e]
  field_simp
  linear_combination (-‖ℓ‖) * hsq

/-- The majorant `(1 + e/a₀)² n² x² e^{-n (x - e) |h|²}` of the model kernel whose coefficient
`y` satisfies `|y - x| ≤ e`, `x ≥ a₀ > 0` (proof of Lemma 5.6, p. 25). -/
noncomputable def majKernel (a₀ x e : ℝ) (n : ℕ) (h : ℂ) : ℝ :=
  (1 + e / a₀) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * (x - e) * ‖h‖ ^ 2)))

/-- The majorant kernel is nonnegative. -/
theorem majKernel_nonneg {a₀ e : ℝ} (ha₀ : 0 < a₀) (he : 0 ≤ e) (x : ℝ) (n : ℕ) (h : ℂ) :
    0 ≤ majKernel a₀ x e n h := by
  unfold majKernel; positivity

/-- Comparison of model kernels with nearby coefficients (proof of Lemma 5.6, p. 25):
if `a₀ ≤ a(v)` and `|a(w) - a(v)| ≤ e`, then
`n² a(w)² e^{-n a(w)|h|²} ≤ (1 + e/a₀)² n² a(v)² e^{-n (a(v) - e)|h|²}`. -/
theorem modelKernel_le_majKernel {a : ℂ → ℝ} {a₀ e : ℝ} (ha₀ : 0 < a₀) (he : 0 ≤ e) {v w : ℂ}
    (hv : a₀ ≤ a v) (hvw : |a w - a v| ≤ e) (n : ℕ) (h : ℂ) :
    modelKernel a n w (w + h) ≤ majKernel a₀ (a v) e n h := by
  rw [modelKernel_add, majKernel]
  obtain ⟨h1, h2⟩ := abs_le.1 hvw
  have hpos : 0 < a v := ha₀.trans_le hv
  have he' : e ≤ e / a₀ * a v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]; nlinarith
  have hsq : a w ^ 2 ≤ (1 + e / a₀) ^ 2 * a v ^ 2 := by
    have : |a w| ≤ (1 + e / a₀) * a v := by
      rw [abs_le]; constructor <;> nlinarith
    calc a w ^ 2 = |a w| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 + e / a₀) * a v) ^ 2 := by gcongr
      _ = _ := by ring
  have hexp : Real.exp (-((n : ℝ) * a w * ‖h‖ ^ 2)) ≤
      Real.exp (-((n : ℝ) * (a v - e) * ‖h‖ ^ 2)) := by
    apply Real.exp_le_exp.2
    have : (n : ℝ) * (a v - e) * ‖h‖ ^ 2 ≤ (n : ℝ) * a w * ‖h‖ ^ 2 := by
      gcongr; linarith
    linarith
  calc (n : ℝ) ^ 2 * a w ^ 2 * Real.exp (-((n : ℝ) * a w * ‖h‖ ^ 2))
      ≤ (n : ℝ) ^ 2 * ((1 + e / a₀) ^ 2 * a v ^ 2) *
          Real.exp (-((n : ℝ) * (a v - e) * ‖h‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-! ## The Gaussian energy -/

/-- On `|z - w| < r` the relative error weight `|z-w| + n|z-w|³ + 1/n` of (21) (NOTEBOOK N-12) is
at most `r + n r³ + 1/n` (proof of Lemma 5.3, p. 23). -/
theorem gaussEnergy3_le (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f ≤ ENNReal.ofReal (r + n * r ^ 3 + 1 / n) * gaussEnergy a n r f := by
  unfold gaussEnergy3 gaussEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
  have hz' : ‖z - w‖ < r := by simpa [dist_eq_norm] using hz
  rw [ENNReal.ofReal_mul (by positivity), mul_left_comm]
  gcongr

/-- The Gaussian energy in the variables `(w, h)`, `z = w + h`. -/
theorem gaussEnergy_eq (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy a n r f = ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r,
      ‖f (w + h) - f w‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA ∂dA := by
  unfold gaussEnergy
  refine lintegral_congr fun w => ?_
  exact setLIntegral_ball_eq (fun z => ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z)) w r

/-- `gaussEnergy3` in the variables `(w, h)`, `z = w + h`. -/
theorem gaussEnergy3_eq (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f = ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r,
      ‖f (w + h) - f w‖ₑ *
        ENNReal.ofReal ((‖h‖ + n * ‖h‖ ^ 3 + 1 / n) * modelKernel a n w (w + h)) ∂dA ∂dA := by
  unfold gaussEnergy3
  refine lintegral_congr fun w => ?_
  rw [setLIntegral_ball_eq (fun z => ‖f z - f w‖ₑ *
    ENNReal.ofReal ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)) w r]
  simp only [add_sub_cancel_left]

/-- Outside the `r`-thickening of `tsupport f`, `f` vanishes on the disc of radius `r`. -/
theorem apply_eq_of_notMem_thickening {f : ℂ → ℝ} {r : ℝ} {w : ℂ}
    (hw : w ∉ thickening r (tsupport f)) {z : ℂ} (hz : z ∈ ball w r) : f z = f w := by
  have hw' : w ∉ tsupport f := fun h => hw (self_subset_thickening (by
    by_contra hr; push Not at hr; simp [ball_eq_empty.2 hr] at hz) _ h)
  have hz' : z ∉ tsupport f := fun h => hw (mem_thickening_iff.2 ⟨z, h, by
    rw [dist_comm]; exact hz⟩)
  rw [image_eq_zero_of_notMem_tsupport hw', image_eq_zero_of_notMem_tsupport hz']

/-- The Gaussian energy only depends on the values of `a` at the points `w` near which `f` is
not constant. -/
theorem gaussEnergy_congr {a a' : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ} {r : ℝ} (haa' : EqOn a a' S)
    (hf : ∀ w ∉ S, ∀ z ∈ ball w r, f z = f w) (n : ℕ) :
    gaussEnergy a n r f = gaussEnergy a' n r f := by
  unfold gaussEnergy
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ S
  · simp [modelKernel, haa' hw]
  · refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
    simp [hf w hw z hz]

/-- `gaussEnergy3` only depends on the values of `a` at the points `w` near which `f` is not
constant. -/
theorem gaussEnergy3_congr {a a' : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ} {r : ℝ} (haa' : EqOn a a' S)
    (hf : ∀ w ∉ S, ∀ z ∈ ball w r, f z = f w) (n : ℕ) :
    gaussEnergy3 a n r f = gaussEnergy3 a' n r f := by
  unfold gaussEnergy3
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ S
  · simp [modelKernel, haa' hw]
  · refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
    simp [hf w hw z hz]

/-- The Gaussian energy is monotone in the radius. -/
theorem gaussEnergy_mono_radius (a : ℂ → ℝ) (n : ℕ) {r r' : ℝ} (hrr' : r ≤ r') (f : ℂ → ℝ) :
    gaussEnergy a n r f ≤ gaussEnergy a n r' f := by
  unfold gaussEnergy
  exact lintegral_mono fun w => lintegral_mono_set (ball_subset_ball hrr')

/-- Triangle inequality `G(f) ≤ G(g) + G(f - g)` (only `g` needs to be measurable). -/
theorem gaussEnergy_le_add {a : ℂ → ℝ} (ha : Measurable a) {g : ℂ → ℝ} (hg : Measurable g)
    (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy a n r f ≤ gaussEnergy a n r g + gaussEnergy a n r (f - g) := by
  unfold gaussEnergy
  have hpt : ∀ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA ≤
      ∫⁻ z in ball w r, ‖g z - g w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA +
        ∫⁻ z in ball w r, ‖(f - g) z - (f - g) w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA := by
    intro w
    have hm : Measurable fun z => ‖g z - g w‖ₑ * ENNReal.ofReal (modelKernel a n w z) :=
      ((hg.sub measurable_const).eNorm).mul
        (ENNReal.measurable_ofReal.comp (continuous_modelKernel a n w).measurable)
    rw [← lintegral_add_left hm]
    refine lintegral_mono fun z => ?_
    rw [← add_mul]
    gcongr
    calc ‖f z - f w‖ₑ = ‖(g z - g w) + ((f - g) z - (f - g) w)‖ₑ := by
          congr 1; simp only [Pi.sub_apply]; ring
      _ ≤ _ := eNorm_add_le _ _
  have hmeas : Measurable fun w => ∫⁻ z in ball w r,
      ‖g z - g w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA := by
    refine measurable_setLIntegral_ball (F := fun w z =>
      ‖g z - g w‖ₑ * ENNReal.ofReal (modelKernel a n w z)) ?_ r
    have h1 : Measurable fun p : ℂ × ℂ => ‖g p.2 - g p.1‖ₑ :=
      ((hg.comp measurable_snd).sub (hg.comp measurable_fst)).eNorm
    exact h1.mul (ENNReal.measurable_ofReal.comp (measurable_modelKernel ha n))
  calc _ ≤ _ := lintegral_mono hpt
    _ = _ := lintegral_add_left hmeas _

/-- The majorant `n² a₁² e^{-n a₀ |u|²}` of the model kernel (for `a₀ ≤ a ≤ a₁`), used in
`gaussEnergy_le_lintegral`. -/
private noncomputable def kbar (a₀ a₁ : ℝ) (n : ℕ) (u : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) ^ 2 * a₁ ^ 2 * Real.exp (-((n : ℝ) * a₀ * ‖u‖ ^ 2)))

private theorem measurable_kbar (a₀ a₁ : ℝ) (n : ℕ) : Measurable (kbar a₀ a₁ n) := by
  unfold kbar; fun_prop

private theorem modelKernel_le_kbar {a : ℂ → ℝ} {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (hbd : ∀ w, a₀ ≤ a w ∧ a w ≤ a₁) (n : ℕ) (w z : ℂ) :
    ENNReal.ofReal (modelKernel a n w z) ≤ kbar a₀ a₁ n (w - z) := by
  unfold kbar
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨h0, h1⟩ := hbd w
  have hw : 0 ≤ a w := ha₀.le.trans h0
  have hsq : a w ^ 2 ≤ a₁ ^ 2 := pow_le_pow_left₀ hw h1 2
  have hexp : Real.exp (-((n : ℝ) * a w * ‖z - w‖ ^ 2)) ≤
      Real.exp (-((n : ℝ) * a₀ * ‖w - z‖ ^ 2)) := by
    apply Real.exp_le_exp.2
    rw [norm_sub_rev w z]
    have : (n : ℝ) * a₀ * ‖z - w‖ ^ 2 ≤ (n : ℝ) * a w * ‖z - w‖ ^ 2 := by gcongr
    linarith
  unfold modelKernel
  gcongr

/-- Finiteness: `G(f) ≤ n (a₁ + a₁²/a₀) ‖f‖_{L¹(dA)}` when `a₀ ≤ a ≤ a₁`. -/
theorem gaussEnergy_le_lintegral {a : ℂ → ℝ} {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (hbd : ∀ w, a₀ ≤ a w ∧ a w ≤ a₁) {f : ℂ → ℝ} (hf : AEMeasurable f dA) (n : ℕ) (r : ℝ) :
    gaussEnergy a n r f ≤ ENNReal.ofReal (n * (a₁ + a₁ ^ 2 / a₀)) * ∫⁻ w, ‖f w‖ₑ ∂dA := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gaussEnergy, modelKernel]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < a₁ := ha₀.trans_le ((hbd 0).1.trans (hbd 0).2)
  have hf' : AEMeasurable (fun w => ‖f w‖ₑ) dA := hf.eNorm
  have hker : ∀ w, Measurable fun z => ENNReal.ofReal (modelKernel a n w z) := fun w =>
    ENNReal.measurable_ofReal.comp (continuous_modelKernel a n w).measurable
  -- step 1 and 2
  have hin : ∀ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA ≤
      ∫⁻ z, ‖f z‖ₑ * kbar a₀ a₁ n (w - z) ∂dA + ‖f w‖ₑ * ENNReal.ofReal (n * a₁) := by
    intro w
    calc ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA
        ≤ ∫⁻ z, ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ∂dA :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ z, (‖f z‖ₑ * kbar a₀ a₁ n (w - z) +
            ‖f w‖ₑ * ENNReal.ofReal (modelKernel a n w z)) ∂dA := by
          refine lintegral_mono fun z => ?_
          calc ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z)
              ≤ (‖f z‖ₑ + ‖f w‖ₑ) * ENNReal.ofReal (modelKernel a n w z) := by
                gcongr; exact eNorm_sub_le
            _ = ‖f z‖ₑ * ENNReal.ofReal (modelKernel a n w z) +
                ‖f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) := add_mul _ _ _
            _ ≤ _ := by gcongr; exact modelKernel_le_kbar ha₀ hbd n w z
      _ = ∫⁻ z, ‖f z‖ₑ * kbar a₀ a₁ n (w - z) ∂dA +
            ‖f w‖ₑ * ∫⁻ z, ENNReal.ofReal (modelKernel a n w z) ∂dA := by
          rw [lintegral_add_right _ ((hker w).const_mul _), lintegral_const_mul _ (hker w)]
      _ ≤ _ := by
          rw [lintegral_modelKernel_dA n (ha₀.trans_le (hbd w).1)]
          gcongr
          exact (hbd w).2
  have hkb : ∫⁻ u, kbar a₀ a₁ n u ∂dA = ENNReal.ofReal ((n : ℝ) * (a₁ ^ 2 / a₀)) := by
    have hb : 0 < (n : ℝ) * a₀ := by positivity
    have : ∀ u : ℂ, kbar a₀ a₁ n u = ENNReal.ofReal ((n : ℝ) ^ 2 * a₁ ^ 2) *
        ENNReal.ofReal (Real.exp (-(((n : ℝ) * a₀) * ‖u‖ ^ 2))) := fun u => by
      unfold kbar; rw [ENNReal.ofReal_mul (by positivity)]
    simp_rw [this]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_dA hb,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hswap : ∫⁻ w, ∫⁻ z, ‖f z‖ₑ * kbar a₀ a₁ n (w - z) ∂dA ∂dA =
      ENNReal.ofReal ((n : ℝ) * (a₁ ^ 2 / a₀)) * ∫⁻ z, ‖f z‖ₑ ∂dA := by
    have hae : AEMeasurable (Function.uncurry fun w z : ℂ => ‖f z‖ₑ * kbar a₀ a₁ n (w - z))
        (dA.prod dA) := by
      have h1 : AEMeasurable (fun p : ℂ × ℂ => ‖f p.2‖ₑ) (dA.prod dA) := hf'.comp_snd
      have h2 : Measurable fun p : ℂ × ℂ => kbar a₀ a₁ n (p.1 - p.2) :=
        (measurable_kbar a₀ a₁ n).comp (measurable_fst.sub measurable_snd)
      exact h1.mul h2.aemeasurable
    rw [lintegral_lintegral_swap hae]
    have : ∀ z, ∫⁻ w, ‖f z‖ₑ * kbar a₀ a₁ n (w - z) ∂dA =
        ‖f z‖ₑ * ENNReal.ofReal ((n : ℝ) * (a₁ ^ 2 / a₀)) := fun z => by
      have hm : Measurable fun w : ℂ => kbar a₀ a₁ n (w - z) :=
        (measurable_kbar a₀ a₁ n).comp (measurable_id.sub_const z)
      rw [lintegral_const_mul _ hm,
        lintegral_sub_right_eq_self (fun u => kbar a₀ a₁ n u) z, hkb]
    simp_rw [this]
    rw [lintegral_mul_const'' _ hf']
    ring
  calc gaussEnergy a n r f
      ≤ ∫⁻ w, (∫⁻ z, ‖f z‖ₑ * kbar a₀ a₁ n (w - z) ∂dA +
          ‖f w‖ₑ * ENNReal.ofReal (n * a₁)) ∂dA := lintegral_mono hin
    _ = ENNReal.ofReal ((n : ℝ) * (a₁ ^ 2 / a₀)) * ∫⁻ z, ‖f z‖ₑ ∂dA +
          ENNReal.ofReal (n * a₁) * ∫⁻ z, ‖f z‖ₑ ∂dA := by
        rw [lintegral_add_right' _ (hf'.mul_const _), hswap, lintegral_mul_const'' _ hf']
        ring
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

end CS
