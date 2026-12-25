/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.FirstOrder

/-!
# The two steps of the decay estimate

Blueprint: `blueprint/M18_BulkKernel.md`, 7.1. `CS.decay_absorb` is the final absorption argument
(numbers only), `CS.exists_decay_correction` the correction of `χ₁ k e^{2θ}` by a polynomial.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real

namespace CS

/-- Absorption: `J ≤ aX√Y + √Y√J + c'X²` and `Y ≤ δ²J + bX²` with `δ ≤ 1/4` give `J ≤ C X²`. -/
theorem decay_absorb {J Y X a b c' δ : ℝ} (hJ : 0 ≤ J) (hX : 0 ≤ X) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (h1 : J ≤ a * X * √Y + √Y * √J + c' * X ^ 2) (h2 : Y ≤ δ ^ 2 * J + b * X ^ 2) :
    J ≤ 2 * ((a + √b) ^ 2 + a * √b + c') * X ^ 2 := by
  have _hsJ := Real.sqrt_nonneg J
  have _hsb := Real.sqrt_nonneg b
  have hJ2 : √J ^ 2 = J := Real.sq_sqrt hJ
  have hb2 : √b ^ 2 = b := Real.sq_sqrt hb
  have h3 : √Y ≤ δ * √J + √b * X := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans ?_⟩
    have : 0 ≤ 2 * (δ * √J) * (√b * X) := by positivity
    calc δ ^ 2 * J + b * X ^ 2 = (δ * √J) ^ 2 + (√b * X) ^ 2 := by rw [mul_pow, mul_pow, hJ2, hb2]
      _ ≤ _ := by nlinarith
  have h4 : J ≤ a * X * (1 / 4 * √J + √b * X) + (1 / 4 * √J + √b * X) * √J + c' * X ^ 2 := by
    have h5 : √Y ≤ 1 / 4 * √J + √b * X := h3.trans (by gcongr)
    refine h1.trans ?_
    gcongr
  have h6 : (a + √b) * X * √J ≤ 1 / 4 * J + (a + √b) ^ 2 * X ^ 2 := by
    nlinarith [sq_nonneg (1 / 2 * √J - (a + √b) * X)]
  have h7 : 0 ≤ a * X * √J := by positivity
  nlinarith

/-- `|∂̄f| ≤ |Df|` for a real function. -/
theorem norm_dbar_cplx_le (f : ℂ → ℝ) (z : ℂ) : ‖dbar (cplx f) z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ (cplx f) z v‖ ≤ ‖fderiv ℝ f z‖ := fun v hv => by
    rw [fderiv_cplx]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, norm_real]
    simpa [hv] using (fderiv ℝ f z).le_opNorm v
  rw [dbar, norm_mul]
  have h1 := h 1 (by simp)
  have h2 := h I (by simp)
  have h3 : ‖fderiv ℝ (cplx f) z 1 + I * fderiv ℝ (cplx f) z I‖ ≤ ‖fderiv ℝ f z‖ + ‖fderiv ℝ f z‖ :=
    (norm_add_le _ _).trans (add_le_add h1 (by rwa [norm_mul, norm_I, one_mul]))
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h4]
  linarith

/-- The cutoff `χ₁(ζ) = 1 - b(√n (ζ - w))`, zero near `w`. -/
noncomputable def farCut (b : ContDiffBump (0 : ℂ)) (n : ℕ) (w ζ : ℂ) : ℂ :=
  1 - (b ((√n : ℂ) * (ζ - w)) : ℂ)

variable {Q Φ θ : ℂ → ℝ} {L : Set ℂ} {n : ℕ} {c B : ℝ}

/-- **The correction** (blueprint M18, 7.1): `χ₁ e^{2θ} k` is a polynomial `q` of degree `< n` up
to an error `u` with `∫ |u|² e^{-nQ-2θ} ≤ C (E² J + S)`. -/
theorem exists_decay_correction (hn : 1 ≤ n) (hc : 0 < c) (hQ : Continuous Q)
    (hm : IsSmoothMinorant Q L c B n Φ) {w : ℂ} {d T E m D : ℝ} (hwL : closedBall w d ⊆ L)
    (hnd : 2 / √n ≤ d) (hθ : ContDiff ℝ 2 θ) (hθ0 : ∀ ζ, 0 ≤ θ ζ) (hθT : ∀ ζ, θ ζ ≤ T)
    (hθc : ∀ ζ, d ≤ ‖ζ - w‖ → θ ζ = T) (hθd : ∀ ζ, d ≤ ‖ζ - w‖ → ddbar θ ζ = 0)
    (hθl : ∀ ζ, |ddbar θ ζ| ≤ c * n / 4) (hθE : ∀ ζ, ‖fderiv ℝ θ ζ‖ ≤ E * √n)
    (hθm : ∀ ζ, ‖ζ - w‖ ≤ 2 / √n → θ ζ ≤ m)
    (b : ContDiffBump (0 : ℂ)) (hb : b.rOut = 2) (hD : ∀ ζ, ‖dbar (fun ζ => (b ζ : ℂ)) ζ‖ ≤ D)
    {k : ℂ[X]} (hk : k.degree < n) (hki : Integrable fun ζ => ‖k.eval ζ‖ ^ 2 * weight Q n ζ) :
    Integrable (fun ζ => ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) ∧
    ∃ q : ℂ[X], q.degree < n ∧
      Integrable (fun ζ => ‖farCut b n w ζ * Complex.exp (2 * θ ζ) * k.eval ζ - q.eval ζ‖ ^ 2 *
        Real.exp (-(n * Q ζ) - 2 * θ ζ)) ∧
      ∫ ζ, ‖farCut b n w ζ * Complex.exp (2 * θ ζ) * k.eval ζ - q.eval ζ‖ ^ 2 *
        Real.exp (-(n * Q ζ) - 2 * θ ζ) ≤ 2 * Real.exp (2 * B) / c *
          (8 * E ^ 2 * (∫ ζ, ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) +
            2 * D ^ 2 * Real.exp (2 * m) * ∫ ζ, ‖k.eval ζ‖ ^ 2 * weight Q n ζ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have _hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have _hkc := k.continuous
  have hθc' := hθ.continuous
  -- integrability of the weighted square of `k`
  have hJi : Integrable (fun ζ => ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) := by
    refine (hki.const_mul (Real.exp (2 * T))).mono' (by fun_prop) (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity), weight, mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hθT ζ])) (by positivity)
  refine ⟨hJi, ?_⟩
  -- the cutoff
  set χ₁ : ℂ → ℂ := farCut b n w with hχ₁
  have hbc : ContDiff ℝ 1 (fun ζ => (b ζ : ℂ)) := ofRealCLM.contDiff.comp b.contDiff
  have hin : Differentiable ℂ fun ζ : ℂ => (√n : ℂ) * (ζ - w) := by fun_prop
  have hχc : ContDiff ℝ 1 χ₁ :=
    contDiff_const.sub (hbc.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hnorm : ∀ ζ, ‖(√n : ℂ) * (ζ - w)‖ = √n * ‖ζ - w‖ := fun ζ => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hsn0.le]
  have hfar : ∀ ζ, 2 / √n ≤ ‖ζ - w‖ → χ₁ ζ = 1 := fun ζ hζ => by
    rw [hχ₁, farCut, b.zero_of_le_dist (by
      rw [dist_zero_right, hb, hnorm]; rwa [div_le_iff₀' hsn0] at hζ)]
    simp
  have hχ1 : ∀ ζ, ‖χ₁ ζ‖ ≤ 1 := fun ζ => by
    have h1 : χ₁ ζ = ((1 - b ((√n : ℂ) * (ζ - w)) : ℝ) : ℂ) := by rw [hχ₁, farCut]; push_cast; rfl
    rw [h1, norm_real, Real.norm_eq_abs, abs_le]
    have h2 := b.nonneg (x := (√n : ℂ) * (ζ - w))
    have h3 := b.le_one (x := (√n : ℂ) * (ζ - w))
    exact ⟨by linarith, by linarith⟩
  have hdχ : ∀ ζ, ‖dbar χ₁ ζ‖ ≤ D * √n := fun ζ => by
    have h1 : dbar χ₁ ζ = -(dbar (fun ζ => (b ζ : ℂ)) ((√n : ℂ) * (ζ - w)) * (√n : ℂ)) := by
      have h2 : HasDerivAt (fun ζ : ℂ => (√n : ℂ) * (ζ - w)) (√n : ℂ) ζ := by
        simpa using ((hasDerivAt_id ζ).sub_const w).const_mul (√n : ℂ)
      have h3 := dbar_comp_of_differentiableAt (f := fun ζ => (b ζ : ℂ))
        (h := fun ζ : ℂ => (√n : ℂ) * (ζ - w)) (z := ζ)
        ((hbc.differentiable one_ne_zero) _) (hin ζ)
      rw [h2.deriv, conj_ofReal] at h3
      rw [← h3]
      have h4 : DifferentiableAt ℝ (fun ζ : ℂ => (b ((√n : ℂ) * (ζ - w)) : ℂ)) ζ :=
        ((hbc.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).differentiable
          one_ne_zero) ζ
      have h5 := dbar_sub (f := fun _ => (1 : ℂ)) (differentiableAt_const _) h4
      rw [dbar_const, zero_sub] at h5
      exact h5
    rw [h1, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hsn0.le]
    gcongr
    exact hD _
  have hdχ0 : ∀ ζ, 2 / √n < ‖ζ - w‖ → dbar χ₁ ζ = 0 := fun ζ hζ => by
    have : χ₁ =ᶠ[𝓝 ζ] fun _ => 1 := by
      have hopen : IsOpen {y : ℂ | 2 / √n < ‖y - w‖} := isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [hopen.mem_nhds hζ] with y hy
      exact hfar y (le_of_lt hy)
    rw [dbar_congr this, dbar_const]
  -- `h = χ₁ e^{2θ}`
  set h : ℂ → ℂ := fun ζ => χ₁ ζ * Complex.exp (2 * θ ζ) with hh
  have hθC : ContDiff ℝ 1 (fun ζ => (2 * θ ζ : ℂ)) :=
    contDiff_const.mul (ofRealCLM.contDiff.comp (hθ.of_le (by norm_num)))
  have hhc : ContDiff ℝ 1 h := hχc.mul hθC.cexp
  have hhT : ∀ ζ, d ≤ ‖ζ - w‖ → h ζ = Complex.exp (2 * T) := fun ζ hζ => by
    simp only [hh]; rw [hfar ζ (hnd.trans hζ), hθc ζ hζ, one_mul]
  have hdh : ∀ ζ, ‖dbar h ζ‖ ≤ (‖dbar χ₁ ζ‖ + 2 * (E * √n)) * Real.exp (2 * θ ζ) := fun ζ => by
    have h1 : dbar (fun ζ => (2 * θ ζ : ℂ)) ζ = 2 * dbar (cplx θ) ζ := dbar_const_mul 2 (cplx θ) ζ
    have h2 : ‖Complex.exp (2 * θ ζ)‖ = Real.exp (2 * θ ζ) := by
      rw [Complex.norm_exp]; simp
    rw [hh, dbar_mul ((hχc.differentiable one_ne_zero) ζ)
      ((hθC.cexp.differentiable one_ne_zero) ζ), dbar_cexp ((hθC.differentiable one_ne_zero) ζ), h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h2, add_mul]
    have h3 := (norm_dbar_cplx_le θ ζ).trans (hθE ζ)
    have h4 := hχ1 ζ
    have h5 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h5]
    refine add_le_add le_rfl ?_
    calc _ ≤ 1 * (Real.exp (2 * θ ζ) * (2 * (E * √n))) := by gcongr
      _ = _ := by ring
  -- the compactly supported function
  set g : ℂ → ℂ := fun ζ => (h ζ - Complex.exp (2 * T)) * k.eval ζ with hg
  have hkC : ContDiff ℝ 1 fun ζ => k.eval ζ :=
    (k.differentiable.contDiff (n := 1)).restrict_scalars ℝ
  have hg1 : ContDiff ℝ 1 g := (hhc.sub contDiff_const).mul hkC
  have hgs : tsupport g ⊆ closedBall w d := by
    refine closure_minimal (fun ζ hζ => ?_) isClosed_closedBall
    by_contra hcon
    rw [mem_closedBall, not_le, dist_eq_norm] at hcon
    refine hζ ?_
    simp only [hg]
    rw [hhT ζ hcon.le, sub_self, zero_mul]
  have hgc : HasCompactSupport g := (isCompact_closedBall w d).of_isClosed_subset
    (isClosed_tsupport _) hgs
  have hdg : ∀ ζ, dbar g ζ = dbar h ζ * k.eval ζ := fun ζ => by
    have h1 := (hhc.differentiable one_ne_zero) ζ
    have h2 : DifferentiableAt ℝ (fun ζ => h ζ - Complex.exp (2 * T)) ζ := h1.sub_const _
    have h3 : dbar (fun ζ => h ζ - Complex.exp (2 * T)) ζ = dbar h ζ - 0 := by
      rw [← dbar_const (Complex.exp (2 * T)) ζ]
      exact dbar_sub h1 (differentiableAt_const _)
    have h4 : dbar (fun ζ => k.eval ζ) ζ = 0 :=
      dbar_eq_zero_of_differentiableAt k.differentiable.differentiableAt
    rw [hg, dbar_mul h2 ((hkC.differentiable one_ne_zero) ζ), h3, h4]
    ring
  obtain ⟨q₀, hq₀, hqi, hqI⟩ := exists_polynomial_dbar_integral hn hc hQ hm hθ
    ⟨T, fun ζ => abs_le.2 ⟨by linarith [hθ0 ζ, hθT ζ], hθT ζ⟩⟩
    (fun ζ hζ => hθd ζ (by
      by_contra hcon
      exact hζ (hwL (by rw [mem_closedBall, dist_eq_norm]; linarith))))
    hθl hg1 hgc (fun ζ hζ => dbar_eq_zero_of_notMem_tsupport fun h => hζ (hwL (hgs h)))
  -- the bound of the right hand side
  have hpt : ∀ ζ, ‖dbar g ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ) ≤
      8 * E ^ 2 * n * (‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) +
        2 * D ^ 2 * n * Real.exp (2 * m) * (‖k.eval ζ‖ ^ 2 * weight Q n ζ) := by
    intro ζ
    set K := ‖k.eval ζ‖ ^ 2 with _hK
    have _hK0 : 0 ≤ K := by positivity
    have h1 : ‖dbar g ζ‖ ^ 2 ≤
        (2 * ‖dbar χ₁ ζ‖ ^ 2 + 8 * E ^ 2 * n) * Real.exp (2 * θ ζ) ^ 2 * K := by
      rw [hdg, norm_mul, mul_pow]
      gcongr
      calc ‖dbar h ζ‖ ^ 2 ≤ ((‖dbar χ₁ ζ‖ + 2 * (E * √n)) * Real.exp (2 * θ ζ)) ^ 2 := by
            gcongr; exact hdh ζ
        _ = (‖dbar χ₁ ζ‖ + 2 * (E * √n)) ^ 2 * Real.exp (2 * θ ζ) ^ 2 := by ring
        _ ≤ _ := by
            gcongr
            have h2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
            nlinarith [sq_nonneg (‖dbar χ₁ ζ‖ - 2 * (E * √n))]
    have h2 : Real.exp (2 * θ ζ) ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ) =
        Real.exp (-(n * Q ζ) + 2 * θ ζ) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h3 : ‖dbar χ₁ ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) ≤
        D ^ 2 * n * (Real.exp (2 * m) * weight Q n ζ) := by
      rcases le_or_gt ‖ζ - w‖ (2 / √n) with hle | hgt
      · have h4 : Real.exp (-(n * Q ζ) + 2 * θ ζ) ≤ Real.exp (2 * m) * weight Q n ζ := by
          rw [weight, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [hθm ζ hle])
        have h5 : ‖dbar χ₁ ζ‖ ^ 2 ≤ D ^ 2 * n := by
          calc _ ≤ (D * √n) ^ 2 := by gcongr; exact hdχ ζ
            _ = _ := by rw [mul_pow, Real.sq_sqrt hn0.le]
        gcongr
      · rw [hdχ0 ζ hgt]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        unfold weight
        positivity
    calc _ ≤ (2 * ‖dbar χ₁ ζ‖ ^ 2 + 8 * E ^ 2 * n) * Real.exp (2 * θ ζ) ^ 2 * K *
          Real.exp (-(n * Q ζ) - 2 * θ ζ) := by gcongr
      _ = 2 * (‖dbar χ₁ ζ‖ ^ 2 * (Real.exp (2 * θ ζ) ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ))) * K +
          8 * E ^ 2 * n * (K * (Real.exp (2 * θ ζ) ^ 2 *
            Real.exp (-(n * Q ζ) - 2 * θ ζ))) := by ring
      _ ≤ 2 * (D ^ 2 * n * (Real.exp (2 * m) * weight Q n ζ)) * K +
          8 * E ^ 2 * n * (K * Real.exp (-(n * Q ζ) + 2 * θ ζ)) := by rw [h2]; gcongr
      _ = _ := by ring
  have hint : ∫ ζ, ‖dbar g ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ) ≤
      8 * E ^ 2 * n * (∫ ζ, ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) +
        2 * D ^ 2 * n * Real.exp (2 * m) * ∫ ζ, ‖k.eval ζ‖ ^ 2 * weight Q n ζ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hJi.const_mul _) (hki.const_mul _)]
    exact integral_mono_of_nonneg (ae_of_all _ fun ζ => by positivity)
      ((hJi.const_mul _).add (hki.const_mul _)) (ae_of_all _ hpt)
  have heq : ∀ ζ, χ₁ ζ * Complex.exp (2 * θ ζ) * k.eval ζ -
      (q₀ + C (Complex.exp (2 * T)) * k).eval ζ = g ζ - q₀.eval ζ := fun ζ => by
    simp only [hg, hh, eval_add, eval_mul, eval_C]; ring
  refine ⟨q₀ + C (Complex.exp (2 * T)) * k, ?_, ?_, ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt hq₀ (by rwa [degree_C_mul (Complex.exp_ne_zero _)]))
  · simpa only [heq] using hqi
  · simp only [heq]
    refine (hqI.trans (mul_le_mul_of_nonneg_left hint (by positivity))).trans (le_of_eq ?_)
    field_simp

end CS
