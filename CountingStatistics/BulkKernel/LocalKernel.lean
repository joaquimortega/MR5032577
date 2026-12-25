/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Pompeiu
import CountingStatistics.Polarization.Local

/-!
# The local reproducing formula with a uniform error

Blueprint: `blueprint/M18_BulkKernel.md`, 5.3.

## Main results

* `CS.exists_exponent_le`: `Re Q₂(z, ζ̄) - Q(z)/2 - Q(ζ)/2 ≤ -c |ζ - z|²` near the diagonal.
* `CS.exists_local_reproducing`: an entire function `u` is reproduced at `z ∈ L` by the first order
  kernel, with an error `C n^{-3/2} e^{nQ(z)/2} ‖u‖`, uniformly in `z ∈ L`, `n ≥ 1` and `u`.
-/

open MeasureTheory Metric Set Filter Complex AnalysisToolkit
open scoped Topology ComplexConjugate Real

namespace CS

variable {Q : ℂ → ℝ} {L : Set ℂ} {V : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ} {ε : ℝ}

/-- The exponent of the first order kernel is negative definite near the diagonal. -/
theorem exists_exponent_le (hL : IsCompact L) (hpos : ∀ w ∈ L, 0 < qLap Q w) (hε : 0 < ε)
    (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V)
    (hdiag : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε → (z, conj z) ∈ V ∧ F (z, conj z) = Q z) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ z ∈ L, ∀ ζ : ℂ, ‖ζ - z‖ ≤ ρ →
      (F (z, conj ζ)).re - Q z / 2 - Q ζ / 2 ≤ -(c * ‖ζ - z‖ ^ 2) := by
  obtain ⟨B, hBε⟩ := exists_polarizationBounds hL hpos hε hV hF hdiag
  have hdV : ∀ w ∈ L, (w, conj w) ∈ V := fun w hw => (hdiag w hw w (by simpa using hε)).1
  obtain ⟨δ, hδ, K, -, hKV, hball⟩ := exists_uniform_closedBall hV hL hdV
  have hΛ := B.Λ_nonneg
  have ha := B.a₀_pos
  refine ⟨B.a₀ / 4, min (min B.ρ (δ / 2)) (B.a₀ / (4 * (B.Λ + 1))), by positivity,
    lt_min (lt_min B.ρ_pos (by positivity)) (by positivity), fun z hz ζ hζ => ?_⟩
  have h1 : ‖ζ - z‖ ≤ B.ρ := hζ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖ζ - z‖ < δ := by
    have := hζ.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have h3 : ‖ζ - z‖ ≤ B.a₀ / (4 * (B.Λ + 1)) := hζ.trans (min_le_right _ _)
  have hsymm : F (ζ, conj z) = conj (F (z, conj ζ)) := by
    refine polarization_conj_symm (r := min δ ε) (Q := Q) (fun q hq => ?_) (fun y hy => ?_)
      (lt_min h2 (h1.trans_lt hBε))
    · exact (hF q (hKV (hball z hz (ball_subset_closedBall
        (ball_subset_ball (min_le_left _ _) hq))))).differentiableAt
    · exact (hdiag z hz y (hy.trans_le (min_le_right _ _))).2
  have hre : (F (ζ, conj z)).re = (F (z, conj ζ)).re := by rw [hsymm, conj_re]
  have h4 := (abs_le.1 (B.abs_re_exponent_le z hz ζ h1)).2
  rw [hre] at h4
  have h5 := B.qLap_ge z hz
  have h6 : B.Λ * ‖ζ - z‖ ≤ B.a₀ / 4 := by
    calc B.Λ * ‖ζ - z‖ ≤ (B.Λ + 1) * (B.a₀ / (4 * (B.Λ + 1))) := by gcongr; linarith
      _ = B.a₀ / 4 := by field_simp
  have h7 : B.Λ * ‖ζ - z‖ ^ 3 ≤ B.a₀ / 4 * ‖ζ - z‖ ^ 2 := by
    calc B.Λ * ‖ζ - z‖ ^ 3 = B.Λ * ‖ζ - z‖ * ‖ζ - z‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h8 : B.a₀ * ‖ζ - z‖ ^ 2 ≤ qLap Q z * ‖ζ - z‖ ^ 2 := by gcongr
  linarith

/-- `∫ e^{-a|ζ - z|²} = π / a`, with integrability. -/
theorem integrable_gauss_sub {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Integrable (fun ζ : ℂ => Real.exp (-a * ‖ζ - z‖ ^ 2)) ∧
      ∫ ζ : ℂ, Real.exp (-a * ‖ζ - z‖ ^ 2) = π / a := by
  have h1 : ∫ ζ : ℂ, Real.exp (-a * ‖ζ - z‖ ^ 2) = π / a := by
    rw [integral_sub_right_eq_self (fun ζ : ℂ => Real.exp (-a * ‖ζ‖ ^ 2)) z,
      GaussianFourier.integral_rexp_neg_mul_sq_norm ha, Complex.finrank_real_complex]
    norm_num
  exact ⟨Integrable.of_integral_ne_zero (by rw [h1]; positivity), h1⟩

/-- Cauchy-Schwarz against a Gaussian on a disc. -/
theorem integral_ball_mul_gauss_le {g : ℂ → ℝ} (hg : Continuous g) (hg0 : ∀ ζ, 0 ≤ g ζ) (z : ℂ)
    (ρ : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ζ => (ball z ρ).indicator g ζ * Real.exp (-a * ‖ζ - z‖ ^ 2)) ∧
      ∫ ζ, (ball z ρ).indicator g ζ * Real.exp (-a * ‖ζ - z‖ ^ 2) ≤
        √(∫ ζ in ball z ρ, g ζ ^ 2) * √(π / (2 * a)) := by
  set b : ℂ → ℝ := fun ζ => Real.exp (-a * ‖ζ - z‖ ^ 2)
  have hb2 : ∀ ζ, b ζ ^ 2 = Real.exp (-(2 * a) * ‖ζ - z‖ ^ 2) := fun ζ => by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hg2 : ∀ ζ, (ball z ρ).indicator g ζ ^ 2 = (ball z ρ).indicator (fun ζ => g ζ ^ 2) ζ :=
    fun ζ => by by_cases h : ζ ∈ ball z ρ <;> simp [h]
  have hga : MemLp ((ball z ρ).indicator g) 2 := by
    refine (memLp_two_iff_integrable_sq
      (hg.aestronglyMeasurable.indicator measurableSet_ball)).2 ?_
    simp only [hg2]
    exact (((hg.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hba : MemLp b 2 := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simp only [hb2]
    exact (integrable_gauss_sub (by positivity) z).1
  refine ⟨hga.integrable_mul hba, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℂ))
    Real.HolderConjugate.two_two
    (ae_of_all _ fun ζ => indicator_nonneg (fun ζ _ => hg0 ζ) ζ)
    (ae_of_all _ fun ζ => (Real.exp_pos _).le) (f := (ball z ρ).indicator g) (g := b)
    (by simpa using hga) (by simpa using hba)
  refine h.trans (le_of_eq ?_)
  simp only [Real.rpow_two, hb2, hg2, ← Real.sqrt_eq_rpow]
  rw [integral_indicator measurableSet_ball, (integrable_gauss_sub (by positivity) z).2]

/-- `|e^{n(Q₂(z, ζ̄) - Q(ζ))}| = e^{n(Re Q₂(z, ζ̄) - Q(ζ))}`. -/
theorem norm_cexp_phase (n : ℕ) (a : ℂ) (q : ℝ) :
    ‖Complex.exp (n * (a - q))‖ = Real.exp (n * (a.re - q)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- `e^{-ncd²/2} ≤ 2/(ncr²)` for `d ≥ r`. -/
theorem exp_neg_mul_sq_le_div {n c r d : ℝ} (hn : 0 < n) (hc : 0 < c) (hr : 0 < r) (hd : r ≤ d) :
    Real.exp (-(n * c / 2) * d ^ 2) ≤ 2 / (c * r ^ 2) / n := by
  have hx : 0 < n * c / 2 * r ^ 2 := by positivity
  have h1 : Real.exp (-(n * c / 2) * d ^ 2) ≤ Real.exp (-(n * c / 2 * r ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have : n * c / 2 * r ^ 2 ≤ n * c / 2 * d ^ 2 := by gcongr
    linarith
  have h2 : Real.exp (-(n * c / 2 * r ^ 2)) ≤ (n * c / 2 * r ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hx (by linarith [Real.add_one_le_exp (n * c / 2 * r ^ 2)])
  refine (h1.trans h2).trans (le_of_eq ?_)
  field_simp

/-- The support of a translated bump function. -/
theorem tsupport_bump_sub_subset (χ : ContDiffBump (0 : ℂ)) (z : ℂ) :
    tsupport (fun ζ => (χ (ζ - z) : ℂ)) ⊆ closedBall z χ.rOut := by
  refine closure_minimal (fun ζ hζ => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall, not_le, dist_eq_norm] at h
  refine hζ ?_
  simp only
  rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact h.le), ofReal_zero]

/-- **The local reproducing formula with a uniform error** (blueprint M18, 5.3). -/
theorem exists_local_reproducing (hQ : Continuous Q) (hL : IsCompact L)
    (hpos : ∀ w ∈ L, 0 < qLap Q w) (hε : 0 < ε) (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V)
    (hdiag : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε → (z, conj z) ∈ V ∧ F (z, conj z) = Q z) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ χ : ContDiffBump (0 : ℂ), χ.rOut < ρ₀ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ z ∈ L, ∀ u : ℂ → ℂ, Differentiable ℂ u →
        ‖u z - ∫ ζ, (χ (ζ - z) : ℂ) * (n * polB0 F z (conj ζ) + polB1 F z (conj ζ)) *
            (u ζ * Complex.exp (n * (F (z, conj ζ) - Q ζ))) ∂dA‖ ≤
          C / (n * √n) * Real.exp (n * Q z / 2) *
            √(∫ ζ in ball z ρ₀, ‖u ζ‖ ^ 2 * weight Q n ζ) := by
  obtain ⟨c, ρ₁, hc, hρ₁, hexp⟩ := exists_exponent_le hL hpos hε hV hF hdiag
  obtain ⟨B, -⟩ := exists_polarizationBounds hL hpos hε hV hF hdiag
  have hdV : ∀ w ∈ L, (w, conj w) ∈ V := fun w hw => (hdiag w hw w (by simpa using hε)).1
  obtain ⟨δ, hδ, K, hK, hKV, hball⟩ := exists_uniform_closedBall hV hL hdV
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKV)
  have hpoly : ∀ z ∈ L, polyBall z (conj z) (min δ ε) ⊆ K := fun z hz p hp =>
    hball z hz (ball_subset_closedBall (ball_subset_ball (min_le_left _ _)
      (by rwa [← ball_prod_same])))
  obtain ⟨s, C, hs, hsr, hC, hamp⟩ := exists_amplitude (r := min δ ε) (M := max M 0) (a := B.a₀)
    (lt_min hδ hε) (le_max_right _ _) B.a₀_pos
  refine ⟨min s ρ₁, lt_min hs hρ₁, fun χ hχ => ?_⟩
  set ρ := min s ρ₁
  have hρs : ρ ≤ s := min_le_left _ _
  have _hρ0 : 0 < ρ := lt_min hs hρ₁
  -- the cutoff at the origin and its derivative
  have hχ₀ : ContDiff ℝ 1 (fun ζ => (χ ζ : ℂ)) := ofRealCLM.contDiff.comp χ.contDiff
  have hχ₀c : HasCompactSupport (fun ζ => (χ ζ : ℂ)) := χ.hasCompactSupport.comp_left ofReal_zero
  obtain ⟨D, hD⟩ := (hasCompactSupport_dbar hχ₀c).exists_bound_of_continuous
    (continuous_dbar hχ₀)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hr1 := χ.rIn_pos
  set K₁ : ℝ := C + χ.rIn⁻¹ * D * (1 + ρ * (C + C)) * (2 / (c * χ.rIn ^ 2)) with hK₁
  have _hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ * π⁻¹ * √(π / c), by positivity, fun n hn z hz u hu => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hFz : AnalyticOnNhd ℂ F (polyBall z (conj z) (min δ ε)) := hF.mono ((hpoly z hz).trans hKV)
  obtain ⟨T, V₁, V₂, hT, hV₁, hV₂, hbd, hid⟩ := hamp F z (conj z) hFz
    (fun p hp => (hM p (hpoly z hz hp)).trans (le_max_left _ _))
    (by rw [B.polB0_diag z hz, ofReal_re]; exact B.qLap_ge z hz)
  set χz : ℂ → ℂ := fun ζ => (χ (ζ - z) : ℂ) with hχz
  have hts : tsupport χz ⊆ closedBall z χ.rOut := tsupport_bump_sub_subset χ z
  have htball : closedBall z χ.rOut ⊆ ball z ρ := closedBall_subset_ball hχ
  have hχz1 : ContDiff ℝ 1 χz := hχ₀.comp (contDiff_id.sub contDiff_const)
  have hχzc : HasCompactSupport χz := (isCompact_closedBall z χ.rOut).of_isClosed_subset
    (isClosed_tsupport _) hts
  have hFs := hFz.mono (polyBall_mono (z := z) (b := conj z) hsr)
  obtain ⟨hint, hform⟩ := eq_integral_local (Q := Q) (χ := χz) (u := u) hs hFs
    (fun ζ hζ => (hdiag z hz ζ (by
      have := mem_ball.1 (ball_subset_ball hsr hζ)
      rw [dist_eq_norm] at this
      exact this.trans_le (min_le_right _ _))).2) hV₁ hV₂ hid hn hχz1 hχzc
    ((hts.trans htball).trans (ball_subset_ball hρs))
    (by simp only [hχz, sub_self]; rw [χ.one_of_mem_closedBall (by simp [hr1.le]), ofReal_one])
    hu.differentiableOn
  set main : ℂ → ℂ := fun ζ => χz ζ * (n * polB0 F z (conj ζ) + polB1 F z (conj ζ)) *
    (u ζ * Complex.exp (n * (F (z, conj ζ) - Q ζ))) with hmain
  set g : ℂ → ℝ := fun ζ => ‖u ζ‖ * Real.exp (-(n * Q ζ) / 2) with hg
  have hgc : Continuous g := by have := hu.continuous; fun_prop
  have hg2 : ∀ ζ, g ζ ^ 2 = ‖u ζ‖ ^ 2 * weight Q n ζ := fun ζ => by
    rw [hg, weight, mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  obtain ⟨hgi, hgle⟩ := integral_ball_mul_gauss_le hgc (fun ζ => by positivity) z ρ
    (a := n * c / 2) (by positivity)
  set E : ℝ := Real.exp (n * Q z / 2) with hE
  -- the pointwise bound of the error
  have hpt : ∀ ζ, ‖localIntegrand F V₁ V₂ Q χz u n z ζ - main ζ‖ ≤
      K₁ / n * E * ((ball z ρ).indicator g ζ * Real.exp (-(n * c / 2) * ‖ζ - z‖ ^ 2)) := by
    intro ζ
    by_cases hζ : ζ ∈ ball z ρ
    swap
    · have h0 : χz ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (htball (hts h))
      have h1 : dbar χz ζ = 0 := dbar_eq_zero_of_notMem_tsupport fun h => hζ (htball (hts h))
      simp [localIntegrand, hmain, h0, h1, hζ]
    have hζρ : ‖ζ - z‖ < ρ := by simpa [dist_eq_norm] using mem_ball.1 hζ
    obtain ⟨-, b1, b2, b3⟩ := hbd _ (antiDiag_mem_polyBall (ball_subset_ball hρs hζ))
    simp only at b1 b2 b3
    rw [indicator_of_mem hζ]
    set d := ‖ζ - z‖
    set G := Real.exp (-(n * c / 2) * d ^ 2) with hG
    have _hG0 : 0 < G := Real.exp_pos _
    -- the phase
    have hph : ‖u ζ * Complex.exp (n * (F (z, conj ζ) - Q ζ))‖ ≤ E * g ζ * (G * G) := by
      rw [norm_mul, norm_cexp_phase]
      have h1 := hexp z hz ζ (hζρ.le.trans (min_le_right _ _))
      have h2 : Real.exp (n * ((F (z, conj ζ)).re - Q ζ)) ≤
          E * Real.exp (-(n * Q ζ) / 2) * (G * G) := by
        rw [hE, hG, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left h1 hn0.le
        linarith
      calc _ ≤ ‖u ζ‖ * (E * Real.exp (-(n * Q ζ) / 2) * (G * G)) := by gcongr
        _ = _ := by rw [hg]; ring
    have _hgζ : 0 ≤ g ζ := by positivity
    have hG1 : G ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ n * c / 2 * d ^ 2 := by positivity
      linarith)
    -- the coefficient
    have hdiff : localIntegrand F V₁ V₂ Q χz u n z ζ - main ζ =
        (χz ζ * (deriv (fun ω => V₂ (ζ, ω)) (conj ζ) / n) + (z - ζ)⁻¹ * dbar χz ζ *
          (1 - (ζ - z) * (V₁ (ζ, conj ζ) + V₂ (ζ, conj ζ) / n))) *
          (u ζ * Complex.exp (n * (F (z, conj ζ) - Q ζ))) := by
      simp only [localIntegrand, hmain]; ring
    have t1 : ‖χz ζ * (deriv (fun ω => V₂ (ζ, ω)) (conj ζ) / n)‖ ≤ C / n := by
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have : ‖χz ζ‖ ≤ 1 := by
        simp only [hχz]
        rw [norm_real, Real.norm_of_nonneg χ.nonneg]
        exact χ.le_one
      calc _ ≤ 1 * (C / n) := by gcongr
        _ = _ := one_mul _
    have t2 : ‖(z - ζ)⁻¹ * dbar χz ζ *
        (1 - (ζ - z) * (V₁ (ζ, conj ζ) + V₂ (ζ, conj ζ) / n))‖ * G ≤
        χ.rIn⁻¹ * D * (1 + ρ * (C + C)) * (2 / (c * χ.rIn ^ 2)) / n := by
      rcases lt_or_ge d χ.rIn with hlt | hge
      · have h1 : dbar χz ζ = 0 := by
          have : χz =ᶠ[𝓝 ζ] fun _ => 1 := by
            filter_upwards [(isOpen_ball (x := z) (ε := χ.rIn)).mem_nhds (by
              rwa [mem_ball, dist_eq_norm])] with y hy
            simp only [hχz]
            rw [χ.one_of_mem_closedBall (by
              rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact (mem_ball.1 hy).le),
              ofReal_one]
          rw [dbar_congr this, dbar_const]
        rw [h1]
        simp only [mul_zero, zero_mul, norm_zero]
        positivity
      · have e1 : ‖(z - ζ)⁻¹‖ ≤ χ.rIn⁻¹ := by
          rw [norm_inv, norm_sub_rev]
          exact inv_anti₀ hr1 hge
        have e2 : ‖dbar χz ζ‖ ≤ D := by
          rw [hχz, dbar_comp_sub (fun ζ => (χ ζ : ℂ)) z ζ]
          exact hD _
        have e3 : ‖V₂ (ζ, conj ζ) / n‖ ≤ C := by
          rw [norm_div, Complex.norm_natCast]
          exact (div_le_self (norm_nonneg _) hn1).trans b2
        have e4 : ‖1 - (ζ - z) * (V₁ (ζ, conj ζ) + V₂ (ζ, conj ζ) / n)‖ ≤ 1 + ρ * (C + C) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_mul]
          have := (norm_add_le (V₁ (ζ, conj ζ)) (V₂ (ζ, conj ζ) / n)).trans (add_le_add b1 e3)
          gcongr
        have e5 : G ≤ 2 / (c * χ.rIn ^ 2) / n := exp_neg_mul_sq_le_div hn0 hc hr1 hge
        rw [norm_mul, norm_mul]
        calc _ ≤ χ.rIn⁻¹ * D * (1 + ρ * (C + C)) * (2 / (c * χ.rIn ^ 2) / n) := by gcongr
          _ = _ := by ring
    rw [hdiff, norm_mul]
    calc _ ≤ (‖χz ζ * (deriv (fun ω => V₂ (ζ, ω)) (conj ζ) / n)‖ + ‖(z - ζ)⁻¹ * dbar χz ζ *
          (1 - (ζ - z) * (V₁ (ζ, conj ζ) + V₂ (ζ, conj ζ) / n))‖) * (E * g ζ * (G * G)) := by
          gcongr; exact norm_add_le _ _
      _ = (‖χz ζ * (deriv (fun ω => V₂ (ζ, ω)) (conj ζ) / n)‖ * G + ‖(z - ζ)⁻¹ * dbar χz ζ *
          (1 - (ζ - z) * (V₁ (ζ, conj ζ) + V₂ (ζ, conj ζ) / n))‖ * G) * (E * g ζ * G) := by ring
      _ ≤ (C / n * 1 + χ.rIn⁻¹ * D * (1 + ρ * (C + C)) * (2 / (c * χ.rIn ^ 2)) / n) *
          (E * g ζ * G) := by gcongr
      _ = K₁ / n * E * (g ζ * G) := by rw [hK₁]; ring
  -- integration
  have hmi : Integrable main := by
    have h1 : Integrable (fun ζ => localIntegrand F V₁ V₂ Q χz u n z ζ - main ζ) := by
      refine Integrable.mono' (hgi.const_mul (K₁ / n * E)) ?_ (ae_of_all _ hpt)
      have hzs : z ∈ ball z s := mem_ball_self hs
      have hcomp : ∀ H : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ H (polyBall z (conj z) s) →
          ContinuousOn (fun ζ => H (z, conj ζ)) (ball z s) := fun H hH =>
        hH.continuousOn.comp (by fun_prop) fun ζ hζ => ⟨hzs, conj_mem_ball hζ⟩
      have c0 : ContinuousOn (fun ζ => polB0 F z (conj ζ)) (ball z s) :=
        (hcomp T hT).congr fun ζ hζ => by
          simpa using (hid (z, conj ζ) ⟨hzs, conj_mem_ball hζ⟩).2.1.symm
      have c1 : ContinuousOn (fun ζ => polB1 F z (conj ζ)) (ball z s) :=
        (hcomp _ (analyticOnNhd_deriv_snd (isOpen_polyBall _ _ _) hV₁)).congr fun ζ hζ => by
          simpa using (hid (z, conj ζ) ⟨hzs, conj_mem_ball hζ⟩).2.2.symm
      have c2 := hcomp F hFs
      have c3 := hu.continuous.continuousOn (s := ball z s)
      have c4 := (Complex.continuous_ofReal.comp hQ).continuousOn (s := ball z s)
      have hm : ContinuousOn main (ball z s) :=
        (hχz1.continuous.continuousOn.mul ((continuousOn_const.mul c0).add c1)).mul
          (c3.mul (continuousOn_const.mul (c2.sub c4)).cexp)
      have hms : tsupport main ⊆ ball z s :=
        ((tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans (hts.trans htball)).trans
          (ball_subset_ball hρs)
      have : Continuous main := contDiff_zero.1
        (ContDiffOn.contDiff_of_tsupport_subset (𝕜 := ℝ) (contDiffOn_zero.2 hm) isOpen_ball hms)
      exact ((integrable_dA_iff.1 hint).aestronglyMeasurable).sub this.aestronglyMeasurable
    exact ((integrable_dA_iff.1 hint).sub h1).congr (ae_of_all _ fun ζ => by simp)
  have hsub : u z - ∫ ζ, main ζ ∂dA =
      ∫ ζ, (localIntegrand F V₁ V₂ Q χz u n z ζ - main ζ) ∂dA := by
    rw [integral_sub hint (integrable_dA_iff.2 hmi), ← hform]
  rw [hsub, integral_dA, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖∫ ζ, (localIntegrand F V₁ V₂ Q χz u n z ζ - main ζ)‖ ≤ K₁ / n * E *
      (√(∫ ζ in ball z ρ, g ζ ^ 2) * √(π / (2 * (n * c / 2)))) := by
    refine (norm_integral_le_of_norm_le (hgi.const_mul (K₁ / n * E)) (ae_of_all _ hpt)).trans ?_
    rw [integral_const_mul]
    gcongr
  have h3 : √(π / (2 * (n * c / 2))) = √(π / c) / √n := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  simp only [hg2] at h2
  rw [h3] at h2
  calc _ ≤ π⁻¹ * (K₁ / n * E * (√(∫ ζ in ball z ρ, ‖u ζ‖ ^ 2 * weight Q n ζ) *
        (√(π / c) / √n))) := by gcongr
    _ = _ := by
      have : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      field_simp

end CS
