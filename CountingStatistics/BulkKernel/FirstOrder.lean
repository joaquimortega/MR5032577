/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.LocalKernel
import CountingStatistics.BulkKernel.KernelPoly
import CountingStatistics.BulkKernel.PolyDbar

/-!
# The first order approximation (14)-(15) of the correlation kernel

Blueprint: `blueprint/M18_BulkKernel.md`, §6. The local reproducing formula applied to `k_w`, and
the correction of the local kernel by Hörmander's estimate for polynomials.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real

namespace CS

variable {Q : ℂ → ℝ} {F : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} {ε : ℝ}

/-- The Cauchy-Schwarz inequality in `L²(e^{-nQ})`. -/
theorem norm_integral_mul_conj_le (hQ : Continuous Q) (n : ℕ) {f h : ℂ → ℂ} (hf : Continuous f)
    (hh : Continuous h) (hfi : Integrable fun z => ‖f z‖ ^ 2 * weight Q n z)
    (hhi : Integrable fun z => ‖h z‖ ^ 2 * weight Q n z) :
    Integrable (fun z => f z * conj (h z) * (weight Q n z : ℂ)) ∧
      ‖∫ z, f z * conj (h z) * (weight Q n z : ℂ)‖ ≤
        √(∫ z, ‖f z‖ ^ 2 * weight Q n z) * √(∫ z, ‖h z‖ ^ 2 * weight Q n z) := by
  have hwc : Continuous (weight Q n) := by unfold weight; fun_prop
  have hw0 : ∀ z, 0 < weight Q n z := fun z => Real.exp_pos _
  have hsq : ∀ (f : ℂ → ℂ) z, (‖f z‖ * √(weight Q n z)) ^ 2 = ‖f z‖ ^ 2 * weight Q n z :=
    fun f z => by rw [mul_pow, Real.sq_sqrt (hw0 z).le]
  have hmem : ∀ f : ℂ → ℂ, Continuous f → Integrable (fun z => ‖f z‖ ^ 2 * weight Q n z) →
      MemLp (fun z => ‖f z‖ * √(weight Q n z)) 2 := fun f hf hfi => by
    have hm : AEStronglyMeasurable (fun z => ‖f z‖ * √(weight Q n z)) :=
      (hf.norm.mul hwc.sqrt).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    simpa only [hsq] using hfi
  have hn : ∀ z, ‖f z * conj (h z) * (weight Q n z : ℂ)‖ =
      ‖f z‖ * √(weight Q n z) * (‖h z‖ * √(weight Q n z)) := fun z => by
    rw [norm_mul, norm_mul, norm_conj, norm_real, Real.norm_of_nonneg (hw0 z).le]
    nth_rewrite 1 [← Real.mul_self_sqrt (hw0 z).le]
    ring
  have hi : Integrable fun z => ‖f z‖ * √(weight Q n z) * (‖h z‖ * √(weight Q n z)) :=
    (hmem f hf hfi).integrable_mul (hmem h hh hhi)
  refine ⟨hi.mono' ((hf.mul (continuous_conj.comp hh)).mul
      (Complex.continuous_ofReal.comp hwc)).aestronglyMeasurable
    (ae_of_all _ fun z => (hn z).le), ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [hn]
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℂ))
    Real.HolderConjugate.two_two (f := fun z => ‖f z‖ * √(weight Q n z))
    (g := fun z => ‖h z‖ * √(weight Q n z)) (ae_of_all _ fun z => by positivity)
    (ae_of_all _ fun z => by positivity) (by simpa using hmem f hf hfi)
    (by simpa using hmem h hh hhi)
  refine key.trans (le_of_eq ?_)
  simp only [Real.rpow_two, hsq, ← Real.sqrt_eq_rpow]

/-- Bounds and holomorphy of the first order amplitude near the diagonal. -/
theorem exists_amplitude_bound {L : Set ℂ} (hL : IsCompact L) (hpos : ∀ w ∈ L, 0 < qLap Q w)
    (hε : 0 < ε) (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V)
    (hdiag : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε → (z, conj z) ∈ V ∧ F (z, conj z) = Q z) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ z ∈ L,
      (∀ ζ ∈ ball z ρ, ‖polB0 F z (conj ζ)‖ ≤ M ∧ ‖polB1 F z (conj ζ)‖ ≤ M) ∧
      ∀ n : ℕ, DifferentiableOn ℂ (fun ζ => conj ((n * polB0 F z (conj ζ) + polB1 F z (conj ζ)) *
        Complex.exp (n * F (z, conj ζ)))) (ball z ρ) := by
  have hdV : ∀ w ∈ L, (w, conj w) ∈ V := fun w hw => (hdiag w hw w (by simpa using hε)).1
  have hB0 : ∀ w ∈ L, polB0 F w (conj w) = qLap Q w := by
    intro w hw
    refine polB0_antiDiag_eq_qLap (hF _ (hdV w hw)) ?_
    filter_upwards [ball_mem_nhds w hε] with z hz
    exact (hdiag w hw z (by rwa [mem_ball, dist_eq_norm] at hz)).2
  obtain ⟨δ, hδ, K, hK, hKW, hball⟩ := exists_uniform_closedBall (isOpen_polB0_mem_slitPlane hV hF)
    hL fun w hw => ⟨hdV w hw, by
      rw [mem_ofPred_eq, hB0 w hw]; exact ofReal_mem_slitPlane.2 (hpos w hw)⟩
  have h0 := analyticOnNhd_polB0 hV hF
  have h1 := analyticOnNhd_polB1 hV hF
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (h0.continuousOn.mono fun q hq => (hKW hq).1)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (h1.continuousOn.mono hKW)
  have hmem : ∀ z ∈ L, ∀ ζ ∈ ball z δ, (z, conj ζ) ∈ K := fun z hz ζ hζ =>
    hball z hz (ball_subset_closedBall (by
      rw [← ball_prod_same]; exact ⟨mem_ball_self hδ, conj_mem_ball hζ⟩))
  refine ⟨δ, max (max M₀ M₁) 0, hδ, le_max_right _ _, fun z hz => ⟨fun ζ hζ =>
    ⟨(hM₀ _ (hmem z hz ζ hζ)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hM₁ _ (hmem z hz ζ hζ)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
    fun n ζ hζ => ?_⟩⟩
  have hq := hKW (hmem z hz ζ hζ)
  have d0 : DifferentiableAt ℂ (fun ω => polB0 F z ω) (conj ζ) :=
    (hasDerivAt_snd (F := fun q => polB0 F q.1 q.2) (h0 _ hq.1)).differentiableAt
  have d1 : DifferentiableAt ℂ (fun ω => polB1 F z ω) (conj ζ) :=
    (hasDerivAt_snd (F := fun q => polB1 F q.1 q.2) (h1 _ hq)).differentiableAt
  have d2 : DifferentiableAt ℂ (fun ω => F (z, ω)) (conj ζ) :=
    (hasDerivAt_snd (hF _ hq.1)).differentiableAt
  have d3 : DifferentiableAt ℂ (fun ω => (n * polB0 F z ω + polB1 F z ω) *
      Complex.exp (n * F (z, ω))) (conj ζ) :=
    ((d0.const_mul _).add d1).mul (d2.const_mul _).cexp
  have d4 := d3.conj_conj
  rw [conj_conj] at d4
  exact d4.differentiableWithinAt

/-- `e^{-a n} ≤ 120 / (a n)^5`. -/
theorem exp_neg_le_inv_pow {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(a * n)) ≤ 120 / a ^ 5 / n ^ 5 := by
  have _hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (a * n) (by positivity) 5
  have h5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h5] at h
  rw [Real.exp_neg, div_div, ← mul_pow]
  calc _ ≤ ((a * n) ^ 5 / 120)⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by rw [inv_div]

/-- The first order local kernel with base point `z`, as a holomorphic function of `ζ`:
`A_z(ζ) = conj [(n B₀(z, ζ̄) + B₁(z, ζ̄)) e^{n Q₂(z, ζ̄)}]`. -/
noncomputable def localAmp (F : ℂ × ℂ → ℂ) (n : ℕ) (z ζ : ℂ) : ℂ :=
  conj ((n * polB0 F z (conj ζ) + polB1 F z (conj ζ)) * Complex.exp (n * F (z, conj ζ)))

/-- The local kernel with cutoff is close to a polynomial of degree `< n` in `L²(e^{-nQ})`. -/
theorem exists_polynomial_localAmp (hQ : Continuous Q) {L₁ L₂ : Set ℂ}
    (hL₁ : IsCompact L₁) (hpos : ∀ w ∈ L₁, 0 < qLap Q w)
    {η : ℝ} (hη : 0 < η) (hL₁₂ : ∀ z ∈ L₁, closedBall z η ⊆ L₂)
    (hε : 0 < ε) (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V)
    (hdiag : ∀ w ∈ L₁, ∀ z : ℂ, ‖z - w‖ < ε → (z, conj z) ∈ V ∧ F (z, conj z) = Q z)
    {c B : ℝ} (hc : 0 < c) {n₀ : ℕ} (hmin : ∀ n ≥ n₀, ∃ Φ, IsSmoothMinorant Q L₂ c B n Φ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∀ χ : ContDiffBump (0 : ℂ), χ.rIn = ρ / 4 → χ.rOut = ρ / 2 →
      ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ n ≥ max n₀ 1, ∀ z ∈ L₁,
        DifferentiableOn ℂ (localAmp F n z) (ball z ρ) ∧
        Continuous (fun ζ => (χ (ζ - z) : ℂ) * localAmp F n z ζ) ∧
        ∃ q : ℂ[X], q.degree < n ∧
          Integrable (fun ζ => ‖(χ (ζ - z) : ℂ) * localAmp F n z ζ - q.eval ζ‖ ^ 2 *
            weight Q n ζ) ∧
          ∫ ζ, ‖(χ (ζ - z) : ℂ) * localAmp F n z ζ - q.eval ζ‖ ^ 2 * weight Q n ζ ≤
            C₃ * Real.exp (n * Q z / 2) ^ 2 / n ^ 4 := by
  obtain ⟨ρ₂, M, hρ₂, hM0, hamp⟩ := exists_amplitude_bound hL₁ hpos hε hV hF hdiag
  obtain ⟨κ, ρ₃, hκ, hρ₃, hexp⟩ := exists_exponent_le hL₁ hpos hε hV hF hdiag
  set ρ : ℝ := min ρ₂ (min ρ₃ η)
  have hρ0 : 0 < ρ := lt_min hρ₂ (lt_min hρ₃ hη)
  have hρ2 : ρ ≤ ρ₂ := min_le_left _ _
  have hρ3 : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ0, hρ4, fun χ hχin hχout => ?_⟩
  have hχ₀ : ContDiff ℝ 1 (fun ζ => (χ ζ : ℂ)) := ofRealCLM.contDiff.comp χ.contDiff
  have hχ₀c : HasCompactSupport (fun ζ => (χ ζ : ℂ)) := χ.hasCompactSupport.comp_left ofReal_zero
  obtain ⟨D, hD⟩ := (hasCompactSupport_dbar hχ₀c).exists_bound_of_continuous
    (continuous_dbar hχ₀)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set a : ℝ := 2 * κ * (ρ / 4) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set C₃ : ℝ := 2 * Real.exp (2 * B) / c * (D ^ 2 * (2 * M) ^ 2 * (120 / a ^ 5) * (π * ρ ^ 2))
    with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨C₃, hC₃0, fun n hn z hzL => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have _hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hAbd, hAd⟩ := hamp z hzL
  set Ez := Real.exp (n * Q z / 2) with hEz
  have hEz2 : Ez ^ 2 = Real.exp (n * Q z) := by
    rw [hEz, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  set A : ℂ → ℂ := localAmp F n z with hA
  set χz : ℂ → ℂ := fun ζ => (χ (ζ - z) : ℂ) with hχz
  set g : ℂ → ℂ := fun ζ => χz ζ * A ζ with hg
  have hAρ : DifferentiableOn ℂ A (ball z ρ) := (hAd n).mono (ball_subset_ball hρ2)
  have hts : tsupport χz ⊆ closedBall z (ρ / 2) := by
    refine closure_minimal (fun ζ hζ => ?_) isClosed_closedBall
    by_contra h
    rw [mem_closedBall, not_le, dist_eq_norm] at h
    refine hζ ?_
    simp only [hχz]
    rw [χ.zero_of_le_dist (by rw [dist_zero_right, hχout]; exact h.le), ofReal_zero]
  have hsubball : closedBall z (ρ / 2) ⊆ ball z ρ := closedBall_subset_ball (by linarith)
  have hχz1 : ContDiff ℝ 1 χz := hχ₀.comp (contDiff_id.sub contDiff_const)
  have hχzc : HasCompactSupport χz := (isCompact_closedBall z (ρ / 2)).of_isClosed_subset
    (isClosed_tsupport _) hts
  have hgs : tsupport g ⊆ closedBall z (ρ / 2) := tsupport_mul_subset_left.trans hts
  have hg1 : ContDiff ℝ 1 g := ContDiffOn.contDiff_of_tsupport_subset
    (hχz1.contDiffOn.mul ((hAρ.contDiffOn isOpen_ball).restrict_scalars ℝ)) isOpen_ball
    (hgs.trans hsubball)
  have hgc : HasCompactSupport g := hχzc.mul_right
  have hχone : ∀ ζ, ‖ζ - z‖ ≤ ρ / 4 → χz ζ = 1 := fun ζ hζ => by
    simp only [hχz]
    rw [χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, hχin]; exact hζ),
      ofReal_one]
  -- the derivative of `g`
  have hdg : ∀ ζ, ‖dbar g ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * 0) ≤
      (closedBall z ρ).indicator
        (fun _ => D ^ 2 * (2 * M) ^ 2 * (120 / a ^ 5) * Ez ^ 2 / n ^ 3) ζ := by
    intro ζ
    by_cases hζ : ζ ∈ closedBall z (ρ / 2)
    swap
    · have : dbar g ζ = 0 := dbar_eq_zero_of_notMem_tsupport fun h => hζ (hgs h)
      rw [this]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact indicator_nonneg (fun _ _ => by positivity) _
    have hζρ := hsubball hζ
    rw [indicator_of_mem (ball_subset_closedBall hζρ)]
    have hAat : DifferentiableAt ℂ A ζ := hAρ.differentiableAt (isOpen_ball.mem_nhds hζρ)
    have h1 : dbar g ζ = dbar χz ζ * A ζ := by
      rw [hg, dbar_mul ((hχz1.differentiable one_ne_zero) ζ) (hAat.restrictScalars ℝ),
        dbar_eq_zero_of_differentiableAt hAat, mul_zero, add_zero]
    have hd : ‖ζ - z‖ < ρ := by simpa [dist_eq_norm] using mem_ball.1 hζρ
    rcases lt_or_ge ‖ζ - z‖ (ρ / 4) with hlt | hge
    · have h2 : dbar χz ζ = 0 := by
        have : χz =ᶠ[𝓝 ζ] fun _ => 1 := by
          filter_upwards [(isOpen_ball (x := z) (ε := ρ / 4)).mem_nhds (by
            rwa [mem_ball, dist_eq_norm])] with y hy
          exact hχone y (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le)
        rw [dbar_congr this, dbar_const]
      rw [h1, h2]
      simp only [zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have e1 : ‖dbar χz ζ‖ ≤ D := by
        rw [hχz, dbar_comp_sub (fun ζ => (χ ζ : ℂ)) z ζ]; exact hD _
      have e2 : ‖A ζ‖ ≤ 2 * M * n * Real.exp (n * (F (z, conj ζ)).re) := by
        rw [hA, localAmp, norm_conj, norm_mul, Complex.norm_exp]
        have h3 := hAbd ζ (ball_subset_ball hρ2 hζρ)
        have h4 : ((n : ℂ) * F (z, conj ζ)).re = n * (F (z, conj ζ)).re := by
          simp [Complex.mul_re]
        rw [h4]
        gcongr
        calc _ ≤ ‖(n : ℂ) * polB0 F z (conj ζ)‖ + ‖polB1 F z (conj ζ)‖ := norm_add_le _ _
          _ ≤ n * M + n * M := by
              rw [norm_mul, Complex.norm_natCast]
              gcongr
              · exact h3.1
              · exact h3.2.trans (le_mul_of_one_le_left hM0 hn1')
          _ = _ := by ring
      have e3 : Real.exp (n * (F (z, conj ζ)).re) ^ 2 * Real.exp (-(n * Q ζ) - 2 * 0) ≤
          Ez ^ 2 * (120 / a ^ 5 / n ^ 5) := by
        rw [hEz2, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_neg_le_inv_pow ha0 hn1)
          (Real.exp_pos _).le)
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 := hexp z hzL ζ (hd.le.trans hρ3)
        have h4 : κ * (ρ / 4) ^ 2 ≤ κ * ‖ζ - z‖ ^ 2 := by gcongr
        have h5 : (F (z, conj ζ)).re - Q z / 2 - Q ζ / 2 ≤ -(κ * (ρ / 4) ^ 2) := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * (n : ℝ))
        rw [ha]
        push_cast
        linarith
      rw [h1, norm_mul]
      calc (‖dbar χz ζ‖ * ‖A ζ‖) ^ 2 * Real.exp (-(n * Q ζ) - 2 * 0)
          ≤ (D * (2 * M * n * Real.exp (n * (F (z, conj ζ)).re))) ^ 2 *
              Real.exp (-(n * Q ζ) - 2 * 0) := by gcongr
        _ = D ^ 2 * (2 * M) ^ 2 * n ^ 2 * (Real.exp (n * (F (z, conj ζ)).re) ^ 2 *
              Real.exp (-(n * Q ζ) - 2 * 0)) := by ring
        _ ≤ D ^ 2 * (2 * M) ^ 2 * n ^ 2 * (Ez ^ 2 * (120 / a ^ 5 / n ^ 5)) := by gcongr
        _ = _ := by field_simp
  have hdgI : ∫ ζ, ‖dbar g ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * 0) ≤
      D ^ 2 * (2 * M) ^ 2 * (120 / a ^ 5) * Ez ^ 2 / n ^ 3 * (π * ρ ^ 2) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun ζ => by positivity)
      ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const
        (measure_closedBall_lt_top).ne)) (ae_of_all _ hdg)).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rw [measureReal_def, Complex.volume_closedBall]
    simp [hρ0.le, mul_comm]
  -- the polynomial
  obtain ⟨Φ, hΦ⟩ := hmin n hnn₀
  obtain ⟨q, hq, hqi, hqI⟩ := exists_polynomial_dbar_integral (θ := fun _ => 0) hn1 hc
    hQ hΦ contDiff_const ⟨0, by simp⟩ (fun _ _ => by simp [ddbar_const])
    (fun _ => by rw [ddbar_const, abs_zero]; positivity) hg1 hgc
    (fun ζ hζ => dbar_eq_zero_of_notMem_tsupport fun h => hζ (hL₁₂ z hzL
      (closedBall_subset_closedBall (by linarith) (hgs h))))
  have hwt : ∀ ζ, Real.exp (-(n * Q ζ) - 2 * 0) = weight Q n ζ := fun ζ => by
    rw [weight]; congr 1; ring
  have hN : ∫ ζ, ‖g ζ - q.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * 0) ≤ C₃ * Ez ^ 2 / n ^ 4 := by
    refine (hqI.trans (mul_le_mul_of_nonneg_left hdgI (by positivity))).trans (le_of_eq ?_)
    rw [hC₃]; field_simp
  simp only [hwt] at hqi hN
  exact ⟨hAρ, hg1.continuous, q, hq, hqi, hN⟩

/-- Assembly of the three errors of §6 (numbers only). -/
theorem norm_sub_conj_le_of_errors {n : ℕ} (hn : 1 ≤ n) {x J y v : ℂ} {N S E E' C₁ a b d : ℝ}
    (hE : 0 ≤ E) (hE' : 0 ≤ E') (hC₁ : 0 ≤ C₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h1 : ‖x - (conj J + conj v)‖ ≤ C₁ / (n * √n) * E * S) (h2 : ‖J‖ ≤ π⁻¹ * (N * S))
    (h3 : ‖y - v‖ ≤ d * √n / n ^ 2 * (E * E')) (hS0 : 0 ≤ S) (hS : S ≤ a * √n * E')
    (hN : N ≤ b * E / n ^ 2) :
    ‖x - conj y‖ ≤ (C₁ * a + π⁻¹ * b * a + d) / n * (E * E') := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : √(n : ℝ) / n ^ 2 ≤ 1 / n := by
    have : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨hn0.le, by nlinarith⟩
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  have h4 : x - conj y = (x - (conj J + conj v)) + conj J - conj (y - v) := by
    rw [map_sub]; ring
  have h5 : N * S ≤ b * E / n ^ 2 * (a * √n * E') := by gcongr
  rw [h4]
  calc _ ≤ ‖x - (conj J + conj v)‖ + ‖J‖ + ‖y - v‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_conj]
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_conj])
    _ ≤ C₁ / (n * √n) * E * (a * √n * E') + π⁻¹ * (b * E / n ^ 2 * (a * √n * E')) +
          d * √n / n ^ 2 * (E * E') := by
        refine add_le_add (add_le_add (h1.trans ?_) (h2.trans ?_)) h3 <;> gcongr
    _ = (C₁ * a * (1 / n) + π⁻¹ * b * a * (√n / n ^ 2) + d * (√n / n ^ 2)) * (E * E') := by
        have : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
        field_simp
    _ ≤ (C₁ * a * (1 / n) + π⁻¹ * b * a * (1 / n) + d * (1 / n)) * (E * E') := by gcongr
    _ = _ := by ring

/-- **(14)-(15)**: the first order approximation of the correlation kernel near the diagonal
(blueprint M18, §6). -/
theorem exists_norm_corrKernel_sub_firstOrder_le (hQ : ContDiff ℝ 2 Q) {L L₁ L₂ : Set ℂ}
    (hL : IsCompact L) (hL₁ : IsCompact L₁) (hpos : ∀ w ∈ L₁, 0 < qLap Q w)
    {η : ℝ} (hη : 0 < η) (hLL₁ : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < η → z ∈ L₁)
    (hL₁₂ : ∀ z ∈ L₁, closedBall z η ⊆ L₂)
    (hε : 0 < ε) (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V)
    (hdiag : ∀ w ∈ L₁, ∀ z : ℂ, ‖z - w‖ < ε → (z, conj z) ∈ V ∧ F (z, conj z) = Q z)
    {c B : ℝ} (hc : 0 < c) {n₀ : ℕ} (hmin : ∀ n ≥ n₀, ∃ Φ, IsSmoothMinorant Q L₂ c B n Φ)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∃ C : ℝ, ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε' →
      ‖corrKernel Q n (p n) z w - firstOrderKernel Q F n z w‖ ≤ C / n := by
  obtain ⟨ρ₁, hρ₁, hrep⟩ := exists_local_reproducing hQ.continuous hL₁ hpos hε hV hF hdiag
  obtain ⟨ρ, hρ0, hρ4, hpoly⟩ := exists_polynomial_localAmp hQ.continuous hL₁ hpos
    (lt_min hη hρ₁) (fun z hz => (closedBall_subset_closedBall (min_le_left _ _)).trans
      (hL₁₂ z hz)) hε hV hF hdiag hc hmin
  have hρη : ρ ≤ η := hρ4.trans (min_le_left _ _)
  have hρ1 : ρ ≤ ρ₁ := hρ4.trans (min_le_right _ _)
  let χ : ContDiffBump (0 : ℂ) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hχin : χ.rIn = ρ / 4 := rfl
  have hχout : χ.rOut = ρ / 2 := rfl
  obtain ⟨C₁, hC₁, hrep⟩ := hrep χ (by rw [hχout]; linarith)
  obtain ⟨C₃, hC₃0, hpoly⟩ := hpoly χ hχin hχout
  obtain ⟨C₄, hC₄, hdiagK⟩ := exists_norm_corrKernel_self_le hQ hL
  obtain ⟨C₅, hC₅, hsub⟩ := exists_norm_sq_mul_weight_le hQ hL
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((8 / ρ) ^ 2)
  refine ⟨ρ / 8, by positivity, C₁ * √(π * C₄) + π⁻¹ * √C₃ * √(π * C₄) + √(C₅ * C₃),
    max (max n₀ 1) n₂, fun n hn w hw z hzw => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have _hnn₀ : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hrad : 1 / √(n : ℝ) < ρ / 8 := by
    have h1 : (8 / ρ) ^ 2 < (n : ℝ) := hn₂.trans_le (by exact_mod_cast (le_max_right _ _).trans hn)
    have h2 : 8 / ρ < √(n : ℝ) := Real.lt_sqrt_of_sq_lt h1
    rw [div_lt_iff₀ (by positivity)] at h2 ⊢
    linarith
  have hzL : z ∈ L₁ := hLL₁ w hw z (hzw.trans_le (by linarith))
  obtain ⟨hAρ, hgcont, q, hq, hqi, hN⟩ := hpoly n ((le_max_left _ _).trans hn) z hzL
  set k := kernelPoly n (p n) w with _hk
  set Ez := Real.exp (n * Q z / 2) with hEz
  set Ew := Real.exp (n * Q w / 2) with hEw
  have _hEz2 : Ez ^ 2 = Real.exp (n * Q z) := by
    rw [hEz, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hEw2 : Ew ^ 2 = Real.exp (n * Q w) := by
    rw [hEw, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hEz0 : 0 < Ez := Real.exp_pos _
  have hEw0 : 0 < Ew := Real.exp_pos _
  -- the norm of `k_w`
  obtain ⟨hki, hkI⟩ := integrable_norm_sq_kernelPoly (hp n) w
  have hki' := integrable_dA_iff.1 hki
  set S := ∫ ζ, ‖k.eval ζ‖ ^ 2 * weight Q n ζ with _hS
  have hSle : √S ≤ √(π * C₄) * √n * Ew := by
    have h1 : S = π * (‖corrKernel Q n (p n) w w‖ * Real.exp (n * Q w)) := by
      rw [← hkI, integral_dA, smul_eq_mul, mul_inv_cancel_left₀ Real.pi_pos.ne']
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn0.le, hEw2, h1]
    have := hdiagK n hn1 (p n) (hp n) w hw
    calc _ ≤ π * (C₄ * n * Real.exp (n * Q w)) := by gcongr
      _ = _ := by ring
  set A : ℂ → ℂ := localAmp F n z with hA
  set g : ℂ → ℂ := fun ζ => (χ (ζ - z) : ℂ) * A ζ with hg
  have hχone : ∀ ζ, ‖ζ - z‖ ≤ ρ / 4 → (χ (ζ - z) : ℂ) = 1 := fun ζ hζ => by
    rw [χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, hχin]; exact hζ),
      ofReal_one]
  set N := ∫ ζ, ‖g ζ - q.eval ζ‖ ^ 2 * weight Q n ζ with _hNdef
  have hNle : √N ≤ √C₃ * Ez / n ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hN.trans (le_of_eq ?_)⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hC₃0]; ring
  -- the three errors
  have herr1 := hrep n hn1 z hzL (fun ζ => k.eval ζ) k.differentiable
  have hkball : √(∫ ζ in ball z ρ₁, ‖k.eval ζ‖ ^ 2 * weight Q n ζ) ≤ √S :=
    Real.sqrt_le_sqrt (setIntegral_le_integral hki' (ae_of_all _ fun ζ => by
      unfold weight; positivity))
  obtain ⟨hi2, herr2⟩ := norm_integral_mul_conj_le hQ.continuous n
    (f := fun ζ => g ζ - q.eval ζ) (h := fun ζ => k.eval ζ)
    (hgcont.sub q.continuous) k.continuous hqi hki'
  obtain ⟨hi3, hrepq⟩ := (hp n).reproducing hq w
  have hJ : ∫ ζ, (χ (ζ - z) : ℂ) * (n * polB0 F z (conj ζ) + polB1 F z (conj ζ)) *
      (k.eval ζ * Complex.exp (n * (F (z, conj ζ) - Q ζ))) ∂dA =
      conj (∫ ζ, (g ζ - q.eval ζ) * conj (k.eval ζ) * (weight Q n ζ : ℂ) ∂dA) +
        conj (q.eval w) := by
    rw [← hrepq, ← map_add, ← integral_add (integrable_dA_iff.2 hi2) hi3, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    have h1 : Complex.exp (n * (F (z, conj ζ) - Q ζ)) =
        Complex.exp (n * F (z, conj ζ)) * (weight Q n ζ : ℂ) := by
      rw [weight, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [h1, hg, hA, localAmp, map_mul, map_add, map_sub, conj_conj, conj_ofReal]
    ring
  have hwz : ‖w - z‖ < ρ / 8 := by rwa [norm_sub_rev]
  have hnear : ∀ ζ ∈ ball w (1 / √n), ‖ζ - z‖ < ρ / 4 := fun ζ hζ => by
    have h1 : ‖ζ - w‖ < 1 / √n := by simpa [dist_eq_norm] using mem_ball.1 hζ
    have h2 := norm_sub_le_norm_sub_add_norm_sub ζ w z
    linarith
  have hgA : ∀ ζ ∈ ball w (1 / √n), g ζ = A ζ := fun ζ hζ => by
    simp only [hg]
    rw [hχone ζ (hnear ζ hζ).le, one_mul]
  have hwb : w ∈ ball w (1 / √(n : ℝ)) := mem_ball_self (by positivity)
  have hw0 : ∀ ζ, 0 < weight Q n ζ := fun ζ => Real.exp_pos _
  have herr3 : ‖g w - q.eval w‖ ≤ √(C₅ * C₃) * √n / n ^ 2 * (Ez * Ew) := by
    have h1 := hsub n hn1 w hw (fun ζ => g ζ - q.eval ζ)
      ((((hAρ.mono fun ζ hζ => by
        rw [mem_ball, dist_eq_norm]; linarith [hnear ζ hζ]).congr hgA)).sub
          q.differentiable.differentiableOn) hqi.integrableOn
    have h2 : ∫ ζ in ball w (1 / √n), ‖g ζ - q.eval ζ‖ ^ 2 * weight Q n ζ ≤ N :=
      setIntegral_le_integral hqi (ae_of_all _ fun ζ => mul_nonneg (by positivity) (hw0 ζ).le)
    have h3 : weight Q n w * Ew ^ 2 = 1 := by
      rw [hEw2, weight, ← Real.exp_add]; simp
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    calc ‖g w - q.eval w‖ ^ 2 = ‖g w - q.eval w‖ ^ 2 * weight Q n w * Ew ^ 2 := by
          rw [mul_assoc, h3, mul_one]
      _ ≤ C₅ * n * (C₃ * Ez ^ 2 / n ^ 4) * Ew ^ 2 := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (h2.trans hN) (by positivity)
      _ = _ := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn0.le]
          ring
  have hgw : conj (g w) = (n * polB0 F z (conj w) + polB1 F z (conj w)) *
      Complex.exp (n * F (z, conj w)) := by
    rw [hgA w hwb, hA, localAmp, conj_conj]
  -- conclusion
  have htot : ‖k.eval z - conj (g w)‖ ≤
      (C₁ * √(π * C₄) + π⁻¹ * √C₃ * √(π * C₄) + √(C₅ * C₃)) / n * (Ez * Ew) := by
    rw [hJ] at herr1
    refine norm_sub_conj_le_of_errors hn1 hEz0.le hEw0.le hC₁ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (herr1.trans (mul_le_mul_of_nonneg_left hkball (by positivity))) ?_ herr3
      (Real.sqrt_nonneg _) hSle hNle
    rw [integral_dA, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left herr2 (by positivity)
  have hfac : (Real.exp (-(n * (Q z + Q w)) / 2) : ℝ) * (Ez * Ew) = 1 := by
    rw [hEz, hEw, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have hfin : corrKernel Q n (p n) z w - firstOrderKernel Q F n z w =
      (Real.exp (-(n * (Q z + Q w)) / 2) : ℂ) * (k.eval z - conj (g w)) := by
    have h1 : Complex.exp (n * (F (z, conj w) - (Q z : ℂ) / 2 - (Q w : ℂ) / 2)) =
        (Real.exp (-(n * (Q z + Q w)) / 2) : ℂ) * Complex.exp (n * F (z, conj w)) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [corrKernel_eq_kernelPoly, firstOrderKernel, h1, hgw]
    ring
  rw [hfin, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (-(n * (Q z + Q w)) / 2) *
        ((C₁ * √(π * C₄) + π⁻¹ * √C₃ * √(π * C₄) + √(C₅ * C₃)) / n * (Ez * Ew)) := by gcongr
    _ = (C₁ * √(π * C₄) + π⁻¹ * √C₃ * √(π * C₄) + √(C₅ * C₃)) / n *
        (Real.exp (-(n * (Q z + Q w)) / 2) * (Ez * Ew)) := by ring
    _ = _ := by rw [hfac, mul_one]

end CS
