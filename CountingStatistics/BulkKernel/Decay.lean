/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.DecayStep
import CountingStatistics.BulkKernel.DecayWeight
import CountingStatistics.BulkKernel.KernelPoly

/-!
# Decay of the kernel in weighted `L²`

Blueprint: `blueprint/M18_BulkKernel.md`, 7.1:
`∫ |k_w|² e^{2θ} e^{-nQ} ≤ C n e^{nQ(w)}`, where `θ ≥ ε √n min(2d, |ζ - w|)`.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real

namespace CS

/-- The properties of the exponent `θ` of the decay estimate at the point `w`, level `n`; `T` is
its value off `B(w, d)`, `ε` the rate, and `A` bounds the gradient and the Laplacian. -/
structure IsDecayExponent (d ε A : ℝ) (n : ℕ) (w : ℂ) (θ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 θ
  low : ∀ ζ, ε * √n * min (2 * d) ‖ζ - w‖ ≤ θ ζ
  up : ∀ ζ, θ ζ ≤ ε * √n * (2 * d)
  far : ∀ ζ, d ≤ ‖ζ - w‖ → θ ζ = ε * √n * (2 * d)
  ddbar_far : ∀ ζ, d ≤ ‖ζ - w‖ → ddbar θ ζ = 0
  near : ∀ ζ, ‖ζ - w‖ ≤ 2 / √n → θ ζ ≤ 3 * ε
  fderiv_le : ∀ ζ, ‖fderiv ℝ θ ζ‖ ≤ A * √n
  ddbar_le : ∀ ζ, |ddbar θ ζ| ≤ A * n

variable {Q : ℂ → ℝ}

/-- Existence of decay exponents. -/
theorem exists_isDecayExponent {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → 16 / d ^ 2 ≤ n → ∀ w : ℂ,
      ∃ θ, IsDecayExponent d ε (ε * C) n w θ := by
  obtain ⟨C, hC, h⟩ := exists_decayWeight hd
  refine ⟨C, hC, fun ε hε n hn hnd w => ?_⟩
  obtain ⟨G, hG, h1, h2, h3, h4, h5, h6, h7⟩ := h n hn hnd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hG' : ContDiff ℝ 2 fun ζ => G (ζ - w) := hG.comp (contDiff_id.sub contDiff_const)
  have hdd : ∀ ζ, ddbar (fun ζ => ε * √n * G (ζ - w)) ζ = ε * √n * ddbar G (ζ - w) := fun ζ => by
    rw [ddbar_const_mul, ddbar_comp_sub]
  refine ⟨fun ζ => ε * √n * G (ζ - w), contDiff_const.mul hG', fun ζ => ?_, fun ζ => ?_,
    fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ => ?_, fun ζ => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (h2 _) (by positivity)
  · simp only [h3 _ hζ]
  · rw [hdd, h7 _ hζ, mul_zero]
  · calc ε * √n * G (ζ - w) ≤ ε * √n * (3 / √n) := by gcongr; exact h4 _ hζ
      _ = 3 * ε := by field_simp
  · have h8 : HasFDerivAt (fun ζ => ε * √n * G (ζ - w)) ((ε * √n) • fderiv ℝ G (ζ - w)) ζ := by
      have h9 := ((hG.differentiable two_ne_zero) (ζ - w)).hasFDerivAt
      exact ((hasFDerivAt_comp_sub w).2 h9).const_mul (ε * √n)
    rw [h8.fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ε * √n * C := by gcongr; exact h5 _
      _ = _ := by ring
  · rw [hdd, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ ε * √n * (C * √n) := by gcongr; exact h6 _
      _ = ε * C * (√n * √n) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hn0.le]

/-- The part of `∫ |k|² e^{2θ - nQ}` near `w`, removed by the
cutoff, is `≤ e^{2m} ∫ |k|² e^{-nQ}`. -/
theorem integral_le_norm_integral_farCut_add {n : ℕ} (hn : 1 ≤ n) (hQc : Continuous Q)
    {θ : ℂ → ℝ} (hθc : Continuous θ) {w : ℂ} {m : ℝ} (hθm : ∀ ζ, ‖ζ - w‖ ≤ 2 / √n → θ ζ ≤ m)
    (b : ContDiffBump (0 : ℂ)) (hbout : b.rOut = 2) {k : ℂ[X]}
    (hki' : Integrable fun ζ => ‖k.eval ζ‖ ^ 2 * weight Q n ζ)
    (hJi : Integrable fun ζ => ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) :
    ∫ ζ, ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) ≤
      ‖∫ ζ, farCut b n w ζ * Complex.exp (2 * θ ζ) * k.eval ζ * conj (k.eval ζ) *
        (weight Q n ζ : ℂ)‖ + Real.exp (2 * m) * ∫ ζ, ‖k.eval ζ‖ ^ 2 * weight Q n ζ := by
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hw0 : ∀ ζ, 0 < weight Q n ζ := fun ζ => Real.exp_pos _
  set J := ∫ ζ, ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) with hJ
  set S := ∫ ζ, ‖k.eval ζ‖ ^ 2 * weight Q n ζ with hS
  set I₁ : ℂ := ∫ ζ, farCut b n w ζ * Complex.exp (2 * θ ζ) * k.eval ζ * conj (k.eval ζ) *
    (weight Q n ζ : ℂ) with hI₁
  -- `J - Re I₁ = ∫ b |k|² e^{2θ} e^{-nQ}`
  set bw : ℂ → ℝ := fun ζ => b ((√n : ℂ) * (ζ - w))
  have hbwc : Continuous bw :=
    b.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have h1 : ∀ ζ, farCut b n w ζ * Complex.exp (2 * θ ζ) * k.eval ζ * conj (k.eval ζ) *
      (weight Q n ζ : ℂ) = (((1 - bw ζ) * (‖k.eval ζ‖ ^ 2 *
        Real.exp (-(n * Q ζ) + 2 * θ ζ)) : ℝ) : ℂ) := fun ζ => by
    have h2 : k.eval ζ * conj (k.eval ζ) = ((‖k.eval ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj, normSq_eq_norm_sq]
    have h3 : Complex.exp (2 * θ ζ) * (weight Q n ζ : ℂ) =
        ((Real.exp (-(n * Q ζ) + 2 * θ ζ) : ℝ) : ℂ) := by
      rw [weight, ofReal_exp, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have h4 : farCut b n w ζ = ((1 - bw ζ : ℝ) : ℂ) := by rw [farCut]; push_cast; rfl
    rw [h4, ofReal_mul, ofReal_mul, ← h2, ← h3]; ring
  have hb0 : ∀ ζ, 0 ≤ bw ζ := fun ζ => b.nonneg
  have hb1 : ∀ ζ, bw ζ ≤ 1 := fun ζ => b.le_one
  have hbi : Integrable fun ζ => bw ζ * (‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) := by
    refine hJi.mono' (by fun_prop) (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hb0 ζ) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (hb1 ζ)
  have h5 : I₁ = ((J - ∫ ζ, bw ζ * (‖k.eval ζ‖ ^ 2 *
      Real.exp (-(n * Q ζ) + 2 * θ ζ)) : ℝ) : ℂ) := by
    rw [hI₁, integral_congr_ae (ae_of_all _ h1), integral_complex_ofReal, hJ,
      ← integral_sub hJi hbi]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ζ => by ring)
  have h6 : ∫ ζ, bw ζ * (‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) ≤
      Real.exp (2 * m) * S := by
    rw [hS, ← integral_const_mul]
    refine integral_mono hbi (hki'.const_mul _) fun ζ => ?_
    rcases le_or_gt ‖ζ - w‖ (2 / √n) with hle | hgt
    · have h7 : Real.exp (-(n * Q ζ) + 2 * θ ζ) ≤ Real.exp (2 * m) * weight Q n ζ := by
        rw [weight, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [hθm ζ hle])
      calc _ ≤ 1 * (‖k.eval ζ‖ ^ 2 * (Real.exp (2 * m) * weight Q n ζ)) := by
            gcongr; exact hb1 ζ
        _ = _ := by ring
    · have h8 : bw ζ = 0 := by
        refine b.zero_of_le_dist ?_
        rw [dist_zero_right, hbout, norm_mul, norm_real, Real.norm_of_nonneg hsn0.le]
        rw [div_lt_iff₀' hsn0] at hgt
        exact hgt.le
      simp only [h8, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (hw0 ζ).le)
  have h9 : J - ∫ ζ, bw ζ * (‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) ≤ ‖I₁‖ := by
    rw [h5, norm_real]; exact le_abs_self _
  linarith

/-- `CS.exists_integral_decay_le` with a distance `d ≥ 2 / √n` and a set `L₂ n` which depend on
`n`, with constants independent of both. -/
theorem exists_integral_decay_le_uniform (hQ : ContDiff ℝ 2 Q) {L : Set ℂ} (hL : IsCompact L)
    {L₂ : ℕ → Set ℂ} {c B : ℝ} (hc : 0 < c) {n₀ : ℕ}
    (hmin : ∀ n ≥ n₀, ∃ Φ, IsSmoothMinorant Q (L₂ n) c B n Φ) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ, 2 / √n ≤ d →
      ∀ w ∈ L, closedBall w d ⊆ L₂ n → ∀ ε A : ℝ, 0 < ε → ε ≤ 1 → A ≤ A₀ →
      ∀ θ, IsDecayExponent d ε A n w θ →
      Integrable (fun ζ => ‖(kernelPoly n (p n) w).eval ζ‖ ^ 2 *
        Real.exp (-(n * Q ζ) + 2 * θ ζ)) ∧
      ∫ ζ, ‖(kernelPoly n (p n) w).eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) ≤
        C * n * Real.exp (n * Q w) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbin : b.rIn = 1 := rfl
  have hbout : b.rOut = 2 := rfl
  have hb₀ : ContDiff ℝ 1 (fun ζ => (b ζ : ℂ)) := ofRealCLM.contDiff.comp b.contDiff
  have hb₀c : HasCompactSupport (fun ζ => (b ζ : ℂ)) := b.hasCompactSupport.comp_left ofReal_zero
  obtain ⟨D, hD⟩ := (hasCompactSupport_dbar hb₀c).exists_bound_of_continuous
    (continuous_dbar hb₀)
  obtain ⟨C₄, hC₄, hdiagK⟩ := exists_norm_corrKernel_self_le hQ hL
  obtain ⟨C₅, hC₅, hsub⟩ := exists_norm_sq_mul_weight_le hQ hL
  set K : ℝ := 2 * Real.exp (2 * B) / c
  have hK0 : 0 < K := by positivity
  set m : ℝ := 3
  set β : ℝ := K * (2 * D ^ 2 * Real.exp (2 * m) * (π * C₄)) with hβ
  have hβ0 : 0 ≤ β := by positivity
  set α : ℝ := π * √(C₅ * Real.exp (2 * m)) with hα
  have hα0 : 0 ≤ α := by positivity
  set γ : ℝ := Real.exp (2 * m) * (π * C₄) with hγ
  refine ⟨min (c / 4) (1 / (12 * (K + 1))), 2 * ((α + √β) ^ 2 + α * √β + γ),
    by positivity, by positivity, max n₀ 1, le_max_right _ _,
    fun n hn d hnd w hw hwL ε A hε hε1 hA θ hθ => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  obtain ⟨Φ, hΦ⟩ := hmin n hnn₀
  have hd0 : 0 ≤ d := le_trans (by positivity) hnd
  have hθ0 : ∀ ζ, 0 ≤ θ ζ := fun ζ => le_trans (by positivity) (hθ.low ζ)
  have hA0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hθ.fderiv_le 0)
    exact nonneg_of_mul_nonneg_left this hsn0
  set k := kernelPoly n (p n) w
  have hkdeg : k.degree < n := degree_kernelPoly_lt (hp n) w
  obtain ⟨hki, hkI⟩ := integrable_norm_sq_kernelPoly (hp n) w
  have hki' := integrable_dA_iff.1 hki
  obtain ⟨hJi, q, hq, hui, huI⟩ := exists_decay_correction hn1 hc hQ.continuous hΦ hwL hnd
    hθ.contDiff hθ0 hθ.up hθ.far hθ.ddbar_far (fun ζ => (hθ.ddbar_le ζ).trans (by
      have := hA.trans (min_le_left _ _)
      calc A * n ≤ c / 4 * n := by gcongr
        _ = _ := by ring)) hθ.fderiv_le (m := m) (fun ζ hζ => (hθ.near ζ hζ).trans (by linarith))
    b hbout hD hkdeg hki'
  refine ⟨hJi, ?_⟩
  set J := ∫ ζ, ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)
  set S := ∫ ζ, ‖k.eval ζ‖ ^ 2 * weight Q n ζ
  set u : ℂ → ℂ := fun ζ => farCut b n w ζ * Complex.exp (2 * θ ζ) * k.eval ζ - q.eval ζ with hu
  set Y := ∫ ζ, ‖u ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ) with hY
  set Ew := Real.exp (n * Q w / 2) with hEw
  have hEw2 : Ew ^ 2 = Real.exp (n * Q w) := by
    rw [hEw, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  set X := √n * Ew with hX
  have hX2 : X ^ 2 = n * Real.exp (n * Q w) := by rw [hX, mul_pow, Real.sq_sqrt hn0.le, hEw2]
  have hSle : S ≤ π * C₄ * X ^ 2 := by
    have h1 : S = π * (‖corrKernel Q n (p n) w w‖ * Real.exp (n * Q w)) := by
      rw [← hkI, integral_dA, smul_eq_mul, mul_inv_cancel_left₀ Real.pi_pos.ne']
    have := hdiagK n hn1 (p n) (hp n) w hw
    rw [h1, hX2]
    calc _ ≤ π * (C₄ * n * Real.exp (n * Q w)) := by gcongr
      _ = _ := by ring
  have hJ0 : 0 ≤ J := integral_nonneg fun ζ => by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun ζ => by positivity
  have hYle : Y ≤ (1 / 4) ^ 2 * J + β * X ^ 2 := by
    have h1 : K * (8 * A ^ 2) ≤ (1 / 4) ^ 2 := by
      have h2 : A ≤ 1 / (12 * (K + 1)) := hA.trans (min_le_right _ _)
      calc K * (8 * A ^ 2) ≤ K * (8 * (1 / (12 * (K + 1))) ^ 2) := by gcongr
        _ = 1 / 18 * (K / (K + 1) ^ 2) := by field_simp; ring
        _ ≤ 1 / 18 * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            nlinarith
        _ ≤ _ := by norm_num
    calc Y ≤ K * (8 * A ^ 2 * J + 2 * D ^ 2 * Real.exp (2 * m) * S) := huI
      _ ≤ K * (8 * A ^ 2 * J + 2 * D ^ 2 * Real.exp (2 * m) * (π * C₄ * X ^ 2)) := by gcongr
      _ = K * (8 * A ^ 2) * J + β * X ^ 2 := by rw [hβ]; ring
      _ ≤ _ := by gcongr
  -- continuity
  have hθc := hθ.contDiff.continuous
  have hQc := hQ.continuous
  have hkc := k.continuous
  have hqc := q.continuous
  have hbcont : Continuous fun ζ => (b ζ : ℂ) := hb₀.continuous
  have hfc : Continuous (farCut b n w) :=
    continuous_const.sub (hbcont.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hEc : Continuous fun ζ => Complex.exp (2 * θ ζ) := by fun_prop
  have huc : Continuous u := ((hfc.mul hEc).mul hkc).sub hqc
  -- the pairing with `k`, with the weight split between the two factors
  have hsplit := norm_integral_mul_conj_le hQc n
    (f := fun ζ => u ζ * (Real.exp (-θ ζ) : ℂ)) (h := fun ζ => k.eval ζ * (Real.exp (θ ζ) : ℂ))
    (by fun_prop) (by fun_prop)
  have e1 : ∀ ζ, ‖u ζ * (Real.exp (-θ ζ) : ℂ)‖ ^ 2 * weight Q n ζ =
      ‖u ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ) := fun ζ => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, weight,
      ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  have e2 : ∀ ζ, ‖k.eval ζ * (Real.exp (θ ζ) : ℂ)‖ ^ 2 * weight Q n ζ =
      ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) := fun ζ => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, weight,
      ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  have e3 : ∀ ζ, u ζ * (Real.exp (-θ ζ) : ℂ) * conj (k.eval ζ * (Real.exp (θ ζ) : ℂ)) *
      (weight Q n ζ : ℂ) = u ζ * conj (k.eval ζ) * (weight Q n ζ : ℂ) := fun ζ => by
    have : (Real.exp (-θ ζ) : ℂ) * (Real.exp (θ ζ) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add]; simp
    rw [map_mul, conj_ofReal]
    linear_combination u ζ * conj (k.eval ζ) * (weight Q n ζ : ℂ) * this
  simp only [e1, e2, e3] at hsplit
  obtain ⟨hpi, hple⟩ := hsplit hui hJi
  obtain ⟨hri, hrI⟩ := (hp n).reproducing hq w
  -- the value of `q` at `w`
  have hqw : ‖q.eval w‖ ≤ √(C₅ * Real.exp (2 * m)) * X * √Y := by
    have hball : ∀ ζ ∈ ball w (1 / √(n : ℝ)), ‖ζ - w‖ < 1 / √n := fun ζ hζ => by
      simpa [dist_eq_norm] using mem_ball.1 hζ
    have h1 := hsub n hn1 w hw (fun ζ => q.eval ζ) q.differentiable.differentiableOn
      (((hqc.norm.pow 2).mul (by unfold weight; fun_prop)).continuousOn.integrableOn_compact
        (isCompact_closedBall w (1 / √n)) |>.mono_set ball_subset_closedBall)
    have h2 : ∫ ζ in ball w (1 / √n), ‖q.eval ζ‖ ^ 2 * weight Q n ζ ≤ Real.exp (2 * m) * Y := by
      rw [hY, ← integral_const_mul]
      refine (setIntegral_mono_on (g := fun ζ => Real.exp (2 * m) *
        (‖u ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ)))
        (((hqc.norm.pow 2).mul (by unfold weight; fun_prop)).continuousOn.integrableOn_compact
          (isCompact_closedBall w (1 / √n)) |>.mono_set ball_subset_closedBall)
        (hui.const_mul _).integrableOn measurableSet_ball fun ζ hζ => ?_).trans
          (setIntegral_le_integral (hui.const_mul _) (ae_of_all _ fun ζ => by positivity))
      have h3 : farCut b n w ζ = 0 := by
        rw [farCut, b.one_of_mem_closedBall]
        · simp
        · rw [mem_closedBall, dist_zero_right, hbin, norm_mul, norm_real,
            Real.norm_of_nonneg hsn0.le]
          have := (hball ζ hζ).le
          rwa [le_div_iff₀' hsn0] at this
      have h4 : u ζ = -q.eval ζ := by simp only [hu]; rw [h3]; ring
      have h5 : θ ζ ≤ m := (hθ.near ζ ((hball ζ hζ).le.trans (by gcongr; norm_num))).trans
        (by linarith)
      change ‖q.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ)) ≤
        Real.exp (2 * m) * (‖u ζ‖ ^ 2 * Real.exp (-(n * Q ζ) - 2 * θ ζ))
      rw [h4, norm_neg, mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    have h6 : weight Q n w * Ew ^ 2 = 1 := by rw [hEw2, weight, ← Real.exp_add]; simp
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    calc ‖q.eval w‖ ^ 2 = ‖q.eval w‖ ^ 2 * weight Q n w * Ew ^ 2 := by rw [mul_assoc, h6, mul_one]
      _ ≤ C₅ * n * (Real.exp (2 * m) * Y) * Ew ^ 2 := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hY0, hX, mul_pow,
            Real.sq_sqrt hn0.le]
          ring
  -- the main inequality
  refine (decay_absorb (a := α) (c' := γ) hJ0 (by positivity) hα0 hβ0 (by norm_num) le_rfl ?_
    hYle).trans (le_of_eq (by rw [hX2]; ring))
  set I₁ : ℂ := ∫ ζ, farCut b n w ζ * Complex.exp (2 * θ ζ) * k.eval ζ * conj (k.eval ζ) *
    (weight Q n ζ : ℂ) with hI₁
  have hri' := integrable_dA_iff.1 hri
  have hI₁eq : I₁ = (∫ ζ, u ζ * conj (k.eval ζ) * (weight Q n ζ : ℂ)) + π * q.eval w := by
    have h1 : (π : ℂ) * q.eval w = ∫ ζ, q.eval ζ * conj (k.eval ζ) * (weight Q n ζ : ℂ) := by
      rw [← hrI, integral_dA, Complex.real_smul]
      push_cast
      rw [mul_inv_cancel_left₀ (by exact_mod_cast Real.pi_pos.ne')]
    rw [h1, ← integral_add hpi hri', hI₁]
    exact integral_congr_ae (ae_of_all _ fun ζ => by simp only [hu]; ring)
  have hI₁le : ‖I₁‖ ≤ √Y * √J + π * (√(C₅ * Real.exp (2 * m)) * X * √Y) := by
    rw [hI₁eq]
    refine (norm_add_le _ _).trans (add_le_add hple ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    gcongr
  have hJle : J ≤ ‖I₁‖ + Real.exp (2 * m) * S :=
    integral_le_norm_integral_farCut_add hn1 hQc hθc
      (fun ζ hζ => (hθ.near ζ hζ).trans (by linarith)) b hbout hki' hJi
  calc J ≤ ‖I₁‖ + Real.exp (2 * m) * S := hJle
    _ ≤ (√Y * √J + π * (√(C₅ * Real.exp (2 * m)) * X * √Y)) +
        Real.exp (2 * m) * (π * C₄ * X ^ 2) := by gcongr
    _ = _ := by rw [hα, hγ]; ring

/-- **Decay in `L²`** (blueprint M18, 7.1). For every small rate `ε` and every decay exponent `θ`,
`∫ |k_w|² e^{2θ} e^{-nQ} ≤ C n e^{nQ(w)}`. -/
theorem exists_integral_decay_le (hQ : ContDiff ℝ 2 Q) {L L₂ : Set ℂ} (hL : IsCompact L)
    {d : ℝ} (hd : 0 < d) (hLL₂ : ∀ w ∈ L, closedBall w d ⊆ L₂) {c B : ℝ} (hc : 0 < c) {n₀ : ℕ}
    (hmin : ∀ n ≥ n₀, ∃ Φ, IsSmoothMinorant Q L₂ c B n Φ) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ w ∈ L, ∀ ε A : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ A₀ → ∀ θ, IsDecayExponent d ε A n w θ →
      Integrable (fun ζ => ‖(kernelPoly n (p n) w).eval ζ‖ ^ 2 *
        Real.exp (-(n * Q ζ) + 2 * θ ζ)) ∧
      ∫ ζ, ‖(kernelPoly n (p n) w).eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) ≤
        C * n * Real.exp (n * Q w) := by
  obtain ⟨A₀, C, hA₀, hC, n₁, hn₁, h⟩ :=
    exists_integral_decay_le_uniform hQ hL (L₂ := fun _ => L₂) hc hmin hp
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (4 / d ^ 2)
  refine ⟨A₀, C, hA₀, hC, max n₁ n₂, hn₁.trans (le_max_left _ _),
    fun n hn w hw ε A hε hε1 hA θ hθ => ?_⟩
  have hsn0 : 0 < √(n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hn₁.trans ((le_max_left _ _).trans hn))
  have hnd : 2 / √(n : ℝ) ≤ d := by
    have h1 : 4 / d ^ 2 ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have h2 : 2 / d ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by rw [div_pow]; norm_num; exact h1)
    rw [div_le_iff₀ hd] at h2
    rw [div_le_iff₀ hsn0]
    linarith
  exact h n ((le_max_left _ _).trans hn) d hnd w hw (hLL₂ w hw) ε A hε hε1 hA θ hθ

end CS
