/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Minorant
import CountingStatistics.BulkKernel.Decay

/-!
# The decay weights up to the boundary

Blueprint: `blueprint/M19_EdgeKernel.md`; review `reviews/rv20_edge_B.md`, §4. The Lipschitz weight
of the bulk (`CountingStatistics/BulkKernel`), with a constant independent of the distance `d` to
the boundary and of `n`. The uniform minorants and decay estimate are in `BulkKernel`.

## Main results

* `CS.exists_decayWeight_scaled`, `CS.exists_isDecayExponent_uniform`: the weights.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real ContDiff

namespace CS

/-- The weight of the decay estimate with one constant for all `d`, `n` with `4 ≤ d √n`
(review `rv20_edge_B`, §4): it is the weight for `d = 1` at the level `n d²`, rescaled. -/
theorem exists_decayWeight_scaled :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → ∀ n : ℕ, 1 ≤ n → 4 ≤ d * √n → ∃ G : ℂ → ℝ,
      ContDiff ℝ 2 G ∧ (∀ t, min (2 * d) ‖t‖ ≤ G t) ∧ (∀ t, G t ≤ 2 * d) ∧
      (∀ t, d ≤ ‖t‖ → G t = 2 * d) ∧ (∀ t, ‖t‖ ≤ 2 / √n → G t ≤ 3 / √n) ∧
      (∀ t, ‖fderiv ℝ G t‖ ≤ C) ∧ (∀ t, |ddbar G t| ≤ C * √n) ∧
      ∀ t, d ≤ ‖t‖ → ddbar G t = 0 := by
  obtain ⟨C, hC, h⟩ := exists_decayWeight_real (d := 1) one_pos
  refine ⟨C, hC, fun d hd n hn hdn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ν : ℝ := d ^ 2 * n with hν
  have hsν : √ν = d * √n := by rw [hν, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  have hν16 : 16 ≤ ν := by
    have h1 : ν = (d * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn0.le]
    rw [h1]; nlinarith
  obtain ⟨G, hG, h1, h2, h3, h4, h5, h6, h7⟩ := h ν (by linarith) (by simpa using hν16)
  set m : ℂ → ℂ := fun t => ((d⁻¹ : ℝ) : ℂ) * t with hm
  have hmn : ∀ t, ‖m t‖ = ‖t‖ / d := fun t => by
    rw [hm, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hd.le), inv_mul_eq_div]
  have hfar : ∀ t : ℂ, d ≤ ‖t‖ → 1 ≤ ‖m t‖ := fun t ht => by
    rw [hmn, le_div_iff₀ hd, one_mul]; exact ht
  have hmC : ContDiff ℝ 2 m := contDiff_const.mul contDiff_id
  have hGm : ContDiff ℝ 2 fun t => G (m t) := hG.comp hmC
  have hdd : ∀ t, ddbar (fun t => d * G (m t)) t = d⁻¹ * ddbar G (m t) := fun t => by
    have ha : AnalyticAt ℂ m t := analyticAt_const.mul analyticAt_id
    have hdm : deriv m t = ((d⁻¹ : ℝ) : ℂ) := by
      have h := (hasDerivAt_id t).const_mul ((d⁻¹ : ℝ) : ℂ)
      rw [mul_one] at h
      exact h.deriv
    rw [ddbar_const_mul, ddbar_comp_of_analyticAt hG.contDiffAt ha, hdm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
    field_simp
  refine ⟨fun t => d * G (m t), contDiff_const.mul hGm, fun t => ?_, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · have h8 := mul_le_mul_of_nonneg_left (h1 (m t)) hd.le
    rw [mul_min_of_nonneg _ _ hd.le, hmn, mul_div_cancel₀ _ hd.ne', mul_one, mul_comm d 2] at h8
    exact h8
  · have h8 := mul_le_mul_of_nonneg_left (h2 (m t)) hd.le
    linarith
  · simp only [h3 _ (hfar t ht)]; ring
  · have h8 : ‖m t‖ ≤ 2 / √ν := by
      rw [hmn, hsν, mul_comm d, ← div_div]; gcongr
    calc d * G (m t) ≤ d * (3 / √ν) := mul_le_mul_of_nonneg_left (h4 _ h8) hd.le
      _ = 3 / √n := by rw [hsν]; field_simp
  · have h8 : HasFDerivAt (fun t => d * G (m t))
        (d • (fderiv ℝ G (m t)).comp (d⁻¹ • ContinuousLinearMap.id ℝ ℂ)) t := by
      have h9 : HasFDerivAt m (d⁻¹ • ContinuousLinearMap.id ℝ ℂ) t := by
        have : m = fun t : ℂ => d⁻¹ • t := by funext t; rw [hm, Complex.real_smul]
        rw [this]
        exact (hasFDerivAt_id t).const_smul d⁻¹
      exact ((((hG.differentiable two_ne_zero) (m t)).hasFDerivAt).comp t h9).const_mul d
    have h10 : d • (fderiv ℝ G (m t)).comp (d⁻¹ • ContinuousLinearMap.id ℝ ℂ) =
        fderiv ℝ G (m t) := by
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
        mul_inv_cancel₀ hd.ne', one_smul]
    rw [h8.fderiv, h10]
    exact h5 _
  · rw [hdd, abs_mul, abs_of_nonneg (inv_nonneg.2 hd.le)]
    calc _ ≤ d⁻¹ * (C * √ν) := mul_le_mul_of_nonneg_left (h6 _) (inv_nonneg.2 hd.le)
      _ = C * √n := by rw [hsν]; field_simp
  · rw [hdd, h7 _ (hfar t ht), mul_zero]

/-- Existence of decay exponents, with one constant for all `d`, `n` with `4 ≤ d √n`. -/
theorem exists_isDecayExponent_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → 4 ≤ d * √n → ∀ w : ℂ,
      ∃ θ, IsDecayExponent d ε (ε * C) n w θ := by
  obtain ⟨C, hC, h⟩ := exists_decayWeight_scaled
  refine ⟨C, hC, fun d hd ε hε n hn hnd w => ?_⟩
  obtain ⟨G, hG, h1, h2, h3, h4, h5, h6, h7⟩ := h d hd n hn hnd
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

end CS
