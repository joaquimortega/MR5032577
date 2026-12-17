/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BV
import CountingStatistics.Smooth
import CountingStatistics.Reduction
import CountingStatistics.Determinantal
import CountingStatistics.Perimeter
import CountingStatistics.Bulk.Lower
import CountingStatistics.Bulk.Upper

/-!
# The bulk theorem

Proposition 5.1 (corrected constant `1/(π√π)`, NOTEBOOK N-01; support in the bulk, N-03;
`[f] = ∞` allowed, N-04), the failure of the printed constant, Theorem 1.1 (weighted perimeter
form, and `ℋ¹` form via (24), `Perimeter.lean`), Corollary 5.8
(N-15).  The lower bound is in `Bulk/Lower.lean`, the upper bound in `Bulk/Upper.lean`.
See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The diagonal of the correlation kernel is bounded on compact sets (for each fixed `n`). -/
theorem exists_norm_corrKernel_diag_le {Q : ℂ → ℝ} (hQ : Continuous Q) (n : ℕ)
    (p : ℕ → ℂ[X]) {L : Set ℂ} (hL : IsCompact L) :
    ∃ B : ℝ, ∀ z ∈ L, ‖corrKernel Q n p z z‖ ≤ B :=
  hL.exists_bound_of_continuousOn
    ((continuous_corrKernel hQ n p).comp (continuous_id.prodMk continuous_id)).continuousOn

/-- Corollary 5.8 for the finitely many `n < N`: `Var N_A ≤ ∫_A K_n(z,z) dA ≤ C`. -/
theorem exists_numberVariance_le_of_lt {Q : ℂ → ℝ} (hQ : Continuous Q) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) {L : Set ℂ} (hL : IsCompact L) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n < N, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤ ENNReal.ofReal C := by
  have hKf := isReproducingFamily_corrKernel hQ hp
  choose B hB using fun n => exists_norm_corrKernel_diag_le hQ n (p n) hL
  refine ⟨∑ n ∈ Finset.range N, max (B n) 0 * (dA L).toReal,
    Finset.sum_nonneg fun n _ => mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg, ?_⟩
  intro n hn A hA hAL
  rw [numberVariance_eq_kernelVariance (hp n) hA]
  calc kernelVariance (corrKernel Q n (p n)) A
      ≤ ∫⁻ z in A, ‖corrKernel Q n (p n) z z‖ₑ ∂dA := kernelVariance_le_lintegral_diag hKf n A
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (max (B n) 0) ∂dA := by
        refine setLIntegral_mono' hA fun z hz => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hB n z (hAL hz)).trans (le_max_left _ _))
    _ = ENNReal.ofReal (max (B n) 0) * dA A := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (max (B n) 0) * dA L := by gcongr
    _ = ENNReal.ofReal (max (B n) 0 * (dA L).toReal) := by
        rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal hL.measure_lt_top.ne]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact Finset.single_le_sum (f := fun n => max (B n) 0 * (dA L).toReal)
          (fun n _ => mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg)
          (Finset.mem_range.2 hn)

/-- ★ Proposition 5.1 (p. 21), corrected: `n^{-1/2} ∫∫ |f(z) - f(w)| |K_n(z,w)|² dA dA →
[f]^{√ΔQ}_BV / (π√π)` for every `f ∈ L¹` supported in a compact subset of the bulk (NOTEBOOK
N-01, N-03, N-04). -/
theorem prop51 {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) := by
  obtain ⟨g, hgm, hgL, hfg⟩ :=
    Reduction.exists_measurable_ae_eq hf.aestronglyMeasurable hL.measurableSet hfL
  have hgi : Integrable g := hf.congr hfg
  have e1 : ∀ n, pairEnergy (K n) f = pairEnergy (K n) g := fun n =>
    Reduction.pairEnergy_congr_ae _ hfg
  simp_rw [e1, weightedVariation_congr_ae _ hfg]
  exact tendsto_of_le_liminf_of_limsup_le (le_liminf_pairEnergy hQ hK hE hL hLU hgm hgi hgL)
    (limsup_pairEnergy_le hQ hK hE hL hLU hgi hgL)

/-- ★ The printed constant `1/(2π√π)` of Proposition 5.1 is false whenever `0 < [f] < ∞`
(NOTEBOOK N-01). -/
theorem prop51_printed_false {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) := by
  intro h
  have h' := prop51 hQ hK hE hL hLU hf hfL
  have h2 := tendsto_nhds_unique h' h
  have h3 : ENNReal.ofReal (1 / (π * √π)) = ENNReal.ofReal (1 / (2 * π * √π)) := by
    have hV := ENNReal.mul_inv_cancel h0 htop
    calc _ = ENNReal.ofReal (1 / (π * √π)) * _ * (_)⁻¹ := by rw [mul_assoc, hV, mul_one]
      _ = _ := by rw [h2, mul_assoc, hV, mul_one]
  have hπ : 0 < π * √π := mul_pos Real.pi_pos (Real.sqrt_pos.2 Real.pi_pos)
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h3
  field_simp at h3
  linarith

/-- ★ Theorem 1.1 (p. 5), weighted-perimeter form:
`Var N_A / √n → [𝟙_A]^{√ΔQ}_BV / (2π√π)` for every Borel `A` in a compact subset of the bulk. -/
theorem theorem11 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1))) := by
  have hKf := isReproducingFamily_corrKernel hQ.contDiff.continuous hp
  have hfi : Integrable (A.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hA).2
      (integrableOn_const ((measure_mono hAL).trans_lt hL.measure_lt_top).ne)
  have hfL : Function.support (A.indicator fun _ => (1 : ℝ)) ⊆ L :=
    Set.support_indicator_subset.trans hAL
  have key : ∀ n : ℕ, (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A =
      2⁻¹ * ((ENNReal.ofReal √n)⁻¹ *
        pairEnergy (corrKernel Q n (p n)) (A.indicator fun _ => 1)) := fun n => by
    rw [numberVariance_eq_kernelVariance (hp n) hA, pairEnergy_indicator_eq hKf n hA,
      mul_left_comm (ENNReal.ofReal √n)⁻¹ 2 _, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  simp_rw [key]
  have h := ENNReal.Tendsto.const_mul (prop51 hQ hKf hE hL hLU hfi hfL)
    (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero) : _ ∨ (2⁻¹ : ℝ≥0∞) ≠ ⊤)
  convert h using 2
  rw [← mul_assoc]
  congr 1
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp

/-- ★ Theorem 1.1 (p. 5), `ℋ¹` form, for every Borel `A ⋐ S̊_Q`: the limit is
`∫_{∂_* A} √ΔQ dℋ¹ / (2π√π)`, by (24) (`weightedVariation_indicator_eq_lintegral`, which covers
infinite perimeter by Federer's criterion, NOTEBOOK N-20). -/
theorem theorem11_hausdorff {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  rw [← weightedVariation_indicator_eq_lintegral (ω := fun z => √(qLap Q z))
    (fun _ => Real.sqrt_nonneg _) hQ.isOpen (contDiffOn_sqrt_qLap hQ.analyticOnNhd hQ.qLap_pos)
    (fun z hz => Real.sqrt_pos.2 (hQ.qLap_pos z hz)) hL hLU hA hAL]
  exact theorem11 hQ hp hE hL hLU hA hAL

/-- The `ℝ≥0∞` bookkeeping of the large-`n` case of Corollary 5.8: half of the bound of
`exists_pairEnergy_le`, for `A ⊆ L` and `n ≥ 1`. -/
theorem half_bound_le {C₁ vL : ℝ} (hC₁ : 0 ≤ C₁) {n : ℕ} (hn : 1 ≤ n) {V F : ℝ≥0∞}
    {vA : ℝ≥0∞} (hvA : vA ≤ ENNReal.ofReal vL)
    (hF : F ≤ ENNReal.ofReal (√n / (π * √π) + C₁) * V + ENNReal.ofReal (C₁ / n) * vA) {C : ℝ}
    (hC : max (C₁ / 2) (C₁ * vL / 2) ≤ C) :
    2⁻¹ * F ≤ ENNReal.ofReal (√n / (2 * π * √π)) * V + ENNReal.ofReal C * (V + 1) := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : 2⁻¹ * (ENNReal.ofReal (√n / (π * √π) + C₁) * V) =
      ENNReal.ofReal (√n / (2 * π * √π)) * V + ENNReal.ofReal (C₁ / 2) * V := by
    rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 3
    field_simp
  have e2 : 2⁻¹ * (ENNReal.ofReal (C₁ / n) * vA) ≤ ENNReal.ofReal C := by
    rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    calc ENNReal.ofReal (2⁻¹ * (C₁ / n)) * vA
        ≤ ENNReal.ofReal (C₁ / 2) * ENNReal.ofReal vL := by
          gcongr
          have := div_le_self hC₁ hn'
          linarith
      _ = ENNReal.ofReal (C₁ / 2 * vL) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by
          have := (le_max_right (C₁ / 2) (C₁ * vL / 2)).trans hC
          linarith [mul_div_right_comm C₁ vL 2])
  calc 2⁻¹ * F ≤ 2⁻¹ * (ENNReal.ofReal (√n / (π * √π) + C₁) * V +
        ENNReal.ofReal (C₁ / n) * vA) := by gcongr
    _ = 2⁻¹ * (ENNReal.ofReal (√n / (π * √π) + C₁) * V) +
        2⁻¹ * (ENNReal.ofReal (C₁ / n) * vA) := mul_add _ _ _
    _ = (ENNReal.ofReal (√n / (2 * π * √π)) * V + ENNReal.ofReal (C₁ / 2) * V) +
        2⁻¹ * (ENNReal.ofReal (C₁ / n) * vA) := by rw [e1]
    _ ≤ (ENNReal.ofReal (√n / (2 * π * √π)) * V + ENNReal.ofReal (C₁ / 2) * V) +
        ENNReal.ofReal C := by gcongr
    _ ≤ _ := by
        rw [mul_add, mul_one, add_assoc]
        gcongr
        exact (le_max_left _ _).trans hC

/-- ★ Corollary 5.8 (p. 27), with the `O(1)` made explicit as `C ([𝟙_A] + 1)` and
`A ⊆ L ⋐ S̊_Q` (NOTEBOOK N-15). -/
theorem cor58 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1) := by
  have hQc := hQ.contDiff.continuous
  have hKf := isReproducingFamily_corrKernel hQc hp
  obtain ⟨C₁, hC₁, n₀, hup⟩ := exists_pairEnergy_le hQ hKf hE hL hLU
  obtain ⟨C₂, -, hlt⟩ := exists_numberVariance_le_of_lt hQc hp hL (max n₀ 1)
  set vL : ℝ := (volume L).toReal
  have hvL' : volume L = ENNReal.ofReal vL := (ENNReal.ofReal_toReal hL.measure_lt_top.ne).symm
  refine ⟨max (max (C₁ / 2) (C₁ * vL / 2)) C₂, fun n A hA hAL => ?_⟩
  set V := weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => (1 : ℝ))
  by_cases hn : n < max n₀ 1
  · calc numberVariance Q n A ≤ ENNReal.ofReal C₂ := hlt n hn A hA hAL
      _ ≤ ENNReal.ofReal (max (max (C₁ / 2) (C₁ * vL / 2)) C₂) :=
          ENNReal.ofReal_le_ofReal (le_max_right _ _)
      _ ≤ ENNReal.ofReal (max (max (C₁ / 2) (C₁ * vL / 2)) C₂) * (V + 1) :=
          le_mul_of_one_le_right zero_le le_add_self
      _ ≤ _ := le_add_self
  · push Not at hn
    have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hfi : Integrable (A.indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff hA).2
        (integrableOn_const ((measure_mono hAL).trans_lt hL.measure_lt_top).ne)
    have hfL : Function.support (A.indicator fun _ => (1 : ℝ)) ⊆ L :=
      Set.support_indicator_subset.trans hAL
    have hF := hup n hn0 _ hfi hfL
    have hint : ∫⁻ z, ‖A.indicator (fun _ => (1 : ℝ)) z‖ₑ = volume A := by
      rw [← lintegral_indicator_one hA]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ A <;> simp [hz]
    rw [hint] at hF
    have hvar : numberVariance Q n A = 2⁻¹ * pairEnergy (corrKernel Q n (p n))
        (A.indicator fun _ => 1) := by
      rw [numberVariance_eq_kernelVariance (hp n) hA, pairEnergy_indicator_eq hKf n hA,
        ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [hvar]
    exact half_bound_le hC₁ hn1 (by rw [← hvL']; exact measure_mono hAL) hF
      (le_max_left _ _)

end CS
