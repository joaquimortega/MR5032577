/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk.Limits
import CountingStatistics.Bulk.Potential
import CountingStatistics.Bulk.Energy
import CountingStatistics.Smooth
import CountingStatistics.Reduction

/-!
# The upper bound of Proposition 5.1 (Lemma 5.7)

For fixed `n`, compare `F_n(f)` with `F_n(f_φ)` for a mollification `f_φ` (the difference is
`≤ 2 sup_{L₁} K_n(w,w) ‖f - f_φ‖_{L¹(dA)}`), bound `F_n(f_φ)` by the Gaussian energy (Lemma 5.3)
and the smooth case (Lemma 5.6), and let `φ.rOut → 0` first: this gives
`F_n(f) ≤ (√n/(π√π) + C) [f]^{√ΔQ} + (C/n) ‖f‖₁` uniformly in `f`, which yields
`limsup n^{-1/2} F_n(f) ≤ [f]^{√ΔQ}/(π√π)` and Corollary 5.8.  See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- (B3) for the weight `√a`: for every `η > 0` and every mollifier of small radius,
`[f_φ]^{√a} ≤ (1 + η) [f]^{√a}`. -/
theorem exists_weightedVariation_mollify_le {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f) (hfL : Function.support f ⊆ L) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ →
      weightedVariation (fun z => √(a z)) (mollify φ f) ≤
        ENNReal.ofReal (1 + η) * weightedVariation (fun z => √(a z)) f := by
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU hLU
  have hL₁ : IsCompact (cthickening δ L) := hL.cthickening
  obtain ⟨a₀, a₁, ha₀, -, hb⟩ := exists_pos_bounds hL₁ (ha.mono hδU) fun z hz => hapos z (hδU hz)
  obtain ⟨ρ₀, hρ₀, hρ⟩ := exists_pos_forall_dist_lt hL₁ (ha.mono hδU) (m := a₀ * η)
    (mul_pos ha₀ hη)
  refine ⟨min (δ / 3) ρ₀, lt_min (by positivity) hρ₀, fun φ hφ => ?_⟩
  have hr := φ.rOut_pos
  have hr3 : φ.rOut ≤ δ / 3 := hφ.trans (min_le_left _ _)
  have hrρ : φ.rOut ≤ ρ₀ := hφ.trans (min_le_right _ _)
  refine weightedVariation_mollify_le_mul φ hL hf hfL hη.le fun x y hx hxy => ?_
  obtain ⟨z, hzL, hxz⟩ := mem_thickening_iff.1 hx
  have hxL₁ : x ∈ cthickening δ L :=
    mem_cthickening_of_dist_le x z δ L hzL (by linarith)
  have hyL₁ : y ∈ cthickening δ L :=
    mem_cthickening_of_dist_le y z δ L hzL (by linarith [dist_triangle y x z, dist_comm x y])
  have h1 := (hρ x hxL₁ y hyL₁ (hxy.trans_le hrρ)).le
  have h2 := (hb y hyL₁).1
  have h3 : a x ≤ (1 + η) * a y := by
    have := (abs_le.1 h1).2
    nlinarith
  calc √(a x) ≤ √((1 + η) * a y) := Real.sqrt_le_sqrt h3
    _ = √(1 + η) * √(a y) := Real.sqrt_mul (by linarith) _
    _ ≤ (1 + η) * √(a y) := by
      gcongr
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- Undoing the normalisation `(ofReal √n)⁻¹`. -/
theorem le_ofReal_sqrt_mul_of_inv_mul_le {n : ℕ} (hn : 0 < n) {G B : ℝ≥0∞}
    (h : (ENNReal.ofReal √n)⁻¹ * G ≤ B) : G ≤ ENNReal.ofReal √n * B := by
  calc G = ENNReal.ofReal √n * ((ENNReal.ofReal √n)⁻¹ * G) :=
        (ofReal_sqrt_mul_inv_ofReal_sqrt_mul hn G).symm
    _ ≤ ENNReal.ofReal √n * B := by gcongr

/-- The two consequences of `gaussEnergy_smooth_le`, with the normalisation removed. -/
theorem gauss_le_of_smooth {n : ℕ} (hn : 0 < n) {G G3 I : ℝ≥0∞} {C₅ C₅' : ℝ} (hC : C₅ ≤ C₅')
    (h1 : (ENNReal.ofReal √n)⁻¹ * G ≤ ENNReal.ofReal (1 / (π * √π) + C₅ / √n) * I)
    (h2 : (ENNReal.ofReal √n)⁻¹ * G3 ≤ ENNReal.ofReal (C₅ / √n) * I) :
    G ≤ ENNReal.ofReal (√n / (π * √π) + C₅') * I ∧ G3 ≤ ENNReal.ofReal C₅' * I := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  constructor
  · refine (le_ofReal_sqrt_mul_of_inv_mul_le hn h1).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le]
    have : √(n : ℝ) * (1 / (π * √π) + C₅ / √n) = √n / (π * √π) + C₅ := by
      field_simp
    rw [this]
    gcongr
  · refine (le_ofReal_sqrt_mul_of_inv_mul_le hn h2).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
    gcongr

/-- The smooth case of the upper bound (Lemmas 5.2, 5.3, 5.6), uniformly in `g ∈ C¹_c` supported
in a compact subset `L₁` of the bulk, with the intended parenthesisation: the integral
`∫⁻ z, ‖Dg z‖ₑ √ΔQ(z)` is closed before the `+`.  (In the frozen statement of
`exists_pairEnergy_le_of_contDiff` the binder `∫⁻ z,` extends over the `+` term.) -/
theorem exists_pairEnergy_le_of_contDiff' {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L₁ : Set ℂ} (hL₁ : IsCompact L₁) (hL₁U : L₁ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g →
      tsupport g ⊆ L₁ →
        pairEnergy (K n) g ≤
          ENNReal.ofReal (√n / (π * √π) + C) *
              (∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(qLap Q z)) +
            ENNReal.ofReal (C / n) * ∫⁻ z, ‖g z‖ₑ := by
  obtain ⟨M, -, C₄, n₄, hred⟩ := exists_pairEnergy_gaussEnergy hQ hK hE hL₁ hL₁U
  obtain ⟨C₅, n₅, hsm⟩ := gaussEnergy_smooth_le hQ.isOpen
    (locallyLipschitzOn_qLap hQ.analyticOnNhd) hQ.qLap_pos hL₁ hL₁U M
  set C₄' := max C₄ 0
  set C₅' := max C₅ 0
  have h4 : 0 ≤ C₄' := le_max_right _ _
  have h5 : 0 ≤ C₅' := le_max_right _ _
  refine ⟨C₅' + C₄' * C₅' + C₄', by positivity, max (max n₄ n₅) 1, by omega,
    fun n hn g hg hgL => ?_⟩
  have hn4 : n₄ ≤ n := le_trans (le_max_left _ _) ((le_max_left _ _).trans hn)
  have hn5 : n₅ ≤ n := le_trans (le_max_right _ _) ((le_max_left _ _).trans hn)
  have hn0 : 0 < n := lt_of_lt_of_le (by omega) hn
  have hgc : HasCompactSupport g := hL₁.of_isClosed_subset (isClosed_tsupport g) hgL
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  obtain ⟨hF, -⟩ := hred n hn4 g hgi ((subset_tsupport g).trans hgL)
  obtain ⟨hs1, hs2⟩ := hsm n hn5 g hg hgL
  obtain ⟨hG, hG3⟩ := gauss_le_of_smooth hn0 (le_max_left C₅ 0) hs1 hs2
  set I := ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(qLap Q z)
  have hc4 : ENNReal.ofReal C₄ ≤ ENNReal.ofReal C₄' := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hcn : ENNReal.ofReal (C₄ / n) ≤ ENNReal.ofReal ((C₅' + C₄' * C₅' + C₄') / n) := by
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    have : C₄ ≤ C₄' := le_max_left _ _
    nlinarith [mul_nonneg h4 h5]
  have hA : ENNReal.ofReal (√n / (π * √π) + C₅') * I + ENNReal.ofReal C₄' *
      (ENNReal.ofReal C₅' * I) ≤ ENNReal.ofReal (√n / (π * √π) + (C₅' + C₄' * C₅' + C₄')) * I := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul h4, ← add_mul, ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  calc pairEnergy (K n) g ≤ _ := hF
    _ ≤ ENNReal.ofReal (√n / (π * √π) + C₅') * I + ENNReal.ofReal C₄' *
        (ENNReal.ofReal C₅' * I) + ENNReal.ofReal ((C₅' + C₄' * C₅' + C₄') / n) *
          ∫⁻ z, ‖g z‖ₑ := by gcongr
    _ ≤ _ := by gcongr

/-- Absorbing a constant term into the integral that (mis)parses over it. -/
theorem mul_add_le_mul_lintegral_add {a : ℂ → ℝ≥0∞} {P c : ℝ≥0∞} (hP : P ≠ 0) :
    P * (∫⁻ z, a z) + c ≤ P * ∫⁻ z, (a z + c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [lintegral_add_right _ measurable_const, lintegral_const,
      measure_univ_of_isAddLeftInvariant, ENNReal.mul_top hc, add_top, ENNReal.mul_top hP]
    exact le_top

/-- The smooth case of the upper bound (Lemmas 5.2, 5.3, 5.6), uniformly in `g ∈ C¹_c` supported
in a compact subset `L₁` of the bulk.  NB: as printed, the binder of the first `∫⁻ z,` extends
over the `+` term (so the right side is `⊤` unless `g = 0` a.e.); this is derived from the
correctly parenthesised `exists_pairEnergy_le_of_contDiff'`, which is the one used downstream. -/
theorem exists_pairEnergy_le_of_contDiff {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L₁ : Set ℂ} (hL₁ : IsCompact L₁) (hL₁U : L₁ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g →
      tsupport g ⊆ L₁ →
        pairEnergy (K n) g ≤
          ENNReal.ofReal (√n / (π * √π) + C) *
              ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(qLap Q z) +
            ENNReal.ofReal (C / n) * ∫⁻ z, ‖g z‖ₑ := by
  obtain ⟨C, hC, n₀, hn₀, h⟩ := exists_pairEnergy_le_of_contDiff' hQ hK hE hL₁ hL₁U
  refine ⟨C, hC, n₀, hn₀, fun n hn g hg hgL => (h n hn g hg hgL).trans ?_⟩
  refine mul_add_le_mul_lintegral_add (a := fun z => ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal
    √(qLap Q z)) (c := ENNReal.ofReal (C / n) * ∫⁻ z, ‖g z‖ₑ) ?_
  have hn' : 0 < n := hn₀.trans_le hn
  have : 0 < √(n : ℝ) / (π * √π) + C := by
    have : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn')
    positivity
  exact (ENNReal.ofReal_pos.2 this).ne'

/-- `‖f - f_φ‖` is supported in `S` if both `f` and `f_φ` are. -/
theorem support_sub_subset' {f g : ℂ → ℝ} {S : Set ℂ} (hf : Function.support f ⊆ S)
    (hg : Function.support g ⊆ S) : Function.support (f - g) ⊆ S := by
  intro z hz
  by_contra hS
  exact hz (by simp [Function.notMem_support.1 fun h => hS (hf h),
    Function.notMem_support.1 fun h => hS (hg h)])

/-- Steps a, b of 7.2: `F_n(f) ≤ F_n(f_φ) + 2 B ‖f_φ - f‖_{L¹(dA)}`. -/
theorem pairEnergy_le_mollify_add {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ))
    {S : Set ℂ} (hfS : Function.support f ⊆ S) (hφS : Function.support (mollify φ f) ⊆ S)
    {B : ℝ} (hB : ∀ z ∈ S, ‖K n z z‖ ≤ B) :
    pairEnergy (K n) f ≤ pairEnergy (K n) (mollify φ f) +
      2 * ENNReal.ofReal B * ((ENNReal.ofReal π)⁻¹ * ∫⁻ z, ‖mollify φ f z - f z‖ₑ) := by
  have hφm : Measurable (mollify φ f) :=
    (contDiff_mollify φ hfi.locallyIntegrable (n := 0)).continuous.measurable
  refine (pairEnergy_le_add (hK.measurable n) f hφm).trans ?_
  gcongr
  refine (pairEnergy_le_of_support_subset hK n (hf.sub hφm) (support_sub_subset' hfS hφS) hB).trans
    (le_of_eq ?_)
  rw [lintegral_dA]
  congr 2
  exact lintegral_congr fun z => eNorm_sub_rev _ _

/-- Step c-g of 7.2 for a fixed mollifier: the smooth bound for `f_φ` plus the comparison with
the `L¹` distance. -/
theorem pairEnergy_le_of_mollify {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ))
    {S : Set ℂ} (hfS : Function.support f ⊆ S) (hφS : Function.support (mollify φ f) ⊆ S)
    {B : ℝ} (hB : ∀ z ∈ S, ‖K n z z‖ ≤ B) {P T η : ℝ} (hP : 0 ≤ P) {ω : ℂ → ℝ}
    (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z) (hsm : ContDiff ℝ 1 (mollify φ f) →
      HasCompactSupport (mollify φ f) → pairEnergy (K n) (mollify φ f) ≤
        ENNReal.ofReal P * (∫⁻ z, ‖fderiv ℝ (mollify φ f) z‖ₑ * ENNReal.ofReal (ω z)) +
          ENNReal.ofReal T * ∫⁻ z, ‖mollify φ f z‖ₑ)
    (hcs : HasCompactSupport (mollify φ f))
    (hη : weightedVariation ω (mollify φ f) ≤ ENNReal.ofReal (1 + η) * weightedVariation ω f) :
    pairEnergy (K n) f ≤ ENNReal.ofReal (P * (1 + η)) * weightedVariation ω f +
      ENNReal.ofReal T * (∫⁻ z, ‖f z‖ₑ) +
      2 * ENNReal.ofReal B * ((ENNReal.ofReal π)⁻¹ * ∫⁻ z, ‖mollify φ f z - f z‖ₑ) := by
  have hg : ContDiff ℝ 1 (mollify φ f) := contDiff_mollify φ hfi.locallyIntegrable
  refine (pairEnergy_le_mollify_add hK n hf hfi φ hfS hφS hB).trans ?_
  have h1 := hsm hg hcs
  have h2 : (∫⁻ z, ‖fderiv ℝ (mollify φ f) z‖ₑ * ENNReal.ofReal (ω z)) ≤
      ENNReal.ofReal (1 + η) * weightedVariation ω f :=
    (lintegral_le_weightedVariation hω hω0 hg hcs).trans hη
  have h3 := lintegral_mollify_le φ hfi.aestronglyMeasurable
  refine add_le_add ?_ le_rfl
  calc pairEnergy (K n) (mollify φ f)
      ≤ ENNReal.ofReal P * (∫⁻ z, ‖fderiv ℝ (mollify φ f) z‖ₑ * ENNReal.ofReal (ω z)) +
          ENNReal.ofReal T * ∫⁻ z, ‖mollify φ f z‖ₑ := h1
    _ ≤ ENNReal.ofReal P * (ENNReal.ofReal (1 + η) * weightedVariation ω f) +
          ENNReal.ofReal T * (∫⁻ z, ‖f z‖ₑ) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hP, mul_assoc]

/-- Step 3 of 7.2: for every `η`, `F_n(f) ≤ ofReal (P (1 + η)) [f]^ω + ofReal T ‖f‖₁`, by
letting the mollifier radius tend to `0`. -/
theorem pairEnergy_le_one_add {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f) {L : Set ℂ} (hL : IsCompact L)
    (hfL : Function.support f ⊆ L) {δ : ℝ} (hδ : 0 < δ) {B : ℝ}
    (hB : ∀ z ∈ cthickening δ L, ‖K n z z‖ ≤ B) {P T η ε₀ : ℝ} (hP : 0 ≤ P) (hε₀ : 0 < ε₀)
    {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    (hsm : ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ cthickening δ L →
      pairEnergy (K n) g ≤
        ENNReal.ofReal P * (∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z)) +
          ENNReal.ofReal T * ∫⁻ z, ‖g z‖ₑ)
    (hε : ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ →
      weightedVariation ω (mollify φ f) ≤ ENNReal.ofReal (1 + η) * weightedVariation ω f) :
    pairEnergy (K n) f ≤ ENNReal.ofReal (P * (1 + η)) * weightedVariation ω f +
      ENNReal.ofReal T * (∫⁻ z, ‖f z‖ₑ) := by
  set R := ENNReal.ofReal (P * (1 + η)) * weightedVariation ω f +
      ENNReal.ofReal T * (∫⁻ z, ‖f z‖ₑ)
  set B' := 2 * ENNReal.ofReal B * (ENNReal.ofReal π)⁻¹
  have hB' : B' ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne')
  have hD := tendsto_lintegral_mollify_sub (f := f) tendsto_stdBump_rOut hfi
  have hlim : Tendsto (fun k => R + B' * ∫⁻ z, ‖mollify (stdBump k) f z - f z‖ₑ) atTop (𝓝 R) := by
    have := tendsto_const_nhds (x := R) |>.add (ENNReal.Tendsto.const_mul hD (Or.inr hB'))
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [tendsto_stdBump_rOut.eventually (ge_mem_nhds (lt_min hε₀ hδ))] with k hk
  have hkε : (stdBump k).rOut ≤ ε₀ := hk.trans (min_le_left _ _)
  have hkδ : (stdBump k).rOut ≤ δ := hk.trans (min_le_right _ _)
  have hcm : cthickening (stdBump k).rOut L ⊆ cthickening δ L := cthickening_mono hkδ L
  have hsupp := support_mollify_subset (stdBump k) hfL
  have := pairEnergy_le_of_mollify hK n hf hfi (stdBump k) (S := cthickening δ L)
    (hfL.trans (self_subset_cthickening L))
    (hsupp.trans ((thickening_subset_cthickening _ _).trans hcm)) hB hP hω hω0
    (fun hg _ => hsm _ hg ((tsupport_mollify_subset _ hfL).trans hcm))
    (hasCompactSupport_mollify _ hL hfL) (hε _ hkε)
  refine this.trans (le_of_eq ?_)
  simp only [R, B']
  ring

/-- Step 2 of 7.2: letting `η → 0` in `pairEnergy_le_one_add`. -/
theorem pairEnergy_le_of_forall_eta {F V N : ℝ≥0∞} {P' T' : ℝ}
    (hV : V ≠ ⊤)
    (h : ∀ η : ℝ, 0 < η → F ≤ ENNReal.ofReal (P' * (1 + η)) * V + ENNReal.ofReal T' * N) :
    F ≤ ENNReal.ofReal P' * V + ENNReal.ofReal T' * N := by
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (P' * (1 + 1 / ((j : ℝ) + 1))) * V +
      ENNReal.ofReal T' * N) atTop (𝓝 (ENNReal.ofReal P' * V + ENNReal.ofReal T' * N)) := by
    have h1 : Tendsto (fun j : ℕ => P' * (1 + 1 / ((j : ℝ) + 1))) atTop (𝓝 (P' * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [add_zero, mul_one] at h1
    exact (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hV)).add_const _
  exact ge_of_tendsto' hlim fun j => h _ (by positivity)

/-- The fixed-`n` bound for a measurable function. -/
theorem pairEnergy_le_of_measurable {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) {L : Set ℂ} (hL : IsCompact L)
    {δ : ℝ} (hδ : 0 < δ) {a₁ C_d C₁ : ℝ} (hC₁ : 0 ≤ C₁) {n : ℕ} (hn : 0 < n)
    (hb : ∀ z ∈ cthickening δ L, qLap Q z ≤ a₁)
    (hdiag : ∀ w ∈ cthickening δ L, |‖K n w w‖ - n * qLap Q w| ≤ C_d)
    (hsm : ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ cthickening δ L →
      pairEnergy (K n) g ≤
        ENNReal.ofReal (√n / (π * √π) + C₁) *
          (∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(qLap Q z)) +
        ENNReal.ofReal (C₁ / n) * ∫⁻ z, ‖g z‖ₑ)
    (hU : cthickening δ L ⊆ U) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) :
    pairEnergy (K n) f ≤
      ENNReal.ofReal (√n / (π * √π) + C₁) * weightedVariation (fun z => √(qLap Q z)) f +
        ENNReal.ofReal (C₁ / n) * ∫⁻ z, ‖f z‖ₑ := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hP : 0 ≤ √(n : ℝ) / (π * √π) + C₁ := by positivity
  have ha := Reduction.continuous_qLap hQ.contDiff
  by_cases hV : weightedVariation (fun z => √(qLap Q z)) f = ⊤
  · have : ENNReal.ofReal (√(n : ℝ) / (π * √π) + C₁) ≠ 0 := by
      refine (ENNReal.ofReal_pos.2 ?_).ne'
      have : 0 < √(n : ℝ) / (π * √π) := div_pos hs (by positivity)
      linarith
    rw [hV, ENNReal.mul_top this, top_add]
    exact le_top
  refine pairEnergy_le_of_forall_eta (P' := √n / (π * √π) + C₁) (T' := C₁ / n) hV
    fun η hη => ?_
  obtain ⟨ε₀, hε₀, hε⟩ := exists_weightedVariation_mollify_le hQ.isOpen ha.continuousOn
    hQ.qLap_pos hL ((self_subset_cthickening L).trans hU) hfi hfL hη
  refine pairEnergy_le_one_add hK n hf hfi hL hfL hδ (B := n * a₁ + C_d) ?_ hP hε₀
    (ha.sqrt) (fun z => Real.sqrt_nonneg _) hsm hε
  intro z hz
  have h1 := (abs_le.1 (hdiag z hz)).2
  have h2 : (n : ℝ) * qLap Q z ≤ n * a₁ := by
    gcongr
    exact hb z hz
  linarith

/-- The fixed-`n` upper bound (Lemma 5.7 and the proof of Corollary 5.8), uniform in `f`. -/
theorem exists_pairEnergy_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤
          ENNReal.ofReal (√n / (π * √π) + C) * weightedVariation (fun z => √(qLap Q z)) f +
            ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ := by
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hQ.isOpen hLU
  have hL₁ : IsCompact (cthickening δ L) := hL.cthickening
  have ha := Reduction.continuous_qLap hQ.contDiff
  obtain ⟨a₀, a₁, -, -, hb⟩ := exists_pos_bounds hL₁ ha.continuousOn
    fun z hz => hQ.qLap_pos z (hδU hz)
  obtain ⟨C₁, hC₁, n₁, hn₁, hsm⟩ := exists_pairEnergy_le_of_contDiff' hQ hK hE hL₁ hδU
  obtain ⟨C_d, n_d, hdiag⟩ := norm_diag_sub_le hQ hE hL₁ hδU
  refine ⟨C₁, hC₁, max n₁ n_d, fun n hn f hfi hfL => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnd : n_d ≤ n := (le_max_right _ _).trans hn
  obtain ⟨g, hgm, hgL, hfg⟩ :=
    Reduction.exists_measurable_ae_eq hfi.aestronglyMeasurable hL.measurableSet hfL
  have hI : ∫⁻ z, ‖f z‖ₑ = ∫⁻ z, ‖g z‖ₑ :=
    lintegral_congr_ae (hfg.mono fun z hz => by simp only [hz])
  rw [Reduction.pairEnergy_congr_ae _ hfg, weightedVariation_congr_ae _ hfg, hI]
  exact pairEnergy_le_of_measurable hQ hK hL hδ hC₁ (lt_of_lt_of_le hn₁ hn1)
    (fun z hz => (hb z hz).2) (hdiag n hnd) (fun g hg ht => hsm n hn1 g hg ht) hδU hgm
    (hfi.congr hfg) hgL

/-- The upper bound of Proposition 5.1 (Lemma 5.7, corrected constant). -/
theorem limsup_pairEnergy_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    limsup (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop ≤
      ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f := by
  have hc : ENNReal.ofReal (1 / (π * √π)) ≠ 0 := by
    refine (ENNReal.ofReal_pos.2 ?_).ne'
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  by_cases hV : weightedVariation (fun z => √(qLap Q z)) f = ⊤
  · rw [hV, ENNReal.mul_top hc]
    exact le_top
  obtain ⟨C, hC, n₀, h⟩ := exists_pairEnergy_le hQ hK hE hL hLU
  have hN : ∫⁻ z, ‖f z‖ₑ ≠ ⊤ := hf.hasFiniteIntegral.ne
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 1 / (π * √π) + C / √(n : ℝ)) atTop (𝓝 (1 / (π * √π) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)
  have h2 : Tendsto (fun n : ℕ => C / (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_atTop hsq
  rw [add_zero] at h1
  have hR : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (π * √π) + C / √(n : ℝ)) *
      weightedVariation (fun z => √(qLap Q z)) f + ENNReal.ofReal (C / (n : ℝ) / √(n : ℝ)) *
        ∫⁻ z, ‖f z‖ₑ) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) := by
    have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hV)
    have h4 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (Or.inr hN)
    simpa using h3.add h4
  rw [← hR.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  have hn0 : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  calc (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f
      ≤ (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal (√n / (π * √π) + C) *
          weightedVariation (fun z => √(qLap Q z)) f +
          ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ) :=
        mul_le_mul' le_rfl (h n ((le_max_left _ _).trans hn) f hf hfL)
    _ = _ := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, inv_ofReal_sqrt_mul_ofReal hn0,
          inv_ofReal_sqrt_mul_ofReal hn0]
        congr 3
        field_simp

end CS
