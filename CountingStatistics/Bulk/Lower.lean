/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk.Limits
import CountingStatistics.Bulk.Potential
import CountingStatistics.Bulk.Compare
import CountingStatistics.Smooth
import CountingStatistics.Reduction

/-!
# The lower bound of Proposition 5.1

`c [f]^{√a} ≤ liminf n^{-1/2} G_n(f)` for the Gaussian energy `G_n = gaussEnergy a n r_n`,
`r_n = M log n / √n`, `c = 1/(π√π)`, and every integrable `f` supported in a compact subset of
the bulk: for `[f] = ∞` by freezing the coefficient (NOTEBOOK N-04), for `[f] < ∞` by the
mollification comparison of Lemma 5.9 (`gaussEnergy_mollify_le`) and lower semicontinuity.
Then the same lower bound for the pair energy, by the reduction of Lemmas 5.2, 5.3.
See `blueprint/M06_Bulk.md`, §§ 5–6.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-! ### Setup and helpers -/

/-- Standing setup for a compact `L` in an open set `U` where `a` is continuous and positive:
`cthickening (2 δ₀) L ⊆ U` and two-sided bounds of `a` there. -/
theorem exists_lower_setup {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (ha : ContinuousOn a U)
    (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ δ₀ a₀ a₁ : ℝ, 0 < δ₀ ∧ 0 < a₀ ∧ a₀ ≤ a₁ ∧ cthickening (2 * δ₀) L ⊆ U ∧
      ∀ z ∈ cthickening (2 * δ₀) L, a₀ ≤ a z ∧ a z ≤ a₁ := by
  obtain ⟨δ, hδ, hsub⟩ := exists_cthickening_two_mul_subset hL hU hLU
  obtain ⟨a₀, a₁, h0, h01, hb⟩ := exists_pos_bounds hL.cthickening (ha.mono hsub)
    (fun z hz => hapos z (hsub hz))
  exact ⟨δ, a₀, a₁, hδ, h0, h01, hsub, hb⟩

/-- A small translate of a point of `thickening r L` lies in `cthickening (2 δ) L`. -/
theorem mem_cthickening_two_mul_add {L : Set ℂ} {v u : ℂ} {r δ : ℝ} (hv : v ∈ thickening r L)
    (hr : r ≤ δ) (hu : ‖u‖ ≤ δ) : v + u ∈ cthickening (2 * δ) L := by
  obtain ⟨y, hy, hvy⟩ := Metric.mem_thickening_iff.1 hv
  refine Metric.mem_cthickening_of_dist_le (v + u) y (2 * δ) L hy ?_
  calc dist (v + u) y ≤ dist (v + u) v + dist v y := dist_triangle _ _ _
    _ ≤ 2 * δ := by rw [dist_eq_norm, add_sub_cancel_left]; linarith

theorem thickening_subset_cthickening_two_mul {L : Set ℂ} {r δ : ℝ} (hr : r ≤ δ) (hδ : 0 ≤ δ) :
    thickening r L ⊆ cthickening (2 * δ) L := fun v hv => by
  simpa using mem_cthickening_two_mul_add hv hr (u := 0) (by simpa using hδ)

theorem contDiff_two_mollify (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f) :
    ContDiff ℝ 2 (mollify φ f) := contDiff_mollify φ hf.locallyIntegrable (n := 2)

/-- Lower semicontinuity (B4) with (B5) for the standard mollifications. -/
theorem weightedVariation_le_liminf_mollify (ω : ℂ → ℝ) {f : ℂ → ℝ} (hfi : Integrable f) :
    weightedVariation ω f ≤
      liminf (fun k : ℕ => weightedVariation ω (mollify (stdBump k) f)) atTop :=
  weightedVariation_le_liminf hfi (fun _ => integrable_mollify _ hfi)
    (tendsto_lintegral_mollify_sub tendsto_stdBump_rOut hfi)

/-- `K [f]^ω ≤ liminf_k K ∫ |∇ f_k| ω` (lower semicontinuity and (B1)). -/
theorem mul_weightedVariation_le_liminf (ω : ℂ → ℝ)
    {f : ℂ → ℝ} (hfi : Integrable f) {L : Set ℂ} (hL : IsCompact L)
    (hfL : Function.support f ⊆ L) {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    K * weightedVariation ω f ≤ liminf (fun k : ℕ => K *
      ∫⁻ z, ‖fderiv ℝ (mollify (stdBump k) f) z‖ₑ * ENNReal.ofReal (ω z)) atTop := by
  calc K * weightedVariation ω f
      ≤ K * liminf (fun k : ℕ => weightedVariation ω (mollify (stdBump k) f)) atTop := by
        gcongr; exact weightedVariation_le_liminf_mollify ω hfi
    _ = liminf (fun k : ℕ => K * weightedVariation ω (mollify (stdBump k) f)) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top hK).symm
    _ ≤ _ := by
        refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
        gcongr
        exact weightedVariation_le_lintegral ω ((contDiff_two_mollify _ hfi).of_le (by norm_num))
          (hasCompactSupport_mollify _ hL hfL)


/-- Infinite variation (NOTEBOOK N-04): if `[f]^{√a} = ∞` then `n^{-1/2} G_n(f) → ∞`. -/
theorem liminf_gaussEnergy_eq_top {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) (htop : weightedVariation (fun z => √(a z)) f = ⊤) :
    liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
      atTop = ⊤ := by
  obtain ⟨δ₀, a₀, a₁, hδ, ha₀, ha01, -, hb⟩ := exists_lower_setup hU ha hapos hL hLU
  have ha₁ : 0 < a₁ := ha₀.trans_le ha01
  have hth : thickening δ₀ L ⊆ cthickening (2 * δ₀) L :=
    (thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  have h1 : weightedVariation (fun _ => 1) f = ⊤ := by
    have h := weightedVariation_sqrt_le hL isOpen_thickening (self_subset_thickening hδ L) hfL
      (a := a) (a₁ := a₁) (fun z hz => (hb z (hth hz)).2)
    rw [htop, top_le_iff] at h
    by_contra hne
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne h
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / (π * √π)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hs0 : ENNReal.ofReal √a₁ ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 ha₁)).ne'
  have hK : c * ENNReal.ofReal √a₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top
  have hV := mul_weightedVariation_le_liminf (fun _ => (1 : ℝ)) hfi hL hfL hK
  rw [h1, ENNReal.mul_top (mul_ne_zero hc0 hs0)] at hV
  have hlim : (⊤ : ℝ≥0∞) ≤ liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
      gaussEnergy (fun _ => a₁) n (M * Real.log n / √n) f) atTop := by
    refine le_liminf_of_approx (y := fun k n => (ENNReal.ofReal √n)⁻¹ *
      gaussEnergy (fun _ => a₁) n (M * Real.log n / √n) (mollify (stdBump k) f))
      (ℓ := fun k => c * ∫⁻ z, ‖fderiv ℝ (mollify (stdBump k) f) z‖ₑ * ENNReal.ofReal √a₁)
      (c := fun _ => 1) (e := fun _ => 0) ?_ ?_ tendsto_const_nhds (fun _ => ENNReal.one_ne_top)
      tendsto_const_nhds ?_
    · refine Eventually.of_forall fun k => ?_
      exact tendsto_gaussEnergy_smooth (a := fun _ => a₁) (V := univ) isOpen_univ
        continuousOn_const (fun _ _ => ha₁) hM (contDiff_two_mollify _ hfi)
        (hasCompactSupport_mollify _ hL hfL) (subset_univ _)
    · refine hV.trans (le_of_eq ?_)
      congr 1
      funext k
      simp only [ENNReal.ofReal_one, mul_one]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      ring
    · refine fun _ => Eventually.of_forall fun k => Eventually.of_forall fun n => ?_
      rw [one_mul, add_zero]
      gcongr
      exact gaussEnergy_const_mollify_le a₁ n _ hf hfi _
  have hq : ENNReal.ofReal ((a₀ / a₁) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ENNReal.ofReal ((a₀ / a₁) ^ 2) * ⊤ := (ENNReal.mul_top hq).symm
    _ ≤ ENNReal.ofReal ((a₀ / a₁) ^ 2) * liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        gaussEnergy (fun _ => a₁) n (M * Real.log n / √n) f) atTop := by gcongr
    _ = liminf (fun n : ℕ => ENNReal.ofReal ((a₀ / a₁) ^ 2) * ((ENNReal.ofReal √n)⁻¹ *
        gaussEnergy (fun _ => a₁) n (M * Real.log n / √n) f)) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      refine liminf_le_liminf ?_
      filter_upwards [(tendsto_radius M).eventually (ge_mem_nhds hδ)] with n hn
      rw [mul_left_comm]
      gcongr
      exact ofReal_mul_gaussEnergy_const_le hfL ha₀
        (fun w hw => hb w (thickening_subset_cthickening_two_mul hn hδ.le hw)) n

/-- Choice of the oscillation `m` in the proof of `exists_eventually_gaussEnergy_mollify_le`. -/
theorem exists_small_oscillation (a₀ T η : ℝ) (ha₀ : 0 < a₀) (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ m : ℝ, 0 < m ∧ m ≤ a₀ / 2 ∧ (1 + m / a₀) ^ 2 ≤ 1 + η ∧ m * T ≤ η := by
  have hs : 1 < √(1 + η) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  refine ⟨min (a₀ / 2) (min (a₀ * (√(1 + η) - 1)) (η / (T + 1))), ?_, min_le_left _ _, ?_, ?_⟩
  · exact lt_min (by positivity) (lt_min (mul_pos ha₀ (by linarith)) (by positivity))
  · set m := min (a₀ / 2) (min (a₀ * (√(1 + η) - 1)) (η / (T + 1)))
    have hm : m ≤ a₀ * (√(1 + η) - 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : 1 + m / a₀ ≤ √(1 + η) := by
      have : m / a₀ ≤ √(1 + η) - 1 := by
        rw [div_le_iff₀ ha₀]; linarith
      linarith
    calc (1 + m / a₀) ^ 2 ≤ √(1 + η) ^ 2 := by
          have : 0 ≤ m / a₀ := by
            refine div_nonneg (le_min (by positivity) (le_min ?_ (by positivity))) ha₀.le
            exact mul_nonneg ha₀.le (by linarith)
          gcongr
      _ = 1 + η := Real.sq_sqrt (by linarith)
  · set m := min (a₀ / 2) (min (a₀ * (√(1 + η) - 1)) (η / (T + 1)))
    have hm : m ≤ η / (T + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc m * T ≤ η / (T + 1) * T := by gcongr
      _ ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- Lemma 5.9 in the form used: for every `η > 0` and every mollifier of small radius,
eventually `n^{-1/2} G_n(f_φ) ≤ (1 + η) (n^{-1/2} G_n(f) + η [f]^1)`. -/
theorem exists_eventually_gaussEnergy_mollify_le {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) (M : ℝ) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ φ : ContDiffBump (0 : ℂ), φ.rOut ≤ ε₀ → ∀ᶠ n : ℕ in atTop,
      (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) (mollify φ f) ≤
        ENNReal.ofReal (1 + η) *
          ((ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f +
            ENNReal.ofReal η * weightedVariation (fun _ => 1) f) := by
  obtain ⟨δ₀, a₀, a₁, hδ, ha₀, -, -, hb⟩ :=
    exists_lower_setup hU ha.continuousOn hapos hL hLU
  have hT : 0 ≤ transCst a₀ a₁ := by
    unfold transCst
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
    positivity
  obtain ⟨m, hm0, hmle, hmsq, hmT⟩ := exists_small_oscillation a₀ (transCst a₀ a₁) η ha₀ hT hη
  obtain ⟨ρ₀, hρ, hunif⟩ :=
    exists_pos_forall_dist_lt (hL.cthickening (r := 2 * δ₀)) ha.continuousOn hm0
  refine ⟨min δ₀ ρ₀, lt_min hδ hρ, fun φ hφ => ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_radius M).eventually (gt_mem_nhds hδ)]
    with n hn1 hr
  have hn : 0 < n := hn1
  have hmain := gaussEnergy_mollify_le ha.measurable hf hfi hfL φ n (r := M * Real.log n / √n)
    (a₀ := a₀) (a₁ := a₁) (m := m) ha₀ hm0.le hmle
    (fun v hv => hb v (thickening_subset_cthickening_two_mul hr.le hδ.le hv))
    (fun v hv u hu => by
      have hu1 : ‖u‖ ≤ δ₀ := hu.le.trans (hφ.trans (min_le_left _ _))
      have hmem := mem_cthickening_two_mul_add hv hr.le hu1
      have hv2 := thickening_subset_cthickening_two_mul hr.le hδ.le hv
      exact (hunif (v + u) hmem v hv2 (by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hu.trans_le (hφ.trans (min_le_right _ _)))).le)
  have h2 : (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal (m * transCst a₀ a₁ * √n) =
      ENNReal.ofReal (m * transCst a₀ a₁) := by
    rw [inv_ofReal_sqrt_mul_ofReal hn,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne']
  calc (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) (mollify φ f)
      ≤ (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal ((1 + m / a₀) ^ 2) *
        (gaussEnergy a n (M * Real.log n / √n) f +
          ENNReal.ofReal (m * transCst a₀ a₁ * √n) * weightedVariation (fun _ => 1) f)) := by
        gcongr
    _ = ENNReal.ofReal ((1 + m / a₀) ^ 2) * ((ENNReal.ofReal √n)⁻¹ *
        gaussEnergy a n (M * Real.log n / √n) f +
          ENNReal.ofReal (m * transCst a₀ a₁) * weightedVariation (fun _ => 1) f) := by
        rw [mul_left_comm, mul_add, ← mul_assoc ((ENNReal.ofReal √n)⁻¹), h2]
    _ ≤ _ := by gcongr

/-- Finite variation: `c [f]^{√a} ≤ liminf n^{-1/2} G_n(f)` (Lemma 5.9 and the proof of
Proposition 5.1, p. 29, corrected: `liminf`, lower semicontinuity, constant `1/(π√π)`). -/
theorem le_liminf_gaussEnergy_of_ne_top {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) (htop : weightedVariation (fun z => √(a z)) f ≠ ⊤) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(a z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
        atTop := by
  obtain ⟨δ₀, a₀, a₁, hδ, ha₀, -, hsub, hb⟩ :=
    exists_lower_setup hU ha.continuousOn hapos hL hLU
  have hth : thickening δ₀ L ⊆ cthickening (2 * δ₀) L :=
    (thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  have h1 : weightedVariation (fun _ => 1) f ≠ ⊤ := by
    have h := weightedVariation_one_le hL isOpen_thickening (self_subset_thickening hδ L) hfL
      ha₀ (a := a) (fun z hz => (hb z (hth hz)).1)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) h
  have hK : ENNReal.ofReal (1 / (π * √π)) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_liminf_of_approx (y := fun k n => (ENNReal.ofReal √n)⁻¹ *
      gaussEnergy a n (M * Real.log n / √n) (mollify (stdBump k) f))
    (ℓ := fun k => ENNReal.ofReal (1 / (π * √π)) *
      ∫⁻ z, ‖fderiv ℝ (mollify (stdBump k) f) z‖ₑ * ENNReal.ofReal √(a z))
    (c := fun j => ENNReal.ofReal (1 + 1 / ((j : ℝ) + 1)))
    (e := fun j => ENNReal.ofReal (1 / ((j : ℝ) + 1)) * weightedVariation (fun _ => 1) f)
    ?_ (mul_weightedVariation_le_liminf (fun z => √(a z)) hfi hL hfL hK) ?_
    (fun _ => ENNReal.ofReal_ne_top) ?_ ?_
  · filter_upwards [tendsto_stdBump_rOut.eventually (ge_mem_nhds hδ)] with k hk
    exact tendsto_gaussEnergy_smooth hU ha.continuousOn hapos hM (contDiff_two_mollify _ hfi)
      (hasCompactSupport_mollify _ hL hfL)
      ((tsupport_mollify_subset _ hfL).trans ((cthickening_mono hk L).trans
        ((cthickening_mono (by linarith) L).trans hsub)))
  · have h := ENNReal.tendsto_ofReal
      (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
        Tendsto (fun j : ℕ => 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 (1 + 0)))
    simpa using h
  · have h := ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h' := ENNReal.Tendsto.mul_const (b := weightedVariation (fun _ => 1) f) h (Or.inr h1)
    simpa using h'
  · intro j
    obtain ⟨ε₀, hε, hφ⟩ := exists_eventually_gaussEnergy_mollify_le hU ha hapos hL hLU M hf hfi
      hfL (η := 1 / ((j : ℝ) + 1)) (by positivity)
    filter_upwards [tendsto_stdBump_rOut.eventually (ge_mem_nhds hε)] with k hk
    exact hφ _ hk

/-- The lower bound for the Gaussian energy. -/
theorem le_liminf_gaussEnergy {a : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : Continuous a) (hapos : ∀ z ∈ U, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {M : ℝ} (hM : 0 < M) {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f)
    (hfL : Function.support f ⊆ L) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(a z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) f)
        atTop := by
  by_cases htop : weightedVariation (fun z => √(a z)) f = ⊤
  · rw [liminf_gaussEnergy_eq_top hU ha.continuousOn hapos hL hLU hM hf hfi hfL htop]
    exact le_top
  · exact le_liminf_gaussEnergy_of_ne_top hU ha hapos hL hLU hM hf hfi hfL htop

/-- Absorbing the relative error `G³ ≤ ρ G` of Lemmas 5.2, 5.3 (abstract form). -/
theorem scaled_le_inv_mul {G F N G3 : ℝ≥0∞} {C ρ : ℝ} {n : ℕ} (hn : 0 < n) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hd : C * ρ < 1) (hG : G ≠ ⊤)
    (hred : G ≤ F + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * N)
    (h3 : G3 ≤ ENNReal.ofReal ρ * G) :
    (ENNReal.ofReal √n)⁻¹ * G ≤ ENNReal.ofReal (1 - C * ρ)⁻¹ *
      ((ENNReal.ofReal √n)⁻¹ * F + ENNReal.ofReal (C / (n * √n)) * N) := by
  have h1 : G ≤ (F + ENNReal.ofReal (C / n) * N) + ENNReal.ofReal (C * ρ) * G :=
    calc G ≤ F + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * N := hred
      _ ≤ F + ENNReal.ofReal C * (ENNReal.ofReal ρ * G) + ENNReal.ofReal (C / n) * N := by
        gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC]; ring
  have h2 := le_ofReal_inv_mul_of_le_add_mul (mul_nonneg hC hρ) hd hG h1
  have hs : (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal (C / n) = ENNReal.ofReal (C / (n * √n)) := by
    rw [inv_ofReal_sqrt_mul_ofReal hn, div_div]
  calc (ENNReal.ofReal √n)⁻¹ * G
      ≤ (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal (1 - C * ρ)⁻¹ *
        (F + ENNReal.ofReal (C / n) * N)) := by gcongr
    _ = _ := by rw [mul_left_comm, mul_add, ← mul_assoc ((ENNReal.ofReal √n)⁻¹), hs]

/-- Lemmas 5.2, 5.3 in the direction `G ≤ F`, with the relative error `G³ ≤ d_n G` absorbed:
eventually `n^{-1/2} G_n(f) ≤ (1 - d_n)⁻¹ (n^{-1/2} F_n(f) + C n^{-3/2} ‖f‖₁)`,
`d_n = C (r_n + n r_n³ + 1/n)`. -/
theorem exists_eventually_gaussEnergy_le_pairEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ}
    {K : ℕ → ℂ → ℂ → ℂ} (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K)
    (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L → ∀ᶠ n : ℕ in atTop,
        (ENNReal.ofReal √n)⁻¹ * gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤
          ENNReal.ofReal
              (1 - C * (M * Real.log n / √n + n * (M * Real.log n / √n) ^ 3 + 1 / n))⁻¹ *
            ((ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f +
              ENNReal.ofReal (C / (n * √n)) * ∫⁻ z, ‖f z‖ₑ) := by
  obtain ⟨M, hM, C, n₄, hred⟩ := exists_pairEnergy_gaussEnergy hQ hK hE hL hLU
  have ha := Reduction.continuous_qLap hQ.contDiff
  obtain ⟨δ₀, a₀, a₁, hδ, ha₀, -, -, hb⟩ :=
    exists_lower_setup hQ.isOpen ha.continuousOn hQ.qLap_pos hL hLU
  refine ⟨M, hM, max C 0, le_max_right _ _, fun f hfi hfL => ?_⟩
  have hd : Tendsto (fun n : ℕ => max C 0 *
      (M * Real.log n / √n + n * (M * Real.log n / √n) ^ 3 + 1 / n)) atTop (𝓝 0) := by
    simpa using (tendsto_gaussEnergy3_factor M).const_mul (max C 0)
  filter_upwards [eventually_ge_atTop (max n₄ 1), (tendsto_radius M).eventually (ge_mem_nhds hδ),
    hd.eventually (gt_mem_nhds zero_lt_one)] with n hn hr hd1
  have hn1 : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  have hn4 : n₄ ≤ n := (le_max_left _ _).trans hn
  have hρ : 0 ≤ M * Real.log n / √n + n * (M * Real.log n / √n) ^ 3 + 1 / n := by
    have := radius_nonneg hM.le n
    positivity
  have hG : gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≠ ⊤ :=
    (gaussEnergy_lt_top hfi hfL ha₀
      (fun w hw => hb w (thickening_subset_cthickening_two_mul hr hδ.le hw)) n).ne
  refine scaled_le_inv_mul hn1 (le_max_right _ _) hρ hd1 hG ?_
    (gaussEnergy3_le (qLap Q) n _ f)
  refine ((hred n hn4 f hfi hfL).2).trans ?_
  have hCn : C / n ≤ max C 0 / n := by gcongr; exact le_max_left _ _
  gcongr
  exact le_max_left _ _

/-- The lower bound of Proposition 5.1 for the pair energy (measurable `f`). -/
theorem le_liminf_pairEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (hfL : Function.support f ⊆ L) :
    ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f ≤
      liminf (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop := by
  obtain ⟨M, hM, C, -, hex⟩ := exists_eventually_gaussEnergy_le_pairEnergy hQ hK hE hL hLU
  have h1 := le_liminf_gaussEnergy hQ.isOpen (Reduction.continuous_qLap hQ.contDiff)
    hQ.qLap_pos hL hLU hM hf hfi hfL
  refine h1.trans (liminf_le_liminf_of_le_mul_add (hex f hfi hfL) ?_ ?_)
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_gaussEnergy3_factor M).const_mul C)
    have h' := ENNReal.tendsto_ofReal (h.inv₀ (by simp))
    simpa using h'
  · have hnn : Tendsto (fun n : ℕ => (n : ℝ) * √n) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := C) |>.div_atTop hnn)
    have h' := ENNReal.Tendsto.mul_const (b := ∫⁻ z, ‖f z‖ₑ) h
      (Or.inr (hfi.hasFiniteIntegral.ne))
    simpa using h'

end CS
