/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Division

/-!
# The amplitude of the local Bergman kernel

Blueprint: `blueprint/M18_BulkKernel.md`, §5. For the polarization `Q₂` near `(z, z̄)`:
`T = θ'` is the divided difference of `∂_ω Q₂`, and `V₁`, `V₂` are the two correctors, with bounds
that depend only on the radius, the bound of `Q₂` and the lower bound of `B₀`.
-/

open Metric Set Filter Complex
open scoped Topology

namespace CS

variable {F : ℂ × ℂ → ℂ} {z b : ℂ} {r : ℝ}

/-- If `F(ζ, ω) = F(z, ω) + (ζ - z) κ(ζ, ω)`, then `∂_ω F(ζ, ω) - ∂_ω F(z, ω) = (ζ - z) ∂_ω κ`. -/
theorem deriv_snd_sub_eq {κ : ℂ × ℂ → ℂ} (hr : 0 < r) (hF : AnalyticOnNhd ℂ F (polyBall z b r))
    (hκ : AnalyticOnNhd ℂ κ (polyBall z b r))
    (h : ∀ p ∈ polyBall z b r, F p - F (z, p.2) = (p.1 - z) * κ p) {ζ ω : ℂ}
    (hζ : ζ ∈ ball z r) (hω : ω ∈ ball b r) :
    deriv (fun ω' => F (ζ, ω')) ω - deriv (fun ω' => F (z, ω')) ω =
      (ζ - z) * deriv (fun ω' => κ (ζ, ω')) ω := by
  have h1 := (hasDerivAt_snd (hF (ζ, ω) ⟨hζ, hω⟩)).sub
    (hasDerivAt_snd (hF (z, ω) ⟨mem_ball_self hr, hω⟩))
  have h2 := (hasDerivAt_snd (hκ (ζ, ω) ⟨hζ, hω⟩)).const_mul (ζ - z)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ball.mem_nhds hω] with ω' hω'
  exact h (ζ, ω') ⟨hζ, hω'⟩

/-- `∂_ζ F(ζ, ω) = κ(ζ, ω) + (ζ - z) ∂_ζ κ(ζ, ω)`. -/
theorem deriv_fst_eq {κ : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (polyBall z b r))
    (hκ : AnalyticOnNhd ℂ κ (polyBall z b r))
    (h : ∀ p ∈ polyBall z b r, F p - F (z, p.2) = (p.1 - z) * κ p) {ζ ω : ℂ}
    (hζ : ζ ∈ ball z r) (hω : ω ∈ ball b r) :
    deriv (fun ζ' => F (ζ', ω)) ζ =
      κ (ζ, ω) + (ζ - z) * deriv (fun ζ' => κ (ζ', ω)) ζ := by
  have h1 := (hasDerivAt_fst (hF (ζ, ω) ⟨hζ, hω⟩)).sub_const (F (z, ω))
  have h2 := ((hasDerivAt_id ζ).sub_const z).mul (hasDerivAt_fst (hκ (ζ, ω) ⟨hζ, hω⟩))
  have := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds hζ] with ζ' hζ'
    exact h (ζ', ω) ⟨hζ', hω⟩))
  simpa using this

/-- `B₀(ζ, ω) = T(ζ, ω) + (ζ - z) ∂_ω ∂_ζ κ(ζ, ω)`, with `T = ∂_ω κ`. -/
theorem polB0_eq_of_kappa {κ : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (polyBall z b r))
    (hκ : AnalyticOnNhd ℂ κ (polyBall z b r))
    (h : ∀ p ∈ polyBall z b r, F p - F (z, p.2) = (p.1 - z) * κ p) {ζ ω : ℂ}
    (hζ : ζ ∈ ball z r) (hω : ω ∈ ball b r) :
    polB0 F ζ ω = deriv (fun ω' => κ (ζ, ω')) ω +
      (ζ - z) * deriv (fun ω' => deriv (fun ζ' => κ (ζ', ω')) ζ) ω := by
  have h1 := hasDerivAt_snd (hκ (ζ, ω) ⟨hζ, hω⟩)
  have h2 := (hasDerivAt_snd (analyticOnNhd_deriv_fst (isOpen_polyBall z b r) hκ (ζ, ω)
    ⟨hζ, hω⟩)).const_mul (ζ - z)
  refine ((h1.add h2).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_ball.mem_nhds hω] with ω' hω'
  exact deriv_fst_eq hF hκ h hζ hω'

/-- On the centre line, `∂_ζ B₀(z, ω) = 2 ∂_ζ T(z, ω)`. -/
theorem hasDerivAt_polB0_center {κ : ℂ × ℂ → ℂ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (polyBall z b r)) (hκ : AnalyticOnNhd ℂ κ (polyBall z b r))
    (h : ∀ p ∈ polyBall z b r, F p - F (z, p.2) = (p.1 - z) * κ p) {ω : ℂ}
    (hω : ω ∈ ball b r) :
    HasDerivAt (fun ζ => polB0 F ζ ω)
      (2 * deriv (fun ζ => deriv (fun ω' => κ (ζ, ω')) ω) z) z := by
  have hz : z ∈ ball z r := mem_ball_self hr
  have ho := isOpen_polyBall z b r
  have h1 := hasDerivAt_fst (analyticOnNhd_deriv_snd ho hκ (z, ω) ⟨hz, hω⟩)
  have h2 := ((hasDerivAt_id z).sub_const z).mul (hasDerivAt_fst
    (analyticOnNhd_deriv_snd ho (analyticOnNhd_deriv_fst ho hκ) (z, ω) ⟨hz, hω⟩))
  have hcomm : deriv (fun ζ => deriv (fun ω' => κ (ζ, ω')) ω) z =
      deriv (fun ω' => deriv (fun ζ => κ (ζ, ω')) z) ω :=
    _root_.deriv_deriv_comm (𝕜 := ℂ) (hκ (z, ω) ⟨hz, hω⟩).contDiffAt
  have h3 := h1.add h2
  refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    exact polB0_eq_of_kappa hF hκ h hζ hω
  · simp only [id, sub_self, zero_mul, add_zero, one_mul]
    rw [two_mul]
    exact congrArg _ hcomm.symm

/-- **The amplitude of the local kernel** (blueprint M18, §5), with bounds uniform in the centre.
`T` is the divided difference of `∂_ω F`, and the correctors `V₁`, `V₂` satisfy
`T (1 - (ζ - z) V₁) = B₀(z, ω)` and `∂_ω V₁ = B₁(z, ω) + (ζ - z) T V₂`. -/
theorem exists_amplitude (hr : 0 < r) {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a) :
    ∃ s C : ℝ, 0 < s ∧ s ≤ r ∧ 0 ≤ C ∧ ∀ (F : ℂ × ℂ → ℂ) (z b : ℂ),
      AnalyticOnNhd ℂ F (polyBall z b r) → (∀ p ∈ polyBall z b r, ‖F p‖ ≤ M) →
      a ≤ (polB0 F z b).re →
      ∃ T V₁ V₂ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ T (polyBall z b s) ∧
        AnalyticOnNhd ℂ V₁ (polyBall z b s) ∧ AnalyticOnNhd ℂ V₂ (polyBall z b s) ∧
        (∀ p ∈ polyBall z b s, ‖T p‖ ≤ C ∧ ‖V₁ p‖ ≤ C ∧ ‖V₂ p‖ ≤ C ∧
          ‖deriv (fun ω => V₂ (p.1, ω)) p.2‖ ≤ C) ∧
        ∀ p ∈ polyBall z b s,
          deriv (fun ω => F (p.1, ω)) p.2 - deriv (fun ω => F (z, ω)) p.2 = (p.1 - z) * T p ∧
          T p * (1 - (p.1 - z) * V₁ p) = polB0 F z p.2 ∧
          deriv (fun ω => V₁ (p.1, ω)) p.2 = polB1 F z p.2 + (p.1 - z) * T p * V₂ p := by
  -- the constants
  set M₂ : ℝ := 2 * (2 * M / r) / r
  have hM₂0 : 0 ≤ M₂ := by positivity
  set t : ℝ := min (r / 2) (a * r / (16 * (M₂ + 1)))
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t ≤ r / 2 := min_le_left _ _
  have hta : 4 * M₂ / (r / 2) * t ≤ a / 2 := by
    calc 4 * M₂ / (r / 2) * t ≤ 4 * M₂ / (r / 2) * (a * r / (16 * (M₂ + 1))) := by
          gcongr; exact min_le_right _ _
      _ = a / 2 * (M₂ / (M₂ + 1)) := by field_simp; ring
      _ ≤ a / 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = a / 2 := mul_one _
  set S₁ : ℝ := 1 + M₂ / (a / 2) with hS₁
  have _hS₁0 : 0 ≤ S₁ := by positivity
  set K : ℝ := 2 * (S₁ / t) / t
  have _hK0 : 0 ≤ K := by positivity
  set N : ℝ := (K + K) / (t / 2) / (a / 2) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨t / 2 / 2, M₂ + S₁ / t + N + 2 * N / (t / 2), by positivity, by linarith,
    by positivity, ?_⟩
  intro F z b hF hFM hB
  have hzr : z ∈ ball z r := mem_ball_self hr
  have ho := isOpen_polyBall z b
  -- the divided difference `κ` of `F` and `T = ∂_ω κ`
  obtain ⟨κ, hκ, hκF, hκM⟩ := exists_eq_sub_mul (F := fun p => F p - F (z, p.2)) (M := 2 * M) hr
    (hF.sub (analyticOnNhd_center hr hF))
    (fun p hp => (norm_sub_le _ _).trans (by
      linarith [hFM p hp, hFM (z, p.2) ⟨hzr, hp.2⟩])) (fun ω _ => sub_self _)
  set T : ℂ × ℂ → ℂ := fun p => deriv (fun ω => κ (p.1, ω)) p.2 with hT
  have hTan : AnalyticOnNhd ℂ T (polyBall z b r) := analyticOnNhd_deriv_snd (ho r) hκ
  have hTM : ∀ p ∈ polyBall z b (r / 2), ‖T p‖ ≤ M₂ := fun p hp => norm_deriv_snd_le hr hκ hκM hp
  have hr2 : 0 < r / 2 := half_pos hr
  have hTan2 := hTan.mono (polyBall_mono (z := z) (b := b) (by linarith : r / 2 ≤ r))
  have hTB : ∀ ω ∈ ball b r, T (z, ω) = polB0 F z ω := fun ω hω => by
    have := polB0_eq_of_kappa hF hκ hκF hzr hω
    simpa [hT] using this.symm
  -- `T` is close to `B₀(z, b)` on the bidisc of radius `t`
  have hbr2 : b ∈ ball b (r / 2) := mem_ball_self hr2
  have hzr2 : z ∈ ball z (r / 2) := mem_ball_self hr2
  have hre : ∀ p ∈ polyBall z b t, a / 2 ≤ (T p).re := by
    rintro ⟨ζ, ω⟩ ⟨hζ, hω⟩
    have hζ2 := ball_subset_ball htr hζ
    have hω2 := ball_subset_ball htr hω
    have d1 : ‖T (ζ, ω) - T (z, ω)‖ ≤ 2 * M₂ / (r / 2) * ‖ζ - z‖ := by
      have hd : DifferentiableOn ℂ (fun ζ => T (ζ, ω)) (ball z (r / 2)) := fun ζ' hζ' =>
        (hasDerivAt_fst (hTan2 (ζ', ω) ⟨hζ', hω2⟩)).differentiableAt.differentiableWithinAt
      have := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M₂) hd (fun ζ' hζ' => by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by
          linarith [hTM (ζ', ω) ⟨hζ', hω2⟩, hTM (z, ω) ⟨hzr2, hω2⟩])) hζ2
      simpa [dist_eq_norm] using this
    have d2 : ‖T (z, ω) - T (z, b)‖ ≤ 2 * M₂ / (r / 2) * ‖ω - b‖ := by
      have hd : DifferentiableOn ℂ (fun ω => T (z, ω)) (ball b (r / 2)) := fun ω' hω' =>
        (hasDerivAt_snd (hTan2 (z, ω') ⟨hzr2, hω'⟩)).differentiableAt.differentiableWithinAt
      have := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M₂) hd (fun ω' hω' => by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by
          linarith [hTM (z, ω') ⟨hzr2, hω'⟩, hTM (z, b) ⟨hzr2, hbr2⟩])) hω2
      simpa [dist_eq_norm] using this
    have hζt : ‖ζ - z‖ ≤ t := by simpa [dist_eq_norm] using (mem_ball.1 hζ).le
    have hωt : ‖ω - b‖ ≤ t := by simpa [dist_eq_norm] using (mem_ball.1 hω).le
    have d3 : ‖T (ζ, ω) - T (z, b)‖ ≤ a / 2 := by
      calc _ ≤ ‖T (ζ, ω) - T (z, ω)‖ + ‖T (z, ω) - T (z, b)‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ 2 * M₂ / (r / 2) * t + 2 * M₂ / (r / 2) * t := by
            refine add_le_add (d1.trans ?_) (d2.trans ?_) <;> gcongr
        _ = 4 * M₂ / (r / 2) * t := by ring
        _ ≤ a / 2 := hta
    have d4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans d3)).1
    rw [Complex.sub_re, hTB b (mem_ball_self hr)] at d4
    linarith
  have hTnorm : ∀ p ∈ polyBall z b t, a / 2 ≤ ‖T p‖ := fun p hp =>
    (hre p hp).trans (Complex.re_le_norm _)
  have hT0 : ∀ p ∈ polyBall z b t, T p ≠ 0 := fun p hp h => by
    have := hTnorm p hp
    rw [h, norm_zero] at this
    linarith
  have hzt : z ∈ ball z t := mem_ball_self ht0
  have htr' : t ≤ r := by linarith
  have hTant := hTan.mono (polyBall_mono (z := z) (b := b) htr')
  -- the first corrector
  obtain ⟨V₁, hV₁, hV₁S, hV₁M⟩ := exists_eq_sub_mul (F := fun p => 1 - T (z, p.2) / T p)
    (M := S₁) ht0
    (analyticOnNhd_const.sub ((analyticOnNhd_center ht0 hTant).div hTant hT0))
    (fun p hp => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div, hS₁]
      have := hTM (z, p.2) ⟨hzr2, ball_subset_ball htr hp.2⟩
      have := hTnorm p hp
      gcongr)
    (fun ω hω => by simp [div_self (hT0 (z, ω) ⟨hzt, hω⟩)])
  have hV₁T : ∀ p ∈ polyBall z b t, T p * (1 - (p.1 - z) * V₁ p) = polB0 F z p.2 := by
    intro p hp
    have h1 := hV₁S p hp
    have h0 := hT0 p hp
    rw [← h1, ← hTB p.2 (ball_subset_ball htr' hp.2)]
    field_simp
    ring
  -- `V₁(z, ω) = ½ ∂_ζ log B₀(z, ω)`
  have hcenter : ∀ ω ∈ ball b t,
      deriv (fun ζ => Complex.log (polB0 F ζ ω)) z = 2 * V₁ (z, ω) := by
    intro ω hω
    have hωr := ball_subset_ball htr' hω
    have hT00 := hT0 (z, ω) ⟨hzt, hω⟩
    have hB' : polB0 F z ω = T (z, ω) := (hTB ω hωr).symm
    have h1 := (hasDerivAt_polB0_center hr hF hκ hκF hωr).clog (by
      rw [hB']
      exact Or.inl (lt_of_lt_of_le (half_pos ha) (hre (z, ω) ⟨hzt, hω⟩)))
    have h2 := (((hasDerivAt_const z (T (z, ω))).div
      (hasDerivAt_fst (hTant (z, ω) ⟨hzt, hω⟩)) hT00).const_sub 1)
    have h3 := ((hasDerivAt_id z).sub_const z).mul (hasDerivAt_fst (hV₁ (z, ω) ⟨hzt, hω⟩))
    have h4 := h2.unique (h3.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hzt] with ζ hζ
      exact hV₁S (ζ, ω) ⟨hζ, hω⟩))
    simp only [id, sub_self, zero_mul, add_zero, one_mul, zero_sub] at h4
    rw [h1.deriv, hB', ← h4]
    simp only [hT]
    field_simp
  have hB1 : ∀ ω ∈ ball b t, polB1 F z ω = deriv (fun ω => V₁ (z, ω)) ω := by
    intro ω hω
    have h1 := (hasDerivAt_snd (hV₁ (z, ω) ⟨hzt, hω⟩)).const_mul 2
    have h2 : deriv (fun ω' => deriv (fun ζ => Complex.log (polB0 F ζ ω')) z) ω = _ :=
      (h1.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hω] with ω' hω'
        exact hcenter ω' hω')).deriv
    rw [polB1, h2]
    ring
  -- the second corrector
  have ht2 : 0 < t / 2 := half_pos ht0
  have htt : t / 2 ≤ t := by linarith
  have hD := analyticOnNhd_deriv_snd (ho t) hV₁
  have hD2 := hD.mono (polyBall_mono (z := z) (b := b) htt)
  have hDM : ∀ p ∈ polyBall z b (t / 2), ‖deriv (fun ω => V₁ (p.1, ω)) p.2‖ ≤ K := fun p hp =>
    norm_deriv_snd_le ht0 hV₁ hV₁M hp
  obtain ⟨h, hh, hhS, hhM⟩ := exists_eq_sub_mul
    (F := fun p => deriv (fun ω => V₁ (p.1, ω)) p.2 - deriv (fun ω => V₁ (z, ω)) p.2)
    (M := K + K) ht2 (hD2.sub (analyticOnNhd_center ht2 hD2))
    (fun p hp => (norm_sub_le _ _).trans
      (add_le_add (hDM p hp) (hDM (z, p.2) ⟨mem_ball_self ht2, hp.2⟩)))
    (fun ω _ => sub_self _)
  have hT0' : ∀ p ∈ polyBall z b (t / 2), T p ≠ 0 := fun p hp => hT0 p (polyBall_mono htt hp)
  have hV₂ : AnalyticOnNhd ℂ (fun p => h p / T p) (polyBall z b (t / 2)) :=
    hh.div (hTant.mono (polyBall_mono htt)) hT0'
  have hV₂M : ∀ p ∈ polyBall z b (t / 2), ‖h p / T p‖ ≤ N := fun p hp => by
    rw [norm_div, hN]
    have := hhM p hp
    have := hTnorm p (polyBall_mono htt hp)
    gcongr
  have hss : t / 2 / 2 ≤ t / 2 := by linarith
  have hst : t / 2 / 2 ≤ t := by linarith
  refine ⟨T, V₁, fun p => h p / T p, hTant.mono (polyBall_mono hst), hV₁.mono (polyBall_mono hst),
    hV₂.mono (polyBall_mono hss), fun p hp => ?_, fun p hp => ?_⟩
  · have e1 := hTM p (polyBall_mono (by linarith) hp)
    have e2 := hV₁M p (polyBall_mono hst hp)
    have e3 := hV₂M p (polyBall_mono hss hp)
    have e4 := norm_deriv_snd_le ht2 hV₂ hV₂M hp
    have p1 : 0 ≤ S₁ / t := by positivity
    have p2 : 0 ≤ 2 * N / (t / 2) := by positivity
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hpt := polyBall_mono hst hp
    have hpr := polyBall_mono (z := z) (b := b) htr' hpt
    refine ⟨deriv_snd_sub_eq hr hF hκ hκF hpr.1 hpr.2, hV₁T p hpt, ?_⟩
    have h1 := hhS p (polyBall_mono hss hp)
    have h0 := hT0 p hpt
    rw [hB1 p.2 hpt.2]
    simp only at h1 ⊢
    rw [mul_assoc, mul_div_cancel₀ _ h0, ← h1]
    ring

end CS
