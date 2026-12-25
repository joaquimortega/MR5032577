/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Mollify
import CountingStatistics.BulkKernel.PolyDbar

/-!
# The smooth subharmonic minorants

Blueprint: `blueprint/M18_BulkKernel.md`, 2.1: the mollifications of the obstacle function at
scale `1/n` have the properties `CS.IsSmoothMinorant` used in Hörmander's estimate.
-/

open MeasureTheory Metric Set Filter AnalysisToolkit
open scoped Topology

namespace CS

variable {Q : ℂ → ℝ}

theorem exists_obstacle_le_log (hQ : Continuous Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ C : ℝ, ∀ z, obstacle Q z ≤ Real.log (1 + ‖z‖ ^ 2) + C := by
  obtain ⟨C, hC⟩ := exists_obstacleSup_le_posLog hQ
  refine ⟨C, fun z => ?_⟩
  have h := hC z
  rw [← coe_obstacle hQ (log_sub_le_of_growth hg) z, EReal.coe_le_coe_iff] at h
  have h1 : Real.log (‖z‖ ^ 2) ≤ Real.log (1 + ‖z‖ ^ 2) := by
    rcases (sq_nonneg ‖z‖).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log h0 (by linarith)
  have h2 : Real.posLog (‖z‖ ^ 2) ≤ Real.log (1 + ‖z‖ ^ 2) := by
    rw [Real.posLog_def]
    exact max_le (Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])) h1
  linarith

theorem locBdd_obstacle (hQ : Continuous Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    LocBdd (obstacle Q) where
  measurable := (upperSemicontinuous_obstacle hQ (log_sub_le_of_growth hg)).measurable
  bound R := by
    obtain ⟨C₁, hC₁⟩ := exists_obstacle_le_log hQ hg
    obtain ⟨C₀, h₀⟩ := exists_isObstacleAdmissible_log hQ (log_sub_le_of_growth hg)
    refine ⟨max C₀ (Real.log (1 + R ^ 2) + C₁), fun z hz => abs_le.2 ⟨?_, ?_⟩⟩
    · have h1 : ((Real.log (‖z‖ ^ 2 + 1) - C₀ : ℝ) : EReal) ≤ obstacleSup Q z :=
        le_obstacleSup h₀ z
      rw [← coe_obstacle hQ (log_sub_le_of_growth hg) z, EReal.coe_le_coe_iff] at h1
      have h2 : 0 ≤ Real.log (‖z‖ ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
      linarith [le_max_left C₀ (Real.log (1 + R ^ 2) + C₁)]
    · refine (hC₁ z).trans (le_trans ?_ (le_max_right _ _))
      gcongr

/-- **The smooth minorants up to the boundary** (review `rv20_edge_B`, R2): the minorants of
`CS.exists_isSmoothMinorant` on the sets `{z | closedBall z (2 / n) ⊆ S}`, with constants `c`, `B`
independent of `n`, for a compact set `S` of the predroplet on which `ΔQ > 0`. -/
theorem exists_isSmoothMinorant_closedBall (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {S : Set ℂ} (hS : IsCompact S) (hSQ : S ⊆ predroplet Q) (hpos : ∀ z ∈ S, 0 < qLap Q z) :
    ∃ c B : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ Φ, IsSmoothMinorant Q {z | closedBall z (2 / n) ⊆ S} c B n Φ ∧
        ∀ z, obstacle Q z ≤ Φ z := by
  have hQc := hQ.continuous
  have hQg := log_sub_le_of_growth hg
  have hfb := locBdd_obstacle hQc hg
  have hle : ∀ z, obstacle Q z ≤ Q z := obstacle_le hQc hQg
  have hSM : ∀ x r, 0 < r → SubMean (obstacle Q) 0 x r := fun x r hr => by
    obtain ⟨K, hK⟩ := hfb.bound (‖x‖ + r)
    refine subMean_zero_of_isSubharmonicOn (isSubharmonicOn_obstacle hQc hQg)
      (upperSemicontinuous_obstacle hQc hQg) hr (K := K) fun y hy => hK y ?_
    have h1 : ‖y - x‖ ≤ r := by simpa [dist_eq_norm] using hy
    linarith [norm_le_norm_add_norm_sub' y x]
  -- the lower bound of the Laplacian on `S`
  have hcd : Continuous (ddbar Q) :=
    continuousOn_univ.1 (continuousOn_ddbar isOpen_univ hQ.contDiffOn)
  obtain ⟨c, hc, hcle⟩ := hS.exists_forall_le' hcd.continuousOn (a := 0) fun z hz => by
    have h1 := hpos z hz
    rw [qLap, laplacian_eq_four_mul_ddbar] at h1
    linarith
  -- the growth
  obtain ⟨C₁, hC₁⟩ := exists_obstacle_le_log hQc hg
  set D : ℝ := Real.log 3 + C₁
  have hfar : ∀ z t : ℂ, ‖t‖ ≤ 1 → obstacle Q (z - t) ≤ Real.log (1 + ‖z‖ ^ 2) + D :=
    fun z t ht => by
      have h1 : ‖z - t‖ ≤ ‖z‖ + 1 := (norm_sub_le _ _).trans (by linarith)
      have h2 : 1 + ‖z - t‖ ^ 2 ≤ 3 * (1 + ‖z‖ ^ 2) := by
        have : ‖z - t‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖z‖ - 1)]
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by norm_num) (by positivity)] at h3
      linarith [hC₁ (z - t)]
  obtain ⟨η, hη, R₀, hR₀⟩ := hg
  set E : ℝ := ((1 + η / 2) * Real.log 2 + D) * (2 / η) with hE
  set R : ℝ := max (max R₀ 1) (Real.exp E)
  have hRη : ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η / 2) * (Real.log (‖z‖ ^ 2) + Real.log 2) + D ≤ Q z := fun z hz => by
    have hz1 : 1 ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hz
    have h1 := hR₀ z (((le_max_left _ _).trans (le_max_left _ _)).trans hz)
    have h2 : E ≤ Real.log ‖z‖ :=
      (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hz)
    have h3 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1
    have h4 : E ≤ Real.log (‖z‖ ^ 2) := by rw [Real.log_pow]; push_cast; linarith
    have h5 : (1 + η / 2) * Real.log 2 + D ≤ η / 2 * Real.log (‖z‖ ^ 2) := by
      calc _ = η / 2 * E := by rw [hE]; field_simp
        _ ≤ _ := by gcongr
    linarith
  -- the Lipschitz constant
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    (hQ.continuous_fderiv two_ne_zero).continuousOn
  have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp; linarith))
  have hLip : ∀ z t : ℂ, ‖z‖ ≤ R → ‖t‖ ≤ 1 → Q (z - t) ≤ Q z + K * ‖t‖ := fun z t hz ht => by
    have h1 := (convex_closedBall (0 : ℂ) (R + 1)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := Q) (fun x _ => (hQ.differentiable two_ne_zero) x) hK
      (show z ∈ closedBall (0 : ℂ) (R + 1) by simpa using hz.trans (by linarith))
      (show z - t ∈ closedBall (0 : ℂ) (R + 1) by
        simpa using (norm_sub_le _ _).trans (add_le_add hz ht))
    rw [sub_sub_cancel_left, norm_neg] at h1
    have := (abs_le.1 h1).2
    linarith
  set B : ℝ := K + Real.log (1 + R ^ 2)
  have hlogR : 0 ≤ Real.log (1 + R ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg R])
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 / η)
  refine ⟨c, B, hc, max 1 n₁, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnη : 1 ≤ n * (η / 2) := by
    have h1 : 2 / η ≤ n := hn₁.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rw [div_le_iff₀ hη] at h1
    linarith
  set δ : ℝ := 1 / n with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hn0]; exact hn1'
  have hΦC := contDiff_radialMollify hδ0 hfb
  have hge : ∀ z, obstacle Q z ≤ radialMollify δ (obstacle Q) z := fun z =>
    le_radialMollify hδ0 hfb fun r hr => hSM z r hr
  have hgr : ∀ z, radialMollify δ (obstacle Q) z ≤ Real.log (1 + ‖z‖ ^ 2) + D := fun z =>
    radialMollify_le hδ0 hfb fun t ht => hfar z t (ht.trans hδ1)
  refine ⟨radialMollify δ (obstacle Q),
    ⟨hΦC, fun z => ?_, fun z hz => ?_, fun z hz => ?_, fun z => ?_,
    ⟨D, hgr⟩⟩, hge⟩
  · refine le_ddbar_of_subMean hΦC ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact subMean_radialMollify hδ0 hfb fun t _ => hSM _ r hr
  · refine le_ddbar_of_subMean hΦC ?_
    filter_upwards [Ioo_mem_nhdsGT hδ0] with r hr
    refine subMean_radialMollify hδ0 hfb fun t ht => ?_
    have hmem : ∀ y : ℂ, ‖y‖ < r → z - t + y ∈ S := fun y hy => by
      refine hz ?_
      rw [mem_closedBall, dist_eq_norm, show z - t + y - z = y - t by ring]
      have h1 := hr.2
      have h2 : (2 : ℝ) / n = δ + δ := by rw [hδ]; ring
      exact (norm_sub_le _ _).trans (by linarith)
    have hcoin : ∀ y : ℂ, ‖y‖ < r → obstacle Q (z - t + y) = Q (z - t + y) := fun y hy =>
      hSQ (hmem y hy)
    have h1 : SubMean Q c (z - t) r := subMean_of_le_ddbar hQ fun y hy =>
      hcle y (by
        have := hmem (y - (z - t)) (by simpa [dist_eq_norm] using hy)
        rwa [add_sub_cancel] at this)
    rw [SubMean] at h1 ⊢
    rw [setIntegral_congr_fun measurableSet_ball (g := fun y =>
      Q (z - t + y) - Q (z - t) - c * ‖y‖ ^ 2) fun y hy => ?_]
    · exact h1
    · have h2 := hcoin y (by simpa using hy)
      have h3 := hcoin 0 (by simpa using hr.1)
      rw [add_zero] at h3
      simp only [h2, h3]
  · have h1 : obstacle Q z = Q z :=
      hSQ (hz (mem_closedBall_self (by positivity)))
    have h2 := hge z
    rw [h1] at h2
    have h3 : n * Q z ≤ n * radialMollify δ (obstacle Q) z := by gcongr
    linarith
  · rcases le_or_gt ‖z‖ R with hz | hz
    · have h1 : radialMollify δ (obstacle Q) z ≤ Q z + K * δ := radialMollify_le hδ0 hfb fun t ht =>
        (hle _).trans ((hLip z t hz (ht.trans hδ1)).trans (by gcongr))
      have h2 : n * radialMollify δ (obstacle Q) z ≤ n * (Q z + K * δ) := by gcongr
      have h3 : n * (Q z + K * δ) = n * Q z + K := by rw [hδ]; field_simp
      have h4 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log (1 + R ^ 2) := by gcongr
      linarith
    · have hz1 : 1 ≤ ‖z‖ := hR1.trans hz.le
      have h1 := hRη z hz.le
      have h2 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log (‖z‖ ^ 2) + Real.log 2 := by
        have := log_add_one_le_log_two_add (one_le_pow₀ hz1 (n := 2))
        rw [add_comm (‖z‖ ^ 2)] at this
        linarith
      have h0 : 0 ≤ Real.log (1 + ‖z‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
      have h3 : n * radialMollify δ (obstacle Q) z ≤ n * (Real.log (1 + ‖z‖ ^ 2) + D) := by
        gcongr; exact hgr z
      have h4 : Real.log (1 + ‖z‖ ^ 2) ≤ n * (η / 2) * Real.log (1 + ‖z‖ ^ 2) :=
        le_mul_of_one_le_left h0 hnη
      have h5 : n * ((1 + η / 2) * Real.log (1 + ‖z‖ ^ 2) + D) ≤ n * Q z := by
        have : (1 + η / 2) * Real.log (1 + ‖z‖ ^ 2) ≤
            (1 + η / 2) * (Real.log (‖z‖ ^ 2) + Real.log 2) := by gcongr
        gcongr
        linarith
      linarith

/-- **The smooth minorants** (blueprint M18, 2.1). -/
theorem exists_isSmoothMinorant (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {U L : Set ℂ} (hU : IsOpen U) (hUQ : U ⊆ predroplet Q) (hpos : ∀ z ∈ U, 0 < qLap Q z)
    (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ c B : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ Φ, IsSmoothMinorant Q L c B n Φ ∧
      ∀ z, obstacle Q z ≤ Φ z := by
  obtain ⟨δ₀, hδ₀, hthick⟩ := hL.exists_cthickening_subset_open hU hLU
  obtain ⟨c, B, hc, n₀, h⟩ := exists_isSmoothMinorant_closedBall hQ hg
    (hL.cthickening (r := δ₀)) (hthick.trans hUQ) (fun z hz => hpos z (hthick hz))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 / δ₀)
  refine ⟨c, B, hc, max (max n₀ n₁) 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  have h2n : 2 / (n : ℝ) ≤ δ₀ := (div_le_comm₀ hδ₀ hn0).1
    (hn₁.trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)))
  have hsub : L ⊆ {z | closedBall z (2 / n) ⊆ cthickening δ₀ L} := fun z hz =>
    (closedBall_subset_closedBall h2n).trans (closedBall_subset_cthickening hz δ₀)
  obtain ⟨Φ, hΦ, hge⟩ := h n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  exact ⟨Φ, ⟨hΦ.contDiff, hΦ.ddbar_nonneg, fun z hz => hΦ.le_ddbar z (hsub hz),
    fun z hz => hΦ.low z (hsub hz), hΦ.up, hΦ.growth⟩, hge⟩

end CS
