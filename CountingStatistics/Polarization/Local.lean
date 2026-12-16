/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Polarization.Symmetry

/-!
# Uniform bounds for a polarization near a compact set

Given a polarization `Q₂` of `Q`, analytic on an open set `V` containing the points `(z, z̄)` with
`z` close to a compact set `L` on which `ΔQ > 0`, this file produces one radius `ρ` and constants
`a₀, a₁, Λ, C₁` such that, for `w ∈ L` and `|z - w| ≤ ρ`:
`a₀ ≤ ΔQ(w) ≤ a₁`, `B₀(w, w̄) = ΔQ(w)`, `|B₀(z, w̄) - ΔQ(w)| ≤ Λ |z - w|`, `|B₁(z, w̄)| ≤ C₁`
and `|Re Q₂(z, w̄) - Q(z)/2 - Q(w)/2 + ΔQ(w)|z - w|²/2| ≤ Λ |z - w|³`
(`CS.PolarizationBounds`, `CS.exists_polarizationBounds`).

Blueprint: `blueprint/M04a_Polarization.md`, §§ 3.8–3.11.
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate

namespace CS

/-- Uniform bounds, on the `ρ`-neighbourhood of a compact set `L`, for a polarization `Q₂` of
`Q` (the consequences of analyticity used in (16) and (21)). -/
structure PolarizationBounds (Q : ℂ → ℝ) (Q₂ : ℂ × ℂ → ℂ) (L : Set ℂ) where
  /-- The radius. -/
  ρ : ℝ
  /-- A lower bound of `ΔQ` on `L`. -/
  a₀ : ℝ
  /-- An upper bound of `ΔQ` on `L`. -/
  a₁ : ℝ
  /-- The Lipschitz constant of `B₀` (and the constant of the cubic error of the exponent). -/
  Λ : ℝ
  /-- A bound of `B₁`. -/
  C₁ : ℝ
  /-- The radius is positive. -/
  ρ_pos : 0 < ρ
  /-- The lower bound of `ΔQ` is positive. -/
  a₀_pos : 0 < a₀
  /-- The Lipschitz constant is nonnegative. -/
  Λ_nonneg : 0 ≤ Λ
  /-- The bound of `B₁` is nonnegative. -/
  C₁_nonneg : 0 ≤ C₁
  /-- `a₀ ≤ ΔQ` on `L`. -/
  qLap_ge : ∀ w ∈ L, a₀ ≤ qLap Q w
  /-- `ΔQ ≤ a₁` on `L`. -/
  qLap_le : ∀ w ∈ L, qLap Q w ≤ a₁
  /-- `Q₂(w, w̄) = Q(w)` on `L`. -/
  diag : ∀ w ∈ L, Q₂ (w, conj w) = Q w
  /-- `B₀(w, w̄) = ΔQ(w)` on `L`. -/
  polB0_diag : ∀ w ∈ L, polB0 Q₂ w (conj w) = qLap Q w
  /-- `|B₀(z, w̄) - ΔQ(w)| ≤ Λ |z - w|`. -/
  norm_polB0_sub : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ ρ →
    ‖polB0 Q₂ z (conj w) - qLap Q w‖ ≤ Λ * ‖z - w‖
  /-- `|B₁(z, w̄)| ≤ C₁`. -/
  norm_polB1_le : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ ρ → ‖polB1 Q₂ z (conj w)‖ ≤ C₁
  /-- `|Re (Q₂(z, w̄) - Q(z)/2 - Q(w)/2) + ΔQ(w)|z - w|²/2| ≤ Λ |z - w|³`. -/
  abs_re_exponent_le : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ ρ →
    |(Q₂ (z, conj w)).re - Q z / 2 - Q w / 2 + qLap Q w * ‖z - w‖ ^ 2 / 2| ≤ Λ * ‖z - w‖ ^ 3

/-- A compact set of points `(w, w̄)` inside an open set `W` has a uniform closed polydisc
neighbourhood inside a compact subset of `W`. -/
theorem exists_uniform_closedBall {W : Set (ℂ × ℂ)} (hW : IsOpen W) {L : Set ℂ}
    (hL : IsCompact L) (hLW : ∀ w ∈ L, (w, conj w) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K₁ : Set (ℂ × ℂ), IsCompact K₁ ∧ K₁ ⊆ W ∧
      ∀ w ∈ L, closedBall (w, conj w) δ ⊆ K₁ := by
  have hD : IsCompact (antiDiag '' L) := hL.image antiDiag.continuous
  have hDW : antiDiag '' L ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact hLW w hw
  obtain ⟨δ, hδ, hδW⟩ := hD.exists_cthickening_subset_open hW hDW
  refine ⟨δ, hδ, cthickening δ (antiDiag '' L), hD.cthickening, hδW, fun w hw q hq => ?_⟩
  exact mem_cthickening_of_dist_le q (w, conj w) δ _ ⟨w, hw, rfl⟩ (mem_closedBall.1 hq)

/-- A continuous function that is positive on a compact set has a positive lower bound there. -/
theorem exists_pos_forall_le_of_isCompact {f : ℂ → ℝ} {L : Set ℂ} (hL : IsCompact L)
    (hf : ContinuousOn f L) (hpos : ∀ w ∈ L, 0 < f w) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ w ∈ L, a₀ ≤ f w := by
  rcases L.eq_empty_or_nonempty with hLe | hLne
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    rw [hLe] at hw
    exact absurd hw (notMem_empty w)
  · obtain ⟨w₀, hw₀, hmin⟩ := hL.exists_isMinOn hLne hf
    exact ⟨f w₀, hpos w₀ hw₀, fun w hw => isMinOn_iff.1 hmin w hw⟩

/-- Mean value inequality for `B₀` on a closed polydisc on which `F` is analytic. -/
theorem norm_polB0_sub_le {F : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hF : AnalyticOnNhd ℂ F V) {p : ℂ × ℂ} {δ Λ : ℝ} (hsub : closedBall p δ ⊆ V)
    (hbound : ∀ q ∈ closedBall p δ,
      ‖fderiv ℂ (fun q : ℂ × ℂ => polB0 F q.1 q.2) q‖ ≤ Λ)
    {q : ℂ × ℂ} (hq : q ∈ closedBall p δ) :
    ‖polB0 F q.1 q.2 - polB0 F p.1 p.2‖ ≤ Λ * dist q p := by
  have hδ : 0 ≤ δ := dist_nonneg.trans (mem_closedBall.1 hq)
  have h := (convex_closedBall p δ).norm_image_sub_le_of_norm_fderiv_le
    (f := fun q : ℂ × ℂ => polB0 F q.1 q.2)
    (fun x hx => (analyticOnNhd_polB0 hV hF x (hsub hx)).differentiableAt) hbound
    (mem_closedBall_self hδ) hq
  rwa [dist_eq_norm]

/-- **Uniform bounds for the polarization** (construction of `PolarizationBounds`). The
hypotheses are those provided by `KernelEstimates.firstOrder` and `BulkPotential.qLap_pos`. -/
theorem exists_polarizationBounds {Q : ℂ → ℝ} {L : Set ℂ} (hL : IsCompact L)
    (hpos : ∀ w ∈ L, 0 < qLap Q w) {ε : ℝ} (hε : 0 < ε) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {Q₂ : ℂ × ℂ → ℂ} (hQ₂ : AnalyticOnNhd ℂ Q₂ V)
    (hdiag : ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε → (z, conj z) ∈ V ∧ Q₂ (z, conj z) = Q z) :
    ∃ B : PolarizationBounds Q Q₂ L, B.ρ < ε := by
  have hmemV : ∀ w ∈ L, (w, conj w) ∈ V := fun w hw => (hdiag w hw w (by simpa using hε)).1
  -- `B₀ = ΔQ` on the diagonal
  have hB0 : ∀ w ∈ L, polB0 Q₂ w (conj w) = qLap Q w := by
    intro w hw
    refine polB0_antiDiag_eq_qLap (hQ₂ _ (hmemV w hw)) ?_
    filter_upwards [ball_mem_nhds w hε] with z hz
    exact (hdiag w hw z (by rwa [mem_ball, dist_eq_norm] at hz)).2
  -- the open set where `log B₀` is analytic, and a uniform polydisc radius `δ`
  have hP₀ : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => polB0 Q₂ q.1 q.2) V := analyticOnNhd_polB0 hV hQ₂
  have hLW : ∀ w ∈ L, (w, conj w) ∈ {q ∈ V | polB0 Q₂ q.1 q.2 ∈ slitPlane} := fun w hw =>
    ⟨hmemV w hw, by rw [mem_ofPred_eq, hB0 w hw]; exact ofReal_mem_slitPlane.2 (hpos w hw)⟩
  obtain ⟨δ, hδ, K₁, hK₁, hK₁W, hball⟩ :=
    exists_uniform_closedBall (isOpen_polB0_mem_slitPlane hV hQ₂) hL hLW
  have hK₁V : K₁ ⊆ V := fun q hq => (hK₁W hq).1
  -- bounds on the compact set `K₁`
  obtain ⟨Λ', hΛ'⟩ := hK₁.exists_bound_of_continuousOn (hP₀.fderiv.continuousOn.mono hK₁V)
  obtain ⟨C₁', hC₁'⟩ := hK₁.exists_bound_of_continuousOn
    ((analyticOnNhd_polB1 hV hQ₂).continuousOn.mono hK₁W)
  obtain ⟨A, hA⟩ := hK₁.exists_bound_of_continuousOn (hP₀.continuousOn.mono hK₁V)
  -- a positive lower bound of `ΔQ` on `L`
  have hcont : ContinuousOn (fun w => (polB0 Q₂ w (conj w)).re) L :=
    continuous_re.comp_continuousOn
      (hP₀.continuousOn.comp (f := antiDiag) antiDiag.continuous.continuousOn hmemV)
  obtain ⟨a₀, ha₀, ha₀L⟩ := exists_pos_forall_le_of_isCompact hL hcont fun w hw => by
    rw [hB0 w hw, ofReal_re]
    exact hpos w hw
  -- the Lipschitz bound of `B₀` on the polydiscs
  have hlipq : ∀ w ∈ L, ∀ q ∈ closedBall (w, conj w) δ,
      ‖polB0 Q₂ q.1 q.2 - qLap Q w‖ ≤ max Λ' 0 * dist q (w, conj w) := by
    intro w hw q hq
    rw [← hB0 w hw]
    exact norm_polB0_sub_le hV hQ₂ ((hball w hw).trans hK₁V)
      (fun x hx => (hΛ' x (hball w hw hx)).trans (le_max_left _ _)) hq
  have hdist : ∀ w h k : ℂ, dist (w + h, conj w + k) (w, conj w) = max ‖h‖ ‖k‖ := by
    intro w h k
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left]
  have hzw : ∀ w z : ℂ, (z, conj w) = (w + (z - w), conj w + 0) := by
    intro w z
    rw [add_sub_cancel, add_zero]
  refine ⟨⟨min (δ / 2) (ε / 2), a₀, A, max Λ' 0, max C₁' 0, lt_min (half_pos hδ) (half_pos hε),
    ha₀, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, hB0, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    have h := ha₀L w hw
    rwa [hB0 w hw, ofReal_re] at h
  · intro w hw
    have h := hA _ (hball w hw (mem_closedBall_self hδ.le))
    simp only [hB0 w hw, norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  · intro w hw
    exact (hdiag w hw w (by simpa using hε)).2
  · intro w hw z hz
    have hq : (z, conj w) ∈ closedBall (w, conj w) δ := by
      rw [mem_closedBall, hzw w z, hdist, norm_zero, max_eq_left (norm_nonneg _)]
      exact hz.trans ((min_le_left _ _).trans (half_le_self hδ.le))
    have h := hlipq w hw _ hq
    rwa [hzw w z, hdist, norm_zero, max_eq_left (norm_nonneg _), ← hzw w z] at h
  · intro w hw z hz
    have hq : (z, conj w) ∈ closedBall (w, conj w) δ := by
      rw [mem_closedBall, hzw w z, hdist, norm_zero, max_eq_left (norm_nonneg _)]
      exact hz.trans ((min_le_left _ _).trans (half_le_self hδ.le))
    exact (hC₁' _ (hball w hw hq)).trans (le_max_left _ _)
  · intro w hw z hz
    have hr : ‖z - w‖ < min δ ε :=
      hz.trans_lt (min_lt_min (half_lt_self hδ) (half_lt_self hε))
    refine abs_re_exponent_le (r := min δ ε) (le_max_right _ _) (fun q hq => ?_)
      (fun z' hz' => (hdiag w hw z' (hz'.trans_le (min_le_right _ _))).2) (fun h k hh hk => ?_)
      (hB0 w hw) hr
    · exact hQ₂ q (hK₁V (hball w hw (closedBall_subset_closedBall (min_le_left _ _) hq)))
    · have hq : (w + h, conj w + k) ∈ closedBall (w, conj w) δ := by
        rw [mem_closedBall, hdist]
        exact max_le (hh.trans (min_le_left _ _)) (hk.trans (min_le_left _ _))
      have h1 := hlipq w hw _ hq
      rw [hdist, ← hB0 w hw] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · exact (min_le_right _ _).trans_lt (half_lt_self hε)

end CS
