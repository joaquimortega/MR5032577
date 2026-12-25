/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Complexify
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Real analytic functions on the unit circle as real parts of holomorphic functions

Blueprint: `blueprint/M19_EdgeKernel.md`, 2.1. A real function `f`, real analytic near the unit
circle, is `ζ ↦ Re F(1/ζ)` on the circle with `F` holomorphic on a disc of radius `> 1`. The
polarization gives a holomorphic function near the circle which is `f` on it, and Cauchy's formula
on an annulus writes it as `F₊(ζ) + F₋(ζ)`; then `F(s) = F₋(1/s) + conj F₊(conj s)`.
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate Real

namespace CS
namespace Edge

/-- **Cauchy's formula on an annulus** centred at `0`. -/
theorem circleIntegral_sub_circleIntegral_eq {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) {w : ℂ}
    (hf : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ f z) (hrw : r < ‖w‖) (hwR : ‖w‖ < R) :
    (∮ z in C(0, R), (z - w)⁻¹ * f z) - (∮ z in C(0, r), (z - w)⁻¹ * f z) = 2 * π * I * f w := by
  have hR : 0 < R := hr.trans (hrw.trans hwR)
  have hfw := hf w hrw.le hwR.le
  have hdc : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → ContinuousAt (dslope f w) z := fun z h1 h2 => by
    rcases eq_or_ne z w with rfl | hz
    · exact continuousAt_dslope_same.2 hfw
    · exact (continuousAt_dslope_of_ne hz).2 (hf z h1 h2).continuousAt
  have key := circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0) hr
    (hrw.trans hwR).le (f := dslope f w) (countable_singleton w)
    (fun z hz => (hdc z (by simpa using hz.2) (by simpa using hz.1)).continuousWithinAt)
    (fun z hz => (differentiableAt_dslope_of_ne hz.2).2
      (hf z (by simpa using hz.1.2 : r < ‖z‖).le (by simpa using hz.1.1 : ‖z‖ < R).le))
  -- the integral of `dslope f w` over a circle which does not contain `w`
  have hsplit : ∀ ρ : ℝ, 0 < ρ → r ≤ ρ → ρ ≤ R → ‖w‖ ≠ ρ → (∮ z in C(0, ρ), dslope f w z) =
      (∮ z in C(0, ρ), (z - w)⁻¹ * f z) - (∮ z in C(0, ρ), (z - w)⁻¹) * f w := by
    intro ρ hρ h1 h2 hwρ
    have hne : ∀ z ∈ sphere (0 : ℂ) ρ, z - w ≠ 0 := fun z hz h => hwρ (by
      rw [← sub_eq_zero.1 h]; simpa using hz)
    have hci : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (sphere 0 ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hcf : ContinuousOn f (sphere 0 ρ) := fun z hz => by
      have hz' : ‖z‖ = ρ := by simpa using hz
      exact (hf z (hz' ▸ h1) (hz' ▸ h2)).continuousAt.continuousWithinAt
    have h3 : (∮ z in C(0, ρ), dslope f w z) =
        ∮ z in C(0, ρ), ((z - w)⁻¹ * f z - (z - w)⁻¹ * f w) := by
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      rw [dslope_of_ne _ (sub_ne_zero.1 (hne z hz)), slope_def_field, div_eq_inv_mul, mul_sub]
    rw [h3, circleIntegral.integral_sub (f := fun z => (z - w)⁻¹ * f z)
      (g := fun z => (z - w)⁻¹ * f w) ((hci.mul hcf).circleIntegrable hρ.le)
      ((hci.mul continuousOn_const).circleIntegrable hρ.le)]
    congr 1
    have := circleIntegral.integral_smul_const (fun z : ℂ => (z - w)⁻¹) (f w) 0 ρ
    simpa only [smul_eq_mul] using this
  rw [hsplit R hR (hrw.trans hwR).le le_rfl hwR.ne, hsplit r hr le_rfl (hrw.trans hwR).le hrw.ne',
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hwR)] at key
  have h0 : (∮ z in C(0, r), (z - w)⁻¹) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (fun z hz => ?_) (fun z hz => ?_)
    · have : z - w ≠ 0 := fun h => by
        rw [sub_eq_zero.1 h] at hz
        exact absurd (by simpa using hz) (not_le.2 hrw)
      exact ((continuousAt_id.sub continuousAt_const).inv₀ this).continuousWithinAt
    · have : z - w ≠ 0 := fun h => by
        rw [sub_eq_zero.1 h] at hz
        exact absurd (by simpa using hz.1 : ‖w‖ < r) (not_lt.2 hrw.le)
      exact (differentiableAt_id.sub_const w).inv this
  rw [h0, zero_mul, sub_zero] at key
  linear_combination key

/-- A real analytic function near the unit circle extends from the circle to a holomorphic function
on an annulus. -/
theorem exists_holomorphic_annulus {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (sphere 0 1)) :
    ∃ R : ℝ, 1 < R ∧ ∃ g : ℂ → ℂ, (∀ z, R⁻¹ ≤ ‖z‖ → ‖z‖ ≤ R → AnalyticAt ℂ g z) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ = f ζ := by
  obtain ⟨ε, hε, V, hV, H, hH, hHV⟩ := exists_polarization (isOpen_analyticAt ℝ f)
    (fun z hz => hz) (isCompact_sphere (0 : ℂ) 1) (fun z hz => hf z hz)
  have hdiag : ∀ ζ ∈ sphere (0 : ℂ) 1, (ζ, ζ⁻¹) ∈ V ∧ H (ζ, ζ⁻¹) = f ζ := fun ζ hζ => by
    have h := hHV ζ hζ ζ (by simpa using hε)
    rw [← inv_eq_conj (by simpa using hζ)] at h
    exact h.2
  set A : Set ℂ := {z | z ≠ 0 ∧ (z, z⁻¹) ∈ V}
  have hAo : IsOpen A := by
    have hc : ContinuousOn (fun z : ℂ => (z, z⁻¹)) {z | z ≠ 0} :=
      continuousOn_id.prodMk (continuousOn_id.inv₀ fun z hz => hz)
    exact hc.isOpen_inter_preimage isOpen_ne hV
  have hSA : sphere (0 : ℂ) 1 ⊆ A := fun ζ hζ =>
    ⟨fun h => by simp [h] at hζ, (hdiag ζ hζ).1⟩
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hAo hSA
  have hmem : ∀ z : ℂ, z ≠ 0 → |‖z‖ - 1| < δ → z ∈ A := fun z hz h => by
    refine hδA (mem_thickening_iff.2 ⟨z / ‖z‖, by simp [hz], ?_⟩)
    have hz' : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    have : z - z / ‖z‖ = (z / ‖z‖) * ((‖z‖ - 1 : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [dist_eq_norm, this, norm_mul, norm_div, norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hz), one_mul, norm_real]
    exact h
  refine ⟨1 + min δ 1 / 2, by have := lt_min hδ one_pos; linarith, fun z => H (z, z⁻¹),
    fun z h1 h2 => ?_, fun ζ hζ => (hdiag ζ hζ).2⟩
  set t := min δ 1 / 2 with ht
  have ht0 : 0 < t := by have := lt_min hδ one_pos; positivity
  have htδ : t < δ := by have := min_le_left δ 1; have := lt_min hδ one_pos; rw [ht]; linarith
  have hz1 : 1 - t ≤ ‖z‖ := by
    refine le_trans ?_ h1
    rw [le_inv_comm₀ (by have := min_le_right δ 1; rw [ht]; linarith) (by positivity),
      ← one_div, le_div_iff₀ (by have := min_le_right δ 1; rw [ht]; linarith)]
    nlinarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h1
    exact absurd (inv_pos.2 (by positivity : 0 < 1 + t)) (not_lt.2 h1)
  have hzA := hmem z hz0 (by rw [abs_lt]; constructor <;> linarith)
  exact (hH _ hzA.2).comp₂ analyticAt_id (analyticAt_id.inv hz0)

/-- The Cauchy integral over a circle is holomorphic inside it. -/
theorem differentiableOn_circleIntegral_sub_inv {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ z, ‖z‖ = R → AnalyticAt ℂ g z) :
    DifferentiableOn ℂ (fun s => ∮ z in C(0, R), (z - s)⁻¹ * g z) (ball 0 R) := by
  refine AnalyticOnNhd.differentiableOn (TauCeti.analyticOnNhd_circleIntegral
    (f := fun p : ℂ × ℂ => (p.2 - p.1)⁻¹ * g p.2) ?_)
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  rw [abs_of_pos hR] at hz
  have hz' : ‖z‖ = R := by simpa using hz
  have hs' : ‖s‖ < R := by simpa using hs
  have hne : z - s ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hz'
    exact hs'.ne hz'
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 - p.1) (s, z) := analyticAt_snd.sub analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => g p.2) (s, z) := (hg z hz').comp analyticAt_snd
  exact (h1.fun_inv hne).fun_mul h2

/-- The exterior Cauchy integral in the variable `s = 1/w` is holomorphic at `s = 0`. -/
theorem differentiableOn_circleIntegral_inv {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ z, ‖z‖ = R⁻¹ → AnalyticAt ℂ g z) :
    DifferentiableOn ℂ (fun s => ∮ z in C(0, R⁻¹), s * (1 - s * z)⁻¹ * g z) (ball 0 R) := by
  refine AnalyticOnNhd.differentiableOn (TauCeti.analyticOnNhd_circleIntegral
    (f := fun p : ℂ × ℂ => p.1 * (1 - p.1 * p.2)⁻¹ * g p.2) ?_)
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  rw [abs_of_pos (inv_pos.2 hR)] at hz
  have hz' : ‖z‖ = R⁻¹ := by simpa using hz
  have hs' : ‖s‖ < R := by simpa using hs
  have hne : 1 - s * z ≠ 0 := fun h => by
    have h1 : ‖s * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, hz', ← div_eq_mul_inv, div_eq_one_iff_eq hR.ne'] at h1
    exact hs'.ne h1
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => 1 - p.1 * p.2) (s, z) :=
    analyticAt_const.fun_sub (analyticAt_fst.fun_mul analyticAt_snd)
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => g p.2) (s, z) := (hg z hz').comp analyticAt_snd
  exact (analyticAt_fst.fun_mul (h1.fun_inv hne)).fun_mul h2

/-- **A real analytic function on the unit circle is `Re F(1/ζ)`** (M19, 2.1), with `F` holomorphic
on a disc of radius larger than `1`. -/
theorem exists_differentiableOn_re_inv_eq {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (sphere 0 1)) :
    ∃ R : ℝ, 1 < R ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 R) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (F ζ⁻¹).re = f ζ := by
  obtain ⟨R, hR, g, hg, hgf⟩ := exists_holomorphic_annulus hf
  have hR0 : 0 < R := one_pos.trans hR
  have hRi : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hRi0 : 0 < R⁻¹ := inv_pos.2 hR0
  set P : ℂ → ℂ := fun s => ∮ z in C(0, R), (z - s)⁻¹ * g z
  set N : ℂ → ℂ := fun s => ∮ z in C(0, R⁻¹), s * (1 - s * z)⁻¹ * g z with hN
  have hPd : DifferentiableOn ℂ P (ball 0 R) :=
    differentiableOn_circleIntegral_sub_inv hR0 fun z hz => hg z (by linarith) hz.le
  have hNd : DifferentiableOn ℂ N (ball 0 R) :=
    differentiableOn_circleIntegral_inv hR0 fun z hz => hg z hz.ge (by linarith)
  have hPc : DifferentiableOn ℂ (fun s => conj ((2 * π * I)⁻¹ * P (conj s))) (ball 0 R) := by
    intro s hs
    have hs' : conj s ∈ ball (0 : ℂ) R := by simpa using hs
    have h1 := ((hPd.differentiableAt (isOpen_ball.mem_nhds hs')).const_mul (2 * π * I)⁻¹)
    exact (differentiableAt_conj_conj_iff.2 h1).differentiableWithinAt
  refine ⟨R, hR, fun s => (2 * π * I)⁻¹ * N s + conj ((2 * π * I)⁻¹ * P (conj s)),
    (hNd.const_mul _).add hPc, fun ζ hζ => ?_⟩
  have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ1
  have hcz : conj ζ⁻¹ = ζ := by rw [inv_eq_conj hζ1, conj_conj]
  have hNz : N ζ⁻¹ = -∮ z in C(0, R⁻¹), (z - ζ)⁻¹ * g z := by
    rw [hN, neg_eq_neg_one_mul, ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hRi0.le fun z hz => ?_
    have hz' : ‖z‖ = R⁻¹ := by simpa using hz
    have h1 : z - ζ ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h, hζ1] at hz'
      linarith
    have h2 : 1 - ζ⁻¹ * z = -(z - ζ) * ζ⁻¹ := by field_simp; ring
    rw [h2]
    field_simp
  have hC := circleIntegral_sub_circleIntegral_eq hRi0 (w := ζ)
    (fun z h1 h2 => (hg z h1 h2).differentiableAt) (by rw [hζ1]; exact hRi) (by rw [hζ1]; exact hR)
  simp only [add_re, conj_re, hcz, hNz]
  rw [← add_re, ← mul_add, neg_add_eq_sub, hC, hgf ζ hζ, inv_mul_cancel_left₀ (by
    simp [Real.pi_ne_zero, I_ne_zero]), ofReal_re]

end Edge
end CS
