/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Indicator

/-!
# Inner cones at the boundary of a set with `C²` boundary

`blueprint/M20_ExteriorChart.md`, E7. If `∂S` is a `C²` curve (`CS.IsEdgeParam`), `a ∈ ∂S` and
`κ > 0`, then near `a` the cone `Re ((z - a) conj ν(a)) < -κ |z - a|` is contained in `S`
(`CS.IsEdgeParam.eventually_mem_of_re_lt`).
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate

namespace CS

variable {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

/-- The outward normal is a unit vector at the points of `∂S`. -/
theorem IsEdgeParam.norm_normal_of_mem (h : IsEdgeParam S ν γ L) {a : ℂ} (ha : a ∈ frontier S) :
    ‖ν a‖ = 1 := by
  obtain ⟨s, rfl⟩ : a ∈ range γ := h.range_eq ▸ ha
  exact h.norm_normal s

/-- **Cones** (M20, E7): near `a ∈ ∂S`, the points `z` with
`Re ((z - a) conj ν(a)) < -κ |z - a|`, `κ > 0`, are in `S`. -/
theorem IsEdgeParam.eventually_mem_of_re_lt (h : IsEdgeParam S ν γ L) {a : ℂ}
    (ha : a ∈ frontier S) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ z in 𝓝 a, ((z - a) * conj (ν a)).re < -κ * ‖z - a‖ → z ∈ S := by
  obtain ⟨s, rfl⟩ : a ∈ range γ := h.range_eq ▸ ha
  obtain ⟨K, hK0, -, hK⟩ := h.exists_deriv2_bound
  obtain ⟨c, hc, hch⟩ := h.exists_chord_ge
  obtain ⟨r, hr, hside⟩ := h.side
  set C : ℝ := K * (2 / c) ^ 2 + K * (2 / c) with hC
  have hlim : Tendsto (fun z => ‖z - γ s‖) (𝓝 (γ s)) (𝓝 0) := by
    have : Continuous fun z => ‖z - γ s‖ := by fun_prop
    simpa using this.tendsto (γ s)
  have h1 : ∀ᶠ z in 𝓝 (γ s), C * ‖z - γ s‖ < κ :=
    (show Tendsto (fun z => C * ‖z - γ s‖) (𝓝 (γ s)) (𝓝 0) by
      simpa using hlim.const_mul C).eventually_lt_const hκ
  have h2 : ∀ᶠ z in 𝓝 (γ s), ‖z - γ s‖ + C * ‖z - γ s‖ ^ 2 < r :=
    (show Tendsto (fun z => ‖z - γ s‖ + C * ‖z - γ s‖ ^ 2) (𝓝 (γ s)) (𝓝 0) by
      simpa using hlim.add ((hlim.pow 2).const_mul C)).eventually_lt_const hr
  filter_upwards [h1, h2] with z h1 h2 hz
  have hν : ν (γ s) * conj (ν (γ s)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, h.norm_normal]; simp
  set η : ℂ := (z - γ s) * conj (ν (γ s)) with hη
  have hηn : ‖η‖ = ‖z - γ s‖ := by rw [hη, norm_mul, norm_conj, h.norm_normal, mul_one]
  have hzη : z = γ s + ν (γ s) * (η * (1 : ℝ)) := by
    rw [hη]; push_cast; linear_combination (γ s - z) * hν
  obtain ⟨σ, ρ, hw, hσ⟩ := Edge.exists_coord_near h hch s η zero_le_one
  have hb := Edge.abs_coord_sub_le h hK zero_le_one hw
  rw [mul_one, mul_one, hηn] at hb
  rw [mul_one, hηn] at hσ
  set t := ‖z - γ s‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have hσ' : |s - σ| ≤ 2 / c * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]; exact hσ
  have hb' : |ρ - η.re| ≤ C * t ^ 2 := by
    refine hb.trans ?_
    have e1 : (s - σ) ^ 2 ≤ (2 / c * t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ' 2
    have e2 : K * |s - σ| * t ≤ K * (2 / c * t) * t := by gcongr
    have e3 := mul_le_mul_of_nonneg_left e1 hK0.le
    rw [hC]; linarith
  have hηt : |η.re| ≤ t := hηn ▸ abs_re_le_norm η
  have hρr : |ρ| < r := by
    have : |ρ| ≤ |ρ - η.re| + |η.re| := by simpa using abs_add_le (ρ - η.re) η.re
    linarith
  have hρ0 : ρ ≤ 0 := by
    have e1 := (abs_le.1 hb').2
    have e2 : C * t ^ 2 ≤ κ * t := by nlinarith
    linarith
  rw [hzη, hw]
  exact (hside σ ρ hρr).2 hρ0

end CS
