/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import CountingStatistics.EdgeTheorem.Tube

/-!
# The microscopic dilation in the affine coordinate at a boundary point

`blueprint/M19_EdgeKernel.md`, §8.4; `reviews/rv20_edge_B.md`, §2, "Indicator". For `z₀ ∈ ∂S` and
`η ∈ ℂ`, the point `z₀ + ν(z₀) η / √(n ΔQ(z₀))` belongs to `A_n(δ_n)`, `δ_n → δ₀`, for large `n`
exactly when `Re η < δ₀/√2`, if `Re η ≠ δ₀/√2`
(`CS.Edge.eventually_edgePointC_mem_edgeDilation_iff`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
namespace Edge

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

/-- Tubular coordinates of `γ s + ν(γ s) η h` near `γ s`: the foot is `O(h)`-close to `γ s`. -/
theorem exists_coord_near (hγ : IsEdgeParam S ν γ L) {c : ℝ}
    (hch : ∀ s s' : ℝ, |s - s'| ≤ L / 2 → c * |s - s'| ≤ ‖γ s - γ s'‖) (s : ℝ) (η : ℂ) {h : ℝ}
    (hh : 0 ≤ h) :
    ∃ σ ρ : ℝ, γ s + ν (γ s) * (η * h) = γ σ + (ρ : ℂ) * ν (γ σ) ∧
      c * |s - σ| ≤ 2 * ‖η‖ * h := by
  obtain ⟨σ₀, -, ρ, hρ, hw⟩ := hγ.exists_coord (γ s + ν (γ s) * (η * h))
  obtain ⟨σ, hσ, k, hk⟩ := hγ.exists_shift s σ₀
  have hγσ : γ σ₀ = γ σ := (hγ.eq_iff.2 ⟨k, hk⟩).symm
  rw [hγσ] at hw
  have hn : ‖ν (γ s) * (η * h)‖ = ‖η‖ * h := by
    rw [norm_mul, hγ.norm_normal, one_mul, norm_mul, norm_real, Real.norm_of_nonneg hh]
  have hρ' : |ρ| ≤ ‖η‖ * h := by
    rw [hρ, ← hn]
    refine (infDist_le_dist_of_mem (hγ.range_eq ▸ mem_range_self s)).trans_eq ?_
    rw [dist_eq_norm, add_sub_cancel_left]
  refine ⟨σ, ρ, hw, (hch s σ hσ).trans ?_⟩
  have h1 : γ s - γ σ = (ρ : ℂ) * ν (γ σ) - ν (γ s) * (η * h) := by linear_combination hw
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [hn, norm_mul, hγ.norm_normal, mul_one, norm_real, Real.norm_eq_abs]
  linarith

/-- The normal coordinate of `γ s + ν(γ s) η h` is `h Re η` up to second order. -/
theorem abs_coord_sub_le (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) {s σ ρ h : ℝ} {η : ℂ} (hh : 0 ≤ h)
    (hw : γ s + ν (γ s) * (η * h) = γ σ + (ρ : ℂ) * ν (γ σ)) :
    |ρ - η.re * h| ≤ K * (s - σ) ^ 2 + K * |s - σ| * (‖η‖ * h) := by
  have hν : ν (γ σ) * conj (ν (γ σ)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hγ.norm_normal]; simp
  have hd : deriv γ σ * conj (ν (γ σ)) = I := by
    have h1 : deriv γ σ = I * ν (γ σ) := by
      rw [hγ.normal_eq]; linear_combination (deriv γ σ) * I_mul_I
    rw [h1, mul_assoc, hν, mul_one]
  have key : ((ρ : ℂ) - η * h) = (γ s - γ σ - ((s - σ : ℝ) : ℂ) * deriv γ σ) * conj (ν (γ σ)) +
      ((ν (γ s) - ν (γ σ)) * (η * h)) * conj (ν (γ σ)) + ((s - σ : ℝ) : ℂ) * I := by
    linear_combination (-(ρ : ℂ) + η * h) * hν - conj (ν (γ σ)) * hw + ((s - σ : ℝ) : ℂ) * hd
  have hre : ρ - η.re * h = ((γ s - γ σ - ((s - σ : ℝ) : ℂ) * deriv γ σ) * conj (ν (γ σ)) +
      ((ν (γ s) - ν (γ σ)) * (η * h)) * conj (ν (γ σ))).re := by
    have := congrArg Complex.re key
    rw [add_re _ (((s - σ : ℝ) : ℂ) * I)] at this
    simpa using this
  rw [hre]
  refine (abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul _ (conj _), norm_mul _ (conj _), norm_conj, hγ.norm_normal, mul_one, mul_one,
    norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hh]
  have h2 : ‖ν (γ s) - ν (γ σ)‖ ≤ K * |s - σ| := by
    rw [hγ.normal_eq, hγ.normal_eq, ← mul_sub, norm_mul, norm_neg, norm_I, one_mul]
    exact hK s σ
  exact add_le_add (hγ.norm_sub_sub_le hK σ s)
    (mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg _) hh))

/-- `1/√(n a) → 0`. -/
theorem tendsto_one_div_sqrt_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => 1 / √(n * a)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ?_)
  exact tendsto_natCast_atTop_atTop.atTop_mul_const ha

/-- The point `z₀ + ν(z₀) η / √(n ΔQ(z₀))`, `z₀ = γ s`, is `edgePoint` at a boundary point
`γ (σ n)` with a real coordinate `ζ n → Re η`, and its depth tends to `0`. -/
theorem exists_edgePointC_eq (hS : EdgeGeometry Q S ν γ L) (s : ℝ) (η : ℂ) :
    ∃ σ ζ : ℕ → ℝ, (∀ᶠ n : ℕ in atTop,
        edgePointC Q ν n (γ s) η = edgePoint Q ν n (γ (σ n)) (ζ n)) ∧
      Tendsto ζ atTop (𝓝 η.re) ∧
      Tendsto (fun n : ℕ => |ζ n| / √(n * qLap Q (γ (σ n)))) atTop (𝓝 0) := by
  have hγ := hS.toIsEdgeParam
  obtain ⟨K, hK0, -, hK⟩ := hγ.exists_deriv2_bound
  obtain ⟨c, hc, hch⟩ := hγ.exists_chord_ge
  have hq : ∀ s, 0 < qLap Q (γ s) := fun s =>
    hS.qLap_pos _ (hγ.range_eq ▸ mem_range_self s)
  set q := qLap Q (γ s) with hqdef
  set h : ℕ → ℝ := fun n => 1 / √(n * q) with hh
  have hh0 : ∀ n, 0 ≤ h n := fun n => by positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_sqrt_mul (hq s)
  choose σ ρ hw hσ using fun n => exists_coord_near hγ hch s η (hh0 n)
  have hσ' : ∀ n, |s - σ n| ≤ 2 * ‖η‖ / c * h n := fun n => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]; exact hσ n
  have hσlim : Tendsto σ atTop (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) 
      (show Tendsto (fun n => 2 * ‖η‖ / c * h n) atTop (𝓝 0) by
        simpa using hlim.const_mul (2 * ‖η‖ / c))
    rw [dist_comm, Real.dist_eq]; exact hσ' n
  set A : ℝ := K * (2 * ‖η‖ / c) ^ 2 + K * (2 * ‖η‖ / c) * ‖η‖ with hA
  have hρ : ∀ n, |ρ n - η.re * h n| ≤ A * h n ^ 2 := fun n => by
    refine (abs_coord_sub_le hγ hK (hh0 n) (hw n)).trans ?_
    have h1 : (s - σ n) ^ 2 ≤ (2 * ‖η‖ / c * h n) ^ 2 := sq_le_sq' (by
      linarith [neg_abs_le (s - σ n), hσ' n]) ((le_abs_self _).trans (hσ' n))
    have h2 : K * |s - σ n| * (‖η‖ * h n) ≤ K * (2 * ‖η‖ / c * h n) * (‖η‖ * h n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ' n) hK0.le)
        (mul_nonneg (norm_nonneg _) (hh0 n))
    calc _ ≤ K * (2 * ‖η‖ / c * h n) ^ 2 + K * (2 * ‖η‖ / c * h n) * (‖η‖ * h n) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hK0.le) h2
      _ = _ := by rw [hA]; ring
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < h n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have := hq s
    exact one_div_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hρlim : Tendsto (fun n => ρ n / h n) atTop (𝓝 η.re) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun n => A * h n) atTop (𝓝 0) by simpa using hlim.const_mul A)
    filter_upwards [hpos] with n hn
    have h1 : ρ n / h n - η.re = (ρ n - η.re * h n) / h n := by field_simp
    rw [Real.dist_eq, h1, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact (hρ n).trans_eq (by ring)
  have hq' : Tendsto (fun n => √(qLap Q (γ (σ n)) / q)) atTop (𝓝 1) := by
    have h1 := ((hS.continuous_qLap.tendsto s).comp hσlim).div_const q
    rw [← hqdef, div_self (hq s).ne'] at h1
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h1
  have hroot : ∀ n : ℕ, √(n * qLap Q (γ (σ n))) = √(n * q) * √(qLap Q (γ (σ n)) / q) := fun n => by
    have : 0 < q := hq s
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  refine ⟨σ, fun n => ρ n * √(n * qLap Q (γ (σ n))), ?_, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : 0 < √(n * qLap Q (γ (σ n))) :=
      Real.sqrt_pos.2 (mul_pos (by positivity) (hq _))
    rw [edgePoint_eq, mul_div_cancel_right₀ _ h1.ne', ← hw n, edgePointC]
    simp only [hh, ← hqdef]
    push_cast
    ring
  · have := hρlim.mul hq'
    rw [mul_one] at this
    refine this.congr fun n => ?_
    rw [hroot, hh]; simp only [div_div_eq_mul_div, div_one]; ring
  · have h3 : Tendsto (fun n => |ρ n / h n| * h n) atTop (𝓝 0) := by
      simpa using hρlim.abs.mul hlim
    refine h3.congr' ?_
    filter_upwards [hpos, eventually_gt_atTop 0] with n hn hn0
    have h1 : 0 < √(n * qLap Q (γ (σ n))) :=
      Real.sqrt_pos.2 (mul_pos (by positivity) (hq _))
    rw [abs_mul, abs_of_pos h1, mul_div_cancel_right₀ _ h1.ne', abs_div, abs_of_pos hn,
      div_mul_cancel₀ _ hn.ne']

/-- `|δ_n| / √(2 n a₀) ≤ r` for large `n`, if `δ_n` converges. -/
theorem eventually_abs_div_sqrt_le {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) {a₀ r : ℝ}
    (ha₀ : 0 < a₀) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, |δ n| / √(2 * n * a₀) ≤ r := by
  have h := hδ.abs.mul (tendsto_one_div_sqrt_mul (a := 2 * a₀) (by positivity))
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hr] with n hn
  rw [show 2 * (n : ℝ) * a₀ = n * (2 * a₀) by ring, div_eq_mul_one_div]
  exact hn.le

/-- **The indicator** (M19, 8.4): for `z₀ = γ s` and `Re η ≠ δ₀/√2`, for large `n` the point
`z₀ + ν(z₀) η / √(n ΔQ(z₀))` is in `A_n(δ_n)` exactly when `Re η < δ₀/√2`. -/
theorem eventually_edgePointC_mem_edgeDilation_iff (hS : EdgeGeometry Q S ν γ L) {δ : ℕ → ℝ}
    {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) (s : ℝ) {η : ℂ} (hη : η.re ≠ δ₀ / √2) :
    ∀ᶠ n : ℕ in atTop,
      (edgePointC Q ν n (γ s) η ∈ edgeDilation Q S ν n (δ n) ↔ η.re < δ₀ / √2) := by
  obtain ⟨σ, ζ, h1, h2, h3⟩ := exists_edgePointC_eq hS s η
  obtain ⟨r, hr⟩ := hS.toIsEdgeParam.exists_isTubeRadius
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  have hδ' : Tendsto (fun n => δ n / √2) atTop (𝓝 (δ₀ / √2)) := hδ.div_const _
  have key := fun (n : ℕ) (hn : 0 < n) (h4 : |δ n| / √(2 * n * a₀) ≤ r)
    (h5 : |ζ n| / √(n * qLap Q (γ (σ n))) < r) =>
      edgePoint_mem_edgeDilation hS hr ha₀ (fun s => (ha s).1) hn h4 h5
  rcases lt_or_gt_of_ne hη with h | h
  · filter_upwards [h1, h3.eventually_lt_const hr.1, eventually_abs_div_sqrt_le hδ ha₀ hr.1,
      eventually_gt_atTop 0, h2.eventually_lt hδ' h] with n h1 h3 h4 hn h5
    rw [h1]
    exact iff_of_true ((key n hn h4 h3).1 h5) h
  · filter_upwards [h1, h3.eventually_lt_const hr.1, eventually_abs_div_sqrt_le hδ ha₀ hr.1,
      eventually_gt_atTop 0, hδ'.eventually_lt h2 h] with n h1 h3 h4 hn h5
    rw [h1]
    exact iff_of_false ((key n hn h4 h3).2 h5) h.not_gt

end Edge
end CS
