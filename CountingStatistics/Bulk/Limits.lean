/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Gaussian

/-!
# Limits in `ℝ≥0∞` for Section 5

Elementary facts about the truncation radius `r_n = M log n / √n` (see also M03's
`tendsto_radius` and M05's `radius_nonneg`), the normalisation
`(ofReal √n)⁻¹`, and two abstract `liminf` comparison lemmas in `ℝ≥0∞` used for the lower bound
of Proposition 5.1 (Lemma 5.9 and the reduction of Lemmas 5.2, 5.3).
See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-! ### The truncation radius -/

/-- The factor of `gaussEnergy3_le` tends to zero: `r_n + n r_n³ + 1/n → 0`. -/
theorem tendsto_gaussEnergy3_factor (M : ℝ) :
    Tendsto (fun n : ℕ => M * Real.log n / √n + n * (M * Real.log n / √n) ^ 3 + 1 / n) atTop
      (𝓝 0) := by
  have h1 := tendsto_radius M
  have h3 : Tendsto (fun n : ℕ => M ^ 3 * (Real.log n ^ 3 / √n)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (s := 1 / 2)
      (by norm_num)).tendsto_div_nhds_zero
    have h2 := (h.comp tendsto_natCast_atTop_atTop).const_mul (M ^ 3)
    rw [mul_zero] at h2
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    simp [Function.comp, Real.sqrt_eq_rpow]
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) * (M * Real.log n / √n) ^ 3) atTop (𝓝 0) := by
    refine h3.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hs : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn'.le
    field_simp
    rw [hs]
  have h5 := (h1.add h4).add tendsto_one_div_atTop_nhds_zero_nat
  simpa using h5

/-! ### The normalisation `(ofReal √n)⁻¹` -/

theorem inv_ofReal_sqrt_mul_ofReal {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal x = ENNReal.ofReal (x / √n) := by
  have h : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [← ENNReal.ofReal_inv_of_pos h, ← ENNReal.ofReal_mul (inv_nonneg.2 h.le), div_eq_inv_mul]

theorem ofReal_sqrt_mul_inv_ofReal_sqrt_mul {n : ℕ} (hn : 0 < n) (y : ℝ≥0∞) :
    ENNReal.ofReal √n * ((ENNReal.ofReal √n)⁻¹ * y) = y := by
  have h : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-! ### Absorbing a small multiple -/

/-- If `x ≤ y + d x` with `x < ∞` and `0 ≤ d < 1`, then `x ≤ (1 - d)⁻¹ y`. -/
theorem le_ofReal_inv_mul_of_le_add_mul {x y : ℝ≥0∞} {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1)
    (hx : x ≠ ⊤) (h : x ≤ y + ENNReal.ofReal d * x) :
    x ≤ ENNReal.ofReal (1 - d)⁻¹ * y := by
  have h1d : 0 < 1 - d := by linarith
  have e1 : ENNReal.ofReal (1 - d) * x + ENNReal.ofReal d * x = x := by
    rw [← add_mul, ← ENNReal.ofReal_add h1d.le hd0, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have h2 : ENNReal.ofReal (1 - d) * x ≤ y := by
    have : ENNReal.ofReal (1 - d) * x + ENNReal.ofReal d * x ≤ y + ENNReal.ofReal d * x := by
      rw [e1]; exact h
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)).1 this
  calc x = ENNReal.ofReal (1 - d)⁻¹ * (ENNReal.ofReal (1 - d) * x) := by
        rw [← mul_assoc, ENNReal.ofReal_inv_of_pos h1d, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_pos.2 h1d).ne' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (1 - d)⁻¹ * y := by gcongr

/-! ### Two `liminf` comparison lemmas -/

/-- Approximation from below: if the limits `ℓ k` of the sequences `y k` are, for every `j`,
eventually in `k` dominated by `c j * (liminf x + e j)` (with `c j → 1`, `e j → 0`), then
`liminf ℓ ≤ liminf x`.  Used with `y k n = n^{-1/2} G_n(f_k)` (mollified `f`). -/
theorem le_liminf_of_approx {x : ℕ → ℝ≥0∞} {y : ℕ → ℕ → ℝ≥0∞} {ℓ : ℕ → ℝ≥0∞} {V : ℝ≥0∞}
    {c e : ℕ → ℝ≥0∞} (hy : ∀ᶠ k in atTop, Tendsto (y k) atTop (𝓝 (ℓ k)))
    (hV : V ≤ liminf ℓ atTop) (hc : Tendsto c atTop (𝓝 1)) (hctop : ∀ j, c j ≠ ⊤)
    (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ j, ∀ᶠ k in atTop, ∀ᶠ n in atTop, y k n ≤ c j * (x n + e j)) :
    V ≤ liminf x atTop := by
  have step : ∀ j, V ≤ c j * (liminf x atTop + e j) := by
    intro j
    have hmono : Monotone (fun t : ℝ≥0∞ => c j * (t + e j)) := fun s t hst => by dsimp only; gcongr
    have hcont : Continuous (fun t : ℝ≥0∞ => c j * (t + e j)) :=
      (ENNReal.continuous_const_mul (hctop j)).comp (continuous_id.add continuous_const)
    have hmap := hmono.map_liminf_of_continuousAt (F := atTop) x hcont.continuousAt
    have hk : ∀ᶠ k in atTop, ℓ k ≤ c j * (liminf x atTop + e j) := by
      filter_upwards [hy, hle j] with k hk1 hk2
      rw [← hk1.liminf_eq]
      calc liminf (y k) atTop ≤ liminf ((fun t : ℝ≥0∞ => c j * (t + e j)) ∘ x) atTop :=
            liminf_le_liminf hk2
        _ = _ := hmap.symm
    exact hV.trans (liminf_le_of_frequently_le' hk.frequently)
  have hlim : Tendsto (fun j => c j * (liminf x atTop + e j)) atTop (𝓝 (liminf x atTop)) := by
    have := ENNReal.Tendsto.mul hc (Or.inl one_ne_zero)
      (tendsto_const_nhds (x := liminf x atTop) |>.add he) (Or.inr ENNReal.one_ne_top)
    simpa using this
  exact ge_of_tendsto' hlim step

/-- If `x n ≤ c n (y n + e n)` eventually, with `c n → 1` and `e n → 0`, then
`liminf x ≤ liminf y`. -/
theorem liminf_le_liminf_of_le_mul_add {x y c e : ℕ → ℝ≥0∞}
    (h : ∀ᶠ n in atTop, x n ≤ c n * (y n + e n)) (hc : Tendsto c atTop (𝓝 1))
    (he : Tendsto e atTop (𝓝 0)) : liminf x atTop ≤ liminf y atTop := by
  by_cases hY : liminf y atTop = ⊤
  · rw [hY]; exact le_top
  refine le_of_forall_gt_imp_ge_of_dense fun Z hZ => ?_
  obtain ⟨Y', hY1, hY2⟩ := exists_between hZ
  have h1 : ∃ᶠ n in atTop, y n < Y' := by
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    have : Y' ≤ liminf y atTop :=
      le_liminf_of_le (by isBoundedDefault) (hcon.mono fun n hn => not_lt.1 hn)
    exact absurd hY1 (not_lt.2 this)
  have h2 : Tendsto (fun n => c n * (Y' + e n)) atTop (𝓝 Y') := by
    have := ENNReal.Tendsto.mul hc (Or.inl one_ne_zero)
      (tendsto_const_nhds (x := Y') |>.add he) (Or.inr ENNReal.one_ne_top)
    simpa using this
  have h3 : ∀ᶠ n in atTop, c n * (Y' + e n) < Z := h2.eventually_lt_const hY2
  have h4 : ∃ᶠ n in atTop, x n ≤ Z := by
    refine ((h1.and_eventually (h.and h3)).mono fun n hn => ?_)
    obtain ⟨hy', hx, hz⟩ := hn
    exact (hx.trans (by gcongr)).trans hz.le
  exact liminf_le_of_frequently_le' h4

end CS
