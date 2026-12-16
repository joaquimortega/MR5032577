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
      (𝓝 0) := sorry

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
    x ≤ ENNReal.ofReal (1 - d)⁻¹ * y := sorry

/-! ### Two `liminf` comparison lemmas -/

/-- Approximation from below: if the limits `ℓ k` of the sequences `y k` are, for every `j`,
eventually in `k` dominated by `c j * (liminf x + e j)` (with `c j → 1`, `e j → 0`), then
`liminf ℓ ≤ liminf x`.  Used with `y k n = n^{-1/2} G_n(f_k)` (mollified `f`). -/
theorem le_liminf_of_approx {x : ℕ → ℝ≥0∞} {y : ℕ → ℕ → ℝ≥0∞} {ℓ : ℕ → ℝ≥0∞} {V : ℝ≥0∞}
    {c e : ℕ → ℝ≥0∞} (hy : ∀ᶠ k in atTop, Tendsto (y k) atTop (𝓝 (ℓ k)))
    (hV : V ≤ liminf ℓ atTop) (hc : Tendsto c atTop (𝓝 1)) (hctop : ∀ j, c j ≠ ⊤)
    (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ j, ∀ᶠ k in atTop, ∀ᶠ n in atTop, y k n ≤ c j * (x n + e j)) :
    V ≤ liminf x atTop := sorry

/-- If `x n ≤ c n (y n + e n)` eventually, with `c n → 1` and `e n → 0`, then
`liminf x ≤ liminf y`. -/
theorem liminf_le_liminf_of_le_mul_add {x y c e : ℕ → ℝ≥0∞}
    (h : ∀ᶠ n in atTop, x n ≤ c n * (y n + e n)) (hc : Tendsto c atTop (𝓝 1))
    (he : Tendsto e atTop (𝓝 0)) : liminf x atTop ≤ liminf y atTop := sorry

end CS
