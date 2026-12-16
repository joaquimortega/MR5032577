/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Printed

/-!
# The Poisson distribution function: tails and local normal approximation (module M13)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 6–7.

For the Ginibre ensemble and a centred disc `D(0, r)` the number variance is
`Σ_{j<n} G_j (1 - G_j)` with `G_j = P(N ≤ j)`, `N` a Poisson variable of mean `x = n r²`
(`GinibreEdge/Variance.lean`). This file collects the elementary facts on
`G_j(x) = e^{-x} Σ_{k ≤ j} x^k/k!` (`CS.poissonCDF`) and the weights `p_k(x) = e^{-x} x^k/k!`
(`CS.poissonWeight`) used in the asymptotics (`GinibreEdge/Asymptotics.lean`):

* bounds `0 ≤ G_j ≤ 1`, `G_j(0) = 1`, `dG_j/dx = -p_j`;
* Chernoff bounds for both tails: `G_j ≤ e^{-(x-j)²/(2x)}` for `j ≤ x` and
  `1 - G_j ≤ e^{-(j+1-x)²/(2(j+1))}` for `x ≤ j + 1`;
* Robbins' upper bound in Stirling's formula, `log k! ≤ ½ log(2πk) + k log k - k + 1/(12k)`;
* the local normal approximation `|p_k - e^{-(k-x)²/(2x)}/√(2πx)| ≤ 8/x` for
  `|k - x| ≤ x/2` and `4|k-x|³/x² + |k-x|/x + 1/(6x) ≤ 1`.

See `blueprint/M13_GinibreEdge.md`.
-/

open Filter Finset
open scoped Topology Real Nat

namespace CS

/-! ## Definitions -/

/-- The Poisson distribution function `G_j(x) = P(N_x ≤ j) = e^{-x} Σ_{k ≤ j} x^k/k!`. -/
noncomputable def poissonCDF (x : ℝ) (j : ℕ) : ℝ := Real.exp (-x) * truncExp (j + 1) x

/-- The Poisson weights `p_k(x) = e^{-x} x^k/k!`. -/
noncomputable def poissonWeight (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * x ^ k / k.factorial

/-- The number variance of a centred disc for the Ginibre ensemble, as a function of
`x = n r²`: `Σ_{j<n} G_j(x) (1 - G_j(x))` (`CS.numberVariance_ginibre_disc`). -/
noncomputable def edgeSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range n, poissonCDF x j * (1 - poissonCDF x j)

/-! ## Elementary properties -/

theorem poissonCDF_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ poissonCDF x j :=
  mul_nonneg (Real.exp_pos _).le (truncExp_nonneg _ hx)

theorem poissonCDF_le_one {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : poissonCDF x j ≤ 1 := by
  have h := truncExp_le_exp (j + 1) hx
  calc poissonCDF x j ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem poissonCDF_zero_left (j : ℕ) : poissonCDF 0 j = 1 := by
  simp [poissonCDF, truncExp, Finset.sum_range_succ']

theorem poissonWeight_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ poissonWeight x k := by
  unfold poissonWeight
  positivity

/-- `G_j(1 - G_j) ≤ G_j` and `≤ 1 - G_j` (for `x ≥ 0`). -/
theorem poissonCDF_mul_one_sub_le {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    poissonCDF x j * (1 - poissonCDF x j) ≤ poissonCDF x j ∧
      poissonCDF x j * (1 - poissonCDF x j) ≤ 1 - poissonCDF x j := by
  have h0 := poissonCDF_nonneg hx j
  have h1 := poissonCDF_le_one hx j
  constructor <;> nlinarith

/-- Splitting the sum of `G_j` at `a ≤ j + 1`:
`G_j = e^{-x} Σ_{k<a} x^k/k! + Σ_{a ≤ k ≤ j} p_k`. -/
theorem poissonCDF_eq_add_sum_Ico (x : ℝ) {a j : ℕ} (h : a ≤ j + 1) :
    poissonCDF x j = Real.exp (-x) * truncExp a x + ∑ k ∈ Ico a (j + 1), poissonWeight x k := by
  unfold poissonCDF truncExp poissonWeight
  rw [← Finset.sum_range_add_sum_Ico (fun k => x ^ k / (k.factorial : ℝ)) h, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  simp_rw [mul_div_assoc]

/-- `d/du e_j(u) = e_{j-1}(u)`: the derivative of `truncExp (j+1)` is `truncExp j`. -/
theorem hasDerivAt_truncExp_succ (j : ℕ) (u : ℝ) :
    HasDerivAt (truncExp (j + 1)) (truncExp j u) u := by
  sorry

/-- `dG_j/dx = -p_j(x)`. -/
theorem hasDerivAt_poissonCDF (j : ℕ) (x : ℝ) :
    HasDerivAt (fun s => poissonCDF s j) (-poissonWeight x j) x := by
  sorry

/-! ## Chernoff bounds -/

/-- `v²/2 ≤ (1 - v) log (1 - v) + v` for `0 ≤ v ≤ 1`. -/
theorem sq_div_two_le_one_sub_mul_log_add {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    v ^ 2 / 2 ≤ (1 - v) * Real.log (1 - v) + v := by
  sorry

/-- `v + v²/2 ≤ -log (1 - v)` for `0 ≤ v < 1` (the first two terms of the series). -/
theorem add_sq_div_two_le_neg_log_one_sub {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    v + v ^ 2 / 2 ≤ -Real.log (1 - v) := by
  sorry

/-- `G_j(x) ≤ (x/j)^j e^{j-x}` for `j ≤ x` (Chernoff; `(x/0)^0 = 1`). -/
theorem poissonCDF_le_pow_mul_exp {x : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ x) :
    poissonCDF x j ≤ (x / j) ^ j * Real.exp (j - x) := by
  sorry

/-- **Lower tail**: `P(N_x ≤ j) ≤ e^{-(x-j)²/(2x)}` for `j ≤ x`. -/
theorem poissonCDF_le_exp {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : (j : ℝ) ≤ x) :
    poissonCDF x j ≤ Real.exp (-((x - j) ^ 2 / (2 * x))) := by
  sorry

/-- **Upper tail**: `P(N_x > j) ≤ e^{-(j+1-x)²/(2(j+1))}` for `x ≤ j + 1`. -/
theorem one_sub_poissonCDF_le_exp {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : x ≤ j + 1) :
    1 - poissonCDF x j ≤ Real.exp (-(((j : ℝ) + 1 - x) ^ 2 / (2 * (j + 1)))) := by
  sorry

/-! ## Stirling's formula with Robbins' remainder -/

/-- **Robbins' upper bound**: `log (stirlingSeq k) ≤ log √π + 1/(12k)` for `k ≠ 0`. -/
theorem log_stirlingSeq_le {k : ℕ} (hk : k ≠ 0) :
    Real.log (Stirling.stirlingSeq k) ≤ Real.log √π + 1 / (12 * k) := by
  sorry

/-- Stirling's formula with remainder: `log k! = ½ log (2πk) + k log k - k + σ`,
`0 ≤ σ ≤ 1/(12k)`, for `k ≠ 0`. -/
theorem log_factorial_eq_stirling {k : ℕ} (hk : k ≠ 0) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 / (12 * k) ∧
      Real.log k.factorial = Real.log (2 * π * k) / 2 + k * Real.log k - k + σ := by
  sorry

/-! ## Local normal approximation -/

/-- `|log (1 + t)| ≤ 2|t|` for `|t| ≤ 1/2`. -/
theorem abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  sorry

/-- `|(1 + t) log (1 + t) - t - t²/2| ≤ 4|t|³` for `|t| ≤ 1/2`. -/
theorem abs_one_add_mul_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(1 + t) * Real.log (1 + t) - t - t ^ 2 / 2| ≤ 4 * |t| ^ 3 := by
  sorry

/-- The logarithm of the Poisson weight near the mean:
`|log p_k + ½ log (2πx) + (k-x)²/(2x)| ≤ 4|k-x|³/x² + |k-x|/x + 1/(6x)` for `|k - x| ≤ x/2`. -/
theorem abs_log_poissonWeight_add_le {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : |(k : ℝ) - x| ≤ x / 2) :
    |Real.log (poissonWeight x k) + Real.log (2 * π * x) / 2 + ((k : ℝ) - x) ^ 2 / (2 * x)| ≤
      4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) := by
  sorry

/-- `u³ e^{-u²/2} ≤ 2` (the maximum is `3^{3/2} e^{-3/2} ≈ 1.16`, at `u = √3`). -/
theorem pow_three_mul_exp_neg_le (u : ℝ) : u ^ 3 * Real.exp (-(u ^ 2 / 2)) ≤ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := u ^ 2 / 2) (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg (u ^ 2 / 2 - u)]

/-- `u e^{-u²/2} ≤ 1` (the maximum is `e^{-1/2}`, at `u = 1`). -/
theorem mul_exp_neg_le (u : ℝ) : u * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
  have h := Real.add_one_le_exp (u ^ 2 / 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg (u - 1)]

/-- **Local normal approximation** of the Poisson weights:
`|p_k(x) - e^{-(k-x)²/(2x)}/√(2πx)| ≤ 8/x` for `x ≥ 1`, `|k - x| ≤ x/2` and
`4|k-x|³/x² + |k-x|/x + 1/(6x) ≤ 1`. -/
theorem abs_poissonWeight_sub_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : |(k : ℝ) - x| ≤ x / 2)
    (hη : 4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) ≤ 1) :
    |poissonWeight x k - Real.exp (-(((k : ℝ) - x) ^ 2 / (2 * x))) / √(2 * π * x)| ≤ 8 / x := by
  sorry

end CS
