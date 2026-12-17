/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Printed
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder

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
* Stirling's formula with Robbins' remainder, `log k! = ½ log(2πk) + k log k - k + σ`,
  `0 ≤ σ ≤ 1/(12k)` (from Tau Ceti's Binet remainder `TauCeti.stirlingRemainder`);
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
  induction j generalizing u with
  | zero =>
    have : truncExp (0 + 1) = fun _ : ℝ => (1 : ℝ) := by
      funext v; simp [truncExp]
    rw [this, truncExp_zero_left]
    exact hasDerivAt_const u 1
  | succ j ih =>
    have e : truncExp (j + 1 + 1) =
        fun v : ℝ => truncExp (j + 1) v + v ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) := by
      funext v; simp only [truncExp, Finset.sum_range_succ _ (j + 1)]
    rw [e]
    refine ((ih u).add ((hasDerivAt_pow (j + 1) u).div_const _)).congr_deriv ?_
    have : truncExp (j + 1) u = truncExp j u + u ^ j / (j.factorial : ℝ) := by
      simp only [truncExp, Finset.sum_range_succ _ j]
    rw [this, Nat.factorial_succ]
    push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- `dG_j/dx = -p_j(x)`. -/
theorem hasDerivAt_poissonCDF (j : ℕ) (x : ℝ) :
    HasDerivAt (fun s => poissonCDF s j) (-poissonWeight x j) x := by
  have h := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).mul
    (hasDerivAt_truncExp_succ j x)
  refine h.congr_deriv ?_
  have : truncExp (j + 1) x = truncExp j x + x ^ j / (j.factorial : ℝ) := by
    simp only [truncExp, Finset.sum_range_succ _ j]
  rw [this, poissonWeight]
  simp only [mul_neg, mul_one, Function.comp_apply]
  ring

/-! ## Chernoff bounds -/

/-- `v²/2 ≤ (1 - v) log (1 - v) + v` for `0 ≤ v ≤ 1`. -/
theorem sq_div_two_le_one_sub_mul_log_add {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    v ^ 2 / 2 ≤ (1 - v) * Real.log (1 - v) + v := by
  set k : ℝ → ℝ := fun v => (1 - v) * Real.log (1 - v) + v - v ^ 2 / 2 with hk
  have hc : ContinuousOn k (Set.Icc 0 1) := by
    have h := Real.continuous_mul_log.comp
      (continuous_const.sub continuous_id : Continuous fun v : ℝ => 1 - v)
    exact ((h.add continuous_id).sub (continuous_pow 2 |>.div_const 2)).continuousOn
  have hd : ∀ v ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt k (-Real.log (1 - v) - v) v := by
    intro v hv
    rw [interior_Icc] at hv
    have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub 1
    have hne : (1 - v : ℝ) ≠ 0 := by linarith [hv.2]
    have h2 := (h1.mul (h1.log hne)).add (hasDerivAt_id v)
      |>.sub ((hasDerivAt_pow 2 v).div_const 2)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn k (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt) fun v hv => ?_
    rw [(hd v hv).deriv]
    rw [interior_Icc] at hv
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - v by linarith [hv.2])
    linarith
  have h := hmono (Set.left_mem_Icc.2 zero_le_one) ⟨h0, h1⟩ h0
  simp only [hk] at h
  norm_num at h
  linarith

/-- `v + v²/2 ≤ -log (1 - v)` for `0 ≤ v < 1` (the first two terms of the series). -/
theorem add_sq_div_two_le_neg_log_one_sub {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    v + v ^ 2 / 2 ≤ -Real.log (1 - v) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := v)
    (by rw [abs_lt]; constructor <;> linarith)
  have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  norm_num [Finset.sum_range_succ] at this
  linarith

/-- `G_j(x) ≤ (x/j)^j e^{j-x}` for `j ≤ x` (Chernoff; `(x/0)^0 = 1`). -/
theorem poissonCDF_le_pow_mul_exp {x : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ x) :
    poissonCDF x j ≤ (x / j) ^ j * Real.exp (j - x) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [poissonCDF, truncExp]
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
  set q : ℝ := x / j with hqdef
  have hq : 1 ≤ q := (one_le_div hjpos).2 hj
  have hxj : x = q * j := by rw [hqdef]; field_simp
  have h1 : truncExp (j + 1) x ≤ q ^ j * Real.exp j := by
    unfold truncExp
    calc ∑ k ∈ range (j + 1), x ^ k / (k.factorial : ℝ)
        ≤ ∑ k ∈ range (j + 1), q ^ j * ((j : ℝ) ^ k / k.factorial) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have : x ^ k = q ^ k * (j : ℝ) ^ k := by rw [← mul_pow, ← hxj]
          rw [← mul_div_assoc, this]
          gcongr
      _ = q ^ j * ∑ k ∈ range (j + 1), (j : ℝ) ^ k / k.factorial :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ q ^ j * Real.exp j :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg j) _)
            (by positivity)
  calc poissonCDF x j = Real.exp (-x) * truncExp (j + 1) x := rfl
    _ ≤ Real.exp (-x) * (q ^ j * Real.exp j) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = q ^ j * Real.exp (j - x) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **Lower tail**: `P(N_x ≤ j) ≤ e^{-(x-j)²/(2x)}` for `j ≤ x`. -/
theorem poissonCDF_le_exp {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : (j : ℝ) ≤ x) :
    poissonCDF x j ≤ Real.exp (-((x - j) ^ 2 / (2 * x))) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have : poissonCDF x 0 = Real.exp (-x) := by simp [poissonCDF, truncExp]
    rw [this]
    refine Real.exp_le_exp.2 ?_
    have e : (x - ((0 : ℕ) : ℝ)) ^ 2 / (2 * x) = x / 2 := by field_simp; simp
    rw [e]
    linarith
  refine (poissonCDF_le_pow_mul_exp hj).trans ?_
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
  set w : ℝ := j / x with hw
  have hw0 : 0 < w := div_pos hjpos hx
  have hw1 : w ≤ 1 := (div_le_one hx).2 hj
  have hjw : (j : ℝ) = w * x := by rw [hw]; field_simp
  have hq : x / j = w⁻¹ := by rw [hw, inv_div]
  have key := sq_div_two_le_one_sub_mul_log_add (v := 1 - w) (by linarith) (by linarith)
  rw [sub_sub_cancel] at key
  have e1 : (w⁻¹) ^ j = Real.exp (j * Real.log w⁻¹) := by
    rw [Real.exp_natCast_mul, Real.exp_log (inv_pos.2 hw0)]
  rw [hq, e1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e2 : (x - j) ^ 2 / (2 * x) = x * (1 - w) ^ 2 / 2 := by
    rw [hjw]; field_simp
  rw [e2, Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left key hx.le]

/-- **Upper tail**: `P(N_x > j) ≤ e^{-(j+1-x)²/(2(j+1))}` for `x ≤ j + 1`. -/
theorem one_sub_poissonCDF_le_exp {x : ℝ} (hx : 0 < x) {j : ℕ} (hj : x ≤ j + 1) :
    1 - poissonCDF x j ≤ Real.exp (-(((j : ℝ) + 1 - x) ^ 2 / (2 * (j + 1)))) := by
  set m : ℝ := (j : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  have h1 := exp_sub_sum_range_le hx.le hj hm0 (j + 1)
  have h2 : 1 - poissonCDF x j ≤ Real.exp (-x) * ((x / m) ^ (j + 1) * Real.exp m) := by
    have : 1 - poissonCDF x j = Real.exp (-x) * (Real.exp x - truncExp (j + 1) x) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  refine h2.trans ?_
  set w : ℝ := x / m with hw
  have hw0 : 0 < w := div_pos hx hm0
  have hw1 : w ≤ 1 := (div_le_one hm0).2 hj
  have hxw : x = w * m := by rw [hw]; field_simp
  have key := add_sq_div_two_le_neg_log_one_sub (v := 1 - w) (by linarith) (by linarith)
  rw [sub_sub_cancel] at key
  have e1 : w ^ (j + 1) = Real.exp (m * Real.log w) := by
    rw [show m = ((j + 1 : ℕ) : ℝ) by rw [hm]; push_cast; ring, Real.exp_natCast_mul,
      Real.exp_log hw0]
  rw [e1, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e2 : (m - x) ^ 2 / (2 * m) = m * (1 - w) ^ 2 / 2 := by
    rw [hxw]; field_simp
  rw [e2, hxw]
  nlinarith [mul_le_mul_of_nonneg_left key hm0.le]

/-! ## Stirling's formula with Robbins' remainder -/

/-- Stirling's formula with remainder: `log k! = ½ log (2πk) + k log k - k + σ`,
`0 ≤ σ ≤ 1/(12k)`, for `k ≠ 0`. -/
theorem log_factorial_eq_stirling {k : ℕ} (hk : k ≠ 0) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 / (12 * k) ∧
      Real.log k.factorial = Real.log (2 * π * k) / 2 + k * Real.log k - k + σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hx : (0 : ℝ) < ((m.succ : ℕ) : ℝ) := by positivity
  have hre := congrArg Complex.re (TauCeti.stirlingRemainder_ofReal hx)
  rw [Complex.ofReal_re] at hre
  refine ⟨_, (TauCeti.stirlingRemainder_ofReal_re_pos hx).le,
    (TauCeti.stirlingRemainder_ofReal_re_lt hx).le, ?_⟩
  have hg : Real.Gamma ((m.succ : ℕ) : ℝ) = m.factorial := by
    rw [Nat.cast_succ]; exact Real.Gamma_nat_eq_factorial m
  have h2 : ((m.succ : ℕ) : ℝ) ≠ 0 := hx.ne'
  rw [hre, hg, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h2]
  push_cast
  ring

/-! ## Local normal approximation -/

/-- `|log (1 + t)| ≤ 2|t|` for `|t| ≤ 1/2`. -/
theorem abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add, abs_neg,
    zero_add, pow_one] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg t]

/-- `|(1 + t) log (1 + t) - t - t²/2| ≤ 4|t|³` for `|t| ≤ 1/2`. -/
theorem abs_one_add_mul_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(1 + t) * Real.log (1 + t) - t - t ^ 2 / 2| ≤ 4 * |t| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add,
    abs_neg] at h
  have h3 : |t| ^ (2 + 1) / (1 - |t|) ≤ 2 * |t| ^ 3 := by
    change |t| ^ 3 / (1 - |t|) ≤ 2 * |t| ^ 3
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |t| ^ 3 := by positivity
    nlinarith
  have h4 : |Real.log (1 + t) - t + t ^ 2 / 2| ≤ 2 * |t| ^ 3 := by
    refine le_trans (le_of_eq ?_) (h.trans h3)
    congr 1
    norm_num
    ring
  have e : (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2 =
      (1 + t) * (Real.log (1 + t) - t + t ^ 2 / 2) - t ^ 3 / 2 := by ring
  rw [e]
  have h5 : |1 + t| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [abs_le.1 ht]
  have h6 : |t ^ 3 / 2| = |t| ^ 3 / 2 := by rw [abs_div, abs_pow]; norm_num
  calc _ ≤ |(1 + t) * (Real.log (1 + t) - t + t ^ 2 / 2)| + |t ^ 3 / 2| := abs_sub _ _
    _ = |1 + t| * |Real.log (1 + t) - t + t ^ 2 / 2| + |t| ^ 3 / 2 := by rw [abs_mul, h6]
    _ ≤ 3 / 2 * (2 * |t| ^ 3) + |t| ^ 3 / 2 := by gcongr
    _ ≤ 4 * |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3]

/-- The logarithm of the Poisson weight near the mean:
`|log p_k + ½ log (2πx) + (k-x)²/(2x)| ≤ 4|k-x|³/x² + |k-x|/x + 1/(6x)` for `|k - x| ≤ x/2`. -/
theorem abs_log_poissonWeight_add_le {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : |(k : ℝ) - x| ≤ x / 2) :
    |Real.log (poissonWeight x k) + Real.log (2 * π * x) / 2 + ((k : ℝ) - x) ^ 2 / (2 * x)| ≤
      4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) := by
  set d : ℝ := (k : ℝ) - x with hd
  set t : ℝ := d / x with ht
  have hkx : x / 2 ≤ k := by linarith [abs_le.1 hk]
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : k ≠ 0 := by rintro rfl; simp at hk0
  have htabs : |t| = |d| / x := by rw [ht, abs_div, abs_of_pos hx]
  have ht2 : |t| ≤ 1 / 2 := by
    rw [htabs, div_le_iff₀ hx]; linarith
  have hkt : (k : ℝ) = x * (1 + t) := by rw [ht, hd]; field_simp; ring
  have hl : Real.log k - Real.log x = Real.log (1 + t) := by
    rw [hkt, Real.log_mul hx.ne' (by linarith [abs_le.1 ht2]), add_sub_cancel_left]
  obtain ⟨σ, hσ0, hσ1, hlog⟩ := log_factorial_eq_stirling hk1
  have hlp : Real.log (poissonWeight x k) =
      -x + k * Real.log x - Real.log k.factorial := by
    unfold poissonWeight
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow]
  have h2 : Real.log (2 * π * k) = Real.log (2 * π * x) + Real.log (1 + t) := by
    rw [Real.log_mul (by positivity) hk0.ne', Real.log_mul (by positivity) hx.ne']
    linarith
  have hdt : d = x * t := by rw [ht]; field_simp
  have iden : Real.log (poissonWeight x k) + Real.log (2 * π * x) / 2 + d ^ 2 / (2 * x) =
      -(x * ((1 + t) * Real.log (1 + t) - t - t ^ 2 / 2)) - Real.log (1 + t) / 2 - σ := by
    have hlk : Real.log k = Real.log x + Real.log (1 + t) := by linarith
    rw [hlp, hlog, h2, hlk, hdt]
    rw [hkt]
    field_simp
    ring
  have hB := abs_one_add_mul_log_one_add_sub_le ht2
  have hℓ := abs_log_one_add_le ht2
  have hσ : σ ≤ 1 / (6 * x) := hσ1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have h3 : x * |t| ^ 3 = |d| ^ 3 / x ^ 2 := by
    rw [htabs]; field_simp
  rw [iden]
  have h4 : |x * ((1 + t) * Real.log (1 + t) - t - t ^ 2 / 2)| ≤ 4 * |d| ^ 3 / x ^ 2 := by
    rw [abs_mul, abs_of_pos hx]
    calc x * _ ≤ x * (4 * |t| ^ 3) := by gcongr
      _ = 4 * |d| ^ 3 / x ^ 2 := by rw [← mul_assoc, mul_comm x 4, mul_assoc, h3]; ring
  have h5 : |Real.log (1 + t) / 2| ≤ |d| / x := by
    rw [abs_div, abs_two, ← htabs]; linarith
  calc _ = |-(x * ((1 + t) * Real.log (1 + t) - t - t ^ 2 / 2)) + (-(Real.log (1 + t) / 2)) +
        (-σ)| := by ring_nf
    _ ≤ |-(x * ((1 + t) * Real.log (1 + t) - t - t ^ 2 / 2)) + (-(Real.log (1 + t) / 2))| +
        |-σ| := abs_add_le _ _
    _ ≤ |-(x * ((1 + t) * Real.log (1 + t) - t - t ^ 2 / 2))| + |-(Real.log (1 + t) / 2)| +
        |-σ| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by
        rw [abs_neg, abs_neg, abs_neg, abs_of_nonneg hσ0]
        linarith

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

/-- Scaled form of the error bound: with `|d| = u s`, `s = √x ≥ 1`,
`(4|d|³/x² + |d|/x + 1/(6x)) e^{-d²/(2x)} ≤ (55/6)/s`. -/
private theorem eta_mul_exp_le {s u : ℝ} (hs : 1 ≤ s) :
    (4 * (u * s) ^ 3 / (s ^ 2) ^ 2 + u * s / s ^ 2 + 1 / (6 * s ^ 2)) *
        Real.exp (-(u ^ 2 / 2)) ≤ 55 / 6 / s := by
  have h1 := pow_three_mul_exp_neg_le u
  have h2 := mul_exp_neg_le u
  have hE : Real.exp (-(u ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
  have hE0 := (Real.exp_pos (-(u ^ 2 / 2))).le
  set E := Real.exp (-(u ^ 2 / 2))
  have e : (4 * (u * s) ^ 3 / (s ^ 2) ^ 2 + u * s / s ^ 2 + 1 / (6 * s ^ 2)) * E =
      4 * (u ^ 3 * E) / s + u * E / s + E / (6 * s ^ 2) := by
    field_simp
  have h3 : E / (6 * s ^ 2) ≤ 1 / (6 * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e]
  have h4 : 4 * (u ^ 3 * E) / s ≤ 8 / s := by gcongr; linarith
  have h5 : u * E / s ≤ 1 / s := by gcongr
  calc _ ≤ 8 / s + 1 / s + 1 / (6 * s) := by linarith
    _ = 55 / 6 / s := by field_simp; norm_num

/-- **Local normal approximation** of the Poisson weights:
`|p_k(x) - e^{-(k-x)²/(2x)}/√(2πx)| ≤ 8/x` for `x ≥ 1`, `|k - x| ≤ x/2` and
`4|k-x|³/x² + |k-x|/x + 1/(6x) ≤ 1`. -/
theorem abs_poissonWeight_sub_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : |(k : ℝ) - x| ≤ x / 2)
    (hη : 4 * |(k : ℝ) - x| ^ 3 / x ^ 2 + |(k : ℝ) - x| / x + 1 / (6 * x) ≤ 1) :
    |poissonWeight x k - Real.exp (-(((k : ℝ) - x) ^ 2 / (2 * x))) / √(2 * π * x)| ≤ 8 / x := by
  set d : ℝ := (k : ℝ) - x
  have hx0 : 0 < x := by linarith
  set η : ℝ := 4 * |d| ^ 3 / x ^ 2 + |d| / x + 1 / (6 * x)
  set ε : ℝ := Real.log (poissonWeight x k) + Real.log (2 * π * x) / 2 + d ^ 2 / (2 * x) with hε
  have hεb : |ε| ≤ η := abs_log_poissonWeight_add_le hx0 hk
  have hp : 0 < poissonWeight x k := by unfold poissonWeight; positivity
  set E : ℝ := Real.exp (-(d ^ 2 / (2 * x))) with hE
  have hsq : 0 < √(2 * π * x) := Real.sqrt_pos.2 (by positivity)
  have hpe : poissonWeight x k * √(2 * π * x) = Real.exp ε * E := by
    have hl : Real.log (poissonWeight x k * √(2 * π * x)) = ε - d ^ 2 / (2 * x) := by
      rw [Real.log_mul hp.ne' hsq.ne', Real.log_sqrt (by positivity), hε]; ring
    rw [← Real.exp_log (mul_pos hp hsq), hl, sub_eq_add_neg, Real.exp_add]
  have hdiff : poissonWeight x k - E / √(2 * π * x) = E / √(2 * π * x) * (Real.exp ε - 1) := by
    have : poissonWeight x k = Real.exp ε * E / √(2 * π * x) := by
      rw [eq_div_iff hsq.ne']; exact hpe
    rw [this]; ring
  have h1 : |Real.exp ε - 1| ≤ 2 * η :=
    (Real.abs_exp_sub_one_le (hεb.trans hη)).trans (by linarith)
  have hφ : 0 ≤ E / √(2 * π * x) := by positivity
  have h2 : |poissonWeight x k - E / √(2 * π * x)| ≤ E / √(2 * π * x) * (2 * η) := by
    rw [hdiff, abs_mul, abs_of_nonneg hφ]
    gcongr
  refine h2.trans ?_
  -- the scaled bound
  have hs : 1 ≤ √x := Real.one_le_sqrt.2 hx
  have hs2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hu : |d| = |d| / √x * √x := by field_simp
  have hEu : E = Real.exp (-((|d| / √x) ^ 2 / 2)) := by
    rw [hE]; congr 2
    rw [div_pow, hs2, sq_abs]; field_simp
  have hηE : η * E ≤ 55 / 6 / √x := by
    have := eta_mul_exp_le (s := √x) (u := |d| / √x) hs
    rw [← hu, hs2, ← hEu] at this
    exact this
  have h5 : (5 / 2 : ℝ) ≤ √(2 * π) := by
    rw [show (5 / 2 : ℝ) = √((5 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have h6 : √(2 * π * x) = √(2 * π) * √x := Real.sqrt_mul (by positivity) x
  calc E / √(2 * π * x) * (2 * η) = 2 * (η * E) / (√(2 * π) * √x) := by rw [h6]; ring
    _ ≤ 2 * (55 / 6 / √x) / (5 / 2 * √x) := by
        gcongr
    _ = 22 / 3 / x := by
        conv_rhs => rw [← Real.mul_self_sqrt hx0.le]
        field_simp
        ring
    _ ≤ 8 / x := by gcongr; norm_num

end CS
