/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel
import CountingStatistics.Ginibre.TruncExp

/-!
# The Ginibre ensemble: orthonormal polynomials, kernel, potential (module M07)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 4, 11.

For the Ginibre potential `Q(z) = |z|²` the polynomials `p_j(z) = √(n^{j+1}/j!) z^j`,
`j < n`, are orthonormal for `e^{-n|z|²} dA` (by rotation invariance and the Gamma integral
`∫ |z|^{2j} e^{-n|z|²} dx dy = π j!/n^{j+1}`), so the correlation kernel (5) is
`𝒦_n(z,w) = n e^{-n(|z|²+|w|²)/2} e_{n-1}(n z w̄)` with the truncated exponential `e_{n-1}`, and
`|𝒦_n(z,w)| ≤ n e^{-n(|z|-|w|)²/2} ≤ n`.  The potential satisfies the hypotheses of
Theorem 1.1 (`CS.BulkPotential`) with `U = 𝔻` and the obstacle function `Q̌ = CS.ginibreQc`, and
`ΔQ = 1` for the quarter Laplacian; for the dilated potentials `Q_R(z) = |z|²/R²`,
`ΔQ_R = 1/R²` (`CS.qLap_dilatedGinibre`, used by `EdgeTheorem/Disc.lean` and
`GinibreEdge/Variance.lean`).

## Main results

* `CS.ginibre_isOrthonormalPolys`, `CS.corrKernel_ginibre`, `CS.norm_corrKernel_ginibre_le`,
  `CS.qLap_ginibreQ`, `CS.ginibre_bulkPotential`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate ComplexOrder Laplacian

namespace CS

/-! ## The orthonormal polynomials -/

/-- `p_j(z) = √(n^{j+1}/j!) z^j`. -/
lemma eval_ginibrePoly (n j : ℕ) (z : ℂ) :
    (ginibrePoly n j).eval z = ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) * z ^ j := by
  simp [ginibrePoly]

/-- The normalising constants are positive for `n ≥ 1`. -/
lemma sqrt_ginibreCoeff_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    0 < √((n : ℝ) ^ (j + 1) / j.factorial) := by
  exact Real.sqrt_pos.2 (div_pos (pow_pos (Nat.cast_pos.2 hn) _)
    (Nat.cast_pos.2 (Nat.factorial_pos j)))

/-- `p_j` has degree `j` (for `n ≥ 1`). -/
lemma natDegree_ginibrePoly {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : (ginibrePoly n j).natDegree = j :=
  natDegree_C_mul_X_pow j _ (Complex.ofReal_ne_zero.2 (sqrt_ginibreCoeff_pos hn j).ne')

/-- The leading coefficient of `p_j` is `√(n^{j+1}/j!)`. -/
lemma leadingCoeff_ginibrePoly (n j : ℕ) :
    (ginibrePoly n j).leadingCoeff = ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) :=
  leadingCoeff_C_mul_X_pow _ _

/-- Rotation invariance of Lebesgue measure: `∫ f(az) dx dy = ∫ f(z) dx dy` for `|a| = 1`. -/
lemma integral_comp_mul_left_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) {a : ℂ} (ha : ‖a‖ = 1) :
    ∫ z, f (a * z) = ∫ z, f z := by
  have key : ∀ b : Circle, ∫ z, f (b * z) = ∫ z, f z := fun b => by
    simpa [rotation_apply] using ((rotation b).measurePreserving).integral_comp
      (rotation b).toHomeomorph.measurableEmbedding f
  exact key ⟨a, by simp [Submonoid.unitSphere, ha]⟩

/-- The Gaussian moments `z^j conj(z)^k e^{-b|z|²}` are integrable for `b > 0`. -/
lemma integrable_pow_mul_conj_pow_mul_exp (j k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun z : ℂ => z ^ j * conj z ^ k * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) := by
  have hm : (-2 : ℝ) < ((j + k : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((j + k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hg : Integrable fun z : ℂ => ‖z‖ ^ ((j + k : ℕ) : ℝ) * Real.exp (-b * ‖z‖ ^ (2 : ℝ)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hm hb]
    exact mul_ne_zero (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hb _).ne')
      (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine hg.mono' (by fun_prop) (ae_of_all _ fun z => le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_natCast, Real.rpow_two, ← pow_add,
    neg_mul]

/-- `∫ |z|^{2j} e^{-b|z|²} dx dy = π j! / b^{j+1}`. -/
lemma integral_pow_mul_conj_pow_mul_exp_self (j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, z ^ j * conj z ^ j * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) =
      ((π * j.factorial / b ^ (j + 1) : ℝ) : ℂ) := by
  have h1 : ∀ z : ℂ, z ^ j * conj z ^ j * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) =
      ((‖z‖ ^ ((2 * j : ℕ) : ℝ) * Real.exp (-b * ‖z‖ ^ (2 : ℝ)) : ℝ) : ℂ) := by
    intro z
    rw [← mul_pow, Complex.mul_conj', Real.rpow_natCast, Real.rpow_two, neg_mul]
    push_cast
    ring
  simp_rw [h1, integral_complex_ofReal]
  have hm : (-2 : ℝ) < ((2 * j : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hm hb]
  have e1 : (((2 * j : ℕ) : ℝ) + 2) / 2 = (j : ℝ) + 1 := by push_cast; ring
  have e2 : -(((2 * j : ℕ) : ℝ) + 2) / 2 = -(((j + 1 : ℕ) : ℝ)) := by push_cast; ring
  rw [e1, e2, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le, Real.rpow_natCast]
  congr 1
  field_simp

/-- Angular orthogonality: `∫ z^j conj(z)^k e^{-b|z|²} dx dy = 0` for `j ≠ k` (rotation by
`a = e^{iπ/(j-k)}` multiplies the integral by `a^j conj(a)^k = -1`). -/
lemma integral_pow_mul_conj_pow_mul_exp_of_ne {j k : ℕ} (hjk : j ≠ k) (b : ℝ) :
    ∫ z : ℂ, z ^ j * conj z ^ k * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) = 0 := by
  have hjk' : (j : ℂ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
  set θ : ℝ := π / ((j : ℝ) - k) with hθ
  set a : ℂ := cexp (θ * I) with ha_def
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hconj : conj a = cexp (-(θ * I)) := by
    rw [ha_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hc : a ^ j * conj a ^ k = -1 := by
    rw [hconj, ha_def, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    have e : (j : ℂ) * (θ * I) + k * (-(θ * I)) = π * I := by
      rw [hθ]
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_pi_mul_I]
  have hf : ∀ z : ℂ, (a * z) ^ j * conj (a * z) ^ k * (Real.exp (-(b * ‖a * z‖ ^ 2)) : ℂ) =
      (a ^ j * conj a ^ k) * (z ^ j * conj z ^ k * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ)) := by
    intro z
    rw [norm_mul, ha, one_mul, map_mul]
    ring
  have key := integral_comp_mul_left_of_norm_eq_one
    (fun z : ℂ => z ^ j * conj z ^ k * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ)) ha
  simp only [hf, integral_const_mul, hc] at key
  linear_combination (-1 / 2 : ℂ) * key

/-- The integrand of the orthonormality relations of the Ginibre polynomials. -/
lemma ginibre_integrand_eq (n j k : ℕ) (z : ℂ) :
    (ginibrePoly n j).eval z * conj ((ginibrePoly n k).eval z) * (weight ginibreQ n z : ℂ) =
      ((√((n : ℝ) ^ (j + 1) / j.factorial) * √((n : ℝ) ^ (k + 1) / k.factorial) : ℝ) : ℂ) *
        (z ^ j * conj z ^ k * (Real.exp (-((n : ℝ) * ‖z‖ ^ 2)) : ℂ)) := by
  simp only [eval_ginibrePoly, weight, ginibreQ, map_mul, map_pow, Complex.conj_ofReal]
  push_cast
  ring

/-- The Ginibre polynomials `p_j(z) = √(n^{j+1}/j!) z^j`, `j < n`, are orthonormal for
`e^{-n|z|²} dA(z)` (p. 3; for the Ginibre ensemble, p. 4). -/
theorem ginibre_isOrthonormalPolys (n : ℕ) : IsOrthonormalPolys ginibreQ n (ginibrePoly n) where
  natDegree_eq j hj := natDegree_ginibrePoly (Nat.one_le_of_lt hj) j
  leadingCoeff_pos j hj := by
    rw [leadingCoeff_ginibrePoly]
    exact Complex.zero_lt_real.2 (sqrt_ginibreCoeff_pos (Nat.one_le_of_lt hj) j)
  integrable j hj k _ := by
    rw [integrable_dA_iff]
    simp_rw [ginibre_integrand_eq]
    exact (integrable_pow_mul_conj_pow_mul_exp j k
      (Nat.cast_pos.2 (Nat.zero_lt_of_lt hj))).const_mul _
  orthonormal j hj k _ := by
    rw [integral_dA]
    simp_rw [ginibre_integrand_eq]
    rw [integral_const_mul]
    by_cases hjk : j = k
    · subst hjk
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt hj)
      rw [integral_pow_mul_conj_pow_mul_exp_self j hn, Complex.real_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
      have h1 : π⁻¹ * ((n : ℝ) ^ (j + 1) / j.factorial * (π * j.factorial / (n : ℝ) ^ (j + 1)))
          = 1 := by
        field_simp
      rw [h1]
      simp
    · rw [integral_pow_mul_conj_pow_mul_exp_of_ne hjk]
      simp [hjk]

/-! ## The Ginibre kernel -/

/-- The Ginibre correlation kernel: `𝒦_n(z,w) = n e^{-n(|z|²+|w|²)/2} ∑_{j<n} (n z w̄)^j / j!`. -/
theorem corrKernel_ginibre (n : ℕ) (z w : ℂ) :
    corrKernel ginibreQ n (ginibrePoly n) z w =
      (n : ℂ) * (Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) : ℂ) *
        ∑ j ∈ Finset.range n, ((n : ℂ) * z * conj w) ^ j / (j.factorial : ℂ) := by
  unfold corrKernel
  rw [mul_comm (n : ℂ) _, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_ginibrePoly, eval_ginibrePoly, map_mul, Complex.conj_ofReal, map_pow]
  have hc : ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) *
      ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) = (n : ℂ) ^ (j + 1) / j.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  calc ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) * z ^ j *
        (((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) * conj w ^ j)
      = (((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ) *
          ((√((n : ℝ) ^ (j + 1) / j.factorial) : ℝ) : ℂ)) * (z ^ j * conj w ^ j) := by ring
    _ = (n : ℂ) * (((n : ℂ) * z * conj w) ^ j / (j.factorial : ℂ)) := by
        rw [hc]
        ring

/-- `|𝒦_n(z,w)| = n e^{-n(|z|²+|w|²)/2} |e_{n-1}(n z w̄)|`. -/
lemma norm_corrKernel_ginibre (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ =
      n * Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) * ‖truncExp n ((n : ℂ) * z * conj w)‖ := by
  rw [corrKernel_ginibre, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

/-- The diagonal: `𝒦_n(z,z) = n e^{-n|z|²} e_{n-1}(n|z|²)`. -/
lemma corrKernel_ginibre_self (n : ℕ) (z : ℂ) :
    corrKernel ginibreQ n (ginibrePoly n) z z =
      ((n * Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  have h1 : (n : ℂ) * z * conj z = (((n : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj']
    push_cast
    ring
  have h2 : Real.exp (-(n * (‖z‖ ^ 2 + ‖z‖ ^ 2)) / 2) = Real.exp (-(n * ‖z‖ ^ 2)) := by
    congr 1
    ring
  have h3 : (((n : ℝ) * Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2) : ℝ) : ℂ) =
      (n : ℂ) * (Real.exp (-(n * ‖z‖ ^ 2)) : ℂ) * truncExp n ((((n : ℝ) * ‖z‖ ^ 2 : ℝ)) : ℂ) := by
    rw [← ofReal_truncExp]
    push_cast
    ring
  rw [corrKernel_ginibre, h1, h2, h3]
  rfl

/-- `|𝒦_n(z,z)| = n e^{-n|z|²} e_{n-1}(n|z|²)`. -/
lemma norm_corrKernel_ginibre_self (n : ℕ) (z : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z z‖ =
      n * Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2) := by
  rw [corrKernel_ginibre_self, Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
    (truncExp_nonneg n (by positivity))

/-- `|𝒦_n(z,w)| ≤ n e^{-n(|z|-|w|)²/2}`. -/
lemma norm_corrKernel_ginibre_le_exp (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      n * Real.exp (-(n * (‖z‖ - ‖w‖) ^ 2) / 2) := by
  rw [norm_corrKernel_ginibre]
  have h1 : ‖truncExp n ((n : ℂ) * z * conj w)‖ ≤ Real.exp (n * (‖z‖ * ‖w‖)) := by
    refine (norm_truncExp_le n _).trans ((truncExp_le_exp n (norm_nonneg _)).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_assoc]
  calc (n : ℝ) * Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) * ‖truncExp n ((n : ℂ) * z * conj w)‖
      ≤ n * Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) * Real.exp (n * (‖z‖ * ‖w‖)) := by
        gcongr
    _ = n * Real.exp (-(n * (‖z‖ - ‖w‖) ^ 2) / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- `|𝒦_n(z,w)| ≤ n` for the Ginibre kernel (in particular (18) holds with `C = 1`). -/
theorem norm_corrKernel_ginibre_le (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤ n := by
  refine (norm_corrKernel_ginibre_le_exp n z w).trans ?_
  calc (n : ℝ) * Real.exp (-(n * (‖z‖ - ‖w‖) ^ 2) / 2) ≤ n * 1 := by
        gcongr
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (n : ℝ) * (‖z‖ - ‖w‖) ^ 2 := by positivity
        linarith
    _ = n := mul_one _

/-! ## The Ginibre potential -/

/-- `|z|²` is continuous. -/
lemma continuous_ginibreQ : Continuous ginibreQ := by
  unfold ginibreQ
  fun_prop

/-- `|z|²` is smooth. -/
lemma contDiff_ginibreQ {k : WithTop ℕ∞} : ContDiff ℝ k ginibreQ :=
  contDiff_norm_sq ℝ

/-- `|z|² = (Re z)² + (Im z)²` is real analytic on `ℂ`. -/
lemma analyticOnNhd_ginibreQ : AnalyticOnNhd ℝ ginibreQ univ := by
  intro z _
  have h : ginibreQ = fun z : ℂ => z.re * z.re + z.im * z.im := by
    funext z
    simp [ginibreQ, Complex.sq_norm, Complex.normSq_apply]
  rw [h]
  exact ((reCLM.analyticAt z).mul (reCLM.analyticAt z)).add
    ((imCLM.analyticAt z).mul (imCLM.analyticAt z))

/-- The quarter Laplacian of `|z|²` is `1` (`Δ|z|² = 4` for Mathlib's Laplacian). -/
theorem qLap_ginibreQ (z : ℂ) : qLap ginibreQ z = 1 := by
  have hf : fderiv ℝ ginibreQ = fun x => (2 : ℝ) • innerSL ℝ x := by
    funext x
    rw [show ginibreQ = fun x : ℂ => ‖x‖ ^ 2 from rfl,
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
    norm_cast
  have h2 : ∀ v : ℂ, iteratedFDeriv ℝ 2 ginibreQ z ![v, v] = 2 * ‖v‖ ^ 2 := by
    intro v
    rw [iteratedFDeriv_two_apply, hf]
    have h : fderiv ℝ (fun x : ℂ => (2 : ℝ) • innerSL ℝ x) z = (2 : ℝ) • innerSL ℝ :=
      ((2 : ℝ) • innerSL ℝ (E := ℂ)).fderiv
    rw [h]
    change (2 : ℝ) • (innerSL ℝ v) v = _
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  simp only [qLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, h2]
  norm_num

/-- `ΔQ_R = 1/R²` for `Q_R(z) = |z|²/R²` (quarter Laplacian; true also for `R = 0`, where both
sides vanish). -/
theorem qLap_dilatedGinibre (R : ℝ) (z : ℂ) : qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z = 1 / R ^ 2 := by
  have hf : (fun z : ℂ => ‖z‖ ^ 2 / R ^ 2) = (R ^ 2)⁻¹ • ginibreQ := by
    funext w
    simp [ginibreQ, div_eq_inv_mul]
  have h1 := qLap_ginibreQ z
  rw [qLap] at h1 ⊢
  rw [hf, InnerProductSpace.laplacian_smul _ (contDiff_ginibreQ (k := 2)).contDiffAt, smul_eq_mul,
    mul_div_assoc, h1, mul_one, one_div]

/-- `2 log x ≤ x` for `x ≥ 0` (`log x ≤ x/2 - 1 + log 2` and `log 2 < 1`). -/
lemma two_mul_log_le_self {x : ℝ} (hx : 0 ≤ x) : 2 * Real.log x ≤ x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · have h1 := Real.log_le_sub_one_of_pos (half_pos h)
    rw [Real.log_div h.ne' two_ne_zero] at h1
    have h2 := Real.log_two_lt_d9
    linarith

/-- `Q̌ ≤ Q` for the Ginibre potential (`1 + log t ≤ t`). -/
lemma ginibreQc_le (z : ℂ) : ginibreQc z ≤ ginibreQ z := by
  unfold ginibreQc ginibreQ
  split_ifs with hz
  · exact le_rfl
  · have hpos : 0 < ‖z‖ ^ 2 := by
      have : 0 < ‖z‖ := lt_trans one_pos (not_le.1 hz)
      positivity
    linarith [Real.log_le_sub_one_of_pos hpos]

/-- `Q̌(z) ≤ log |z|² + 1` for `|z| ≥ 1`. -/
lemma ginibreQc_le_log_add_one {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ginibreQc z ≤ Real.log (‖z‖ ^ 2) + 1 := by
  unfold ginibreQc
  split_ifs with h
  · have h1 : ‖z‖ = 1 := le_antisymm h hz
    simp [h1]
  · linarith

/-- The Ginibre potential satisfies the hypotheses of Theorem 1.1 with `U = 𝔻` and
`Q̌ = CS.ginibreQc` (growth (2) with `η = 1`, `R = 0`). -/
theorem ginibre_bulkPotential : BulkPotential ginibreQ ginibreQc (ball 0 1) where
  contDiff := contDiff_ginibreQ
  growth := ⟨1, one_pos, 0, fun z _ => by
    have h := two_mul_log_le_self (sq_nonneg ‖z‖)
    simp only [ginibreQ]
    linarith⟩
  isOpen := isOpen_ball
  analyticOnNhd := analyticOnNhd_ginibreQ.mono (subset_univ _)
  qLap_pos z _ := by rw [qLap_ginibreQ]; exact one_pos
  obstacle_le := ginibreQc_le
  obstacle_growth := ⟨1, fun _ hz => ginibreQc_le_log_add_one hz⟩

end CS
