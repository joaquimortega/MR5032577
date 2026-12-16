/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Ginibre.Basic

/-!
# The kernel estimates for the Ginibre ensemble (module M07)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 10–11.

The hypotheses `CS.KernelEstimates` of Section 5 ((14)–(15) and (17)) hold for the Ginibre
ensemble with `U = 𝔻` and `Q̌ = CS.ginibreQc`; so the main theorems are not vacuous.

* (14)–(15): the polarization of `|z|²` is `Q(z, w) = z w`, so `B₀ = 1`, `B₁ = 0` and
  `𝒦¹_n(z,w) = n e^{-n(|z|²+|w|²)/2} e^{n z w̄}`.  Then
  `𝒦_n - 𝒦¹_n = n e^{-n(|z|²+|w|²)/2} (e_{n-1}(u) - e^u)`, `u = n z w̄`, is bounded by
  `n (h(|z|) h(|w|))ⁿ` for `|z||w| ≤ 1` (`CS.decayFactor`), exponentially small near `L ⋐ 𝔻`.
* (17): with `L ⊆ B(0, r)`, `r < 1`, `d = 1 - r`: for `|z| ≤ 1`,
  `|𝒦_n| ≤ n e^{-n|z-w|²/2} + n h(r)ⁿ`; for `|z| > 1` and `|z||w| ≤ 1`,
  `|𝒦_n| ≤ n e^{-n(|z|-|w|)²/2} ≤ n e^{-n(Q-Q̌)(z)/2} e^{-n(1-r)²/2}`; for `|z||w| ≥ 1`,
  `|𝒦_n| ≤ n h(|z|)ⁿ h(r)ⁿ = n e^{-n(Q-Q̌)(z)/2} h(r)ⁿ`.

We also record the diagonal estimate `|𝒦_n(z,z)/n - 1| ≤ h(|z|)^{2n}` for `|z| ≤ 1` (used for
the counterexamples of `Printed.lean`).
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## The polarization and the first-order kernel -/

/-- The polarization `Q(z, w) = z w` of the Ginibre potential: `Q(z, z̄) = |z|²`. -/
def ginibreQ₂ (p : ℂ × ℂ) : ℂ := p.1 * p.2

/-- `(z, w) ↦ z w` is complex analytic on `ℂ²`. -/
lemma analyticOnNhd_ginibreQ₂ : AnalyticOnNhd ℂ ginibreQ₂ univ := fun p _ =>
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p)

/-- `Q(z, z̄) = |z|²`. -/
lemma ginibreQ₂_conj (z : ℂ) : ginibreQ₂ (z, conj z) = ginibreQ z := by
  simp [ginibreQ₂, ginibreQ, Complex.mul_conj']

/-- `B₀ = ∂_z ∂_w (z w) = 1`. -/
lemma polB0_ginibreQ₂ : polB0 ginibreQ₂ = fun _ _ => 1 := by
  funext z w
  simp [polB0, ginibreQ₂]

/-- `B₁ = ½ ∂_z ∂_w log 1 = 0`. -/
lemma polB1_ginibreQ₂ : polB1 ginibreQ₂ = fun _ _ => 0 := by
  funext z w
  simp [polB1, polB0_ginibreQ₂]

/-- `𝒦¹_n(z,w) = n e^{-n(|z|²+|w|²)/2} e^{n z w̄}` for the Ginibre potential. -/
lemma firstOrderKernel_ginibre (n : ℕ) (z w : ℂ) :
    firstOrderKernel ginibreQ ginibreQ₂ n z w =
      (n : ℂ) * (Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) : ℂ) * cexp ((n : ℂ) * z * conj w) := by
  rw [firstOrderKernel, polB0_ginibreQ₂, polB1_ginibreQ₂, Complex.ofReal_exp, mul_assoc,
    ← Complex.exp_add]
  simp only [ginibreQ₂, ginibreQ, mul_one, add_zero]
  congr 2
  push_cast
  ring

/-- `|𝒦¹_n(z,w)| = n e^{-n|z-w|²/2}`. -/
lemma norm_firstOrderKernel_ginibre (n : ℕ) (z w : ℂ) :
    ‖firstOrderKernel ginibreQ ginibreQ₂ n z w‖ = n * Real.exp (-(n * ‖z - w‖ ^ 2) / 2) := by
  rw [firstOrderKernel_ginibre, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, mul_assoc, ← Real.exp_add]
  have h : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * conj w).re := by
    simp only [Complex.sq_norm, Complex.normSq_sub]
  have h2 : ((n : ℂ) * z * conj w).re = n * (z * conj w).re := by
    rw [mul_assoc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rw [h, h2]
  congr 2
  ring

/-- (14) for Ginibre, pointwise: `|𝒦_n(z,w) - 𝒦¹_n(z,w)| ≤ n (h(|z|) h(|w|))ⁿ` if
`|z||w| ≤ 1`. -/
lemma norm_corrKernel_ginibre_sub_firstOrder_le (n : ℕ) {z w : ℂ} (hzw : ‖z‖ * ‖w‖ ≤ 1) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w - firstOrderKernel ginibreQ ginibreQ₂ n z w‖ ≤
      n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n := by
  have hu : ‖(n : ℂ) * z * conj w‖ = n * (‖z‖ * ‖w‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_assoc]
  have heq : corrKernel ginibreQ n (ginibrePoly n) z w - firstOrderKernel ginibreQ ginibreQ₂ n z w
      = ((n * Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) : ℝ) : ℂ) *
        (truncExp n ((n : ℂ) * z * conj w) - cexp ((n : ℂ) * z * conj w)) := by
    rw [corrKernel_ginibre, firstOrderKernel_ginibre]
    push_cast
    unfold truncExp
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev,
    mul_assoc]
  gcongr
  calc Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) *
        ‖cexp ((n : ℂ) * z * conj w) - truncExp n ((n : ℂ) * z * conj w)‖
      ≤ Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) *
        (Real.exp (n * (‖z‖ * ‖w‖)) - truncExp n ((n : ℝ) * (‖z‖ * ‖w‖))) := by
        gcongr
        rw [← hu]
        exact norm_exp_sub_truncExp_le n _
    _ ≤ _ := exp_mul_exp_sub_truncExp_le n (norm_nonneg _) (norm_nonneg _) hzw

/-! ## Pointwise bounds for the off-diagonal estimate (17) -/

/-- `|𝒦_n(z,w)| ≤ n e^{-n|z-w|²/2} + n (h(|z|)h(|w|))ⁿ` if `|z||w| ≤ 1`. -/
lemma norm_corrKernel_ginibre_le_add (n : ℕ) {z w : ℂ} (hzw : ‖z‖ * ‖w‖ ≤ 1) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      n * Real.exp (-(n * ‖z - w‖ ^ 2) / 2) + n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n := by
  calc ‖corrKernel ginibreQ n (ginibrePoly n) z w‖
      = ‖firstOrderKernel ginibreQ ginibreQ₂ n z w + (corrKernel ginibreQ n (ginibrePoly n) z w -
          firstOrderKernel ginibreQ ginibreQ₂ n z w)‖ := by rw [add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
        rw [norm_firstOrderKernel_ginibre]
        gcongr
        exact norm_corrKernel_ginibre_sub_firstOrder_le n hzw

/-- `|𝒦_n(z,w)| ≤ n (h(|z|)h(|w|))ⁿ` if `|z||w| ≥ 1`. -/
lemma norm_corrKernel_ginibre_le_of_one_le (n : ℕ) {z w : ℂ} (hzw : 1 ≤ ‖z‖ * ‖w‖) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤ n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n := by
  have hu : ‖(n : ℂ) * z * conj w‖ = n * (‖z‖ * ‖w‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast, mul_assoc]
  rw [norm_corrKernel_ginibre, mul_assoc]
  gcongr
  calc Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) * ‖truncExp n ((n : ℂ) * z * conj w)‖
      ≤ Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) * truncExp n ((n : ℝ) * (‖z‖ * ‖w‖)) := by
        gcongr
        rw [← hu]
        exact norm_truncExp_le n _
    _ ≤ _ := exp_mul_truncExp_le_of_one_le n hzw

/-- `Q = Q̌` on the closed unit disc. -/
lemma ginibreQ_sub_ginibreQc_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ginibreQ z - ginibreQc z = 0 := by
  simp [ginibreQc, ginibreQ, hz]

/-- `h(|z|)ⁿ = e^{-n(Q - Q̌)(z)/2}` for `|z| > 1`. -/
lemma decayFactor_pow_of_one_lt (n : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    decayFactor ‖z‖ ^ n = Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2) := by
  have hx : 0 < ‖z‖ := lt_trans one_pos hz
  have hQ : ginibreQ z - ginibreQc z = ‖z‖ ^ 2 - 1 - 2 * Real.log ‖z‖ := by
    simp only [ginibreQc, ginibreQ, not_le.2 hz, ↓reduceIte, Real.log_pow]
    push_cast
    ring
  rw [hQ, decayFactor, mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_natCast,
    Real.rpow_def_of_pos hx, ← Real.exp_add]
  congr 1
  ring

/-- `(x² - 1 - log x²) + (1 - y)² ≤ (x - y)²` for `x ≥ 1`, `xy ≤ 1`
(equivalently `y (x - 1) ≤ log x`, from `log x ≥ 1 - 1/x`). -/
lemma sq_sub_one_sub_log_add_sq_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x * y ≤ 1) :
    x ^ 2 - 1 - Real.log (x ^ 2) + (1 - y) ^ 2 ≤ (x - y) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have h1 : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx0
  have hy' : y ≤ x⁻¹ := by
    rw [← one_div, le_div_iff₀ hx0]
    linarith [mul_comm x y]
  have h2 : y * (x - 1) ≤ 1 - x⁻¹ := by
    calc y * (x - 1) ≤ x⁻¹ * (x - 1) := mul_le_mul_of_nonneg_right hy' (by linarith)
      _ = 1 - x⁻¹ := by field_simp
  rw [Real.log_pow]
  push_cast
  nlinarith [h1, h2]

/-- A compact subset of the open unit disc lies in a smaller disc. -/
lemma exists_radius_of_isCompact {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w ∈ L, ‖w‖ < r := by
  obtain ⟨r, hr, hLr⟩ := exists_pos_lt_subset_ball one_pos hL.isClosed hLU
  exact ⟨r, hr.1, hr.2, fun w hw => by simpa using hLr hw⟩

/-- `√n ≤ n` for natural numbers. -/
lemma sqrt_natCast_le (n : ℕ) : √(n : ℝ) ≤ n := by
  rw [Real.sqrt_le_self_iff]
  rcases Nat.eq_zero_or_pos n with h | h
  · left; simp [h]
  · right; exact_mod_cast h

/-- `e^{-εn} ≤ e^{-ε√n m}` for `ε ≥ 0` and `m ≤ 1`. -/
lemma exp_neg_mul_le_exp_neg_sqrt_mul (n : ℕ) {ε m : ℝ} (hε : 0 ≤ ε) (hm : m ≤ 1) :
    Real.exp (-(ε * n)) ≤ Real.exp (-(ε * √n * m)) := by
  apply Real.exp_le_exp.2
  have h1 : √(n : ℝ) * m ≤ n :=
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hm).trans (sqrt_natCast_le n)
  nlinarith [mul_le_mul_of_nonneg_left h1 hε]

/-- `0 ≤ h(|z|) h(|w|)`. -/
lemma decayFactor_mul_nonneg (z w : ℂ) : 0 ≤ decayFactor ‖z‖ * decayFactor ‖w‖ :=
  mul_nonneg (decayFactor_nonneg (norm_nonneg _)) (decayFactor_nonneg (norm_nonneg _))

/-- `h(|z|) h(|w|) ≤ h(r)` if `|w| ≤ r ≤ 1`. -/
lemma decayFactor_mul_le {r : ℝ} (hr : r ≤ 1) (z : ℂ) {w : ℂ} (hw : ‖w‖ ≤ r) :
    decayFactor ‖z‖ * decayFactor ‖w‖ ≤ decayFactor r :=
  calc decayFactor ‖z‖ * decayFactor ‖w‖ ≤ 1 * decayFactor r :=
        mul_le_mul (decayFactor_le_one _) (decayFactor_le_decayFactor (norm_nonneg _) hw hr)
          (decayFactor_nonneg (norm_nonneg _)) zero_le_one
    _ = decayFactor r := one_mul _

/-- (17) for Ginibre, `|z| ≤ 1`: with `‖w‖ ≤ r ≤ 1`, `d = 1 - r` and `h(r)ⁿ ≤ e^{-εn}`. -/
lemma norm_corrKernel_ginibre_le_offdiag_of_norm_le_one {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hε : 0 ≤ ε) (hq : ∀ n : ℕ, decayFactor r ^ n ≤ Real.exp (-(ε * n))) (n : ℕ) {z w : ℂ}
    (hw : ‖w‖ ≤ r) (hz : ‖z‖ ≤ 1) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      (Real.exp (ε ^ 2 / 2) + 1) * n * Real.exp (-(ε * √n * min (1 - r) ‖z - w‖)) *
        Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2) := by
  have hzw : ‖z‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have hm : min (1 - r) ‖z - w‖ ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hΦ : Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2) = 1 := by
    rw [ginibreQ_sub_ginibreQc_of_norm_le_one hz]
    simp
  have hX : 0 ≤ ε * √n := mul_nonneg hε (Real.sqrt_nonneg _)
  have h1 : Real.exp (-(n * ‖z - w‖ ^ 2) / 2) ≤
      Real.exp (ε ^ 2 / 2) * Real.exp (-(ε * √n * min (1 - r) ‖z - w‖)) := by
    refine (exp_neg_sq_le n ε ‖z - w‖).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _) hX))) (Real.exp_pos _).le)
  have h2 : (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n ≤
      Real.exp (-(ε * √n * min (1 - r) ‖z - w‖)) :=
    calc (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n ≤ decayFactor r ^ n :=
          pow_le_pow_left₀ (decayFactor_mul_nonneg z w) (decayFactor_mul_le hr1 z hw) n
      _ ≤ Real.exp (-(ε * n)) := hq n
      _ ≤ _ := exp_neg_mul_le_exp_neg_sqrt_mul n hε hm
  calc ‖corrKernel ginibreQ n (ginibrePoly n) z w‖
      ≤ n * Real.exp (-(n * ‖z - w‖ ^ 2) / 2) + n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n :=
        norm_corrKernel_ginibre_le_add n hzw
    _ ≤ n * (Real.exp (ε ^ 2 / 2) * Real.exp (-(ε * √n * min (1 - r) ‖z - w‖))) +
          n * Real.exp (-(ε * √n * min (1 - r) ‖z - w‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n))
          (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
    _ = _ := by rw [hΦ]; ring

/-- (17) for Ginibre, `|z| > 1`: with `‖w‖ ≤ r < 1`, `d = 1 - r`, and
`max(h(r), e^{-(1-r)²/2})ⁿ ≤ e^{-εn}`. -/
lemma norm_corrKernel_ginibre_le_offdiag_of_one_lt {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hε : 0 ≤ ε)
    (hq : ∀ n : ℕ, max (decayFactor r) (Real.exp (-((1 - r) ^ 2 / 2))) ^ n ≤
      Real.exp (-(ε * n))) (n : ℕ) {z w : ℂ} (hw : ‖w‖ ≤ r) (hz : 1 < ‖z‖) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
      (Real.exp (ε ^ 2 / 2) + 1) * n * Real.exp (-(ε * √n * min (1 - r) ‖z - w‖)) *
        Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2) := by
  have hd : 1 - r < ‖z - w‖ := by
    have := norm_sub_norm_le z w
    linarith
  have hmin : min (1 - r) ‖z - w‖ = 1 - r := min_eq_left hd.le
  set X := Real.exp (-(ε * √n * min (1 - r) ‖z - w‖))
  set Φ := ginibreQ z - ginibreQc z with hΦ_def
  have hq' : max (decayFactor r) (Real.exp (-((1 - r) ^ 2 / 2))) ^ n ≤ X :=
    (hq n).trans (exp_neg_mul_le_exp_neg_sqrt_mul n hε (by rw [hmin]; linarith))
  suffices h : ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤ n * X * Real.exp (-(n * Φ) / 2) by
    refine h.trans ?_
    rw [mul_assoc (Real.exp (ε ^ 2 / 2) + 1), mul_assoc (Real.exp (ε ^ 2 / 2) + 1)]
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.exp_pos (ε ^ 2 / 2)])
  rcases le_total (‖z‖ * ‖w‖) 1 with hzw | hzw
  · have hsq := sq_sub_one_sub_log_add_sq_le hz.le hzw
    have hΦeq : Φ = ‖z‖ ^ 2 - 1 - Real.log (‖z‖ ^ 2) := by
      simp only [hΦ_def, ginibreQc, ginibreQ, not_le.2 hz, ↓reduceIte]
      ring
    have h1r : (1 - r) ^ 2 ≤ (1 - ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    have hexp : Real.exp (-((1 - r) ^ 2 / 2)) ^ n ≤ X :=
      (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n).trans hq'
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc ‖corrKernel ginibreQ n (ginibrePoly n) z w‖
        ≤ n * Real.exp (-(n * (‖z‖ - ‖w‖) ^ 2) / 2) := norm_corrKernel_ginibre_le_exp n z w
      _ ≤ n * (Real.exp (-((1 - r) ^ 2 / 2)) ^ n * Real.exp (-(n * Φ) / 2)) := by
          gcongr
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          apply Real.exp_le_exp.2
          rw [hΦeq]
          nlinarith [mul_le_mul_of_nonneg_left hsq hn0, mul_le_mul_of_nonneg_left h1r hn0]
      _ ≤ n * (X * Real.exp (-(n * Φ) / 2)) := by gcongr
      _ = n * X * Real.exp (-(n * Φ) / 2) := by ring
  · have hhw : decayFactor ‖w‖ ^ n ≤ X :=
      (pow_le_pow_left₀ (decayFactor_nonneg (norm_nonneg _))
        ((decayFactor_le_decayFactor (norm_nonneg _) hw hr1.le).trans (le_max_left _ _)) n).trans
        hq'
    calc ‖corrKernel ginibreQ n (ginibrePoly n) z w‖
        ≤ n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n :=
          norm_corrKernel_ginibre_le_of_one_le n hzw
      _ = n * (decayFactor ‖w‖ ^ n * decayFactor ‖z‖ ^ n) := by ring
      _ ≤ n * (X * Real.exp (-(n * Φ) / 2)) := by
          rw [decayFactor_pow_of_one_lt n hz]
          gcongr
      _ = n * X * Real.exp (-(n * Φ) / 2) := by ring

/-! ## The kernel estimates -/

/-- (14)–(15) for the Ginibre ensemble, with `Q₂(z,w) = z w`, `V = ℂ²`, `ε = 1 - r`. -/
lemma ginibre_firstOrder {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ V : Set (ℂ × ℂ), IsOpen V ∧ ∃ Q₂ : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ Q₂ V ∧
        (∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε →
          (z, conj w) ∈ V ∧ (z, conj z) ∈ V ∧ Q₂ (z, conj z) = ginibreQ z) ∧
        ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ < ε →
          ‖corrKernel ginibreQ n (ginibrePoly n) z w - firstOrderKernel ginibreQ Q₂ n z w‖ ≤
            C / n := by
  obtain ⟨r, hr0, hr1, hLr⟩ := exists_radius_of_isCompact hL hLU
  obtain ⟨C, hC⟩ :=
    exists_natCast_pow_mul_pow_le 2 (decayFactor_nonneg hr0.le) (decayFactor_lt_one hr0.le hr1)
  refine ⟨1 - r, by linarith, univ, isOpen_univ, ginibreQ₂, analyticOnNhd_ginibreQ₂,
    fun w _ z _ => ⟨mem_univ _, mem_univ _, ginibreQ₂_conj z⟩, C, 1,
    fun n hn w hw z hzw => ?_⟩
  have hwr := (hLr w hw).le
  have hz1 : ‖z‖ ≤ 1 := by
    have := norm_sub_norm_le z w
    linarith
  have hzw' : ‖z‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [le_div_iff₀ hn']
  calc ‖corrKernel ginibreQ n (ginibrePoly n) z w -
        firstOrderKernel ginibreQ ginibreQ₂ n z w‖ * n
      ≤ n * (decayFactor ‖z‖ * decayFactor ‖w‖) ^ n * n := by
        gcongr
        exact norm_corrKernel_ginibre_sub_firstOrder_le n hzw'
    _ ≤ n * decayFactor r ^ n * n := by
        gcongr
        exacts [decayFactor_mul_nonneg z w, decayFactor_mul_le hr1.le z hwr]
    _ = (n : ℝ) ^ 2 * decayFactor r ^ n := by ring
    _ ≤ C := hC n

/-- (17) for the Ginibre ensemble, with `d = 1 - r` and `ε` from `exists_pow_le_exp_neg`. -/
lemma ginibre_offdiag_le {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) :
    ∃ C ε d : ℝ, 0 < ε ∧ 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ,
      ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤
        C * n * Real.exp (-(ε * √n * min d ‖z - w‖)) *
          Real.exp (-(n * (ginibreQ z - ginibreQc z)) / 2) := by
  obtain ⟨r, hr0, hr1, hLr⟩ := exists_radius_of_isCompact hL hLU
  have hq0 : 0 ≤ max (decayFactor r) (Real.exp (-((1 - r) ^ 2 / 2))) :=
    le_max_of_le_left (decayFactor_nonneg hr0.le)
  have hq1 : max (decayFactor r) (Real.exp (-((1 - r) ^ 2 / 2))) < 1 := by
    refine max_lt (decayFactor_lt_one hr0.le hr1) ?_
    rw [Real.exp_lt_one_iff]
    have : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
    linarith
  obtain ⟨ε, hε, hqε⟩ := exists_pow_le_exp_neg hq0 hq1
  refine ⟨Real.exp (ε ^ 2 / 2) + 1, ε, 1 - r, hε, by linarith, 0, fun n _ w hw z => ?_⟩
  have hwr := (hLr w hw).le
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact norm_corrKernel_ginibre_le_offdiag_of_norm_le_one hr0.le hr1.le hε.le
      (fun n => (pow_le_pow_left₀ (decayFactor_nonneg hr0.le) (le_max_left _ _) n).trans
        (hqε n)) n hwr hz
  · exact norm_corrKernel_ginibre_le_offdiag_of_one_lt hr0.le hr1 hε.le hqε n hwr hz

/-- The Ginibre kernels satisfy the kernel estimates (14)–(15) and (17) on `U = 𝔻`, with
`Q̌ = CS.ginibreQc`: the hypotheses of Theorem 1.1 are not vacuous. -/
theorem ginibre_kernelEstimates :
    KernelEstimates ginibreQ ginibreQc (ball 0 1)
      (fun n => corrKernel ginibreQ n (ginibrePoly n)) where
  firstOrder _ hL hLU := ginibre_firstOrder hL hLU
  offdiag_le _ hL hLU := ginibre_offdiag_le hL hLU

/-! ## The diagonal -/

/-- `|𝒦_n(z,z)/n - 1| ≤ h(|z|)^{2n}` for `|z| ≤ 1` (for `n = 0` both sides are `1`). -/
lemma abs_norm_corrKernel_ginibre_self_div_sub_one_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |‖corrKernel ginibreQ n (ginibrePoly n) z z‖ / n - 1| ≤ decayFactor ‖z‖ ^ (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx : (0 : ℝ) ≤ n * ‖z‖ ^ 2 := by positivity
  rw [norm_corrKernel_ginibre_self]
  have hg : (n : ℝ) * Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2) / n =
      Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ hn'.ne'
  rw [hg]
  have hle : Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2) ≤ 1 :=
    calc Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2)
        ≤ Real.exp (-(n * ‖z‖ ^ 2)) * Real.exp (n * ‖z‖ ^ 2) := by
          gcongr
          exact truncExp_le_exp n hx
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [abs_of_nonpos (by linarith), neg_sub]
  have key := exp_mul_exp_sub_truncExp_le n (norm_nonneg z) (norm_nonneg z)
    (by nlinarith [norm_nonneg z] : ‖z‖ * ‖z‖ ≤ 1)
  have e1 : -((n : ℝ) * (‖z‖ ^ 2 + ‖z‖ ^ 2)) / 2 = -(n * ‖z‖ ^ 2) := by ring
  have e2 : (n : ℝ) * (‖z‖ * ‖z‖) = n * ‖z‖ ^ 2 := by ring
  rw [e1, e2] at key
  calc 1 - Real.exp (-(n * ‖z‖ ^ 2)) * truncExp n ((n : ℝ) * ‖z‖ ^ 2)
      = Real.exp (-(n * ‖z‖ ^ 2)) *
          (Real.exp (n * ‖z‖ ^ 2) - truncExp n ((n : ℝ) * ‖z‖ ^ 2)) := by
        rw [mul_sub, ← Real.exp_add]
        simp
    _ ≤ (decayFactor ‖z‖ * decayFactor ‖z‖) ^ n := key
    _ = decayFactor ‖z‖ ^ (2 * n) := by rw [← sq, ← pow_mul]

end CS
