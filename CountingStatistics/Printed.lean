/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Ginibre
import CountingStatistics.EdgeIntegrals
import CountingStatistics.RiemannSum

/-!
# Printed statements that are false, and the integral of Lemma 6.3

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. 2026.  Blueprint: `blueprint/M11_Printed.md`.

* `lemma13_printed_false`: Lemma 1.3 (p. 8, (13)) is false as printed (NOTEBOOK N-05): for the
  Ginibre ensemble, `z₀ = 1`, `w₀ = e^{-iτ}`, `τ = √(log n / n)`, `ξ = η = 0`, the printed right
  side is `≥ (1 + log n / 2)/2`, while `|𝒦_n|/n ≤ 1`.
* `lemma14_printed_false`: Lemma 1.4 (p. 9) is false as printed (N-07): for the Ginibre ensemble,
  `z₀ = w₀ = 1`, `ξ = η = -2√(log n)`, `𝒦_n(z,z) ≥ n/2` (a Poisson tail bound) while the printed
  right side is `O(√n / n)`.
* `lemma63_integral`: the integral in the proof of Lemma 6.3 (p. 33), with the circular distance
  (N-10), equals `2π cot(r/2)`.
* `theorem12_printed_false`: Theorem 1.2 (p. 7) is false as printed (N-08): the number variance is
  invariant under the dilation `z ↦ R z` of the Ginibre ensemble, the printed limit is not.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## Lemma 1.3 -/

/-- `log(conj(e^{-iτ})) = iτ` on the principal branch, for `τ ∈ (-π, π]`. -/
theorem log_conj_exp_neg_mul_I {τ : ℝ} (h1 : -π < τ) (h2 : τ ≤ π) :
    Complex.log (conj (cexp (((-τ : ℝ) : ℂ) * I))) = τ * I := by
  rw [← Complex.exp_conj]
  have : conj (((-τ : ℝ) : ℂ) * I) = (τ : ℂ) * I := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [this, Complex.log_exp] <;> simpa

/-- `|erfc(iy)| ≥ Re erfc(iy) = 1`. -/
theorem one_le_norm_erfc_mul_I (y : ℝ) : 1 ≤ ‖erfc (y * I)‖ := by
  have := Complex.abs_re_le_norm (erfc (y * I))
  rw [re_erfc_mul_I, abs_one] at this
  exact this

/-- The printed right side of (13) at `z₀ = 1`, `w₀ = e^{-iτ}`, `τ = √(log n / n)`, `ξ = η = 0`
(Ginibre: `ΔQ = 1`, `φ = id`, `n⃗(z₀) = z₀`) is `e^{(log n)/2} |erfc(i √(log n / 2))| ≥
1 + log n / 2`; the printed exponent `- n L²/2` with `L = iτ` is `+ (log n)/2`. -/
theorem lemma13_X_ge {n : ℕ} (hn : 1 ≤ n) :
    1 + Real.log n / 2 ≤
      ‖cexp (-‖(0 : ℂ) - 0‖ ^ 2 / 2 -
          n * Complex.log (1 * conj (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I))) ^ 2 / 2)‖ *
        ‖erfc (((0 : ℂ) + conj 0) / √2 +
          √n * Complex.log (1 * conj (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I))) / √2)‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hτ1 : √(Real.log n / n) ≤ π := by
    have : Real.log n / n ≤ 1 := by
      rw [div_le_one hn0]
      exact (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
    calc √(Real.log n / n) ≤ 1 := Real.sqrt_le_one.mpr this
      _ ≤ π := by linarith [Real.pi_gt_three]
  have hL := log_conj_exp_neg_mul_I (τ := √(Real.log n / n))
    (by linarith [Real.pi_pos, Real.sqrt_nonneg (Real.log n / n)]) hτ1
  rw [one_mul, hL]
  have hnτ : (n : ℝ) * √(Real.log n / n) ^ 2 = Real.log n := by
    rw [Real.sq_sqrt (div_nonneg hlog0 hn0.le)]
    field_simp
  have harg : ((0 : ℂ) + conj 0) / √2 + √n * (√(Real.log n / n) * I) / √2 =
      ((√n * √(Real.log n / n) / √2 : ℝ) : ℂ) * I := by
    push_cast; simp; ring
  have hexp : -‖(0 : ℂ) - 0‖ ^ 2 / 2 - n * ((√(Real.log n / n) : ℂ) * I) ^ 2 / 2 =
      (((n : ℝ) * √(Real.log n / n) ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [sub_self, norm_zero, Complex.ofReal_zero, mul_pow, Complex.I_sq,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  rw [harg, hexp, Complex.norm_exp_ofReal, hnτ]
  have h1 := one_le_norm_erfc_mul_I (√n * √(Real.log n / n) / √2)
  have h2 : 1 + Real.log n / 2 ≤ Real.exp (Real.log n / 2) := by
    have := Real.add_one_le_exp (Real.log n / 2)
    linarith
  calc 1 + Real.log n / 2 ≤ Real.exp (Real.log n / 2) * 1 := by rw [mul_one]; exact h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- **Lemma 1.3 as printed is false** (p. 8, (13); NOTEBOOK N-05).  Ginibre ensemble
(`S_Q` the closed unit disc, `φ = id`, `n⃗(z₀) = z₀`, `ΔQ = 1`), `z₀ = 1`, `w₀ = e^{-iτ}`,
`τ = √(log n / n)`, `ξ = η = 0`: the printed right side `X` satisfies `X ≥ 1 + (log n)/2`
(the sign of the `n ΔQ L²` term is wrong: `L² = -τ² < 0`), while `|𝒦_n(z,w)|/n ≤ 1`.  The
multiplicative form of the error is moreover untenable near the zeros of `erfc` (N-17). -/
theorem lemma13_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ‖z₀ - w₀‖ ≤ √(Real.log n / n) → ∀ ξ η : ℂ, ‖ξ‖ ≤ √(Real.log n) → ‖η‖ ≤ √(Real.log n) →
        |‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / n
            - 1 / 2 * (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖)| ≤
          C * Real.log n ^ 3 / √n *
            (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖) := by
  rintro ⟨C, n₀, H⟩
  have h1 : ∀ᶠ n : ℕ in atTop, n₀ ≤ n := eventually_ge_atTop n₀
  have h2 : ∀ᶠ n : ℕ in atTop, 6 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 6
  have h3 : ∀ᶠ n : ℕ in atTop, |C| * (Real.log n ^ 3 / √n) < 1 / 4 := by
    have := (tendsto_log_pow_div_sqrt 3).const_mul |C|
    rw [mul_zero] at this
    exact this.eventually_lt_const (by norm_num)
  obtain ⟨n, hn₀, hlog, hC⟩ := (h1.and (h2.and h3)).exists
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hlog; linarith
    · exact h
  have hw : ‖cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hzw : ‖(1 : ℂ) - cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I)‖ ≤ √(Real.log n / n) := by
    calc ‖(1 : ℂ) - cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I)‖
          = ‖cexp (I * ((-√(Real.log n / n) : ℝ) : ℂ)) - 1‖ := by
          rw [norm_sub_rev, mul_comm]
      _ ≤ ‖-√(Real.log n / n)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = √(Real.log n / n) := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : ‖(0 : ℂ)‖ ≤ √(Real.log n) := by simp
  have HH := H n hn₀ 1 (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I)) norm_one hw hzw 0 0 hsq hsq
  have hX := lemma13_X_ge hn1
  have hk : ‖corrKernel ginibreQ n (ginibrePoly n) (1 + 1 * 0 / √n)
      (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I) +
        cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I) * 0 / √n)‖ / n ≤ 1 :=
    div_le_one_of_le₀ (norm_corrKernel_ginibre_le _ _ _) (Nat.cast_nonneg _)
  have hk0 : 0 ≤ ‖corrKernel ginibreQ n (ginibrePoly n) (1 + 1 * 0 / √n)
      (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I) +
        cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I) * 0 / √n)‖ / n := by positivity
  have hlog3 : 0 ≤ Real.log n ^ 3 / √n := by positivity
  have hCle : C * Real.log n ^ 3 / √n ≤ 1 / 4 := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) hlog3).trans hC.le
  generalize ‖corrKernel ginibreQ n (ginibrePoly n) (1 + 1 * 0 / √n)
      (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I) +
        cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I) * 0 / √n)‖ / n = k at HH hk hk0
  generalize ‖cexp (-‖(0 : ℂ) - 0‖ ^ 2 / 2 -
      n * Complex.log (1 * conj (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I))) ^ 2 / 2)‖ *
    ‖erfc (((0 : ℂ) + conj 0) / √2 +
      √n * Complex.log (1 * conj (cexp (((-√(Real.log n / n) : ℝ) : ℂ) * I))) / √2)‖ = X
    at HH hX
  have h1 := (le_abs_self _).trans (abs_sub_comm k (1 / 2 * X) ▸ HH)
  nlinarith

/-! ## Lemma 1.4 -/

/-- The Ginibre kernel on the real diagonal: `𝒦_n(s,s) = n e^{-ns²} ∑_{j<n} (ns²)^j/j!`. -/
theorem corrKernel_ginibre_ofReal (n : ℕ) (s : ℝ) :
    corrKernel ginibreQ n (ginibrePoly n) s s =
      ((n * Real.exp (-(n * s ^ 2)) *
        ∑ j ∈ Finset.range n, ((n : ℝ) * s ^ 2) ^ j / j.factorial : ℝ) : ℂ) := by
  sorry

/-- Chernoff bound for the tail of the exponential series: for `0 ≤ x ≤ y`, `0 < y`,
`e^x - ∑_{j<n} x^j/j! ≤ (x/y)^n e^y`. -/
theorem exp_sub_sum_range_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (n : ℕ) :
    Real.exp x - ∑ j ∈ Finset.range n, x ^ j / j.factorial ≤ (x / y) ^ n * Real.exp y := by
  sorry

/-- Poisson lower bound: `P(Poisson(ns²) < n) ≥ 1 - e^{-n(1-s)²}` for `0 ≤ s ≤ 1`. -/
theorem one_sub_exp_le_poisson (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - Real.exp (-(n * (1 - s) ^ 2)) ≤
      Real.exp (-(n * s ^ 2)) * ∑ j ∈ Finset.range n, ((n : ℝ) * s ^ 2) ^ j / j.factorial := by
  sorry

/-- The left side of Lemma 1.4 at `z₀ = w₀ = 1`, `ξ = η = -2√(log n)`:
`𝒦_n(s,s)/√n ≥ √n/2`, `s = 1 - 2√(log n)/√n`. -/
theorem lemma14_lhs_ge {n : ℕ} (hlog : 1 ≤ Real.log n) (hn : 4 * Real.log n ≤ n) :
    √n / 2 ≤ ‖corrKernel ginibreQ n (ginibrePoly n)
        (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n)
        (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n)‖ / √n := by
  sorry

/-- The printed right side of Lemma 1.4 at `z₀ = w₀ = 1`, `ξ = η = -2√(log n)` is
`≤ |C| √n / n`: `|S(z,z)| = 1/(2π(1-s²)) ≤ √n/2` and `e^{-8 log n} ≤ 1/n`. -/
theorem lemma14_rhs_le {n : ℕ} (hlog : 1 ≤ Real.log n) (hn : 4 * Real.log n ≤ n) (C : ℝ) :
    C * ‖(1 / (2 * π) : ℂ) / ((1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n) *
        conj (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n) - 1)‖ *
      Real.exp (-((-2 * √(Real.log n) : ℝ) : ℂ).re ^ 2 -
        ((-2 * √(Real.log n) : ℝ) : ℂ).re ^ 2) ≤ |C| * √n / n := by
  sorry

/-- **Lemma 1.4 as printed is false** (p. 9; NOTEBOOK N-07).  Ginibre ensemble
(`S(z,w) = 1/(2π(z w̄ - 1))`), `z₀ = w₀ = 1`, `ξ = η = -2√(log n)` (inside the droplet): the left
side is `≥ √n/2`, the printed right side is `≤ |C| √n/n`.  The proof fails at
`∫_0^∞ t e^{-2(x+t)²} dt = O(e^{-2x²})`, false for `x → -∞` (`lemma14_integral_not_isBigO`). -/
theorem lemma14_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ∀ ξ η : ℂ, ‖ξ‖ ≤ 2 * √(Real.log n) → ‖η‖ ≤ 2 * √(Real.log n) →
        (z₀ + z₀ * ξ / √n) * conj (w₀ + w₀ * η / √n) ≠ 1 →
        ‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / √n ≤
          C * ‖(1 / (2 * π) : ℂ) /
              ((z₀ + z₀ * ξ / √n) * conj (w₀ + w₀ * η / √n) - 1)‖ *
            Real.exp (-ξ.re ^ 2 - η.re ^ 2) := by
  rintro ⟨C, n₀, H⟩
  have h1 : ∀ᶠ n : ℕ in atTop, n₀ ≤ n := eventually_ge_atTop n₀
  have h2 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have h3 : ∀ᶠ n : ℕ in atTop, Real.log n ^ 1 / √n < 1 / 4 :=
    (tendsto_log_pow_div_sqrt 1).eventually_lt_const (by norm_num)
  have h4 : ∀ᶠ n : ℕ in atTop, 2 * |C| < n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * |C|)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (by exact_mod_cast hn)
  obtain ⟨n, hn₀, hlog, hsq, hC⟩ := (h1.and (h2.and (h3.and h4))).exists
  have hn1 : (1 : ℝ) ≤ n := by
    by_contra h
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (not_le.mp h).le
    linarith
  have hsqrt : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hspos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h4log : 4 * Real.log n ≤ n := by
    rw [pow_one, div_lt_iff₀ hspos] at hsq
    linarith
  have hξn : ‖((-2 * √(Real.log n) : ℝ) : ℂ)‖ ≤ 2 * √(Real.log n) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_two,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hne : (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n) *
      conj (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n) ≠ 1 := by
    have hs : (1 + 1 * ((-2 * √(Real.log n) : ℝ) : ℂ) / √n) =
        ((1 - 2 * √(Real.log n) / √n : ℝ) : ℂ) := by push_cast; ring
    rw [hs, Complex.conj_ofReal, ← Complex.ofReal_mul, Ne, Complex.ofReal_eq_one]
    have ha : 0 < 2 * √(Real.log n) / √n := by
      have : 0 < √(Real.log n) := Real.sqrt_pos.2 (by linarith)
      positivity
    have hb : 2 * √(Real.log n) / √n ≤ 1 := by
      rw [div_le_one hspos]
      have : √(4 * Real.log n) ≤ √(n : ℝ) := Real.sqrt_le_sqrt h4log
      rwa [Real.sqrt_mul' _ (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at this
    intro h
    nlinarith
  have HH := H n hn₀ 1 1 norm_one norm_one _ _ hξn hξn hne
  have key : √(n : ℝ) / 2 ≤ |C| * √n / n :=
    (lemma14_lhs_ge hlog h4log).trans (HH.trans (lemma14_rhs_le hlog h4log C))
  rw [le_div_iff₀ (by linarith)] at key
  nlinarith

/-! ## The integral of Lemma 6.3 -/

/-- The integrand of the proof of Lemma 6.3 as a function of `u = θ₁ - θ₂`:
`𝟙_{|arg e^{iu}| ≥ r} / |e^{iu} - 1|²` (`|arg e^{iu}|` is the circular distance). -/
noncomputable def lemma63G (r u : ℝ) : ℝ :=
  {v : ℝ | r ≤ |Complex.arg (cexp (v * I))|}.indicator (fun v => 1 / ‖cexp (v * I) - 1‖ ^ 2) u

theorem lemma63_integrand_eq (r θ₁ θ₂ : ℝ) :
    {u : ℝ × ℝ | r ≤ |Complex.arg (cexp ((u.1 - u.2) * I))|}.indicator
        (fun u => 1 / ‖cexp ((u.1 - u.2) * I) - 1‖ ^ 2) (θ₁, θ₂) = lemma63G r (θ₁ - θ₂) := by
  simp only [lemma63G, Set.indicator_apply, Set.mem_ofPred_eq, Complex.ofReal_sub]

theorem lemma63G_periodic (r : ℝ) : Function.Periodic (lemma63G r) (2 * π) := by
  intro u
  have : cexp (((u + 2 * π : ℝ) : ℂ) * I) = cexp ((u : ℂ) * I) := by
    simpa using Complex.exp_mul_I_periodic (u : ℂ)
  simp only [lemma63G, Set.indicator_apply, Set.mem_ofPred_eq, this]

/-- `|arg e^{iu}| = |u|` for `u ∈ [-π, π]` (at `u = -π`, `arg(-1) = π`). -/
theorem abs_arg_exp_mul_I {u : ℝ} (hu : u ∈ Icc (-π) π) : |Complex.arg (cexp (u * I))| = |u| := by
  sorry

/-- `|e^{iu} - 1|² = 4 sin²(u/2)`. -/
theorem norm_exp_mul_I_sub_one_sq (u : ℝ) : ‖cexp (u * I) - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
  sorry

/-- `G(u) = 1/(4 sin²(u/2))` for `r ≤ |u| ≤ π`. -/
theorem lemma63G_of_le {r u : ℝ} (hu : r ≤ |u|) (huπ : |u| ≤ π) :
    lemma63G r u = 1 / (4 * Real.sin (u / 2) ^ 2) := by
  sorry

/-- `G(u) = 0` for `|u| < r ≤ π`. -/
theorem lemma63G_of_lt {r u : ℝ} (hrπ : r ≤ π) (hu : |u| < r) : lemma63G r u = 0 := by
  sorry

/-- `(-½ cot(u/2))' = 1/(4 sin²(u/2))` where `sin(u/2) ≠ 0`. -/
theorem hasDerivAt_neg_half_cot_half {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) :
    HasDerivAt (fun v => -(1 / 2) * Real.cot (v / 2)) (1 / (4 * Real.sin (u / 2) ^ 2)) u := by
  sorry

/-- `∫_a^b du/(4 sin²(u/2)) = ½cot(a/2) - ½cot(b/2)` if `sin(u/2) ≠ 0` on `[a, b]`. -/
theorem integral_inv_four_sin_sq {a b : ℝ} (hab : a ≤ b)
    (hsin : ∀ u ∈ Icc a b, Real.sin (u / 2) ≠ 0) :
    ∫ u in a..b, 1 / (4 * Real.sin (u / 2) ^ 2) =
      -(1 / 2) * Real.cot (b / 2) - -(1 / 2) * Real.cot (a / 2) := by
  sorry

/-- `∫_{-π}^{π} 𝟙_{|u| ≥ r} du / |e^{iu} - 1|² = cot(r/2)` for `0 < r ≤ π`. -/
theorem integral_lemma63G {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    ∫ u in -π..π, lemma63G r u = Real.cot (r / 2) := by
  sorry

/-- For each `θ₁`, the inner integral is `cot(r/2)` (substitution `u = θ₁ - θ₂`, periodicity). -/
theorem integral_lemma63G_sub {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) (θ₁ : ℝ) :
    ∫ θ₂ in -π..π, lemma63G r (θ₁ - θ₂) = Real.cot (r / 2) := by
  rw [intervalIntegral.integral_comp_sub_left (lemma63G r) θ₁]
  have h := (lemma63G_periodic r).intervalIntegral_add_eq (θ₁ - π) (-π)
  rw [show θ₁ - π + 2 * π = θ₁ - -π by ring, show -π + 2 * π = π by ring] at h
  rw [h, integral_lemma63G hr hrπ]

/-- **The integral in the proof of Lemma 6.3** (p. 33; NOTEBOOK N-10), with the circular distance
`|arg e^{i(θ₁-θ₂)}| = d(z₀, w₀)` in place of the printed `|θ₁ - θ₂|` (with which the integral
diverges at the corners `θ₁ = -θ₂ = ±π`):
`∫_{-π}^{π} ∫_{-π}^{π} 𝟙_{d ≥ r} dθ₂ dθ₁ / |e^{i(θ₁-θ₂)} - 1|² = 2π cot(r/2)`, which is
`O(√(n / log n))` for `r = √(log n / n)`. -/
theorem lemma63_integral {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    ∫ θ₁ in -π..π, ∫ θ₂ in -π..π,
        {u : ℝ × ℝ | r ≤ |Complex.arg (cexp ((u.1 - u.2) * I))|}.indicator
          (fun u => 1 / ‖cexp ((u.1 - u.2) * I) - 1‖ ^ 2) (θ₁, θ₂) =
      2 * π * Real.cot (r / 2) := by
  simp_rw [lemma63_integrand_eq, integral_lemma63G_sub hr hrπ]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## Theorem 1.2: dilation invariance of the number variance -/

/-- `dA = π⁻¹ dx dy` is an additive Haar measure on `ℂ`. -/
instance isAddHaarMeasure_dA : Measure.IsAddHaarMeasure dA := by
  unfold dA
  exact Measure.IsAddHaarMeasure.smul _ (by simp) (by simp [Real.pi_pos])

/-- The joint density (3) of `Q_R(z) = |z|²/R²` at `R z` is a constant multiple of the Ginibre
joint density at `z`: each `|z_j - z_i|²` scales by `R²`, and `Q_R(R z_j) = |z_j|²`. -/
theorem jointDensity_smul {R : ℝ} (hR : R ≠ 0) (n : ℕ) (z : Fin n → ℂ) :
    jointDensity (fun w => ‖w‖ ^ 2 / R ^ 2) n (R • z) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, R ^ 2) * jointDensity ginibreQ n z := by
  simp only [jointDensity, weight, ginibreQ, Pi.smul_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hR), Finset.prod_mul_distrib]
  ring

/-- The push-forward under `z ↦ R z` of the unnormalised Ginibre law is a positive finite
multiple of the unnormalised law of `Q_R`. -/
theorem map_smul_withDensity_jointDensity {R : ℝ} (hR : R ≠ 0) (n : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      Measure.map (R • ·) ((Measure.pi fun _ : Fin n => dA).withDensity
          fun z => ENNReal.ofReal (jointDensity ginibreQ n z)) =
        c • (Measure.pi fun _ : Fin n => dA).withDensity
          fun z => ENNReal.ofReal (jointDensity (fun w => ‖w‖ ^ 2 / R ^ 2) n z) := by
  set μ := Measure.pi fun _ : Fin n => dA
  set k : ℝ := ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, R ^ 2
  have hk0 : 0 < k := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by positivity
  set a : ℝ≥0∞ := ENNReal.ofReal (abs (R ^ Module.finrank ℝ (Fin n → ℂ))⁻¹)
  have ha : Measure.map (R • ·) μ = a • μ := Measure.map_addHaar_smul μ hR
  have ha0 : a ≠ 0 := by
    simp only [a, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine ⟨ENNReal.ofReal k⁻¹ * a, mul_ne_zero (by simp [hk0]) ha0,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  let e : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) := (Homeomorph.smulOfNeZero R hR).toMeasurableEquiv
  have he : ⇑e = (R • ·) := rfl
  ext E hE
  rw [Measure.map_apply (measurable_const_smul R) hE,
    withDensity_apply _ (measurable_const_smul R hE), smul_apply, withDensity_apply _ hE,
    smul_eq_mul]
  have hpt : ∀ z, ENNReal.ofReal (jointDensity ginibreQ n z) =
      ENNReal.ofReal k⁻¹ *
        ENNReal.ofReal (jointDensity (fun w => ‖w‖ ^ 2 / R ^ 2) n (R • z)) := by
    intro z
    rw [jointDensity_smul hR, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      inv_mul_cancel₀ hk0.ne', one_mul]
  rw [← lintegral_indicator (measurable_const_smul R hE), ← lintegral_indicator hE]
  have : ∀ z, ((R • ·) ⁻¹' E).indicator
      (fun z => ENNReal.ofReal (jointDensity ginibreQ n z)) z =
      ENNReal.ofReal k⁻¹ * E.indicator
        (fun w => ENNReal.ofReal (jointDensity (fun w => ‖w‖ ^ 2 / R ^ 2) n w)) (e z) := by
    intro z
    by_cases hz : R • z ∈ E
    · rw [indicator_of_mem (by exact hz), he, indicator_of_mem hz, hpt]
    · rw [indicator_of_notMem (by exact hz), he, indicator_of_notMem hz, mul_zero]
  simp_rw [this]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map_equiv, he, ha,
    lintegral_smul_measure, smul_eq_mul, mul_assoc]

/-- The eigenvalue law (3) of `Q_R(z) = |z|²/R²` is the image of the Ginibre law under
`z ↦ R z` (the normalising constants cancel). -/
theorem eigenvalueLaw_smul {R : ℝ} (hR : R ≠ 0) (n : ℕ) :
    eigenvalueLaw (fun w => ‖w‖ ^ 2 / R ^ 2) n =
      Measure.map (R • ·) (eigenvalueLaw ginibreQ n) := by
  obtain ⟨c, hc0, hctop, hmap⟩ := map_smul_withDensity_jointDensity hR n
  have hZ : ∫⁻ z, ENNReal.ofReal (jointDensity ginibreQ n z) ∂(Measure.pi fun _ => dA) =
      c * ∫⁻ z, ENNReal.ofReal (jointDensity (fun w => ‖w‖ ^ 2 / R ^ 2) n z)
        ∂(Measure.pi fun _ => dA) := by
    have := congrArg (fun ν : Measure (Fin n → ℂ) => ν univ) hmap
    simpa [Measure.map_apply (measurable_const_smul R) MeasurableSet.univ] using this
  unfold eigenvalueLaw
  rw [Measure.map_smul, hmap, smul_smul, hZ, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop),
    mul_comm _ c, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
  exact (measurable_const_smul R).aemeasurable

/-- The extended variance is invariant under push-forward of the measure. -/
theorem evariance_map_of_measurable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω'} {S : Ω' → Ω} (hS : Measurable S) {X : Ω → ℝ} (hX : Measurable X) :
    ProbabilityTheory.evariance X (μ.map S) = ProbabilityTheory.evariance (X ∘ S) μ := by
  simp only [ProbabilityTheory.evariance]
  rw [integral_map hS.aemeasurable hX.aestronglyMeasurable,
    lintegral_map ((hX.sub_const _).eNorm.pow_const 2) hS]
  rfl

/-- `N_{D̄(0,R)}(R z) = N_{D̄(0,1)}(z)`. -/
theorem linearStatistic_closedBall_smul {R : ℝ} (hR : 0 < R) {n : ℕ} (z : Fin n → ℂ) :
    linearStatistic ((closedBall (0 : ℂ) R).indicator fun _ => 1) (R • z) =
      linearStatistic ((closedBall (0 : ℂ) 1).indicator fun _ => 1) z := by
  unfold linearStatistic
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : R • z j ∈ closedBall (0 : ℂ) R ↔ z j ∈ closedBall (0 : ℂ) 1 := by
    simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [Pi.smul_apply]
  by_cases h : z j ∈ closedBall (0 : ℂ) 1
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]

/-- **Dilation invariance**: the number variance of `D̄(0, R)` for `Q_R(z) = |z|²/R²` equals the
number variance of the unit disc for the Ginibre ensemble. -/
theorem numberVariance_dilate {R : ℝ} (hR : 0 < R) (n : ℕ) :
    numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n (closedBall 0 R) =
      numberVariance ginibreQ n (closedBall 0 1) := by
  unfold numberVariance
  have hX : Measurable
      (linearStatistic (n := n) ((closedBall (0 : ℂ) R).indicator fun _ => 1)) := by
    unfold linearStatistic
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator measurableSet_closedBall).comp (measurable_pi_apply j)
  rw [eigenvalueLaw_smul hR.ne', evariance_map_of_measurable (measurable_const_smul R) hX]
  congr 1
  funext z
  exact linearStatistic_closedBall_smul hR z

/-- **Theorem 1.2 (p. 7) is false as printed** (NOTEBOOK N-08). For `Q_R(z) = |z|²/R²` (the Ginibre
ensemble dilated by `R`) the droplet is the closed disc `S_Q = D̄(0, R)`, `ΔQ = 1/R²`,
`φ(z) = z/R`, so `dω = |φ'| dℋ¹ = R⁻¹ dℋ¹` on `∂S_Q`, and `A_n(0) = S_Q`; the printed right side
is `f(0)/(2π√π) ∫_{∂S_Q} √ΔQ dω = f(0)/(R√π)`. It depends on `R`, while the number variance does
not (the law (3) is invariant under the dilation `z ↦ R z`), so the printed formula cannot hold
for two radii. (With arc length `dℋ¹` in place of `dω` the right side is `f(0)/√π` for all `R`.) -/
theorem theorem12_printed_false :
    ¬ ∀ R : ℝ, 0 < R →
      Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
          numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n (closedBall 0 R)) atTop
        (𝓝 (ENNReal.ofReal (edgeProfile 0 / (R * √π)))) := by
  intro H
  have h1 := H 1 one_pos
  have h2 := H 2 two_pos
  simp_rw [numberVariance_dilate one_pos] at h1
  simp_rw [numberVariance_dilate two_pos] at h2
  have := tendsto_nhds_unique h1 h2
  rw [edgeProfile_zero] at this
  have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at this
  field_simp at this
  norm_num at this

end CS
