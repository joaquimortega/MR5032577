/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Lemma 4.2: a Riemann sum of a Gaussian

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. 2026, Lemma 4.2 (p. 17).  Blueprint:
`blueprint/M10_RiemannSum.md`.

With `h = γ/√n`, `m = ⌊√n log n⌋₊` and `F(t) = exp(-(a+t)² - (b+t)² + iβt)` (`a = Re ξ`,
`b = Re η`, `β = √n α`, `γ = γ₀`), Lemma 4.2 compares `h ∑_{j=1}^m F(jh)` with `∫_0^∞ F`.

* The composite trapezoid rule for `C²` functions `ℝ → ℂ` (Peano kernel form):
  `trapezoid_cell_eq`, `norm_trapezoid_le`.
* `lemma42`: the corrected Lemma 4.2 (NOTEBOOK N-09): the endpoint term
  `-(γ/(2√n)) e^{-a²-b²}` is present, and the uniformity is for `a ≥ -(γ/2) log n` (one-sided).
* `lemma42_printed_false`: the printed uniformity "for `ξ, η ∈ ℂ`" is false
  (`a = b = -2γ log n`, `β = 0`).
* `lemma42_printed_endpoint_false`: the lemma exactly as printed in the PDF, without the endpoint
  term, is false even in the corrected range (`a = b = β = 0`).
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## The composite trapezoid rule -/

/-- The trapezoid rule on one cell `[c, c + h]` in Peano kernel form:
`(h/2)(F(c) + F(c+h)) - ∫_c^{c+h} F = ∫_c^{c+h} K F''` with `K(t) = (t-c)(c+h-t)/2 ≥ 0`. -/
theorem trapezoid_cell_eq {F F' F'' : ℝ → ℂ} {c h : ℝ} (hh : 0 ≤ h)
    (hF : ∀ t ∈ Icc c (c + h), HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Icc c (c + h), HasDerivAt F' (F'' t) t)
    (hF'' : ContinuousOn F'' (Icc c (c + h))) :
    ((h / 2 : ℝ) : ℂ) * (F c + F (c + h)) - ∫ t in c..c + h, F t =
      ∫ t in c..c + h, (((t - c) * (c + h - t) / 2 : ℝ) : ℂ) * F'' t := by
  have hle : c ≤ c + h := by linarith
  have hu : uIcc c (c + h) = Icc c (c + h) := uIcc_of_le hle
  have hFc : ContinuousOn F (Icc c (c + h)) := fun t ht =>
    (hF t ht).continuousAt.continuousWithinAt
  -- `Φ = K F' - K' F` has derivative `K F'' + F`, since `K'' = -1`.
  set Φ : ℝ → ℂ := fun t => (((t - c) * (c + h - t) / 2 : ℝ) : ℂ) * F' t
      - ((h / 2 - (t - c) : ℝ) : ℂ) * F t with hΦ
  have hderiv : ∀ t ∈ uIcc c (c + h), HasDerivAt Φ
      ((((t - c) * (c + h - t) / 2 : ℝ) : ℂ) * F'' t + F t) t := by
    intro t ht
    rw [hu] at ht
    have hK : HasDerivAt (fun t : ℝ => (((t - c) * (c + h - t) / 2 : ℝ) : ℂ))
        (((h / 2 - (t - c)) : ℝ) : ℂ) t := by
      have : HasDerivAt (fun t : ℝ => ((t - c) * (c + h - t) / 2 : ℝ)) (h / 2 - (t - c)) t := by
        have h1 := ((hasDerivAt_id' t).sub_const c).mul ((hasDerivAt_id' t).const_sub (c + h))
        convert h1.div_const 2 using 1
        ring
      exact this.ofReal_comp
    have hK' : HasDerivAt (fun t : ℝ => ((h / 2 - (t - c) : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) t := by
      have : HasDerivAt (fun t : ℝ => (h / 2 - (t - c) : ℝ)) (-1) t := by
        convert ((hasDerivAt_id' t).sub_const c).const_sub (h / 2) using 1
      exact this.ofReal_comp
    convert (hK.mul (hF' t ht)).sub (hK'.mul (hF t ht)) using 1
    push_cast; ring
  have hcont : Continuous fun t : ℝ => (((t - c) * (c + h - t) / 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hint : IntervalIntegrable
      (fun t => (((t - c) * (c + h - t) / 2 : ℝ) : ℂ) * F'' t + F t) volume c (c + h) := by
    apply ContinuousOn.intervalIntegrable
    rw [hu]
    exact (hcont.continuousOn.mul hF'').add hFc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hFi : IntervalIntegrable F volume c (c + h) := (hu ▸ hFc).intervalIntegrable
  have hKi : IntervalIntegrable (fun t => (((t - c) * (c + h - t) / 2 : ℝ) : ℂ) * F'' t)
      volume c (c + h) := by
    apply ContinuousOn.intervalIntegrable
    rw [hu]
    exact hcont.continuousOn.mul hF''
  rw [intervalIntegral.integral_add hKi hFi] at hFTC
  simp only [hΦ] at hFTC
  push_cast at hFTC ⊢
  linear_combination -hFTC

/-- The error of the trapezoid rule on one cell: `≤ M h³/12` if `‖F''‖ ≤ M` on the cell. -/
theorem norm_trapezoid_cell_le {F F' F'' : ℝ → ℂ} {c h M : ℝ} (hh : 0 ≤ h)
    (hF : ∀ t ∈ Icc c (c + h), HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Icc c (c + h), HasDerivAt F' (F'' t) t)
    (hF'' : ContinuousOn F'' (Icc c (c + h))) (hM : ∀ t ∈ Icc c (c + h), ‖F'' t‖ ≤ M) :
    ‖((h / 2 : ℝ) : ℂ) * (F c + F (c + h)) - ∫ t in c..c + h, F t‖ ≤ M * h ^ 3 / 12 := by
  sorry

/-- Telescoping the trapezoid weights: `∑_{j<m} (h/2)(F(jh) + F(jh+h)) =
h ∑_{j=1}^m F(jh) + (h/2)(F(0) - F(mh))`. -/
theorem sum_trapezoid_weights (F : ℝ → ℂ) (h : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((h / 2 : ℝ) : ℂ) * (F (j * h) + F (j * h + h)) =
      (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) + ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h)) := by
  sorry

/-- The composite trapezoid error as a sum of cell errors. -/
theorem trapezoid_sum_sub_integral {F : ℝ → ℂ} {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hF : ContinuousOn F (Icc 0 (m * h))) :
    (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) - (∫ t in (0 : ℝ)..m * h, F t) +
        ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h)) =
      ∑ j ∈ Finset.range m,
        (((h / 2 : ℝ) : ℂ) * (F (j * h) + F (j * h + h)) - ∫ t in (j * h)..(j * h + h), F t) := by
  sorry

/-- **The composite trapezoid rule** (p. 17, corrected, NOTEBOOK N-09): for `F : ℝ → ℂ` of class
`C²` on `[0, L]`, `L = m h`, `h ≥ 0`,
`|h ∑_{j=1}^m F(jh) - ∫_0^L F + (h/2)(F(0) - F(L))| ≤ L h² sup_{[0,L]} |F''| / 12`. -/
theorem norm_trapezoid_le {F F' F'' : ℝ → ℂ} {h M : ℝ} {m : ℕ} (hh : 0 ≤ h)
    (hF : ∀ t ∈ Icc 0 (m * h), HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Icc 0 (m * h), HasDerivAt F' (F'' t) t)
    (hF'' : ContinuousOn F'' (Icc 0 (m * h))) (hM : ∀ t ∈ Icc 0 (m * h), ‖F'' t‖ ≤ M) :
    ‖(h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) - (∫ t in (0 : ℝ)..m * h, F t) +
        ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h))‖ ≤ m * h * h ^ 2 * M / 12 := by
  sorry

/-! ## The integrand of Lemma 4.2 -/

/-- The integrand `F(t) = exp(-(a+t)² - (b+t)² + iβt)` of Lemma 4.2 (p. 17), with `a = Re ξ`,
`b = Re η`, `β = √n α`. -/
noncomputable def gaussF (a b β t : ℝ) : ℂ := cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I)

/-- The derivative of the exponent of `gaussF`: `φ'(t) = -2(a+t) - 2(b+t) + iβ`. -/
noncomputable def gaussPhi' (a b β t : ℝ) : ℂ := -2 * (a + t) - 2 * (b + t) + β * I

/-- `F' = φ' F`. -/
noncomputable def gaussF' (a b β t : ℝ) : ℂ := gaussPhi' a b β t * gaussF a b β t

/-- `F'' = (φ'² + φ'') F = (φ'² - 4) F`. -/
noncomputable def gaussF'' (a b β t : ℝ) : ℂ := (gaussPhi' a b β t ^ 2 - 4) * gaussF a b β t

theorem hasDerivAt_gaussF (a b β t : ℝ) : HasDerivAt (gaussF a b β) (gaussF' a b β t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id' t).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => -((a : ℂ) + t) ^ 2 - ((b : ℂ) + t) ^ 2 + β * t * I)
      (gaussPhi' a b β t) t := by
    have := (((h1.const_add (a : ℂ)).pow 2).neg.sub ((h1.const_add (b : ℂ)).pow 2)).add
      ((h1.const_mul (β : ℂ)).mul_const I)
    convert this using 1
    simp only [gaussPhi']
    ring
  rw [gaussF', mul_comm]
  exact h2.cexp

theorem hasDerivAt_gaussF' (a b β t : ℝ) : HasDerivAt (gaussF' a b β) (gaussF'' a b β t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id' t).ofReal_comp
  have hφ : HasDerivAt (gaussPhi' a b β) (-4) t := by
    have := ((h1.const_add (a : ℂ)).const_mul (-2)).sub ((h1.const_add (b : ℂ)).const_mul 2)
    have := this.add_const ((β : ℂ) * I)
    convert this using 1
    · funext s; simp only [gaussPhi', Pi.sub_apply]
    · ring
  have := hφ.mul (hasDerivAt_gaussF a b β t)
  rw [gaussF'']
  convert this using 1
  · funext s; rfl
  · rw [gaussF']; ring

theorem continuous_gaussF (a b β : ℝ) : Continuous (gaussF a b β) := by
  sorry

theorem continuous_gaussF'' (a b β : ℝ) : Continuous (gaussF'' a b β) := by
  sorry

theorem norm_gaussF (a b β t : ℝ) :
    ‖gaussF a b β t‖ = Real.exp (-(a + t) ^ 2 - (b + t) ^ 2) := by
  rw [gaussF, Complex.norm_exp]
  congr 1
  simp [Complex.add_re, sq]

theorem norm_gaussF_le_exp (a b β t : ℝ) : ‖gaussF a b β t‖ ≤ Real.exp (-(a + t) ^ 2) := by
  sorry

theorem norm_gaussF_le_one (a b β t : ℝ) : ‖gaussF a b β t‖ ≤ 1 := by
  sorry

theorem norm_gaussF''_le (a b β t : ℝ) :
    ‖gaussF'' a b β t‖ ≤ (2 * |a + t| + 2 * |b + t| + |β|) ^ 2 + 4 := by
  sorry

theorem gaussF_zero (a b β : ℝ) : gaussF a b β 0 = ((Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ) := by
  sorry

theorem integrable_gaussF (a b β : ℝ) : Integrable (gaussF a b β) := by
  sorry

/-- The tail of the integral: `|∫_L^∞ F| ≤ e^{-(a+L)²}/(a+L)` when `a + L > 0`. -/
theorem norm_integral_Ioi_gaussF_le (a b β : ℝ) {L : ℝ} (hL : 0 < a + L) :
    ‖∫ t in Ioi L, gaussF a b β t‖ ≤ Real.exp (-(a + L) ^ 2) / (a + L) := by
  sorry

/-! ## Lemma 4.2 (corrected) -/

/-- The sum of Lemma 4.2, written with `gaussF` and the step `h = γ/√n`. -/
theorem lemma42_sum_eq (γ a b β : ℝ) (n m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((γ / √n : ℝ) : ℂ) *
        cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I) =
      ((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * (γ / √n)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gaussF]
  push_cast
  ring_nf

/-- The error of Lemma 4.2 = trapezoid error + right endpoint term - tail. -/
theorem lemma42_decomp (a b β h : ℝ) (m : ℕ) :
    (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * h) -
        ((∫ t in Ioi (0 : ℝ), gaussF a b β t) - ((h / 2 * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ)) =
      ((h : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * h) -
            (∫ t in (0 : ℝ)..m * h, gaussF a b β t) +
          ((h / 2 : ℝ) : ℂ) * (gaussF a b β 0 - gaussF a b β (m * h))) +
        ((h / 2 : ℝ) : ℂ) * gaussF a b β (m * h) - ∫ t in Ioi ((m : ℝ) * h), gaussF a b β t := by
  sorry

/-- The trapezoid rule for `gaussF`, with `sup_{[0, mh]} |F''| ≤ (2|a| + 2|b| + |β| + 4mh)² + 4`. -/
theorem norm_trap_gaussF_le (a b β : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    ‖(h : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * h) -
          (∫ t in (0 : ℝ)..m * h, gaussF a b β t) +
        ((h / 2 : ℝ) : ℂ) * (gaussF a b β 0 - gaussF a b β (m * h))‖ ≤
      m * h * h ^ 2 * ((2 * |a| + 2 * |b| + |β| + 4 * (m * h)) ^ 2 + 4) / 12 := by
  sorry

/-- The cut-off point `L = ⌊√n log n⌋₊ · γ/√n` satisfies `L ≤ γ log n`. -/
theorem floor_mul_step_le {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n) ≤ γ * Real.log n := by
  sorry

/-- The cut-off point `L = ⌊√n log n⌋₊ · γ/√n` satisfies `L > γ log n - γ/√n`. -/
theorem sub_lt_floor_mul_step {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    γ * Real.log n - γ / √n < (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n) := by
  sorry

/-- The trapezoid part of the error of Lemma 4.2: `≤ (γ³((2+4γ)²+4)/12) S² log n / n`,
`S = |a| + |b| + |β| + log n`. -/
theorem lemma42_trap_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hlog : 1 ≤ Real.log n) (a b β : ℝ) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, gaussF a b β (j * (γ / √n)) -
          (∫ t in (0 : ℝ)..⌊√n * Real.log n⌋₊ * (γ / √n), gaussF a b β t) +
        ((γ / √n / 2 : ℝ) : ℂ) *
          (gaussF a b β 0 - gaussF a b β (⌊√n * Real.log n⌋₊ * (γ / √n)))‖ ≤
      γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 * (|a| + |b| + |β| + Real.log n) ^ 2 *
        Real.log n / n := by
  sorry

/-- The right endpoint term and the tail `∫_L^∞` of Lemma 4.2 are `≤ (γ/2 + 1)/n` when
`a ≥ -(γ/2) log n` (then `a + L ≥ (γ/4) log n`). -/
theorem lemma42_endpoint_tail_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : (16 : ℝ) ≤ n)
    (hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n) {a : ℝ} (ha : -(γ / 2 * Real.log n) ≤ a)
    (b β : ℝ) :
    ‖((γ / √n / 2 : ℝ) : ℂ) * gaussF a b β (⌊√n * Real.log n⌋₊ * (γ / √n))‖ +
        ‖∫ t in Ioi ((⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n)), gaussF a b β t‖ ≤
      (γ / 2 + 1) / n := by
  sorry

/-- Lemma 4.2 for one `n`, with explicit constant `C₀ = γ³((2+4γ)² + 4)/12 + γ/2 + 1`, under
`n ≥ 16` and `log n ≥ 4/γ + 16/γ²`.  Only the lower bound on `a` is used. -/
theorem lemma42_bound {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : (16 : ℝ) ≤ n)
    (hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n) {a b β : ℝ} (ha : -(γ / 2 * Real.log n) ≤ a) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, gaussF a b β (j * (γ / √n))
        - ((∫ t in Ioi (0 : ℝ), gaussF a b β t)
          - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
      (γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 + γ / 2 + 1) *
        (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n := by
  sorry

/-- **Lemma 4.2, corrected** (p. 17; NOTEBOOK N-09, N-17).  With `h = γ/√n`,
`m = ⌊√n log n⌋₊`, uniformly for `a ≥ -(γ/2) log n`, `b ∈ ℝ` and `β ∈ ℝ`:
`h ∑_{j=1}^m F(jh) = ∫_0^∞ F - (γ/(2√n)) e^{-a²-b²} + O((|a|+|b|+|β|+log n)² log n / n)`.
The printed statement omits the endpoint term `-(γ/(2√n)) e^{-a²-b²}` (the TeX has it, with the
wrong sign in its Euler–Maclaurin display) and claims uniformity for all `ξ, η ∈ ℂ`. -/
theorem lemma42 {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ, -(γ / 2 * Real.log n) ≤ a →
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n := by
  sorry

/-! ## The printed forms of Lemma 4.2 are false -/

/-- `log^k n / √n → 0`. -/
theorem tendsto_log_pow_div_sqrt (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ k / √n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n => ?_)
  simp [Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- For `a = b = -c`, `β = 0` the integrand is the real Gaussian `e^{-2(t-c)²}`. -/
theorem gaussF_neg_neg_zero (c t : ℝ) :
    gaussF (-c) (-c) 0 t = ((Real.exp (-2 * (t - c) ^ 2) : ℝ) : ℂ) := by
  sorry

/-- `∫_0^∞ e^{-2(t-c)²} dt ≥ ∫_c^{c+1} e^{-2(t-c)²} dt ≥ e^{-2}` for `c ≥ 0`. -/
theorem exp_neg_two_le_integral_Ioi {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-2) ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (t - c) ^ 2) := by
  sorry

/-- For `a = b = -2γ log n`, `β = 0` the Riemann sum is `≤ 1/(2γ log n)`: every node lies at
distance `≥ γ log n` to the left of the peak. -/
theorem norm_sum_gaussF_neg_neg_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hlog : 0 < Real.log n) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊,
        gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 (j * (γ / √n))‖ ≤
      1 / (2 * γ * Real.log n) := by
  sorry

/-- **Lemma 4.2 as stated ("uniformly for `ξ, η ∈ ℂ`") is false** (p. 17; NOTEBOOK N-09):
for `a = b = -2γ log n`, `β = 0` the sum is `O(e^{-2γ² log² n})` while `∫_0^∞ F ≥ e^{-2}`,
and the right side tends to `0`.  (The endpoint term is the corrected one; without it the
statement is false as well, see `lemma42_printed_endpoint_false`.) -/
theorem lemma42_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ,
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n := by
  sorry

/-- **Lemma 4.2 exactly as printed in the PDF is false** (p. 17; NOTEBOOK N-09): without the
endpoint term `-(γ/(2√n)) e^{-a²-b²}` the estimate fails already at `a = b = β = 0`, even in the
corrected range `a, b ≥ -(γ/2) log n`: the error is `γ/(2√n) + O(log³ n / n)`. -/
theorem lemma42_printed_endpoint_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ, -(γ / 2 * Real.log n) ≤ a →
      -(γ / 2 * Real.log n) ≤ b →
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I)‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n := by
  sorry

end CS
