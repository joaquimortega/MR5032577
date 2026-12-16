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
  rw [trapezoid_cell_eq hh hF hF' hF'']
  have hle : c ≤ c + h := by linarith
  have key : ‖∫ t in c..c + h, (((t - c) * (c + h - t) / 2 : ℝ) : ℂ) * F'' t‖ ≤
      ∫ t in c..c + h, M * ((t - c) * (c + h - t) / 2) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hle
    · refine Eventually.of_forall fun t ht => ?_
      have ht' : t ∈ Icc c (c + h) := Ioc_subset_Icc_self ht
      have hK : 0 ≤ (t - c) * (c + h - t) / 2 := by
        have h1 := ht'.1
        have h2 := ht'.2
        have : 0 ≤ (t - c) * (c + h - t) := mul_nonneg (by linarith) (by linarith)
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM t ht') hK
    · exact (by fun_prop : Continuous fun t : ℝ =>
        M * ((t - c) * (c + h - t) / 2)).intervalIntegrable _ _
  have hI : ∫ t in c..c + h, M * ((t - c) * (c + h - t) / 2) = M * h ^ 3 / 12 := by
    have hP : ∀ t ∈ uIcc c (c + h), HasDerivAt
        (fun t : ℝ => M * ((t - c) ^ 2 * h / 4 - (t - c) ^ 3 / 6))
        (M * ((t - c) * (c + h - t) / 2)) t := by
      intro t _
      have h1 := ((hasDerivAt_id' t).sub_const c).pow 2
      have h2 := ((hasDerivAt_id' t).sub_const c).pow 3
      have h3 := ((h1.mul_const h).div_const 4).sub (h2.div_const 6)
      refine (h3.const_mul M).congr_deriv ?_
      simp only [Nat.add_one_sub_one, Nat.cast_ofNat, pow_one]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
      ((by fun_prop : Continuous fun t : ℝ =>
        M * ((t - c) * (c + h - t) / 2)).intervalIntegrable _ _)]
    ring
  rw [hI] at key
  exact key

/-- Telescoping the trapezoid weights: `∑_{j<m} (h/2)(F(jh) + F(jh+h)) =
h ∑_{j=1}^m F(jh) + (h/2)(F(0) - F(mh))`. -/
theorem sum_trapezoid_weights (F : ℝ → ℂ) (h : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((h / 2 : ℝ) : ℂ) * (F (j * h) + F (j * h + h)) =
      (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) + ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have : ((m + 1 : ℕ) : ℝ) * h = m * h + h := by push_cast; ring
    rw [this]
    generalize ∑ x ∈ Finset.Icc 1 m, F (x * h) = S
    generalize F (m * h + h) = A
    generalize F (m * h) = B
    push_cast
    ring

/-- The composite trapezoid error as a sum of cell errors. -/
theorem trapezoid_sum_sub_integral {F : ℝ → ℂ} {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hF : ContinuousOn F (Icc 0 (m * h))) :
    (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) - (∫ t in (0 : ℝ)..m * h, F t) +
        ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h)) =
      ∑ j ∈ Finset.range m,
        (((h / 2 : ℝ) : ℂ) * (F (j * h) + F (j * h + h)) - ∫ t in (j * h)..(j * h + h), F t) := by
  rw [Finset.sum_sub_distrib, sum_trapezoid_weights]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) * h) (n := m) (fun k hk => by
      apply ContinuousOn.intervalIntegrable
      refine hF.mono ?_
      have hk' : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk
      have h0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
      have h1 : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
        push_cast; nlinarith
      have h2 : ((k + 1 : ℕ) : ℝ) * h ≤ m * h := by
        push_cast; exact mul_le_mul_of_nonneg_right hk' hh
      rw [uIcc_of_le h1]
      exact Icc_subset_Icc h0 h2)
  have hconv : ∑ j ∈ Finset.range m, ∫ t in (j * h)..(j * h + h), F t =
      ∫ t in (0 : ℝ)..m * h, F t := by
    rw [← show (((0 : ℕ) : ℝ) * h) = 0 by simp] at *
    rw [← hadj]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring_nf
  rw [hconv]
  ring

/-- **The composite trapezoid rule** (p. 17, corrected, NOTEBOOK N-09): for `F : ℝ → ℂ` of class
`C²` on `[0, L]`, `L = m h`, `h ≥ 0`,
`|h ∑_{j=1}^m F(jh) - ∫_0^L F + (h/2)(F(0) - F(L))| ≤ L h² sup_{[0,L]} |F''| / 12`. -/
theorem norm_trapezoid_le {F F' F'' : ℝ → ℂ} {h M : ℝ} {m : ℕ} (hh : 0 ≤ h)
    (hF : ∀ t ∈ Icc 0 (m * h), HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Icc 0 (m * h), HasDerivAt F' (F'' t) t)
    (hF'' : ContinuousOn F'' (Icc 0 (m * h))) (hM : ∀ t ∈ Icc 0 (m * h), ‖F'' t‖ ≤ M) :
    ‖(h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) - (∫ t in (0 : ℝ)..m * h, F t) +
        ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h))‖ ≤ m * h * h ^ 2 * M / 12 := by
  have hFc : ContinuousOn F (Icc 0 (m * h)) := fun t ht =>
    (hF t ht).continuousAt.continuousWithinAt
  rw [trapezoid_sum_sub_integral hh hFc]
  refine (norm_sum_le _ _).trans ?_
  have hsub : ∀ j ∈ Finset.range m, Icc ((j : ℝ) * h) (j * h + h) ⊆ Icc 0 (m * h) := by
    intro j hj
    have hj' : (j + 1 : ℝ) ≤ m := by exact_mod_cast Finset.mem_range.1 hj
    apply Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hh)
    nlinarith
  have hcell : ∀ j ∈ Finset.range m,
      ‖((h / 2 : ℝ) : ℂ) * (F (j * h) + F (j * h + h)) - ∫ t in (j * h)..(j * h + h), F t‖ ≤
        M * h ^ 3 / 12 := fun j hj =>
    norm_trapezoid_cell_le hh (fun t ht => hF t (hsub j hj ht)) (fun t ht => hF' t (hsub j hj ht))
      (hF''.mono (hsub j hj)) (fun t ht => hM t (hsub j hj ht))
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply le_of_eq
  ring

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
  exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_gaussF a b β t).continuousAt

theorem continuous_gaussF'' (a b β : ℝ) : Continuous (gaussF'' a b β) := by
  unfold gaussF'' gaussPhi'
  have := continuous_gaussF a b β
  fun_prop

theorem norm_gaussF (a b β t : ℝ) :
    ‖gaussF a b β t‖ = Real.exp (-(a + t) ^ 2 - (b + t) ^ 2) := by
  rw [gaussF, Complex.norm_exp]
  congr 1
  simp [Complex.add_re, sq]

theorem norm_gaussF_le_exp (a b β t : ℝ) : ‖gaussF a b β t‖ ≤ Real.exp (-(a + t) ^ 2) := by
  rw [norm_gaussF]
  exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (b + t)])

theorem norm_gaussF_le_one (a b β t : ℝ) : ‖gaussF a b β t‖ ≤ 1 := by
  exact (norm_gaussF_le_exp a b β t).trans
    (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (a + t)]))

theorem norm_gaussF''_le (a b β t : ℝ) :
    ‖gaussF'' a b β t‖ ≤ (2 * |a + t| + 2 * |b + t| + |β|) ^ 2 + 4 := by
  have hφ : ‖gaussPhi' a b β t‖ ≤ 2 * |a + t| + 2 * |b + t| + |β| := by
    unfold gaussPhi'
    have e1 : ‖(-2 : ℂ) * ((a : ℂ) + t)‖ = 2 * |a + t| := by
      rw [norm_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      simp
    have e2 : ‖(2 : ℂ) * ((b : ℂ) + t)‖ = 2 * |b + t| := by
      rw [norm_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      simp
    have e3 : ‖(β : ℂ) * I‖ = |β| := by simp
    calc ‖-2 * ((a : ℂ) + t) - 2 * ((b : ℂ) + t) + β * I‖
        ≤ ‖-2 * ((a : ℂ) + t) - 2 * ((b : ℂ) + t)‖ + ‖(β : ℂ) * I‖ := norm_add_le _ _
      _ ≤ ‖(-2 : ℂ) * ((a : ℂ) + t)‖ + ‖(2 : ℂ) * ((b : ℂ) + t)‖ + ‖(β : ℂ) * I‖ := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by rw [e1, e2, e3]
  rw [gaussF'', norm_mul]
  have h1 : ‖gaussPhi' a b β t ^ 2 - 4‖ ≤ ‖gaussPhi' a b β t‖ ^ 2 + 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    simp
  have h2 := norm_gaussF_le_one a b β t
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hφ 2
  calc ‖gaussPhi' a b β t ^ 2 - 4‖ * ‖gaussF a b β t‖
      ≤ (‖gaussPhi' a b β t‖ ^ 2 + 4) * 1 := by
        apply mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ _ := by linarith

theorem gaussF_zero (a b β : ℝ) : gaussF a b β 0 = ((Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ) := by
  unfold gaussF
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem integrable_gaussF (a b β : ℝ) : Integrable (gaussF a b β) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-1 * (t + a) ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).comp_add_right a
  refine Integrable.mono' h1 (continuous_gaussF a b β).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  refine (norm_gaussF_le_exp a b β t).trans (le_of_eq ?_)
  congr 1
  ring

/-- The tail of the integral: `|∫_L^∞ F| ≤ e^{-(a+L)²}/(a+L)` when `a + L > 0`. -/
theorem norm_integral_Ioi_gaussF_le (a b β : ℝ) {L : ℝ} (hL : 0 < a + L) :
    ‖∫ t in Ioi L, gaussF a b β t‖ ≤ Real.exp (-(a + L) ^ 2) / (a + L) := by
  set c := a + L with hc
  have hpt : ∀ t ∈ Ioi L, ‖gaussF a b β t‖ ≤ Real.exp (-c * a) * Real.exp ((-c) * t) := by
    intro t ht
    have ht' : L < t := ht
    refine (norm_gaussF_le_exp a b β t).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : c ≤ a + t := by rw [hc]; linarith
    nlinarith
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * a) * Real.exp ((-c) * t)) (Ioi L) :=
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) L).const_mul _
  refine (norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0) L]
  rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  rw [hc]
  ring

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
  have hI := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := (m : ℝ) * h)
    (integrable_gaussF a b β).integrableOn (integrable_gaussF a b β).integrableOn
  rw [← hI, gaussF_zero]
  push_cast
  ring

/-- The trapezoid rule for `gaussF`, with `sup_{[0, mh]} |F''| ≤ (2|a| + 2|b| + |β| + 4mh)² + 4`. -/
theorem norm_trap_gaussF_le (a b β : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    ‖(h : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * h) -
          (∫ t in (0 : ℝ)..m * h, gaussF a b β t) +
        ((h / 2 : ℝ) : ℂ) * (gaussF a b β 0 - gaussF a b β (m * h))‖ ≤
      m * h * h ^ 2 * ((2 * |a| + 2 * |b| + |β| + 4 * (m * h)) ^ 2 + 4) / 12 := by
  have hM : ∀ t ∈ Icc 0 ((m : ℝ) * h), ‖gaussF'' a b β t‖ ≤
      (2 * |a| + 2 * |b| + |β| + 4 * (m * h)) ^ 2 + 4 := by
    intro t ht
    refine (norm_gaussF''_le a b β t).trans ?_
    have ht0 : |t| = t := abs_of_nonneg ht.1
    have h1 : |a + t| ≤ |a| + t := by have := abs_add_le a t; linarith
    have h2 : |b + t| ≤ |b| + t := by have := abs_add_le b t; linarith
    have h3 : 2 * |a + t| + 2 * |b + t| + |β| ≤ 2 * |a| + 2 * |b| + |β| + 4 * (m * h) := by
      linarith [ht.2]
    have := pow_le_pow_left₀ (by positivity) h3 2
    linarith
  exact norm_trapezoid_le hh (fun t _ => hasDerivAt_gaussF a b β t)
    (fun t _ => hasDerivAt_gaussF' a b β t) (continuous_gaussF'' a b β).continuousOn hM

/-- The cut-off point `L = ⌊√n log n⌋₊ · γ/√n` satisfies `L ≤ γ log n`. -/
theorem floor_mul_step_le {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n) ≤ γ * Real.log n := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hm : (⌊√n * Real.log n⌋₊ : ℝ) ≤ √n * Real.log n := Nat.floor_le (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h0 | hpos
  · rw [← h0, div_zero, mul_zero]
    exact mul_nonneg hγ hl
  · calc (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n) ≤ √n * Real.log n * (γ / √n) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = γ * Real.log n := by field_simp

/-- The cut-off point `L = ⌊√n log n⌋₊ · γ/√n` satisfies `L > γ log n - γ/√n`. -/
theorem sub_lt_floor_mul_step {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    γ * Real.log n - γ / √n < (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n) := by
  have h1 : √n * Real.log n - 1 < ⌊√n * Real.log n⌋₊ := Nat.sub_one_lt_floor _
  calc γ * Real.log n - γ / √n = (√n * Real.log n - 1) * (γ / √n) := by field_simp
    _ < _ := mul_lt_mul_of_pos_right h1 (by positivity)

/-- The trapezoid part of the error of Lemma 4.2: `≤ (γ³((2+4γ)²+4)/12) S² log n / n`,
`S = |a| + |b| + |β| + log n`. -/
theorem lemma42_trap_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hlog : 1 ≤ Real.log n) (a b β : ℝ) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, gaussF a b β (j * (γ / √n)) -
          (∫ t in (0 : ℝ)..⌊√n * Real.log n⌋₊ * (γ / √n), gaussF a b β t) +
        ((γ / √n / 2 : ℝ) : ℂ) *
          (gaussF a b β 0 - gaussF a b β (⌊√n * Real.log n⌋₊ * (γ / √n)))‖ ≤
      γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 * (|a| + |b| + |β| + Real.log n) ^ 2 *
        Real.log n / n := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp at hlog
      linarith
    · exact h0
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hh : 0 ≤ γ / √n := by positivity
  refine (norm_trap_gaussF_le a b β hh _).trans ?_
  have hL := floor_mul_step_le hγ.le n
  have hha := abs_nonneg a
  have hhb := abs_nonneg b
  have hhβ := abs_nonneg β
  have h1 : 2 * |a| + 2 * |b| + |β| +
      4 * ((⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n)) ≤ (2 + 4 * γ) * (|a| + |b| + |β| + Real.log n) := by
    nlinarith [mul_nonneg hγ.le hha, mul_nonneg hγ.le hhb, mul_nonneg hγ.le hhβ]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (2 * |a| + 2 * |b| + |β| + 4 * ((⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n))) ^ 2 + 4 ≤
      ((2 + 4 * γ) ^ 2 + 4) * (|a| + |b| + |β| + Real.log n) ^ 2 := by
    nlinarith
  have hh2 : (γ / √n) ^ 2 = γ ^ 2 / n := by rw [div_pow, Real.sq_sqrt hN.le]
  rw [hh2]
  calc (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n) * (γ ^ 2 / n) *
        ((2 * |a| + 2 * |b| + |β| + 4 * ((⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n))) ^ 2 + 4) / 12
      ≤ (γ * Real.log n) * (γ ^ 2 / n) *
        (((2 + 4 * γ) ^ 2 + 4) * (|a| + |b| + |β| + Real.log n) ^ 2) / 12 := by
        gcongr
    _ = _ := by field_simp

/-- `1 ≤ log n` as soon as `n ≥ 16`. -/
theorem one_le_log_of_sixteen_le {n : ℕ} (hn : (16 : ℝ) ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The right endpoint term and the tail `∫_L^∞` of Lemma 4.2 are `≤ (γ/2 + 1)/n` when
`a ≥ -(γ/2) log n` (then `a + L ≥ (γ/4) log n`). -/
theorem lemma42_endpoint_tail_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : (16 : ℝ) ≤ n)
    (hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n) {a : ℝ} (ha : -(γ / 2 * Real.log n) ≤ a)
    (b β : ℝ) :
    ‖((γ / √n / 2 : ℝ) : ℂ) * gaussF a b β (⌊√n * Real.log n⌋₊ * (γ / √n))‖ +
        ‖∫ t in Ioi ((⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n)), gaussF a b β t‖ ≤
      (γ / 2 + 1) / n := by
  have hN : (0 : ℝ) < n := by linarith
  have hs4 : 4 ≤ √(n : ℝ) := by
    have h16 : √(16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h16]
    exact Real.sqrt_le_sqrt hn
  have hh0 : 0 < γ / √n := by positivity
  have hh4 : γ / √n ≤ γ / 4 := div_le_div_of_nonneg_left hγ.le (by norm_num) hs4
  have hl1 : 1 ≤ Real.log n := one_le_log_of_sixteen_le hn
  have hg4 : 4 ≤ Real.log n * γ := by
    have : 4 / γ ≤ Real.log n := by
      have : 0 ≤ 16 / γ ^ 2 := by positivity
      linarith
    exact (div_le_iff₀ hγ).1 this
  have hg16 : 16 ≤ Real.log n * γ ^ 2 := by
    have : 16 / γ ^ 2 ≤ Real.log n := by
      have : 0 ≤ 4 / γ := by positivity
      linarith
    exact (div_le_iff₀ (by positivity)).1 this
  have hL := floor_mul_step_le hγ.le n
  have hL1 := sub_lt_floor_mul_step hγ (n := n) (by exact_mod_cast (by linarith : (1 : ℝ) ≤ n))
  set L := (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n)
  have hc1 : γ * Real.log n / 4 ≤ a + L := by nlinarith
  have hc3 : Real.log n ≤ (γ * Real.log n / 4) ^ 2 := by
    have : 0 ≤ (Real.log n * γ ^ 2 - 16) * Real.log n := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hsq : Real.log n ≤ (a + L) ^ 2 :=
    hc3.trans (pow_le_pow_left₀ (by linarith) hc1 2)
  have hexp : Real.exp (-(a + L) ^ 2) ≤ 1 / n := by
    calc Real.exp (-(a + L) ^ 2) ≤ Real.exp (-Real.log n) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / n := by rw [Real.exp_neg, Real.exp_log hN, one_div]
  have hE : ‖((γ / √n / 2 : ℝ) : ℂ) * gaussF a b β L‖ ≤ γ / 2 * (1 / n) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc γ / √n / 2 * ‖gaussF a b β L‖ ≤ γ / 2 * Real.exp (-(a + L) ^ 2) := by
          exact mul_le_mul (by linarith : γ / √n / 2 ≤ γ / 2) (norm_gaussF_le_exp a b β L)
            (norm_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hT : ‖∫ t in Ioi L, gaussF a b β t‖ ≤ 1 / n := by
    refine (norm_integral_Ioi_gaussF_le a b β (by linarith)).trans ?_
    exact (div_le_self (Real.exp_pos _).le (by linarith)).trans hexp
  calc _ ≤ γ / 2 * (1 / n) + 1 / n := add_le_add hE hT
    _ = (γ / 2 + 1) / n := by ring

/-- Lemma 4.2 for one `n`, with explicit constant `C₀ = γ³((2+4γ)² + 4)/12 + γ/2 + 1`, under
`n ≥ 16` and `log n ≥ 4/γ + 16/γ²`.  Only the lower bound on `a` is used. -/
theorem lemma42_bound {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : (16 : ℝ) ≤ n)
    (hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n) {a b β : ℝ} (ha : -(γ / 2 * Real.log n) ≤ a) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, gaussF a b β (j * (γ / √n))
        - ((∫ t in Ioi (0 : ℝ), gaussF a b β t)
          - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
      (γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 + γ / 2 + 1) *
        (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n := by
  have hN : (0 : ℝ) < n := by linarith
  have hl1 : 1 ≤ Real.log n := one_le_log_of_sixteen_le hn
  rw [show γ / (2 * √n) = γ / √n / 2 by ring, lemma42_decomp]
  have hT := lemma42_trap_le hγ hl1 a b β
  have hE := lemma42_endpoint_tail_le hγ hn hlog ha b β
  have hS : 1 ≤ (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n := by
    have h1 : 1 ≤ |a| + |b| + |β| + Real.log n := by
      linarith [abs_nonneg a, abs_nonneg b, abs_nonneg β]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) hl1
  have tri : ∀ x y z : ℂ, ‖x + y - z‖ ≤ ‖x‖ + (‖y‖ + ‖z‖) := fun x y z =>
    (norm_sub_le _ _).trans (by linarith [norm_add_le x y])
  refine (tri _ _ _).trans ?_
  have h2 : (γ / 2 + 1) / n ≤
      (γ / 2 + 1) * ((|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n) / n := by
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith
  have : (γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 + γ / 2 + 1) *
      (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n =
      γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 * (|a| + |b| + |β| + Real.log n) ^ 2 *
        Real.log n / n + (γ / 2 + 1) * ((|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n) / n := by
    ring
  rw [this]
  linarith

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
  refine ⟨γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 + γ / 2 + 1,
    max 16 ⌈Real.exp (4 / γ + 16 / γ ^ 2)⌉₊, fun n hn a b β ha => ?_⟩
  have hn16 : (16 : ℝ) ≤ n := by
    have : 16 ≤ n := le_of_max_le_left hn
    exact_mod_cast this
  have hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n := by
    have h1 : ⌈Real.exp (4 / γ + 16 / γ ^ 2)⌉₊ ≤ n := le_of_max_le_right hn
    have h2 : Real.exp (4 / γ + 16 / γ ^ 2) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rwa [Real.le_log_iff_exp_le (by linarith)]
  rw [lemma42_sum_eq]
  exact lemma42_bound hγ hn16 hlog ha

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
  unfold gaussF
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- `∫_0^∞ e^{-2(t-c)²} dt ≥ ∫_c^{c+1} e^{-2(t-c)²} dt ≥ e^{-2}` for `c ≥ 0`. -/
theorem exp_neg_two_le_integral_Ioi {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-2) ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (t - c) ^ 2) := by
  have hf : Integrable (fun t : ℝ => Real.exp (-2 * (t - c) ^ 2)) :=
    (integrable_exp_neg_mul_sq two_pos).comp_sub_right c
  have h1 : ∫ t in Ioc c (c + 1), Real.exp (-2 * (t - c) ^ 2) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (t - c) ^ 2) :=
    setIntegral_mono_set hf.integrableOn (ae_of_all _ fun t => (Real.exp_pos _).le)
      (ae_of_all _ (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hc)))
  refine le_trans ?_ h1
  rw [← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1)]
  have h2 : ∫ t in c..c + 1, Real.exp (-2) ≤ ∫ t in c..c + 1, Real.exp (-2 * (t - c) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hf.intervalIntegrable ?_
    intro t ht
    apply Real.exp_le_exp.2
    nlinarith [ht.1, ht.2]
  refine le_trans (le_of_eq ?_) h2
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- For `a = b = -2γ log n`, `β = 0` the Riemann sum is `≤ 1/(2γ log n)`: every node lies at
distance `≥ γ log n` to the left of the peak. -/
theorem norm_sum_gaussF_neg_neg_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hlog : 0 < Real.log n) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊,
        gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 (j * (γ / √n))‖ ≤
      1 / (2 * γ * Real.log n) := by
  have hL := floor_mul_step_le hγ.le n
  have hh : 0 ≤ γ / √n := by positivity
  have hγl : 0 ≤ γ * Real.log n := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊,
      ‖gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 (j * (γ / √n))‖ ≤
        Real.exp (-(2 * γ ^ 2 * Real.log n ^ 2)) := by
    intro j hj
    have hjm : (j : ℝ) ≤ ⌊√n * Real.log n⌋₊ := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    have hjh : j * (γ / √n) ≤ γ * Real.log n := (mul_le_mul_of_nonneg_right hjm hh).trans hL
    rw [gaussF_neg_neg_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    nlinarith
  have hsum : ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊,
      gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 (j * (γ / √n))‖ ≤
        ⌊√n * Real.log n⌋₊ * Real.exp (-(2 * γ ^ 2 * Real.log n ^ 2)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  have hx : 0 < 2 * γ ^ 2 * Real.log n ^ 2 := by positivity
  have hE : Real.exp (-(2 * γ ^ 2 * Real.log n ^ 2)) ≤ 1 / (2 * γ ^ 2 * Real.log n ^ 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hx
      (by linarith [Real.add_one_le_exp (2 * γ ^ 2 * Real.log n ^ 2)])
  calc γ / √n * ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊,
        gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 (j * (γ / √n))‖
      ≤ γ / √n * (⌊√n * Real.log n⌋₊ * Real.exp (-(2 * γ ^ 2 * Real.log n ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hh
    _ = ((⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n)) * Real.exp (-(2 * γ ^ 2 * Real.log n ^ 2)) := by ring
    _ ≤ (γ * Real.log n) * Real.exp (-(2 * γ ^ 2 * Real.log n ^ 2)) :=
        mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
    _ ≤ (γ * Real.log n) * (1 / (2 * γ ^ 2 * Real.log n ^ 2)) := mul_le_mul_of_nonneg_left hE hγl
    _ = 1 / (2 * γ * Real.log n) := by field_simp

/-- Linear-algebra step of `lemma42_printed_false`: the integral is not small. -/
theorem printed_false_aux (S I E : ℂ) (r : ℝ) (hA : Real.exp (-2) ≤ ‖I‖)
    (hB : ‖S‖ ≤ Real.exp (-2) / 4) (hC : ‖E‖ ≤ Real.exp (-2) / 4)
    (hD : ‖S - (I - E)‖ ≤ r) (hr : r < Real.exp (-2) / 4) : False := by
  have hI : I = S - (S - (I - E)) + E := by ring
  have h1 : ‖I‖ ≤ ‖S‖ + ‖S - (I - E)‖ + ‖E‖ := by
    conv_lhs => rw [hI]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have := Real.exp_pos (-2)
  linarith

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
  rintro ⟨C, n₀, H⟩
  have e2 : ∀ᶠ n : ℕ in atTop, max 1 (2 * Real.exp 2 / γ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have e3 : ∀ᶠ n : ℕ in atTop,
      |C| * (4 * γ + 1) ^ 2 * (Real.log n ^ 3 / √n) < Real.exp (-2) / 4 := by
    have := (tendsto_log_pow_div_sqrt 3).const_mul (|C| * (4 * γ + 1) ^ 2)
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  have e4 : ∀ᶠ n : ℕ in atTop, γ / 2 * (Real.log n ^ 0 / √n) < Real.exp (-2) / 4 := by
    have := (tendsto_log_pow_div_sqrt 0).const_mul (γ / 2)
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨n, hn₀, hℓ, h3, h4⟩ :=
    ((eventually_ge_atTop n₀).and (e2.and (e3.and e4))).exists
  have hℓ1 : 1 ≤ Real.log n := (le_max_left _ _).trans hℓ
  have hℓ2 : 2 * Real.exp 2 / γ ≤ Real.log n := (le_max_right _ _).trans hℓ
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact absurd hℓ1 (by simp)
    · exact h0
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have HH := H n hn₀ (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0
  rw [lemma42_sum_eq] at HH
  change ‖_ - ((∫ t in Ioi (0 : ℝ), gaussF (-(2 * γ * Real.log n))
    (-(2 * γ * Real.log n)) 0 t) - _)‖ ≤ _ at HH
  have hA : Real.exp (-2) ≤ ‖∫ t in Ioi (0 : ℝ),
      gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 t‖ := by
    simp_rw [gaussF_neg_neg_zero]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs.2 (Or.inl (exp_neg_two_le_integral_Ioi (by positivity)))
  have hB : ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊,
      gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 (j * (γ / √n))‖ ≤
        Real.exp (-2) / 4 := by
    refine (norm_sum_gaussF_neg_neg_le hγ (by linarith)).trans ?_
    have h1 : 4 * Real.exp 2 ≤ 2 * γ * Real.log n := by
      have := (div_le_iff₀ hγ).1 hℓ2
      linarith
    have h2 : 1 / (2 * γ * Real.log n) ≤ 1 / (4 * Real.exp 2) :=
      one_div_le_one_div_of_le (by positivity) h1
    refine h2.trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
  have hC : ‖(((γ / (2 * √n) * Real.exp (-(-(2 * γ * Real.log n)) ^ 2 -
      (-(2 * γ * Real.log n)) ^ 2)) : ℝ) : ℂ)‖ ≤ Real.exp (-2) / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [pow_zero] at h4
    calc γ / (2 * √n) * Real.exp (-(-(2 * γ * Real.log n)) ^ 2 - (-(2 * γ * Real.log n)) ^ 2)
        ≤ γ / (2 * √n) * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (2 * γ * Real.log n)])
      _ = γ / 2 * (1 / √n) := by field_simp
      _ ≤ _ := h4.le
  have hsq : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have habs : |-(2 * γ * Real.log n)| = 2 * γ * Real.log n := by
    rw [abs_neg]
    exact abs_of_nonneg (by positivity)
  have hr : C * (|-(2 * γ * Real.log n)| + |-(2 * γ * Real.log n)| + |(0 : ℝ)| +
      Real.log n) ^ 2 * Real.log n / n < Real.exp (-2) / 4 := by
    rw [habs, abs_zero]
    refine lt_of_le_of_lt ?_ h3
    calc C * (2 * γ * Real.log n + 2 * γ * Real.log n + 0 + Real.log n) ^ 2 * Real.log n / n
        = C * ((4 * γ + 1) ^ 2 * Real.log n ^ 3) / n := by ring
      _ ≤ |C| * ((4 * γ + 1) ^ 2 * Real.log n ^ 3) / n := by
          gcongr
          exact le_abs_self C
      _ ≤ |C| * ((4 * γ + 1) ^ 2 * Real.log n ^ 3) / √n :=
          div_le_div_of_nonneg_left (by positivity) hs hsq
      _ = |C| * (4 * γ + 1) ^ 2 * (Real.log n ^ 3 / √n) := by ring
  exact printed_false_aux _ _ _ _ hA hB hC HH hr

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
  rintro ⟨C, n₀, H⟩
  obtain ⟨C', n₁, H'⟩ := lemma42 hγ
  have e3 : ∀ᶠ n : ℕ in atTop, (|C| + |C'|) * (Real.log n ^ 3 / √n) < γ / 2 := by
    have := (tendsto_log_pow_div_sqrt 3).const_mul (|C| + |C'|)
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  have e2 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n, hn₀, hn₁, hℓ, h3⟩ :=
    ((eventually_ge_atTop n₀).and ((eventually_ge_atTop n₁).and (e2.and e3))).exists
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact absurd hℓ (by simp)
    · exact h0
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h0 : -(γ / 2 * Real.log n) ≤ 0 := by nlinarith
  have H1 := H n hn₀ 0 0 0 h0 h0
  have H2 := H' n hn₁ 0 0 0 h0
  generalize ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
      cexp (-((0 : ℝ) + j * γ / √n) ^ 2 - ((0 : ℝ) + j * γ / √n) ^ 2 +
        (0 : ℝ) * (j * γ / √n) * I) = S at H1 H2
  generalize ∫ t in Ioi (0 : ℝ), cexp (-((0 : ℝ) + t) ^ 2 - ((0 : ℝ) + t) ^ 2 +
      (0 : ℝ) * t * I) = J at H1 H2
  have hE : ‖(((γ / (2 * √n) * Real.exp (-(0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ) : ℂ)‖ ≤
      ‖S - (J - (((γ / (2 * √n) * Real.exp (-(0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ) : ℂ))‖ +
        ‖S - J‖ := by
    have := norm_sub_le (S - (J - (((γ / (2 * √n) *
      Real.exp (-(0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ) : ℂ))) (S - J)
    convert this using 2
    ring
  have hEn : ‖(((γ / (2 * √n) * Real.exp (-(0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ) : ℂ)‖ =
      γ / (2 * √n) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp
  rw [hEn] at hE
  simp only [abs_zero, add_zero, zero_add] at H1 H2
  have hl0 : 0 ≤ Real.log n ^ 3 / n := by positivity
  have h1 : γ / (2 * √n) ≤ ((|C| + |C'|) * Real.log n ^ 3) / n := by
    have hC1 : C * Real.log n ^ 2 * Real.log n / n ≤ |C| * (Real.log n ^ 3 / n) := by
      calc C * Real.log n ^ 2 * Real.log n / n = C * (Real.log n ^ 3 / n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C) hl0
    have hC2 : C' * Real.log n ^ 2 * Real.log n / n ≤ |C'| * (Real.log n ^ 3 / n) := by
      calc C' * Real.log n ^ 2 * Real.log n / n = C' * (Real.log n ^ 3 / n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C') hl0
    calc γ / (2 * √n) ≤ _ := hE
      _ ≤ C' * Real.log n ^ 2 * Real.log n / n + C * Real.log n ^ 2 * Real.log n / n :=
          add_le_add H2 H1
      _ ≤ |C'| * (Real.log n ^ 3 / n) + |C| * (Real.log n ^ 3 / n) := add_le_add hC2 hC1
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by linarith)] at h1
  have hn2 : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (by linarith)).symm
  have h2 : γ * √n ≤ 2 * ((|C| + |C'|) * Real.log n ^ 3) := by
    have : γ * √n * √n ≤ 2 * ((|C| + |C'|) * Real.log n ^ 3) * √n := by
      calc γ * √n * √n = γ * n := by rw [mul_assoc, ← hn2]
        _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hs
  have h4 : γ / 2 ≤ (|C| + |C'|) * (Real.log n ^ 3 / √n) := by
    rw [← mul_div_assoc, le_div_iff₀ hs]
    nlinarith
  linarith

end CS
