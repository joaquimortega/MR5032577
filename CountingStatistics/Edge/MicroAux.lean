/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Outer
import CountingStatistics.Erfc

/-!
# Tools for the microscopic limit at the edge

Blueprint: `blueprint/M19_EdgeKernel.md`, 7.2. A Riemann sum of Gaussian exponentials with
convergent coefficients (`CS.Edge.tendsto_riemann_exp`), the integral
`∫₀^∞ e^{-τX/a - τ²/(2a²)} dτ` (`CS.Edge.integral_Ioi_exp_eq_erfc`), and the factorization
`F_k(ζ) = F₀(ζ) ζ^{-k} e^{(k²/n) G₁}` (`CS.Edge.edgeF_eq_zero_mul`).
-/

open MeasureTheory Metric Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace CS
namespace Edge

/-- The integral of a step function with steps of length `1/s`. -/
theorem integral_step (g : ℕ → ℂ) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ t in (0 : ℝ)..(m / s), g ⌈t * s⌉₊ =
      ((1 / s : ℝ) : ℂ) * ∑ j ∈ Finset.range m, g (j + 1) := by
  have key : ∀ j : ℕ, EqOn (fun t : ℝ => g ⌈t * s⌉₊) (fun _ => g (j + 1))
      (uIoc ((j : ℝ) / s) ((j + 1 : ℕ) / s)) := by
    intro j t ht
    have hle : (j : ℝ) / s ≤ (j + 1 : ℕ) / s := by gcongr; simp
    rw [uIoc_of_le hle] at ht
    have h1 : (j : ℝ) < t * s := (div_lt_iff₀ hs).1 ht.1
    have h2 : t * s ≤ (j + 1 : ℕ) := (le_div_iff₀ hs).1 ht.2
    have : ⌈t * s⌉₊ = j + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      exact ⟨by simpa using h1, h2⟩
    simp only [this]
  have hint : ∀ j < m, IntervalIntegrable (fun t : ℝ => g ⌈t * s⌉₊) volume
      ((j : ℝ) / s) ((j + 1 : ℕ) / s) := fun j _ =>
    (intervalIntegrable_const (c := g (j + 1))).congr (key j).symm
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => g ⌈t * s⌉₊) (a := fun j : ℕ => (j : ℝ) / s) (n := m) hint
  simp only [Nat.cast_zero, zero_div] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_congr_ae (g := fun _ => g (j + 1))
    (Eventually.of_forall fun t ht => key j ht), intervalIntegral.integral_const,
    Complex.real_smul]
  congr 2
  push_cast
  ring

/-- **Riemann sums** of `e^{ατ + βτ²}` on `[0, M]` with nodes `(j+1)/√n` and coefficients which
converge to `α` and `β`. -/
theorem tendsto_riemann_exp {α β : ℂ} {x y : ℕ → ℂ}
    (hx : Tendsto (fun n : ℕ => (√n : ℂ) * x n) atTop (𝓝 α))
    (hy : Tendsto y atTop (𝓝 β)) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n : ℕ => ((1 / √n : ℝ) : ℂ) * ∑ j ∈ Finset.range ⌊M * √n⌋₊,
      cexp (((j + 1 : ℕ) : ℂ) * x n + ((j + 1 : ℕ) : ℂ) ^ 2 / n * y n)) atTop
      (𝓝 (∫ t in (0 : ℝ)..M, cexp (α * t + β * t ^ 2))) := by
  set g : ℕ → ℕ → ℂ := fun n k => cexp ((k : ℂ) * x n + (k : ℂ) ^ 2 / n * y n) with hg
  set F : ℕ → ℝ → ℂ := fun n => indicator (Iic ((⌊M * √n⌋₊ : ℝ) / √n))
    (fun t => g n ⌈t * √n⌉₊) with hF
  have hs : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs' : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- the argument in terms of `τ = k / √n`
  have harg : ∀ n : ℕ, 0 < √(n : ℝ) → ∀ k : ℕ, g n k =
      cexp (((k / √n : ℝ) : ℂ) * ((√n : ℂ) * x n) + ((k / √n : ℝ) : ℂ) ^ 2 * y n) := by
    intro n hn k
    have h0 : (√(n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : (√(n : ℝ) : ℂ) ^ 2 = n := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
    simp only [hg]
    congr 1
    push_cast
    rw [div_pow, h1]
    field_simp
  have heq : ∀ᶠ n : ℕ in atTop, ∫ t in (0 : ℝ)..M, F n t = ((1 / √n : ℝ) : ℂ) *
      ∑ j ∈ Finset.range ⌊M * √n⌋₊, g n (j + 1) := by
    filter_upwards [hs] with n hn
    have h1 : (⌊M * √n⌋₊ : ℝ) / √n ≤ M := (div_le_iff₀ hn).2 (Nat.floor_le (by positivity))
    have h0 : 0 ≤ (⌊M * √n⌋₊ : ℝ) / √n := by positivity
    rw [← integral_step (g n) hn, intervalIntegral.integral_of_le hM,
      intervalIntegral.integral_of_le h0, hF]
    simp only
    rw [setIntegral_indicator measurableSet_Iic]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, c.trans h1⟩, c⟩
  refine Tendsto.congr' heq ?_
  -- bounds
  have hbx := hx.norm.eventually (gt_mem_nhds (lt_add_one ‖α‖))
  have hby := hy.norm.eventually (gt_mem_nhds (lt_add_one ‖β‖))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => Real.exp ((M + 1) * (‖α‖ + 1) + (M + 1) ^ 2 * (‖β‖ + 1))) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => ?_
    refine (Measurable.indicator ?_ measurableSet_Iic).aestronglyMeasurable
    exact (measurable_from_nat (f := g n)).comp
      (Nat.measurable_ceil.comp (measurable_id.mul_const _))
  · filter_upwards [hs, hbx, hby, hs'.eventually_ge_atTop 1] with n hn h1 h2 h3
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hM] at ht
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [harg n hn, Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_))
    have hk : (⌈t * √n⌉₊ : ℝ) / √n ≤ M + 1 := by
      rw [div_le_iff₀ hn]
      have := (Nat.ceil_lt_add_one (a := t * √n) (by nlinarith [ht.1])).le
      nlinarith [ht.2]
    have hk0 : 0 ≤ (⌈t * √n⌉₊ : ℝ) / √n := by positivity
    rw [norm_mul _ ((√n : ℂ) * x n), norm_mul _ (y n), norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hk0]
    gcongr
  · have hne : ∀ᵐ t : ℝ, t ≠ M := Measure.ae_ne volume M
    filter_upwards [hne] with t htM ht
    rw [uIoc_of_le hM] at ht
    have htM' : t < M := lt_of_le_of_ne ht.2 htM
    have hc : Tendsto (fun n : ℕ => (⌈t * √n⌉₊ : ℝ) / √n) atTop (𝓝 t) :=
      (tendsto_nat_ceil_mul_div_atTop ht.1.le).comp hs'
    have hf : Tendsto (fun n : ℕ => (⌊M * √n⌋₊ : ℝ) / √n) atTop (𝓝 M) :=
      (tendsto_nat_floor_mul_div_atTop hM).comp hs'
    have hlim : Tendsto (fun n : ℕ => cexp ((((⌈t * √n⌉₊ : ℝ) / √n : ℝ) : ℂ) *
        ((√n : ℂ) * x n) + (((⌈t * √n⌉₊ : ℝ) / √n : ℝ) : ℂ) ^ 2 * y n)) atTop
        (𝓝 (cexp (α * t + β * t ^ 2))) := by
      have hc' := (Complex.continuous_ofReal.tendsto t).comp hc
      have := (Complex.continuous_exp.tendsto _).comp ((hc'.mul hx).add ((hc'.pow 2).mul hy))
      rw [mul_comm α, mul_comm β]
      exact this
    refine hlim.congr' ?_
    filter_upwards [hs, hf.eventually (lt_mem_nhds htM')] with n hn h1
    simp only [hF]
    rw [indicator_of_mem (show t ∈ Iic ((⌊M * √n⌋₊ : ℝ) / √n) from h1.le), harg n hn]

/-- Completing the square in the limit integrand. -/
private theorem exp_square {a : ℝ} (ha : 0 < a) (X : ℂ) (t : ℝ) :
    cexp (-(X / a) * t + ((-(1 / (2 * a ^ 2)) : ℝ) : ℂ) * t ^ 2) =
      cexp (X ^ 2 / 2) * cexp (-(X / (√2 : ℂ) + ((1 / (√2 * a) : ℝ) : ℂ) * t) ^ 2) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : (√2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2' : (√2 : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  have e : X / (√2 : ℂ) + ((1 / (√2 * a) : ℝ) : ℂ) * t = (X + t / a) / (√2 : ℂ) := by
    push_cast; field_simp
  rw [← Complex.exp_add, e, div_pow, h2]
  congr 1
  push_cast
  field_simp
  ring

/-- `τ ↦ e^{-τX/a - τ²/(2a²)}` is integrable. -/
theorem integrable_exp_edge {a : ℝ} (ha : 0 < a) (X : ℂ) :
    Integrable (fun t : ℝ => cexp (-(X / a) * t + ((-(1 / (2 * a ^ 2)) : ℝ) : ℂ) * t ^ 2)) := by
  simp_rw [exp_square ha]
  refine Integrable.const_mul ?_ _
  have := (integrable_cexp_neg_add_sq (X / (√2 : ℂ))).comp_mul_left'
    (R := 1 / (√2 * a)) (by positivity)
  simpa only [Complex.ofReal_mul] using this

/-- `∫₀^∞ e^{-τX/a - τ²/(2a²)} dτ = a √(π/2) e^{X²/2} erfc(X/√2)`. -/
theorem integral_Ioi_exp_eq_erfc {a : ℝ} (ha : 0 < a) (X : ℂ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(X / a) * t + ((-(1 / (2 * a ^ 2)) : ℝ) : ℂ) * t ^ 2) =
      ((√π * √2 * a / 2 : ℝ) : ℂ) * (cexp (X ^ 2 / 2) * erfc (X / (√2 : ℂ))) := by
  simp_rw [exp_square ha]
  rw [integral_const_mul, integral_cexp_neg_add_mul_sq _ (by positivity : 0 < 1 / (√2 * a)),
    show √π / (2 * (1 / (√2 * a))) = √π * √2 * a / 2 by field_simp]
  ring

/-- `F_k(ζ) = F₀(ζ) ζ^{-k} e^{(k²/n) G₁(ζ)}`. -/
theorem edgeF_eq_zero_mul (Qh Eh Gh : ℂ → ℂ) (n k : ℕ) (ζ : ℂ) :
    edgeF Qh Eh Gh n k ζ =
      edgeF Qh Eh Gh n 0 ζ * (ζ⁻¹ ^ k * cexp ((k : ℂ) ^ 2 / n * Gh ζ⁻¹)) := by
  simp only [edgeF, edgeE]
  rw [Complex.exp_add ((n : ℂ) / 2 * Qh ζ⁻¹ + Eh ζ⁻¹)]
  simp only [Nat.cast_zero, pow_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, zero_mul, add_zero]
  ring

/-- `|F₀|² e^{-nQ}` in the coordinates `ζ = e^{v+iθ}`. -/
theorem norm_sq_edgeF_zero_mul_weight (Q : ℂ → ℝ) (ψ Qh Eh Gh : ℂ → ℂ) (n : ℕ) (v θ : ℝ) :
    ‖edgeF Qh Eh Gh n 0 (eexp v θ)‖ ^ 2 * weight Q n (ψ (eexp v θ)) = (√(2 * π))⁻¹ * √n *
      Real.exp (-(n * edgeD Q ψ Qh v θ) + 2 * (Eh (eexp (-v) (-θ))).re) := by
  rw [norm_sq_edgeF, weight, mul_assoc, ← Real.exp_add, edgeD]
  congr 2
  simp only [Nat.cast_zero]
  ring

end Edge
end CS
