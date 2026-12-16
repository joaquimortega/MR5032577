/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Polarization.Local

/-!
# Consequences of the first-order approximation (14)–(15)

From the first-order approximation of the kernel near the diagonal (the field
`KernelEstimates.firstOrder`) and the uniform bounds for the polarization
(`CS.exists_polarizationBounds`): `B₀(w, w̄) = ΔQ(w)`, `|B₀(z, w̄) - ΔQ(w)| ≤ Λ|z - w|`,
`|B₁| ≤ C₁` and `Re (Q(z, w̄) - Q(z)/2 - Q(w)/2) = -ΔQ(w)|z - w|²/2 + O(|z - w|³)`.
This gives the diagonal asymptotics (16) on compact sets (`CS.norm_diag_sub_le`) and a corrected
form of the Berezin asymptotics (21) (`CS.norm_sq_sub_modelKernel_le`, with a relative error
`O(|z - w|)` that (21) omits; NOTEBOOK N-12).  Both are pinned in `blueprint/README.md` §4.

## Main results

* `CS.norm_diag_sub_le`: `|K_n(w,w)| = n ΔQ(w) + O(1)` uniformly on compact subsets of the bulk.
* `CS.norm_sq_sub_modelKernel_le`: `|K_n(z,w)|² = (1 + O(|z-w| + n|z-w|³ + 1/n)) n² ΔQ(w)²
  e^{-nΔQ(w)|z-w|²} + O(e^{-cn|z-w|²}) + O(n⁻²)` for `w ∈ L`, `|z - w| ≤ M log n / √n`.

Blueprint: `blueprint/M04a_Polarization.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- On the diagonal the exponent of (15) vanishes:
`𝒦¹_n(w, w) = n B₀(w, w̄) + B₁(w, w̄)`. -/
theorem firstOrderKernel_self {Q : ℂ → ℝ} {Q₂ : ℂ × ℂ → ℂ} {w : ℂ} (hw : Q₂ (w, conj w) = Q w)
    (n : ℕ) :
    firstOrderKernel Q Q₂ n w w = n * polB0 Q₂ w (conj w) + polB1 Q₂ w (conj w) := by
  have h0 : (n : ℂ) * ((Q w : ℂ) - (Q w : ℂ) / 2 - (Q w : ℂ) / 2) = 0 := by ring
  rw [firstOrderKernel, hw, h0, Complex.exp_zero, mul_one]

/-- `|𝒦¹_n(z, w)| = |n B₀(z, w̄) + B₁(z, w̄)| e^{n Re (Q(z, w̄) - Q(z)/2 - Q(w)/2)}`. -/
theorem norm_firstOrderKernel (Q : ℂ → ℝ) (Q₂ : ℂ × ℂ → ℂ) (n : ℕ) (z w : ℂ) :
    ‖firstOrderKernel Q Q₂ n z w‖ =
      ‖(n : ℂ) * polB0 Q₂ z (conj w) + polB1 Q₂ z (conj w)‖ *
        Real.exp (n * ((Q₂ (z, conj w)).re - Q z / 2 - Q w / 2)) := by
  rw [firstOrderKernel, norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

/-- `||a|² - |b|²| ≤ |a - b| (2|b| + |a - b|)`. -/
theorem abs_norm_sq_sub_norm_sq_le (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (2 * ‖b‖ + ‖a - b‖) := by
  have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h2 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    have := norm_sub_norm_le a b
    linarith
  rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  calc _ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by gcongr
    _ ≤ ‖a - b‖ * (2 * ‖b‖ + ‖a - b‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- The amplitude of (15): `|n b₀ + b₁|² = n² a² (1 + O(r + 1/n))` when `|b₀ - a| ≤ Λ r` and
`|b₁| ≤ C₁`, with an explicit constant. -/
theorem abs_norm_sq_amp_sub_le {n : ℕ} (hn : 1 ≤ n) {a a₀ a₁ Λ C₁ ρ r : ℝ} {b₀ b₁ : ℂ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (ha₁ : a ≤ a₁) (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hr : 0 ≤ r)
    (hrρ : r ≤ ρ) (hb₀ : ‖b₀ - a‖ ≤ Λ * r) (hb₁ : ‖b₁‖ ≤ C₁) :
    |‖(n : ℂ) * b₀ + b₁‖ ^ 2 - n ^ 2 * a ^ 2| ≤
      (Λ + C₁) * (2 * a₁ + Λ * ρ + C₁) / a₀ ^ 2 * (r + 1 / n) * (n ^ 2 * a ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 ≤ a := ha₀.le.trans ha
  have ha₁0 : 0 ≤ a₁ := ha0.trans ha₁
  have hρ : 0 ≤ ρ := hr.trans hrρ
  have hv : ‖(((n : ℝ) * a : ℝ) : ℂ)‖ = n * a := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have huv : ‖(n : ℂ) * b₀ + b₁ - (((n : ℝ) * a : ℝ) : ℂ)‖ ≤ n * Λ * r + C₁ := by
    have e : (n : ℂ) * b₀ + b₁ - (((n : ℝ) * a : ℝ) : ℂ) = (n : ℂ) * (b₀ - a) + b₁ := by
      push_cast
      ring
    rw [e]
    calc _ ≤ ‖(n : ℂ) * (b₀ - a)‖ + ‖b₁‖ := norm_add_le _ _
      _ ≤ n * (Λ * r) + C₁ := by
          rw [norm_mul, Complex.norm_natCast]
          gcongr
      _ = n * Λ * r + C₁ := by ring
  have h := abs_norm_sq_sub_norm_sq_le ((n : ℂ) * b₀ + b₁) (((n : ℝ) * a : ℝ) : ℂ)
  rw [hv, show ((n : ℝ) * a) ^ 2 = n ^ 2 * a ^ 2 by ring] at h
  refine h.trans ?_
  have step1 : ‖(n : ℂ) * b₀ + b₁ - (((n : ℝ) * a : ℝ) : ℂ)‖ *
      (2 * (n * a) + ‖(n : ℂ) * b₀ + b₁ - (((n : ℝ) * a : ℝ) : ℂ)‖) ≤
      (n * Λ * r + C₁) * (2 * (n * a) + (n * Λ * r + C₁)) := by
    gcongr
  have step2 : n * Λ * r + C₁ ≤ n * ((Λ + C₁) * (r + 1 / n)) := by
    have e : (n : ℝ) * ((Λ + C₁) * (r + 1 / n)) = n * Λ * r + Λ + n * C₁ * r + C₁ := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ (n : ℝ) * C₁ * r := by positivity
    linarith
  have step3 : 2 * (n * a) + (n * Λ * r + C₁) ≤ n * (2 * a₁ + Λ * ρ + C₁) := by
    have h1 : (n : ℝ) * a ≤ n * a₁ := by gcongr
    have h2 : (n : ℝ) * Λ * r ≤ n * Λ * ρ := by gcongr
    have h3 : C₁ ≤ n * C₁ := le_mul_of_one_le_left hC₁ hn'
    nlinarith
  have hratio : 1 ≤ a ^ 2 / a₀ ^ 2 := by
    rw [one_le_div (by positivity)]
    nlinarith
  calc _ ≤ (n * Λ * r + C₁) * (2 * (n * a) + (n * Λ * r + C₁)) := step1
    _ ≤ (n * ((Λ + C₁) * (r + 1 / n))) * (n * (2 * a₁ + Λ * ρ + C₁)) :=
        mul_le_mul step2 step3 (by positivity) (by positivity)
    _ = n ^ 2 * ((Λ + C₁) * (2 * a₁ + Λ * ρ + C₁) * (r + 1 / n)) * 1 := by ring
    _ ≤ n ^ 2 * ((Λ + C₁) * (2 * a₁ + Λ * ρ + C₁) * (r + 1 / n)) * (a ^ 2 / a₀ ^ 2) := by
        gcongr
    _ = _ := by
        field_simp

/-- **Algebraic core of (21).** If `|b₀ - a| ≤ Λ r`, `|b₁| ≤ C₁`,
`|e + a r²/2| ≤ Λ r³` and `2Λ n r³ ≤ 1`, then
`(|n b₀ + b₁| e^{n e})² = (1 + O(r + n r³ + 1/n)) n² a² e^{-n a r²}`, with an explicit constant. -/
theorem abs_sq_amp_mul_exp_sub_le {n : ℕ} (hn : 1 ≤ n) {a a₀ a₁ Λ C₁ ρ r e : ℝ} {b₀ b₁ : ℂ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (ha₁ : a ≤ a₁) (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hr : 0 ≤ r)
    (hrρ : r ≤ ρ) (hb₀ : ‖b₀ - a‖ ≤ Λ * r) (hb₁ : ‖b₁‖ ≤ C₁)
    (he : |e + a * r ^ 2 / 2| ≤ Λ * r ^ 3) (hsmall : 2 * Λ * n * r ^ 3 ≤ 1) :
    |(‖(n : ℂ) * b₀ + b₁‖ * Real.exp (n * e)) ^ 2 - n ^ 2 * a ^ 2 * Real.exp (-(n * a * r ^ 2))| ≤
      (3 * ((Λ + C₁) * (2 * a₁ + Λ * ρ + C₁) / a₀ ^ 2) + 4 * Λ) * (r + n * r ^ 3 + 1 / n) *
        (n ^ 2 * a ^ 2 * Real.exp (-(n * a * r ^ 2))) := by
  have hX := abs_norm_sq_amp_sub_le hn ha₀ ha ha₁ hΛ hC₁ hr hrρ hb₀ hb₁
  set C₂ := (Λ + C₁) * (2 * a₁ + Λ * ρ + C₁) / a₀ ^ 2
  set X := ‖(n : ℂ) * b₀ + b₁‖ ^ 2
  set x₀ := (n : ℝ) ^ 2 * a ^ 2
  set y₀ := Real.exp (-(n * a * r ^ 2))
  set θ := e + a * r ^ 2 / 2 with hθ
  set E := Real.exp (2 * n * θ)
  have ha0 : 0 ≤ a := ha₀.le.trans ha
  have hC₂0 : 0 ≤ C₂ := by
    have : 0 ≤ a₁ := ha0.trans ha₁
    have : 0 ≤ ρ := hr.trans hrρ
    positivity
  have hY : Real.exp (n * e) ^ 2 = y₀ * E := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hθ]
    ring
  have h2θ : |2 * n * θ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
    calc 2 * n * |θ| ≤ 2 * n * (Λ * r ^ 3) := by gcongr
      _ = 2 * Λ * n * r ^ 3 := by ring
      _ ≤ 1 := hsmall
  have hE1 : |E - 1| ≤ 4 * Λ * n * r ^ 3 := by
    refine (Real.abs_exp_sub_one_le h2θ).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
    calc 2 * (2 * n * |θ|) ≤ 2 * (2 * n * (Λ * r ^ 3)) := by gcongr
      _ = 4 * Λ * n * r ^ 3 := by ring
  have hE3 : E ≤ 3 := by
    have := (abs_le.1 hE1).2
    linarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hy0 : 0 ≤ y₀ := (Real.exp_pos _).le
  have hx0 : 0 ≤ x₀ := by positivity
  have key : (‖(n : ℂ) * b₀ + b₁‖ * Real.exp (n * e)) ^ 2 - x₀ * y₀ =
      (X - x₀) * y₀ * E + x₀ * y₀ * (E - 1) := by
    rw [mul_pow, hY]
    ring
  rw [key]
  calc _ ≤ |(X - x₀) * y₀ * E| + |x₀ * y₀ * (E - 1)| := abs_add_le _ _
    _ = |X - x₀| * y₀ * E + x₀ * y₀ * |E - 1| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg hE0,
          abs_of_nonneg hx0]
    _ ≤ C₂ * (r + 1 / n) * x₀ * y₀ * 3 + x₀ * y₀ * (4 * Λ * n * r ^ 3) := by
        gcongr
    _ ≤ (3 * C₂ + 4 * Λ) * (r + n * r ^ 3 + 1 / n) * (x₀ * y₀) := by
        have h1 : 0 ≤ C₂ * (n * r ^ 3) * (x₀ * y₀) := by positivity
        have h2 : 0 ≤ Λ * (r + 1 / n) * (x₀ * y₀) := by positivity
        nlinarith [h1, h2]

/-- Gaussian decay of the first-order kernel near the diagonal:
`|n b₀ + b₁| e^{n e} ≤ 3 (a₁ + Λρ + C₁) n e^{-(a₀/2) n r²}`. -/
theorem amp_mul_exp_le {n : ℕ} (hn : 1 ≤ n) {a a₀ a₁ Λ C₁ ρ r e : ℝ} {b₀ b₁ : ℂ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (ha₁ : a ≤ a₁) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hb₀ : ‖b₀ - a‖ ≤ Λ * r) (hb₁ : ‖b₁‖ ≤ C₁) (he : |e + a * r ^ 2 / 2| ≤ Λ * r ^ 3)
    (hsmall : 2 * Λ * n * r ^ 3 ≤ 1) :
    ‖(n : ℂ) * b₀ + b₁‖ * Real.exp (n * e) ≤
      3 * (a₁ + Λ * ρ + C₁) * n * Real.exp (-(a₀ / 2 * n * r ^ 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 ≤ a := ha₀.le.trans ha
  have ha₁0 : 0 ≤ a₁ := ha0.trans ha₁
  have hρ : 0 ≤ ρ := hr.trans hrρ
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans hb₁
  have hamp : ‖(n : ℂ) * b₀ + b₁‖ ≤ n * (a₁ + Λ * ρ + C₁) := by
    have e : (n : ℂ) * b₀ + b₁ = (n : ℂ) * (a : ℂ) + (n : ℂ) * (b₀ - a) + b₁ := by ring
    have h2 : ‖(n : ℂ) * (a : ℂ)‖ = n * a := by
      rw [norm_mul, Complex.norm_natCast, norm_real, Real.norm_of_nonneg ha0]
    have h3 : ‖(n : ℂ) * (b₀ - a)‖ ≤ n * (Λ * r) := by
      rw [norm_mul, Complex.norm_natCast]
      gcongr
    have h4 : (n : ℝ) * a ≤ n * a₁ := by gcongr
    have h5 : (n : ℝ) * (Λ * r) ≤ n * (Λ * ρ) := by gcongr
    have h6 : C₁ ≤ n * C₁ := le_mul_of_one_le_left hC₁ hn'
    rw [e]
    calc _ ≤ ‖(n : ℂ) * (a : ℂ)‖ + ‖(n : ℂ) * (b₀ - a)‖ + ‖b₁‖ := norm_add₃_le
      _ ≤ n * (a₁ + Λ * ρ + C₁) := by rw [h2]; nlinarith
  have hexp : n * e ≤ -(a₀ / 2 * n * r ^ 2) + 1 / 2 := by
    have h1 : e ≤ -(a * r ^ 2 / 2) + Λ * r ^ 3 := by
      have := (abs_le.1 he).2
      linarith
    have h2 : (n : ℝ) * (a₀ * r ^ 2) ≤ n * (a * r ^ 2) := by gcongr
    have h3 : (n : ℝ) * e ≤ n * (-(a * r ^ 2 / 2) + Λ * r ^ 3) := by gcongr
    nlinarith
  have hexp3 : Real.exp (1 / 2) ≤ 3 :=
    (Real.exp_le_exp.2 (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  calc _ ≤ n * (a₁ + Λ * ρ + C₁) * Real.exp (-(a₀ / 2 * n * r ^ 2) + 1 / 2) := by
        gcongr
    _ = n * (a₁ + Λ * ρ + C₁) * Real.exp (1 / 2) * Real.exp (-(a₀ / 2 * n * r ^ 2)) := by
        rw [Real.exp_add]
        ring
    _ ≤ n * (a₁ + Λ * ρ + C₁) * 3 * Real.exp (-(a₀ / 2 * n * r ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- `(log n)^k / √n → 0`. -/
theorem tendsto_log_pow_div_sqrt_natCast (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ k / √n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    ).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- For `n` large, `|M| log n / √n ≤ τ` and `n (|M| log n / √n)³ ≤ τ`. -/
theorem eventually_log_div_sqrt_le (M : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, |M| * Real.log n / √n ≤ τ ∧ n * (|M| * Real.log n / √n) ^ 3 ≤ τ := by
  have h1 : Tendsto (fun n : ℕ => |M| * (Real.log n ^ 1 / √n)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_sqrt_natCast 1).const_mul |M|
  have h3 : Tendsto (fun n : ℕ => |M| ^ 3 * (Real.log n ^ 3 / √n)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_sqrt_natCast 3).const_mul (|M| ^ 3)
  filter_upwards [(tendsto_order.1 h1).2 τ hτ, (tendsto_order.1 h3).2 τ hτ,
    eventually_ge_atTop 1] with n hn1 hn3 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by rw [mul_div_assoc]; simpa using hn1.le, ?_⟩
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have key : (n : ℝ) * (|M| * Real.log n / √n) ^ 3 = |M| ^ 3 * (Real.log n ^ 3 / √n) := by
    field_simp
    rw [hsq]
    ring
  rw [key]
  exact hn3.le

/-- (16) (p. 11) on compact sets: `K_n(w,w) = n ΔQ(w) + O(1)`, derived from (14)–(15) (p. 10)
(NOTEBOOK N-19: this also gives (18) on compact subsets of the bulk). -/
theorem norm_diag_sub_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, |‖K n w w‖ - n * qLap Q w| ≤ C := by
  obtain ⟨ε, hε, V, hV, Q₂, hQ₂, hVL, C₀, n₀, hK⟩ := hE.firstOrder L hL hLU
  obtain ⟨B, -⟩ := exists_polarizationBounds hL (fun w hw => hQ.qLap_pos w (hLU hw)) hε hV hQ₂
    fun w hw z hz => ⟨(hVL w hw z hz).2.1, (hVL w hw z hz).2.2⟩
  refine ⟨max C₀ 0 + B.C₁, max n₀ 1, fun n hn w hw => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hKw := hK n (le_of_max_le_left hn) w hw w (by simpa using hε)
  rw [firstOrderKernel_self (B.diag w hw), B.polB0_diag w hw] at hKw
  have hnq : 0 ≤ (n : ℝ) * qLap Q w :=
    mul_nonneg (Nat.cast_nonneg n) (B.a₀_pos.le.trans (B.qLap_ge w hw))
  have hsplit : K n w w - (((n : ℝ) * qLap Q w : ℝ) : ℂ) =
      (K n w w - ((n : ℂ) * (qLap Q w : ℂ) + polB1 Q₂ w (conj w))) + polB1 Q₂ w (conj w) := by
    push_cast
    ring
  calc |‖K n w w‖ - n * qLap Q w|
      = |‖K n w w‖ - ‖(((n : ℝ) * qLap Q w : ℝ) : ℂ)‖| := by
        rw [norm_real, Real.norm_of_nonneg hnq]
    _ ≤ ‖K n w w - (((n : ℝ) * qLap Q w : ℝ) : ℂ)‖ := abs_norm_sub_norm_le _ _
    _ ≤ ‖K n w w - ((n : ℂ) * (qLap Q w : ℂ) + polB1 Q₂ w (conj w))‖
        + ‖polB1 Q₂ w (conj w)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ max C₀ 0 / n + B.C₁ :=
        add_le_add (hKw.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)))
          (B.norm_polB1_le w hw w (by simpa using B.ρ_pos.le))
    _ ≤ max C₀ 0 + B.C₁ := by
        gcongr
        exact div_le_self (le_max_right _ _) hn1

/-- The Berezin asymptotics (21) (p. 12), in the form used in Section 5 and with the relative error
`O(|z-w|)` included (NOTEBOOK N-12): `|K_n(z,w)|² = (1 + O(|z-w| + n|z-w|³ + 1/n)) n² ΔQ(w)²
e^{-nΔQ(w)|z-w|²} + O(e^{-c n |z-w|²}) + O(n⁻²)` for `w ∈ L`, `|z - w| ≤ M log n / √n`. -/
theorem norm_sq_sub_modelKernel_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) (M : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ M * Real.log n / √n →
      |‖K n z w‖ ^ 2 - modelKernel (qLap Q) n w z| ≤
        C * (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z
          + C * Real.exp (-(c * n * ‖z - w‖ ^ 2)) + C / n ^ 2 := by
  obtain ⟨ε, hε, V, hV, Q₂, hQ₂, hVL, C₀, n₀, hK⟩ := hE.firstOrder L hL hLU
  obtain ⟨B, hBε⟩ := exists_polarizationBounds hL (fun w hw => hQ.qLap_pos w (hLU hw)) hε hV hQ₂
    fun w hw z hz => ⟨(hVL w hw z hz).2.1, (hVL w hw z hz).2.2⟩
  set C₀' := max C₀ 0 with hC₀'
  set C₃ := 3 * ((B.Λ + B.C₁) * (2 * B.a₁ + B.Λ * B.ρ + B.C₁) / B.a₀ ^ 2) + 4 * B.Λ with hC₃
  set C₄ := 3 * (B.a₁ + B.Λ * B.ρ + B.C₁) with hC₄
  have hτ : 0 < min B.ρ (1 / (2 * B.Λ + 1)) :=
    lt_min B.ρ_pos (one_div_pos.2 (by linarith [B.Λ_nonneg]))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_log_div_sqrt_le M hτ)
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  refine ⟨C₃ + 2 * C₀' * C₄ + C₀' ^ 2, B.a₀ / 2, half_pos B.a₀_pos, max (max n₀ 1) n₁, ?_⟩
  intro n hn w hw z hz
  have hnn₀ : n₀ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨hX1, hX2⟩ := hn₁ n (le_of_max_le_right hn)
  have hr0 : 0 ≤ ‖z - w‖ := norm_nonneg _
  have hrX : ‖z - w‖ ≤ |M| * Real.log n / √n :=
    hz.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.log_natCast_nonneg n))
      (Real.sqrt_nonneg _))
  have hrρ : ‖z - w‖ ≤ B.ρ := hrX.trans (hX1.trans (min_le_left _ _))
  have hsmall : 2 * B.Λ * n * ‖z - w‖ ^ 3 ≤ 1 := by
    have h1 : n * ‖z - w‖ ^ 3 ≤ 1 / (2 * B.Λ + 1) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrX 3) hnpos.le).trans
        (hX2.trans (min_le_right _ _))
    have h2 : n * ‖z - w‖ ^ 3 * (2 * B.Λ + 1) ≤ 1 := by
      rwa [le_div_iff₀ (by linarith [B.Λ_nonneg])] at h1
    nlinarith [B.Λ_nonneg, mul_nonneg hnpos.le (pow_nonneg hr0 3)]
  have hKz := hK n hnn₀ w hw z (hrρ.trans_lt hBε)
  have hb₀ := B.norm_polB0_sub w hw z hrρ
  have hb₁ := B.norm_polB1_le w hw z hrρ
  have he := B.abs_re_exponent_le w hw z hrρ
  have ha := B.qLap_ge w hw
  have ha' := B.qLap_le w hw
  have hamp := abs_sq_amp_mul_exp_sub_le hn1 B.a₀_pos ha ha' B.Λ_nonneg B.C₁_nonneg hr0 hrρ hb₀
    hb₁ he hsmall
  have hdecay := amp_mul_exp_le hn1 B.a₀_pos ha ha' B.Λ_nonneg hr0 hrρ hb₀ hb₁ he hsmall
  rw [← norm_firstOrderKernel, ← hC₃] at hamp
  rw [← norm_firstOrderKernel, ← hC₄] at hdecay
  have hK1 : ‖K n z w - firstOrderKernel Q Q₂ n z w‖ ≤ C₀' / n :=
    hKz.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
  have ha₁0 : 0 ≤ B.a₁ := B.a₀_pos.le.trans (ha.trans ha')
  have hC₃0 : 0 ≤ C₃ := by
    have := B.Λ_nonneg
    have := B.C₁_nonneg
    have := B.ρ_pos.le
    positivity
  have hC₄0 : 0 ≤ C₄ := by
    have := B.Λ_nonneg
    have := B.C₁_nonneg
    have := B.ρ_pos.le
    positivity
  clear_value C₃ C₄ C₀'
  set E := Real.exp (-(B.a₀ / 2 * n * ‖z - w‖ ^ 2))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hA1 : |‖K n z w‖ ^ 2 - ‖firstOrderKernel Q Q₂ n z w‖ ^ 2| ≤
      2 * C₀' * C₄ * E + C₀' ^ 2 / n ^ 2 := by
    refine (abs_norm_sq_sub_norm_sq_le _ _).trans ?_
    calc _ ≤ C₀' / n * (2 * (C₄ * n * E) + C₀' / n) := by
          gcongr
      _ = 2 * C₀' * C₄ * E + C₀' ^ 2 / n ^ 2 := by
          field_simp
  have hmk : modelKernel (qLap Q) n w z =
      (n : ℝ) ^ 2 * qLap Q w ^ 2 * Real.exp (-((n : ℝ) * qLap Q w * ‖z - w‖ ^ 2)) := rfl
  rw [hmk]
  set P := (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) *
    ((n : ℝ) ^ 2 * qLap Q w ^ 2 * Real.exp (-((n : ℝ) * qLap Q w * ‖z - w‖ ^ 2))) with hP
  have hP0 : 0 ≤ P := by positivity
  calc _ ≤ |‖K n z w‖ ^ 2 - ‖firstOrderKernel Q Q₂ n z w‖ ^ 2|
        + |‖firstOrderKernel Q Q₂ n z w‖ ^ 2 - (n : ℝ) ^ 2 * qLap Q w ^ 2 *
          Real.exp (-((n : ℝ) * qLap Q w * ‖z - w‖ ^ 2))| := abs_sub_le _ _ _
    _ ≤ (2 * C₀' * C₄ * E + C₀' ^ 2 / n ^ 2) + C₃ * P :=
        add_le_add hA1 (hamp.trans_eq (by rw [hP]; ring))
    _ ≤ (C₃ + 2 * C₀' * C₄ + C₀' ^ 2) * P + (C₃ + 2 * C₀' * C₄ + C₀' ^ 2) * E
        + (C₃ + 2 * C₀' * C₄ + C₀' ^ 2) / n ^ 2 := by
        have h1 : C₃ * P ≤ (C₃ + 2 * C₀' * C₄ + C₀' ^ 2) * P :=
          mul_le_mul_of_nonneg_right (by nlinarith) hP0
        have h2 : 2 * C₀' * C₄ * E ≤ (C₃ + 2 * C₀' * C₄ + C₀' ^ 2) * E :=
          mul_le_mul_of_nonneg_right (by nlinarith) hE0
        have h3 : C₀' ^ 2 / n ^ 2 ≤ (C₃ + 2 * C₀' * C₄ + C₀' ^ 2) / n ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        linarith
    _ = _ := by rw [hP]; ring

end CS
