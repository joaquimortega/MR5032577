/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Gaussian

/-!
# The smooth case, part 2: moments of the majorant kernel (module M05)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, proof of Lemma 5.6
(pp. 25–26).

Directional moments `∫ |ℓ(h)| ρ(h) majKernel a₀ x e n h dA(h)` of the majorant of the model
kernel, for the two kinds of perturbation used in `Smooth.lean`:
* `e = K|h|` (Lipschitz coefficient; Lemma 5.6): the main term `‖ℓ‖ √(nx)/√π` plus `O(‖ℓ‖)`;
  the `e^{nK|h|³}` factor is handled pointwise by `e^X ≤ 1 + X e^X`, and `X = nK|h|³ ≤ n x|h|²/2`
  on `|h| < r` when `K r ≤ a₀/2`;
* `e = ε` constant (continuous coefficient; Lemma 5.4): `(1 + 2ε/a₀)⁴ ‖ℓ‖ √(nx)/√π`.
See `blueprint/M05_Smooth.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- Pointwise bound behind the Lipschitz case: for `0 ≤ s ≤ 1`,
`(1 + K's)² e^X ≤ 1 + (X + (2K' + K'²) s) e^X` (from `e^{-X} ≥ 1 - X`). -/
theorem sq_mul_exp_le {K' s X : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + K' * s) ^ 2 * Real.exp X ≤ 1 + (X + (2 * K' + K' ^ 2) * s) * Real.exp X := by
  have hpos := Real.exp_pos X
  have h1 : Real.exp X ≤ 1 + X * Real.exp X := by
    have := Real.add_one_le_exp (-X)
    rw [Real.exp_neg] at this
    have : (1 - X) * Real.exp X ≤ 1 := by
      have := mul_le_mul_of_nonneg_right this hpos.le
      rwa [inv_mul_cancel₀ hpos.ne', show (-X + 1) = 1 - X by ring] at this
    nlinarith
  have h2 : (1 + K' * s) ^ 2 ≤ 1 + (2 * K' + K' ^ 2) * s := by
    have : s ^ 2 ≤ s := by nlinarith
    nlinarith [sq_nonneg K']
  nlinarith [mul_le_mul_of_nonneg_right h2 hpos.le]

/-- Pointwise form of the Lipschitz majorant on `|h| < r` (with `r ≤ 1`, `K r ≤ a₀/2`):
`majKernel ≤ n²x² e^{-nx|h|²} + n²x² (nK|h|³ + (2K' + K'²)|h|) e^{-nx|h|²/2}`, `K' = K/a₀`. -/
theorem majKernel_lip_le {a₀ x K r : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hK : 0 ≤ K)
    (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) {h : ℂ} (hh : ‖h‖ < r) :
    majKernel a₀ x (K * ‖h‖) n h ≤
      (n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x * ‖h‖ ^ 2)) +
        (n : ℝ) ^ 2 * x ^ 2 * ((n : ℝ) * K * ‖h‖ ^ 3 + (2 * (K / a₀) + (K / a₀) ^ 2) * ‖h‖) *
          Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2)) := by
  set s := ‖h‖
  have hs : 0 ≤ s := norm_nonneg h
  have hs1 : s ≤ 1 := hh.le.trans hr1
  set X := (n : ℝ) * K * s ^ 3 with hX
  have hXle : X ≤ (n : ℝ) * x / 2 * s ^ 2 := by
    have h1 : K * s ≤ K * r := mul_le_mul_of_nonneg_left hh.le hK
    have h2 : K * s ≤ x / 2 := by linarith
    calc X = (n : ℝ) * (K * s) * s ^ 2 := by rw [hX]; ring
      _ ≤ (n : ℝ) * (x / 2) * s ^ 2 := by gcongr
      _ = _ := by ring
  have hsplit : Real.exp (-((n : ℝ) * (x - K * s) * s ^ 2)) =
      Real.exp (-((n : ℝ) * x * s ^ 2)) * Real.exp X := by
    rw [← Real.exp_add]; congr 1; rw [hX]; ring
  have hkey := sq_mul_exp_le (K' := K / a₀) (X := X) hs hs1
  have hEX : Real.exp X * Real.exp (-((n : ℝ) * x * s ^ 2)) ≤
      Real.exp (-((n : ℝ) * x / 2 * s ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  unfold majKernel
  rw [hsplit, show K * s / a₀ = K / a₀ * s by ring]
  calc (1 + K / a₀ * s) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2 *
        (Real.exp (-((n : ℝ) * x * s ^ 2)) * Real.exp X))
      = (n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x * s ^ 2)) *
          ((1 + K / a₀ * s) ^ 2 * Real.exp X) := by ring
    _ ≤ (n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x * s ^ 2)) *
          (1 + (X + (2 * (K / a₀) + (K / a₀) ^ 2) * s) * Real.exp X) := by gcongr
    _ = (n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x * s ^ 2)) +
          (n : ℝ) ^ 2 * x ^ 2 * (X + (2 * (K / a₀) + (K / a₀) ^ 2) * s) *
            (Real.exp X * Real.exp (-((n : ℝ) * x * s ^ 2))) := by ring
    _ ≤ _ := by gcongr

/-- Uniform form of the Lipschitz majorant on `|h| < r`:
`majKernel ≤ (1 + K/a₀)² n²x² e^{-nx|h|²/2}`. -/
theorem majKernel_lip_le_uniform {a₀ x K r : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hK : 0 ≤ K)
    (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) {h : ℂ} (hh : ‖h‖ < r) :
    majKernel a₀ x (K * ‖h‖) n h ≤
      (1 + K / a₀) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) := by
  set s := ‖h‖
  have hs1 : s ≤ 1 := hh.le.trans hr1
  have hK' : 0 ≤ K / a₀ := by positivity
  have h2 : K * s ≤ x / 2 := by
    have : K * s ≤ K * r := mul_le_mul_of_nonneg_left hh.le hK
    linarith
  have hexp : Real.exp (-((n : ℝ) * (x - K * s) * s ^ 2)) ≤
      Real.exp (-((n : ℝ) * x / 2 * s ^ 2)) := by
    apply Real.exp_le_exp.2
    have : (n : ℝ) * x / 2 * s ^ 2 ≤ (n : ℝ) * (x - K * s) * s ^ 2 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * (x / 2) ≤ (n : ℝ) * (x - K * s) :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      nlinarith [sq_nonneg s]
    linarith
  have hsq : (1 + K * s / a₀) ^ 2 ≤ (1 + K / a₀) ^ 2 := by
    rw [show K * s / a₀ = K / a₀ * s by ring]
    have : K / a₀ * s ≤ K / a₀ := mul_le_of_le_one_right hK' hs1
    gcongr
  unfold majKernel
  gcongr

/-- Pointwise bound for `|ℓ h| majKernel` on `|h| < r` (Lipschitz case). -/
theorem abs_mul_majKernel_lip_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x)
    (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) {h : ℂ} (hh : ‖h‖ < r) :
    |ℓ h| * majKernel a₀ x (K * ‖h‖) n h ≤
      (n : ℝ) ^ 2 * x ^ 2 * (|ℓ h| * Real.exp (-((n : ℝ) * x * ‖h‖ ^ 2))) +
      ‖ℓ‖ * (n : ℝ) ^ 3 * x ^ 2 * K * (‖h‖ ^ 4 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) +
      ‖ℓ‖ * (n : ℝ) ^ 2 * x ^ 2 * (2 * (K / a₀) + (K / a₀) ^ 2) *
        (‖h‖ ^ 2 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) := by
  have hm := majKernel_lip_le ha₀ hx hK hr1 hKr n hh
  have hl : |ℓ h| ≤ ‖ℓ‖ * ‖h‖ := by simpa [Real.norm_eq_abs] using ℓ.le_opNorm h
  have h0 : 0 ≤ |ℓ h| := abs_nonneg _
  have : 0 ≤ ‖h‖ := norm_nonneg h
  have : 0 ≤ K / a₀ := by positivity
  have := Real.exp_pos (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))
  have : 0 ≤ x := ha₀.le.trans hx
  calc |ℓ h| * majKernel a₀ x (K * ‖h‖) n h
      ≤ |ℓ h| * ((n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x * ‖h‖ ^ 2)) +
        (n : ℝ) ^ 2 * x ^ 2 * ((n : ℝ) * K * ‖h‖ ^ 3 + (2 * (K / a₀) + (K / a₀) ^ 2) * ‖h‖) *
          Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) := mul_le_mul_of_nonneg_left hm h0
    _ ≤ (n : ℝ) ^ 2 * x ^ 2 * (|ℓ h| * Real.exp (-((n : ℝ) * x * ‖h‖ ^ 2))) +
        (‖ℓ‖ * ‖h‖) * ((n : ℝ) ^ 2 * x ^ 2 * ((n : ℝ) * K * ‖h‖ ^ 3 +
          (2 * (K / a₀) + (K / a₀) ^ 2) * ‖h‖) * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) := by
        rw [mul_add, ← mul_assoc, mul_comm (|ℓ h|), mul_assoc]
        gcongr
    _ = _ := by ring

/-- Lipschitz case, weight `1`: for `x ≥ a₀ > 0`, `K ≥ 0`, `r ≤ 1`, `K r ≤ a₀/2`,
`∫_{|h|<r} |ℓ(h)| majKernel a₀ x (K|h|) n h dA(h) ≤ ‖ℓ‖ √(nx)/√π + ‖ℓ‖ (24 K/a₀ + 4 (K/a₀)²)`. -/
theorem lintegral_ball_majKernel_lip_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h) ∂dA ≤
      ENNReal.ofReal (‖ℓ‖ * √(n * x) / √π) +
        ENNReal.ofReal (‖ℓ‖ * (24 * (K / a₀) + 4 * (K / a₀) ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [majKernel]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx0 : 0 < x := ha₀.trans_le hx
  have hb : 0 < (n : ℝ) * x := mul_pos hn' hx0
  have hb2 : 0 < (n : ℝ) * x / 2 := half_pos hb
  have : 0 ≤ K / a₀ := by positivity
  set C₁ := 2 * (K / a₀) + (K / a₀) ^ 2 with hC₁
  have : 0 ≤ C₁ := by positivity
  have hpt : ∀ h ∈ ball (0 : ℂ) r,
      ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h) ≤
        ENNReal.ofReal ((n : ℝ) ^ 2 * x ^ 2) *
            ENNReal.ofReal (|ℓ h| * Real.exp (-((n : ℝ) * x * ‖h‖ ^ 2))) +
          ENNReal.ofReal (‖ℓ‖ * (n : ℝ) ^ 3 * x ^ 2 * K) *
            ENNReal.ofReal (‖h‖ ^ 4 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) +
          ENNReal.ofReal (‖ℓ‖ * (n : ℝ) ^ 2 * x ^ 2 * C₁) *
            ENNReal.ofReal (‖h‖ ^ 2 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) := by
    intro h hh
    have hh' : ‖h‖ < r := by simpa using hh
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (abs_mul_majKernel_lip_le ℓ ha₀ hx hK hr1 hKr n hh')
  refine (setLIntegral_mono' measurableSet_ball hpt).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_abs_clm_mul_exp_dA ℓ hb,
    lintegral_norm_pow_four_mul_exp_dA hb2, lintegral_norm_sq_mul_exp_dA hb2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), add_assoc,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have : 0 < √((n : ℝ) * x) := Real.sqrt_pos.2 hb
  have h32 : ((n : ℝ) * x) ^ (3 / 2 : ℝ) = (n : ℝ) * x * √((n : ℝ) * x) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  gcongr
  · apply le_of_eq
    rw [h32]
    have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    rw [Real.sq_sqrt hb.le]; ring
  · have : ‖ℓ‖ * (n : ℝ) ^ 3 * x ^ 2 * K * (2 / ((n : ℝ) * x / 2) ^ 3) = 16 * ‖ℓ‖ * K / x := by
      field_simp; ring
    have h2 : ‖ℓ‖ * (n : ℝ) ^ 2 * x ^ 2 * C₁ * (1 / ((n : ℝ) * x / 2) ^ 2) = 4 * ‖ℓ‖ * C₁ := by
      field_simp; ring
    rw [this, h2, hC₁]
    have h3 : K / x ≤ K / a₀ := div_le_div_of_nonneg_left hK ha₀ hx
    have hl := norm_nonneg ℓ
    rw [show 16 * ‖ℓ‖ * K / x = 16 * (‖ℓ‖ * (K / x)) by ring]
    nlinarith [mul_le_mul_of_nonneg_left h3 hl]


/-- Pointwise bound for the weighted majorant `|ℓ h| (|h| + n|h|³) majKernel` on `|h| < r`. -/
theorem abs_mul_weight_majKernel_lip_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) {h : ℂ}
    (hh : ‖h‖ < r) :
    |ℓ h| * ((‖h‖ + n * ‖h‖ ^ 3) * majKernel a₀ x (K * ‖h‖) n h) ≤
      ‖ℓ‖ * (1 + K / a₀) ^ 2 * (n : ℝ) ^ 2 * x ^ 2 *
          (‖h‖ ^ 2 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) +
        ‖ℓ‖ * (1 + K / a₀) ^ 2 * (n : ℝ) ^ 3 * x ^ 2 *
          (‖h‖ ^ 4 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) := by
  have hm := majKernel_lip_le_uniform ha₀ hx hK hr1 hKr n hh
  have hl : |ℓ h| ≤ ‖ℓ‖ * ‖h‖ := by simpa [Real.norm_eq_abs] using ℓ.le_opNorm h
  have : 0 ≤ |ℓ h| := abs_nonneg _
  have : 0 ≤ ‖h‖ := norm_nonneg h
  have : 0 ≤ (‖h‖ + n * ‖h‖ ^ 3) := by positivity
  have := majKernel_nonneg ha₀ (mul_nonneg hK (norm_nonneg h)) x n h
  calc |ℓ h| * ((‖h‖ + n * ‖h‖ ^ 3) * majKernel a₀ x (K * ‖h‖) n h)
      ≤ (‖ℓ‖ * ‖h‖) * ((‖h‖ + n * ‖h‖ ^ 3) * ((1 + K / a₀) ^ 2 *
          ((n : ℝ) ^ 2 * x ^ 2 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))))) := by
        gcongr
    _ = _ := by ring

/-- Lipschitz case, weight `|h| + n|h|³` (the relative error of (21), NOTEBOOK N-12):
`∫_{|h|<r} |ℓ(h)| (|h| + n|h|³) majKernel a₀ x (K|h|) n h dA(h) ≤
‖ℓ‖ (1 + K/a₀)² (4 + 16/a₀)`. -/
theorem lintegral_ball_majKernel_lip_weight_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) ∂dA ≤
      ENNReal.ofReal (‖ℓ‖ * ((1 + K / a₀) ^ 2 * (4 + 16 / a₀))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [majKernel]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx0 : 0 < x := ha₀.trans_le hx
  have hb : 0 < (n : ℝ) * x := mul_pos hn' hx0
  have hb2 : 0 < (n : ℝ) * x / 2 := half_pos hb
  have : 0 ≤ K / a₀ := by positivity
  have hpt : ∀ h ∈ ball (0 : ℂ) r,
      ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) ≤
        ENNReal.ofReal (‖ℓ‖ * (1 + K / a₀) ^ 2 * (n : ℝ) ^ 2 * x ^ 2) *
            ENNReal.ofReal (‖h‖ ^ 2 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) +
          ENNReal.ofReal (‖ℓ‖ * (1 + K / a₀) ^ 2 * (n : ℝ) ^ 3 * x ^ 2) *
            ENNReal.ofReal (‖h‖ ^ 4 * Real.exp (-((n : ℝ) * x / 2 * ‖h‖ ^ 2))) := by
    intro h hh
    have hh' : ‖h‖ < r := by simpa using hh
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (abs_mul_weight_majKernel_lip_le ℓ ha₀ hx hK hr1 hKr n hh')
  refine (setLIntegral_mono' measurableSet_ball hpt).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_norm_pow_four_mul_exp_dA hb2,
    lintegral_norm_sq_mul_exp_dA hb2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ‖ℓ‖ * (1 + K / a₀) ^ 2 * (n : ℝ) ^ 2 * x ^ 2 * (1 / ((n : ℝ) * x / 2) ^ 2) =
      ‖ℓ‖ * (1 + K / a₀) ^ 2 * 4 := by field_simp; ring
  have e2 : ‖ℓ‖ * (1 + K / a₀) ^ 2 * (n : ℝ) ^ 3 * x ^ 2 * (2 / ((n : ℝ) * x / 2) ^ 3) =
      ‖ℓ‖ * (1 + K / a₀) ^ 2 * (16 / x) := by field_simp; ring
  rw [e1, e2]
  have h3 : 16 / x ≤ 16 / a₀ := div_le_div_of_nonneg_left (by norm_num) ha₀ hx
  have : 0 ≤ ‖ℓ‖ * (1 + K / a₀) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 this]

/-- The real inequality behind `lintegral_majKernel_const_le`: for `x ≥ a₀ > 0`,
`0 ≤ ε ≤ a₀/2`, `n > 0`: `(1 + ε/a₀)² n²x² / (n(x - ε))^{3/2} ≤ (1 + 2ε/a₀)⁴ √(nx)`
(with `y = x/(x-ε) ∈ [1, 1 + 2ε/a₀]`, the left side is `(1 + ε/a₀)² y^{3/2} √(nx)`). -/
theorem majKernel_const_ineq {a₀ x ε : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hε : 0 ≤ ε)
    (hε' : ε ≤ a₀ / 2) {n : ℝ} (hn : 0 < n) :
    (1 + ε / a₀) ^ 2 * (n ^ 2 * x ^ 2) / (n * (x - ε)) ^ (3 / 2 : ℝ) ≤
      (1 + 2 * ε / a₀) ^ 4 * √(n * x) := by
  have hx0 : 0 < x := ha₀.trans_le hx
  have hb' : 0 < n * (x - ε) := mul_pos hn (by linarith)
  set y := x / (x - ε) with hy
  have hxe0 : 0 < x - ε := by linarith
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hxe0]; linarith
  have hym : y ≤ 1 + 2 * ε / a₀ := by
    rw [hy, div_le_iff₀ hxe0]
    have : ε * x ≤ 2 * ε / a₀ * (x - ε) * a₀ := by
      rw [show 2 * ε / a₀ * (x - ε) * a₀ = 2 * ε * (x - ε) by field_simp]; nlinarith
    have h2 : ε ≤ 2 * ε / a₀ * (x - ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]; nlinarith
    nlinarith
  have hsy : √y ≤ y := by
    calc √y ≤ √(y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = y := Real.sqrt_sq (by linarith)
  have hrpow : (n * (x - ε)) ^ (3 / 2 : ℝ) = (n * (x - ε)) * √(n * (x - ε)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb', Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hnx : n * x = y * (n * (x - ε)) := by rw [hy]; field_simp
  rw [hrpow, div_le_iff₀ (mul_pos hb' (Real.sqrt_pos.2 hb')), hnx, Real.sqrt_mul (by linarith)]
  set b' := n * (x - ε)
  have hm1 : (1 + ε / a₀) ^ 2 ≤ (1 + 2 * ε / a₀) ^ 2 := by
    gcongr; linarith
  have hy2 : y * √y ≤ (1 + 2 * ε / a₀) ^ 2 := by
    calc y * √y ≤ y * y := by gcongr
      _ ≤ (1 + 2 * ε / a₀) * (1 + 2 * ε / a₀) := by gcongr
      _ = _ := by ring
  have key : n ^ 2 * x ^ 2 = (y * b') ^ 2 := by rw [← hnx]; ring
  rw [key]
  have hb2 : b' * √b' * √b' = b' ^ 2 := by rw [mul_assoc, Real.mul_self_sqrt hb'.le]; ring
  calc (1 + ε / a₀) ^ 2 * (y * b') ^ 2
      = (1 + ε / a₀) ^ 2 * y ^ 2 * (b' * √b' * √b') := by rw [hb2]; ring
    _ ≤ (1 + 2 * ε / a₀) ^ 2 * ((1 + 2 * ε / a₀) ^ 2 * √y) * (b' * √b' * √b') := by
        gcongr
        calc y ^ 2 = y * √y * √y := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]; ring
          _ ≤ (1 + 2 * ε / a₀) ^ 2 * √y := by gcongr
    _ = _ := by ring

/-- Continuous case: for `x ≥ a₀ > 0` and `0 ≤ ε ≤ a₀/2`,
`∫ |ℓ(h)| majKernel a₀ x ε n h dA(h) ≤ (1 + 2ε/a₀)⁴ ‖ℓ‖ √(nx)/√π`. -/
theorem lintegral_majKernel_const_le (ℓ : ℂ →L[ℝ] ℝ) {a₀ x ε : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x)
    (hε : 0 ≤ ε) (hε' : ε ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x ε n h) ∂dA ≤
      ENNReal.ofReal ((1 + 2 * ε / a₀) ^ 4 * (‖ℓ‖ * √(n * x) / √π)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [majKernel]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb' : 0 < (n : ℝ) * (x - ε) := mul_pos hn' (by linarith)
  have hfun : ∀ h : ℂ, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x ε n h) =
      ENNReal.ofReal ((1 + ε / a₀) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2)) *
        ENNReal.ofReal (|ℓ h| * Real.exp (-((n : ℝ) * (x - ε) * ‖h‖ ^ 2))) := by
    intro h
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold majKernel; ring
  simp_rw [hfun]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_abs_clm_mul_exp_dA ℓ hb',
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have key := majKernel_const_ineq ha₀ hx hε hε' hn'
  calc (1 + ε / a₀) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2) *
        (‖ℓ‖ / (√π * ((n : ℝ) * (x - ε)) ^ (3 / 2 : ℝ)))
      = (1 + ε / a₀) ^ 2 * ((n : ℝ) ^ 2 * x ^ 2) / ((n : ℝ) * (x - ε)) ^ (3 / 2 : ℝ) *
          (‖ℓ‖ / √π) := by
        field_simp
    _ ≤ (1 + 2 * ε / a₀) ^ 4 * √((n : ℝ) * x) * (‖ℓ‖ / √π) := by gcongr
    _ = _ := by ring

/-- `ofReal (‖ℓ‖ √x κ) = ‖ℓ‖ₑ * ofReal √x * ofReal κ`. -/
theorem ofReal_norm_mul_sqrt_mul (ℓ : ℂ →L[ℝ] ℝ) (x κ : ℝ) :
    ENNReal.ofReal (‖ℓ‖ * √x * κ) = ‖ℓ‖ₑ * ENNReal.ofReal √x * ENNReal.ofReal κ := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- `C ≤ √x · (C/√a₀)` for `x ≥ a₀ > 0`, `C ≥ 0`. -/
theorem le_sqrt_mul_div {a₀ x C : ℝ} (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hC : 0 ≤ C) :
    C ≤ √x * (C / √a₀) := by
  have : 0 < √a₀ := Real.sqrt_pos.2 ha₀
  calc C = C / √a₀ * √a₀ := by field_simp
    _ ≤ C / √a₀ * √x := by gcongr
    _ = _ := by ring

/-- Per-point form of `lintegral_ball_majKernel_lip_le` (Lemma 5.6):
`∫_{|h|<r} |ℓ(h)| majKernel a₀ x (K|h|) n h dA(h) ≤ ‖ℓ‖ √x (√n/√π + C_L/√a₀)`,
`C_L = 24 K/a₀ + 4 (K/a₀)²`. -/
theorem lintegral_ball_majKernel_lip_le_sqrt (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h) ∂dA ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √x *
        ENNReal.ofReal (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) := by
  refine (lintegral_ball_majKernel_lip_le ℓ ha₀ hx hK hr1 hKr n).trans ?_
  have : 0 ≤ K / a₀ := by positivity
  have hCL : 0 ≤ 24 * (K / a₀) + 4 * (K / a₀) ^ 2 := by positivity
  have : 0 ≤ √n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀ := by positivity
  rw [← ofReal_norm_mul_sqrt_mul ℓ x, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖ℓ‖ * √(n * x) / √π = ‖ℓ‖ * √x * (√n / √π) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]; ring
  have h2 := mul_le_mul_of_nonneg_left (le_sqrt_mul_div ha₀ hx hCL) (norm_nonneg ℓ)
  rw [h1]
  nlinarith [h2]

/-- Per-point bound for the weight `|h| + n|h|³ + 1/n` of `gaussEnergy3` (Lemma 5.6):
`≤ ‖ℓ‖ √x (A₃ + (1/n)(√n/√π + C_L/√a₀))`, `A₃ = (1 + K/a₀)² (4 + 16/a₀)/√a₀`. -/
theorem lintegral_ball_majKernel_lip_weight3_le_sqrt (ℓ : ℂ →L[ℝ] ℝ) {a₀ x K r : ℝ}
    (ha₀ : 0 < a₀) (hx : a₀ ≤ x) (hK : 0 ≤ K) (hr1 : r ≤ 1) (hKr : K * r ≤ a₀ / 2) (n : ℕ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3 + 1 / n) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) ∂dA ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √x *
        ENNReal.ofReal ((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ +
          1 / n * (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀)) := by
  have : 0 ≤ K / a₀ := by positivity
  have : 0 < √a₀ := Real.sqrt_pos.2 ha₀
  have : 0 < x := ha₀.trans_le hx
  have hA : 0 ≤ (1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ := by positivity
  have hsplit : ∀ h : ℂ, ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3 + 1 / n) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) =
      ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) +
      ENNReal.ofReal (1 / n) * (‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) := by
    intro h
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    ring
  simp_rw [hsplit]
  have hm1 : Measurable fun h : ℂ => ‖ℓ h‖ₑ * (ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3) *
        ENNReal.ofReal (majKernel a₀ x (K * ‖h‖) n h)) := by
    unfold majKernel; fun_prop
  rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hw := lintegral_ball_majKernel_lip_weight_le ℓ ha₀ hx hK hr1 hKr n
  have hl := lintegral_ball_majKernel_lip_le_sqrt ℓ ha₀ hx hK hr1 hKr n
  have hP : 0 ≤ (1 + K / a₀) ^ 2 * (4 + 16 / a₀) := by positivity
  have ha : ENNReal.ofReal (‖ℓ‖ * ((1 + K / a₀) ^ 2 * (4 + 16 / a₀))) ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √x * ENNReal.ofReal ((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀) := by
    rw [← ofReal_norm_mul_sqrt_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖ℓ‖ * ((1 + K / a₀) ^ 2 * (4 + 16 / a₀))
        ≤ ‖ℓ‖ * (√x * ((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀)) :=
          mul_le_mul_of_nonneg_left (le_sqrt_mul_div ha₀ hx hP) (norm_nonneg _)
      _ = _ := by ring
  have hb : ENNReal.ofReal (1 / n) * (‖ℓ‖ₑ * ENNReal.ofReal √x * ENNReal.ofReal
          (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀)) =
      ‖ℓ‖ₑ * ENNReal.ofReal √x * ENNReal.ofReal (1 / n * (√n / √π +
          (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀)) := by
    rw [ENNReal.ofReal_mul (by positivity)]; ring
  calc _ ≤ ENNReal.ofReal (‖ℓ‖ * ((1 + K / a₀) ^ 2 * (4 + 16 / a₀))) +
        ENNReal.ofReal (1 / n) * (‖ℓ‖ₑ * ENNReal.ofReal √x * ENNReal.ofReal
          (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀)) := add_le_add hw (by gcongr)
    _ ≤ _ := by
        rw [hb]
        refine (add_le_add_left ha _).trans (le_of_eq ?_)
        rw [← mul_add, ← ENNReal.ofReal_add hA (by positivity)]

/-- Per-point form of `lintegral_majKernel_const_le` on a disc (Lemma 5.4, upper bound). -/
theorem setLIntegral_ball_majKernel_const_le_sqrt (ℓ : ℂ →L[ℝ] ℝ) {a₀ x ε : ℝ} (ha₀ : 0 < a₀)
    (hx : a₀ ≤ x) (hε : 0 ≤ ε) (hε' : ε ≤ a₀ / 2) (n : ℕ) (r : ℝ) :
    ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (majKernel a₀ x ε n h) ∂dA ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √x * ENNReal.ofReal ((1 + 2 * ε / a₀) ^ 4 * (√n / √π)) := by
  refine (setLIntegral_le_lintegral _ _).trans
    ((lintegral_majKernel_const_le ℓ ha₀ hx hε hε' n).trans ?_)
  rw [← ofReal_norm_mul_sqrt_mul ℓ x]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  ring

end CS
