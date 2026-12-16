/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Bulk.Energy
import CountingStatistics.Gaussian

/-!
# Mollification and the Gaussian energy (Lemma 5.9)

For `f` supported in `L`, a mollifier of radius `φ.rOut`, and a coefficient `a` with
`a₀ ≤ a ≤ a₁` near `L` and oscillation `≤ m` at scale `φ.rOut`:
`G_n(f_φ) ≤ (1 + m/a₀)² (G_n(f) + m T √n [f]^1)` (`gaussEnergy_mollify_le`), where the error
term comes from `e^{nm|h|²} ≤ 1 + nm|h|² e^{nm|h|²}` and the translation estimate (B7).
This is the corrected form of Lemma 5.9 (p. 27).  See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-- The constant `T(a₀, a₁) = a₁² Γ(5/2) (2/a₀)^{5/2} / π` of the error term of Lemma 5.9. -/
noncomputable def transCst (a₀ a₁ : ℝ) : ℝ :=
  a₁ ^ 2 * Real.Gamma (5 / 2) * (2 / a₀) ^ (5 / 2 : ℝ) / π



/-- `e^x ≤ 1 + x e^x`. -/
theorem exp_le_one_add_mul_exp {x : ℝ} : Real.exp x ≤ 1 + x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h2 : 0 < Real.exp x := Real.exp_pos x
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- Pointwise comparison of the model kernels at `v` and at a nearby point `v'`:
`n² a(v')² e^{-n a(v') s²} ≤ (1 + m/a₀)² (n² a(v)² e^{-n a(v) s²} + n³ m a₁² s² e^{-n a₀ s²/2})`
for `s = |z - v| = |z' - v'|`, `a₀ ≤ a(v) ≤ a₁`, `|a(v') - a(v)| ≤ m ≤ a₀/2`. -/
theorem modelKernel_shift_le {a : ℂ → ℝ} {a₀ a₁ m : ℝ} (ha₀ : 0 < a₀)
    (hm' : m ≤ a₀ / 2) {v v' : ℂ} (hv : a₀ ≤ a v ∧ a v ≤ a₁) (hvv : |a v' - a v| ≤ m)
    (n : ℕ) {z z' : ℂ} (hzz : ‖z' - v'‖ = ‖z - v‖) :
    modelKernel a n v' z' ≤ (1 + m / a₀) ^ 2 *
      (modelKernel a n v z +
        (n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2))) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans hvv
  obtain ⟨hA0, hA1⟩ := hv
  obtain ⟨hl, hu⟩ := abs_le.1 hvv
  set A := a v with hA
  set A' := a v' with hA'
  set x : ℝ := n * ‖z - v‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  unfold modelKernel
  rw [hzz, ← hA, ← hA']
  have e1 : A' ^ 2 ≤ (1 + m / a₀) ^ 2 * A ^ 2 := by
    have : A' ≤ (1 + m / a₀) * A := by
      have : m ≤ m / a₀ * A := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]
        nlinarith
      nlinarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) this 2
  have e2 : Real.exp (-(n * A' * ‖z - v‖ ^ 2)) ≤
      Real.exp (-(n * A * ‖z - v‖ ^ 2)) * Real.exp (m * x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : n * A' * ‖z - v‖ ^ 2 = A' * x := by rw [hx]; ring
    have h2 : n * A * ‖z - v‖ ^ 2 = A * x := by rw [hx]; ring
    rw [this, h2]; nlinarith [mul_le_mul_of_nonneg_right hl hx0]
  have e3 := exp_le_one_add_mul_exp (x := m * x)
  have f1 : n * A * ‖z - v‖ ^ 2 = A * x := by rw [hx]; ring
  have f2 : (n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2))
      = n ^ 2 * a₁ ^ 2 * (m * x) * Real.exp (-((a₀ / 2) * x)) := by
    rw [hx]; ring_nf
  have e4 : Real.exp (-(A * x)) * Real.exp (m * x) ≤ Real.exp (-((a₀ / 2) * x)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right (show a₀ / 2 ≤ A - m by linarith) hx0
    linarith
  rw [f1] at e2 ⊢
  rw [f2]
  have hE := Real.exp_pos (-(A * x))
  have hmx : 0 ≤ m * x := mul_nonneg hm hx0
  have hn2 : 0 ≤ (n : ℝ) ^ 2 := by positivity
  have hA2 : A ^ 2 ≤ a₁ ^ 2 := pow_le_pow_left₀ (by linarith) hA1 2
  have hl0 : 0 ≤ (1 + m / a₀) ^ 2 := by positivity
  have s1 : (n : ℝ) ^ 2 * A' ^ 2 * Real.exp (-(A' * x)) ≤
      n ^ 2 * ((1 + m / a₀) ^ 2 * A ^ 2) * (Real.exp (-(A * x)) * Real.exp (m * x)) := by
    have : Real.exp (-(A' * x)) = Real.exp (-(n * A' * ‖z - v‖ ^ 2)) := by
      congr 1; rw [hx]; ring
    rw [this]
    have := mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)
    linarith [mul_le_mul_of_nonneg_left this hn2]
  have s2 : Real.exp (-(A * x)) * Real.exp (m * x) ≤
      Real.exp (-(A * x)) * (1 + m * x * Real.exp (m * x)) :=
    mul_le_mul_of_nonneg_left e3 hE.le
  have s3 : Real.exp (-(A * x)) * (m * x * Real.exp (m * x)) ≤
      m * x * Real.exp (-((a₀ / 2) * x)) := by
    have := mul_le_mul_of_nonneg_left e4 hmx
    linarith
  have hA2' : 0 ≤ A ^ 2 := by positivity
  have s4 : n ^ 2 * A ^ 2 * (Real.exp (-(A * x)) * (m * x * Real.exp (m * x))) ≤
      n ^ 2 * a₁ ^ 2 * (m * x * Real.exp (-((a₀ / 2) * x))) := by
    have h1 := mul_le_mul_of_nonneg_left s3 (mul_nonneg hn2 hA2')
    have h2 := mul_le_mul_of_nonneg_right hA2 (mul_nonneg hn2 (mul_nonneg hmx (Real.exp_pos
      (-((a₀ / 2) * x))).le))
    linarith
  have s5 : (n : ℝ) ^ 2 * ((1 + m / a₀) ^ 2 * A ^ 2) * (Real.exp (-(A * x)) * Real.exp (m * x))
      ≤ n ^ 2 * ((1 + m / a₀) ^ 2 * A ^ 2) *
        (Real.exp (-(A * x)) * (1 + m * x * Real.exp (m * x))) :=
    mul_le_mul_of_nonneg_left s2 (by positivity)
  have s6 : (1 + m / a₀) ^ 2 * (n ^ 2 * A ^ 2 * Real.exp (-(A * x)) +
      n ^ 2 * A ^ 2 * (Real.exp (-(A * x)) * (m * x * Real.exp (m * x)))) ≤
      (1 + m / a₀) ^ 2 * (n ^ 2 * A ^ 2 * Real.exp (-(A * x)) +
      n ^ 2 * a₁ ^ 2 * (m * x * Real.exp (-((a₀ / 2) * x)))) :=
    mul_le_mul_of_nonneg_left (add_le_add_right s4 _) hl0
  have s7 : n ^ 2 * ((1 + m / a₀) ^ 2 * A ^ 2) *
        (Real.exp (-(A * x)) * (1 + m * x * Real.exp (m * x))) = (1 + m / a₀) ^ 2 *
      (n ^ 2 * A ^ 2 * Real.exp (-(A * x)) +
        n ^ 2 * A ^ 2 * (Real.exp (-(A * x)) * (m * x * Real.exp (m * x)))) := by ring
  have fin := (s1.trans s5).trans (s7.le.trans s6)
  have g : Real.exp (-(n * A' * ‖z - v‖ ^ 2)) = Real.exp (-(A' * x)) := by
    congr 1; rw [hx]; ring
  rw [g]
  calc _ ≤ _ := fin
    _ = _ := by ring


/-- Tonelli for a triple integral (order `t` innermost to outermost). -/
theorem lintegral_swap3 {μ ν ρ : Measure ℂ} [SFinite μ] [SFinite ν] [SFinite ρ]
    {F : ℂ → ℂ → ℂ → ℝ≥0∞} (hF : Measurable fun p : ℂ × ℂ × ℂ => F p.1 p.2.1 p.2.2) :
    ∫⁻ w, ∫⁻ h, ∫⁻ t, F w h t ∂ρ ∂ν ∂μ = ∫⁻ t, ∫⁻ w, ∫⁻ h, F w h t ∂ν ∂μ ∂ρ := by
  have h1 : ∀ w, ∫⁻ h, ∫⁻ t, F w h t ∂ρ ∂ν = ∫⁻ t, ∫⁻ h, F w h t ∂ν ∂ρ := fun w => by
    apply lintegral_lintegral_swap
    exact (hF.comp (by fun_prop : Measurable fun q : ℂ × ℂ => (w, q.1, q.2))).aemeasurable
  simp_rw [h1]
  apply lintegral_lintegral_swap
  have hh : Measurable fun q : (ℂ × ℂ) × ℂ => F q.1.1 q.2 q.1.2 :=
    hF.comp (by fun_prop : Measurable fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.2, q.1.2))
  have h2 : Measurable fun q : ℂ × ℂ => ∫⁻ h, F q.1 h q.2 ∂ν := hh.lintegral_prod_right'
  exact h2.aemeasurable

/-- Translation `w = v + t` in the `(w, h)` form of the Gaussian energy. -/
theorem lintegral_translate_gauss (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) (t : ℂ) :
    ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r,
        ‖f (w + h - t) - f (w - t)‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA ∂dA =
      ∫⁻ v, ∫⁻ z in ball v r,
        ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n (v + t) (z + t)) ∂dA ∂dA := by
  rw [← lintegral_add_right_eq_self (μ := dA) _ t]
  refine lintegral_congr fun v => ?_
  rw [setLIntegral_ball_eq (fun z => ‖f z - f v‖ₑ *
    ENNReal.ofReal (modelKernel a n (v + t) (z + t))) v r]
  refine lintegral_congr fun h => ?_
  simp only [add_sub_cancel_right]
  rw [show v + t + h - t = v + h by ring, show v + t + h = v + h + t by ring]

/-- Steps 1–4 of the proof of `gaussEnergy_mollify_le`: Minkowski's inequality, Tonelli and the
translation invariance of `dA`. -/
theorem gaussEnergy_mollify_le_lintegral {a : ℂ → ℝ} (ha : Measurable a) {f : ℂ → ℝ}
    (hf : Measurable f) (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ)) (n : ℕ) (r : ℝ) :
    gaussEnergy a n r (mollify φ f) ≤ ∫⁻ t, ENNReal.ofReal (φ.normed volume t) *
      ∫⁻ v, ∫⁻ z in ball v r,
        ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n (v + t) (z + t)) ∂dA ∂dA := by
  set ρ := fun t => ENNReal.ofReal (φ.normed volume t)
  have hρm : Measurable ρ := φ.continuous_normed.measurable.ennreal_ofReal
  let F : ℂ → ℂ → ℂ → ℝ≥0∞ := fun w h t =>
    ρ t * ‖f (w + h - t) - f (w - t)‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h))
  have hF : Measurable fun p : ℂ × ℂ × ℂ => F p.1 p.2.1 p.2.2 := by
    have hk' : Measurable fun p : ℂ × ℂ × ℂ => modelKernel a n p.1 (p.1 + p.2.1) := by
      unfold modelKernel; fun_prop
    have h1 : Measurable fun p : ℂ × ℂ × ℂ => ‖f (p.1 + p.2.1 - p.2.2) - f (p.1 - p.2.2)‖ₑ :=
      (((hf.comp (by fun_prop : Measurable fun p : ℂ × ℂ × ℂ => p.1 + p.2.1 - p.2.2)).sub
        (hf.comp (by fun_prop : Measurable fun p : ℂ × ℂ × ℂ => p.1 - p.2.2)))).eNorm
    exact ((hρm.comp (by fun_prop : Measurable fun p : ℂ × ℂ × ℂ => p.2.2)).mul h1).mul
      hk'.ennreal_ofReal
  rw [gaussEnergy_eq]
  calc _ ≤ ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r, ∫⁻ t, F w h t ∂volume ∂dA ∂dA := by
        refine lintegral_mono fun w => lintegral_mono fun h => ?_
        have hm := enorm_mollify_sub_mollify_le φ hfi (w + h) w
        simp only [F]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_left hm _
    _ = ∫⁻ t, ∫⁻ w, ∫⁻ h in ball (0 : ℂ) r, F w h t ∂dA ∂dA ∂volume := lintegral_swap3 hF
    _ = _ := by
        refine lintegral_congr fun t => ?_
        have : ∀ w h, F w h t = ρ t * (‖f (w + h - t) - f (w - t)‖ₑ *
            ENNReal.ofReal (modelKernel a n w (w + h))) := fun w h => by simp only [F]; ring
        simp_rw [this]
        rw [← lintegral_translate_gauss a n r f t]
        simp_rw [lintegral_const_mul' _ _ (show ρ t ≠ ⊤ from ENNReal.ofReal_ne_top)]
        rfl


/-- The real arithmetic of the error term. -/
theorem gauss_const_eq {N : ℝ} (hN : 0 < N) {a₀ : ℝ} (ha₀ : 0 < a₀) (m a₁ : ℝ) :
    N ^ 3 * m * a₁ ^ 2 * (Real.Gamma (5 / 2) / (N * (a₀ / 2)) ^ (5 / 2 : ℝ)) / π =
      m * transCst a₀ a₁ * √N := by
  have h1 : N ^ 3 = N ^ (5 / 2 : ℝ) * √N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    rw [show (5 / 2 : ℝ) + 1 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have h2 : (2 / a₀) ^ (5 / 2 : ℝ) = ((a₀ / 2) ^ (5 / 2 : ℝ))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have h3 : (N * (a₀ / 2)) ^ (5 / 2 : ℝ) = N ^ (5 / 2 : ℝ) * (a₀ / 2) ^ (5 / 2 : ℝ) :=
    Real.mul_rpow hN.le (by positivity)
  unfold transCst
  rw [h1, h2, h3]
  field_simp

/-- The error term of Lemma 5.9, bounded with the translation estimate (B7) and the Gaussian
moment of order `3`. -/
theorem lintegral_gaussError_le {f : ℂ → ℝ} (hf : Measurable f) (hfi : Integrable f) {n : ℕ}
    (hn : 0 < n) {r a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m) :
    ∫⁻ v, ∫⁻ z in ball v r, ‖f z - f v‖ₑ * ENNReal.ofReal
        ((n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))
          ∂dA ∂dA ≤
      ENNReal.ofReal (m * transCst a₀ a₁ * √n) * weightedVariation (fun _ => 1) f := by
  set e : ℂ → ℝ := fun u => (n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖u‖ ^ 2 *
    Real.exp (-(n * (a₀ / 2) * ‖u‖ ^ 2)) with he
  set W := weightedVariation (fun _ => 1) f
  have hN : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb : 0 < (n : ℝ) * (a₀ / 2) := by positivity
  set c₀ : ℝ := (n : ℝ) ^ 3 * m * a₁ ^ 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have h1 : ∀ v, ∫⁻ z in ball v r, ‖f z - f v‖ₑ * ENNReal.ofReal (e (z - v)) ∂dA ≤
      ∫⁻ h, ‖f (v + h) - f v‖ₑ * ENNReal.ofReal (e h) ∂dA := by
    intro v
    rw [setLIntegral_ball_eq (fun z => ‖f z - f v‖ₑ * ENNReal.ofReal (e (z - v))) v r]
    simp only [add_sub_cancel_left]
    exact setLIntegral_le_lintegral _ _
  have hem : Measurable e := by simp only [he]; fun_prop
  have hmeas : Measurable fun p : ℂ × ℂ => ‖f (p.1 + p.2) - f p.1‖ₑ * ENNReal.ofReal (e p.2) :=
    (((hf.comp (by fun_prop : Measurable fun p : ℂ × ℂ => p.1 + p.2)).sub
      (hf.comp measurable_fst)).eNorm).mul (hem.comp measurable_snd).ennreal_ofReal
  have key : ∀ h : ℂ, ‖h‖ₑ * ENNReal.ofReal (e h) = ENNReal.ofReal c₀ *
      ENNReal.ofReal (‖h‖ ^ (3 : ℝ) * Real.exp (-((n * (a₀ / 2)) * ‖h‖ ^ 2))) := fun h => by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul hc₀0]
    congr 1
    rw [he, hc₀, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h2 : ∀ h : ℂ, ∫⁻ v, ‖f (v + h) - f v‖ₑ * ENNReal.ofReal (e h) ∂dA ≤
      (ENNReal.ofReal π)⁻¹ * W * ENNReal.ofReal c₀ *
        ENNReal.ofReal (‖h‖ ^ (3 : ℝ) * Real.exp (-((n * (a₀ / 2)) * ‖h‖ ^ 2))) := fun h => by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_dA]
    calc _ ≤ (ENNReal.ofReal π)⁻¹ * (‖h‖ₑ * W) * ENNReal.ofReal (e h) := by
          gcongr
          exact lintegral_norm_sub_comp_add_le hfi h
      _ = (ENNReal.ofReal π)⁻¹ * W * (‖h‖ₑ * ENNReal.ofReal (e h)) := by ring
      _ = _ := by rw [key]; ring
  calc _ ≤ ∫⁻ v, ∫⁻ h, ‖f (v + h) - f v‖ₑ * ENNReal.ofReal (e h) ∂dA ∂dA :=
        lintegral_mono h1
    _ = ∫⁻ h, ∫⁻ v, ‖f (v + h) - f v‖ₑ * ENNReal.ofReal (e h) ∂dA ∂dA :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ h, (ENNReal.ofReal π)⁻¹ * W * ENNReal.ofReal c₀ *
        ENNReal.ofReal (‖h‖ ^ (3 : ℝ) * Real.exp (-((n * (a₀ / 2)) * ‖h‖ ^ 2))) ∂dA :=
        lintegral_mono h2
    _ = (ENNReal.ofReal π)⁻¹ * W * ENNReal.ofReal c₀ *
        ENNReal.ofReal (Real.Gamma (3 / 2 + 1) / (n * (a₀ / 2)) ^ (3 / 2 + 1 : ℝ)) := by
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_norm_rpow_mul_exp_dA (k := 3) (by norm_num) hb]
    _ = _ := by
        rw [show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
          mul_comm _ W, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_comm, ← gauss_const_eq hN ha₀ m a₁]
        congr 2
        rw [hc₀]; ring


/-- Step 5 of Lemma 5.9: the pointwise kernel comparison under a shift `t` of size `< φ.rOut`. -/
theorem pointwise_shift_le {a : ℂ → ℝ} {L : Set ℂ} {f : ℂ → ℝ} (hfL : Function.support f ⊆ L)
    (φ : ContDiffBump (0 : ℂ)) (n : ℕ) {r a₀ a₁ m : ℝ} (ha₀ : 0 < a₀)
    (hm : 0 ≤ m) (hm' : m ≤ a₀ / 2) (hbd : ∀ v ∈ thickening r L, a₀ ≤ a v ∧ a v ≤ a₁)
    (hmod : ∀ v ∈ thickening r L, ∀ u : ℂ, ‖u‖ < φ.rOut → |a (v + u) - a v| ≤ m)
    {t v z : ℂ} (ht : ‖t‖ < φ.rOut) (hz : z ∈ ball v r) :
    ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n (v + t) (z + t)) ≤
      ENNReal.ofReal ((1 + m / a₀) ^ 2) *
        (‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n v z) + ‖f z - f v‖ₑ * ENNReal.ofReal
          ((n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 *
            Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))) := by
  by_cases hfz : f z = f v
  · simp [hfz]
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hz)
  have hv : v ∈ thickening r L := by
    by_cases hv0 : f v = 0
    · have hz0 : f z ≠ 0 := fun h => hfz (h.trans hv0.symm)
      exact mem_thickening_iff.2 ⟨z, hfL (Function.mem_support.2 hz0), by
        rw [dist_comm]; exact mem_ball.1 hz⟩
    · exact self_subset_thickening hr L (hfL (Function.mem_support.2 hv0))
  have hk := modelKernel_shift_le (a := a) (z := z) (z' := z + t) ha₀ hm' (hbd v hv)
    (hmod v hv t ht) n (by simp)
  have hnn : 0 ≤ (n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 *
      Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)) := by positivity
  calc _ ≤ ‖f z - f v‖ₑ * ENNReal.ofReal ((1 + m / a₀) ^ 2 * (modelKernel a n v z +
        (n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))) := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (modelKernel_nonneg _ _ _ _) hnn]
        ring

/-- Lemma 5.9, corrected: mollification increases the Gaussian energy at most by the factor
`(1 + m/a₀)²` and the additive error `m T √n [f]^1`. -/
theorem gaussEnergy_mollify_le {a : ℂ → ℝ} (ha : Measurable a) {L : Set ℂ} {f : ℂ → ℝ}
    (hf : Measurable f) (hfi : Integrable f) (hfL : Function.support f ⊆ L)
    (φ : ContDiffBump (0 : ℂ)) (n : ℕ) {r a₀ a₁ m : ℝ} (ha₀ : 0 < a₀) (hm : 0 ≤ m)
    (hm' : m ≤ a₀ / 2) (hbd : ∀ v ∈ thickening r L, a₀ ≤ a v ∧ a v ≤ a₁)
    (hmod : ∀ v ∈ thickening r L, ∀ u : ℂ, ‖u‖ < φ.rOut → |a (v + u) - a v| ≤ m) :
    gaussEnergy a n r (mollify φ f) ≤ ENNReal.ofReal ((1 + m / a₀) ^ 2) *
      (gaussEnergy a n r f +
        ENNReal.ofReal (m * transCst a₀ a₁ * √n) * weightedVariation (fun _ => 1) f) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gaussEnergy, modelKernel]
  set lam := ENNReal.ofReal ((1 + m / a₀) ^ 2) 
  set E := ∫⁻ v, ∫⁻ z in ball v r, ‖f z - f v‖ₑ * ENNReal.ofReal
    ((n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))
      ∂dA ∂dA
  have hkm : Measurable fun p : ℂ × ℂ => modelKernel a n p.1 p.2 := measurable_modelKernel ha n
  have hX : Measurable fun p : ℂ × ℂ =>
      ‖f p.2 - f p.1‖ₑ * ENNReal.ofReal (modelKernel a n p.1 p.2) :=
    (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).eNorm).mul hkm.ennreal_ofReal
  have hI : ∀ t : ℂ, ‖t‖ < φ.rOut → ∫⁻ v, ∫⁻ z in ball v r,
      ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n (v + t) (z + t)) ∂dA ∂dA ≤
      lam * (gaussEnergy a n r f + E) := by
    intro t ht
    calc _ ≤ ∫⁻ v, ∫⁻ z in ball v r, lam * (‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n v z) +
          ‖f z - f v‖ₑ * ENNReal.ofReal ((n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 *
            Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))) ∂dA ∂dA := by
          refine lintegral_mono fun v => setLIntegral_mono' measurableSet_ball fun z hz => ?_
          exact pointwise_shift_le hfL φ n ha₀ hm hm' hbd hmod ht hz
      _ = lam * (gaussEnergy a n r f + E) := by
          simp_rw [lintegral_const_mul' _ _ (show lam ≠ ⊤ from ENNReal.ofReal_ne_top)]
          congr 1
          have h1 : ∀ v, ∫⁻ z in ball v r, (‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n v z) +
              ‖f z - f v‖ₑ * ENNReal.ofReal ((n : ℝ) ^ 3 * m * a₁ ^ 2 * ‖z - v‖ ^ 2 *
                Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2)))) ∂dA =
              ∫⁻ z in ball v r, ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n v z) ∂dA +
              ∫⁻ z in ball v r, ‖f z - f v‖ₑ * ENNReal.ofReal ((n : ℝ) ^ 3 * m * a₁ ^ 2 *
                ‖z - v‖ ^ 2 * Real.exp (-(n * (a₀ / 2) * ‖z - v‖ ^ 2))) ∂dA := fun v =>
            lintegral_add_left (hX.comp (measurable_const.prodMk measurable_id)) _
          simp_rw [h1]
          exact lintegral_add_left (measurable_setLIntegral_ball
            (F := fun v z => ‖f z - f v‖ₑ * ENNReal.ofReal (modelKernel a n v z)) hX r) _
  have hρm : Measurable fun t => ENNReal.ofReal (φ.normed volume t) :=
    φ.continuous_normed.measurable.ennreal_ofReal
  calc _ ≤ _ := gaussEnergy_mollify_le_lintegral ha hf hfi φ n r
    _ ≤ ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * (lam * (gaussEnergy a n r f + E)) := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ ball (0 : ℂ) φ.rOut
        · exact mul_le_mul_right (hI t (by simpa using ht)) _
        · have : φ.normed volume t = 0 := by
            rw [← Function.notMem_support, φ.support_normed_eq]; exact ht
          simp [this]
    _ = lam * (gaussEnergy a n r f + E) := by
        rw [lintegral_mul_const _ hρm, lintegral_ofReal_normed, one_mul]
    _ ≤ _ := by
        gcongr
        exact lintegral_gaussError_le hf hfi hn ha₀ hm

end CS
