/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Near
import CountingStatistics.EdgeTheorem.Profile
import CountingStatistics.Asymptotics

/-!
# Lemma 6.1 (corrected): the region `d(z₀, w₀) ≤ √(log n / n)`

`blueprint/M12_EdgeTheorem.md` §6. In the region of `I_n` the corrected Lemma 1.3 replaces
`|𝒦_n|² / (n √(ΔQ(z₀)ΔQ(w₀)))` by `n √(ΔQ(z₀)ΔQ(w₀)) (P + e)²`, `|e| ≤ C log³ n / √n`
(NOTEBOOK N-17), and the substitution `θ = √(nΔQ(z₀)) (τ(s) - τ(s'))/τ'(s)` (which is
`√(nΔQ(z₀))` times the arc length from `w₀` to `z₀` up to `1 + o(1)`, NOTEBOOK N-08) turns the
`s'`-integral into `(nΔQ(z₀))^{-1/2} ∫_{|θ| ≤ c√(log n)} … dθ`, `c = √ΔQ(γ s)/τ'(s)`:

`n^{-1/2} I_n(s) = (√ΔQ(γ s) / 4) · edgeTriple(c √(log n), ε_n, δ') + o(1)`,

uniformly in `s` and in `δ'` on compact sets. The additive error of Lemma 1.3 is handled
pointwise (`P ≤ 1`), without the Cauchy–Schwarz step of p. 31.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- The corrected Lemma 1.3 in the coordinates of Section 6: for `s'` in the region of `I_n`,
`|K_n(z, w)| / (n √(ΔQ(γ s) ΔQ(γ s'))) = P(ξ, η, θ) + O(log³ n / √n)` with
`θ = √(n ΔQ(γ s)) (τ(s) - τ(s')) / τ'(s)`. -/
theorem lemma13_coord (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) {m : ℝ} (hm : 0 < m) (hτm : ∀ s, m ≤ deriv τ s)
    (B : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s s' : ℝ, |τ s - τ s'| ≤ √(Real.log n / n) →
      ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
        |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
              (n * √(qLap Q (γ s) * qLap Q (γ s')))
            - edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤
          C * Real.log n ^ 3 / √n := by
  have hγ := hS.toIsEdgeParam
  obtain ⟨C, n₁, h⟩ := h13 (max B (1 / m))
  refine ⟨C, max n₁ 1, fun n hn s s' hss' ξ η hξ hη => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn0 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hr1 : √(Real.log n / n) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one (by linarith)]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  have hπ : |τ s - τ s'| < π := lt_of_le_of_lt (hss'.trans hr1) (by linarith [Real.pi_gt_three])
  have hd : Differentiable ℝ τ := hφ.contDiff.differentiable (by norm_num)
  have hms : m * |s - s'| ≤ |τ s - τ s'| := by
    rcases le_total s' s with hle | hle
    · have := mul_sub_le_image_sub_of_le_deriv hd hτm hle
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hφ.strictMono.monotone hle])]
      exact this
    · have := mul_sub_le_image_sub_of_le_deriv hd hτm hle
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hφ.strictMono.monotone hle])]
      linarith
  have hz : ‖γ s - γ s'‖ ≤ max B (1 / m) * √(Real.log n / n) := by
    have h1 : |s - s'| ≤ √(Real.log n / n) / m := by
      rw [le_div_iff₀ hm]; nlinarith
    calc ‖γ s - γ s'‖ ≤ |s - s'| := hγ.norm_sub_le s s'
      _ ≤ √(Real.log n / n) / m := h1
      _ = 1 / m * √(Real.log n / n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hB : ∀ x : ℝ, |x| ≤ B * √(Real.log n) → |x| ≤ max B (1 / m) * √(Real.log n) :=
    fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have h1 := h n hn1 (γ s) (hS.range_eq ▸ mem_range_self s) (γ s')
    (hS.range_eq ▸ mem_range_self s') hz ξ η (hB ξ hξ) (hB η hη)
  rw [hφ.log_mul_conj_eq hπ, hφ.norm_deriv_eq hγ s] at h1
  have hτs := hφ.deriv_pos s
  have e1 : ((ξ - η : ℝ) : ℂ) + (√(n * qLap Q (γ s)) : ℂ) * (((τ s - τ s' : ℝ) : ℂ) * I) /
      ((deriv τ s : ℝ) : ℂ) = ((ξ - η : ℝ) : ℂ) + ((√(n * qLap Q (γ s)) * (τ s - τ s') /
        deriv τ s : ℝ) : ℂ) * I := by
    have : ((deriv τ s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hτs.ne'
    push_cast; field_simp
  have e2 : (((ξ + η) / √2 : ℝ) : ℂ) + (√(n * qLap Q (γ s)) : ℂ) * (((τ s - τ s' : ℝ) : ℂ) * I) /
      ((√2 * deriv τ s : ℝ) : ℂ) = (((ξ + η) / √2 : ℝ) : ℂ) + ((√(n * qLap Q (γ s)) *
        (τ s - τ s') / deriv τ s : ℝ) : ℂ) * I / (√2 : ℂ) := by
    have : ((deriv τ s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hτs.ne'
    have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    push_cast; field_simp
  rw [e1, e2, edgeKernelProfile_eq] at h1
  exact h1

/-- Pointwise two-sided bound for the integrand of `I_n`:
`n√(aa') (P² - 2E) ≤ edgeIntegrand ≤ n√(aa') (P² + 2E + E²)` when `|‖K‖/(n√(aa')) - P| ≤ E`. -/
theorem edgeIntegrand_mem_of_abs_sub_le (hS : EdgeGeometry Q S ν γ L) {n : ℕ} (hn : 0 < n)
    {s ξ s' η P E : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hE : 0 ≤ E)
    (h : |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
        (n * √(qLap Q (γ s) * qLap Q (γ s'))) - P| ≤ E) :
    ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 - 2 * E)) ≤
        edgeIntegrand Q ν γ K n s ξ s' η ∧
      edgeIntegrand Q ν γ K n s ξ s' η ≤
        ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 + 2 * E + E ^ 2)) := by
  have h1 := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have h2 := hS.qLap_pos (γ s') (hS.range_eq ▸ mem_range_self s')
  have hw : 0 < n * √(qLap Q (γ s) * qLap Q (γ s')) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set w := n * √(qLap Q (γ s) * qLap Q (γ s'))
  set Kn := ‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖
  set X := Kn / w with hX
  have hX0 : 0 ≤ X := by positivity
  have hKw : Kn = w * X := by rw [hX]; field_simp
  have hint : edgeIntegrand Q ν γ K n s ξ s' η = ENNReal.ofReal (w * X ^ 2) := by
    rw [edgeIntegrand_eq hS hn]
    congr 1
    change Kn ^ 2 / w = w * X ^ 2
    rw [hKw]; field_simp
  rw [hint]
  have hh := abs_le.1 h
  constructor
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hw.le)
    rcases le_total E P with hEP | hPE
    · nlinarith [mul_nonneg hE (sub_nonneg.2 hP1)]
    · nlinarith [sq_nonneg X, mul_nonneg hP0 (sub_nonneg.2 hP1), mul_nonneg hE (sub_nonneg.2 hP1)]
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hw.le)
    nlinarith [mul_nonneg hE (sub_nonneg.2 hP1)]

/-- The substitution `θ = √(nΔQ(γ s)) (τ(s) - τ(s'))/τ'(s)` on `angleNear τ s r`
(one-dimensional change of variables): for every `H ≥ 0`, with `T = √(nΔQ(γ s)) r / τ'(s)`,
`∫_{[-T, T]} H = ∫_{angleNear} √(nΔQ(γ s)) τ'(s')/τ'(s) · H(θ(s')) ds'`. -/
theorem lintegral_angleNear_subst (hφ : IsBoundaryAngle φ γ L τ) {s r b : ℝ} (hb : 0 < b)
    (H : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Icc (-(b * r / deriv τ s)) (b * r / deriv τ s), H θ =
      ∫⁻ s' in angleNear τ s r,
        ENNReal.ofReal (b * deriv τ s' / deriv τ s) * H (b * (τ s - τ s') / deriv τ s) := by
  have hd : Differentiable ℝ τ := hφ.contDiff.differentiable (by norm_num)
  have hτs := hφ.deriv_pos s
  set f : ℝ → ℝ := fun s' => b * (τ s - τ s') / deriv τ s with hf
  have hfd : ∀ x, HasDerivAt f (-(b * deriv τ x / deriv τ s)) x := fun x => by
    have := (((hd x).hasDerivAt.const_sub (τ s)).const_mul b).div_const (deriv τ s)
    convert this using 1
    ring
  have hfinj : Function.Injective f := fun x y hxy => by
    simp only [hf] at hxy
    have : τ x = τ y := by
      field_simp at hxy
      nlinarith [hxy, hb]
    exact hφ.strictMono.injective this
  have himg : f '' angleNear τ s r = Icc (-(b * r / deriv τ s)) (b * r / deriv τ s) := by
    ext θ
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := hx
      constructor
      · simp only [hf]
        rw [← neg_div, div_le_div_iff_of_pos_right hτs]
        nlinarith
      · simp only [hf]
        rw [div_le_div_iff_of_pos_right hτs]
        nlinarith
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := hφ.surjective (τ s - θ * deriv τ s / b)
      refine ⟨x, ?_, ?_⟩
      · rw [← neg_div, div_le_iff₀ hτs] at h1
        rw [le_div_iff₀ hτs] at h2
        constructor
        · change τ s - r ≤ τ x
          rw [hx]
          have : θ * deriv τ s / b ≤ r := by rw [div_le_iff₀ hb]; nlinarith
          linarith
        · change τ x ≤ τ s + r
          rw [hx]
          have : -r ≤ θ * deriv τ s / b := by rw [le_div_iff₀ hb]; nlinarith
          linarith
      · simp only [hf]
        rw [hx]; field_simp; ring
  have := lintegral_image_eq_lintegral_abs_deriv_mul (f := f)
    (f' := fun x => -(b * deriv τ x / deriv τ s)) (measurableSet_angleNear hφ s r)
    (fun x _ => (hfd x).hasDerivWithinAt)
    hfinj.injOn H
  rw [himg] at this
  rw [this]
  refine lintegral_congr fun x => ?_
  rw [abs_neg, abs_of_pos (div_pos (mul_pos hb (hφ.deriv_pos x)) hτs)]

/-- The `θ`-integral of `P²`: `∫ P(ξ,η,θ)² dθ = ¼ ∫ I₆₂(ξ,η,θ) dθ`. -/
theorem lintegral_profile_sq (ξ η : ℝ) (X : Set ℝ) :
    ∫⁻ θ in X, ENNReal.ofReal (edgeKernelProfile ξ η θ ^ 2) =
      ENNReal.ofReal (1 / 4) * ∫⁻ θ in X, ENNReal.ofReal (edgeIntegrand62 ξ η θ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← ENNReal.ofReal_mul (by norm_num), edgeKernelProfile_sq]
  rfl

/-- The upper bound for the `s'`-integral of the integrand of `I_n` at fixed `s, ξ, η`. -/
theorem closeInner_le (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ) {n : ℕ}
    (hn : 0 < n) {s ξ η r ω E' W V : ℝ} (hω : 0 ≤ ω) (hE' : 0 ≤ E') (hW : 0 ≤ W)
    (hY : ∀ s' ∈ angleNear τ s r,
      |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
          (n * √(qLap Q (γ s) * qLap Q (γ s'))) -
        edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤ E')
    (hR : ∀ s' ∈ angleNear τ s r,
      √(qLap Q (γ s')) * deriv τ s ≤ (1 + ω) * (√(qLap Q (γ s)) * deriv τ s'))
    (hw : ∀ s' ∈ angleNear τ s r, n * √(qLap Q (γ s) * qLap Q (γ s')) ≤ W)
    (hV : volume (angleNear τ s r) ≤ ENNReal.ofReal V) :
    ∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η ≤
      ENNReal.ofReal ((1 + ω) * √n * √(qLap Q (γ s)) / 4) *
        (∫⁻ θ in Icc (-(√(n * qLap Q (γ s)) * r / deriv τ s))
          (√(n * qLap Q (γ s)) * r / deriv τ s), ENNReal.ofReal (edgeIntegrand62 ξ η θ)) +
        ENNReal.ofReal (W * (2 * E' + E' ^ 2) * V) := by
  have ha := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have hτs := hφ.deriv_pos s
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set b := √(n * qLap Q (γ s))
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  set c : ℝ := (1 + ω) * √n * √(qLap Q (γ s)) with hc
  have hc0 : 0 ≤ c := by positivity
  set η' : ℝ := 2 * E' + E' ^ 2 with hη'
  have hη0 : 0 ≤ η' := by positivity
  have hpt : ∀ s' ∈ angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η ≤
      ENNReal.ofReal c * (ENNReal.ofReal (b * deriv τ s' / deriv τ s) *
        ENNReal.ofReal (edgeKernelProfile ξ η (b * (τ s - τ s') / deriv τ s) ^ 2)) +
        ENNReal.ofReal (W * η') := fun s' hs' => by
    have ha' := hS.qLap_pos (γ s') (hS.range_eq ▸ mem_range_self s')
    have hτs' := hφ.deriv_pos s'
    set P := edgeKernelProfile ξ η (b * (τ s - τ s') / deriv τ s)
    have h1 := (edgeIntegrand_mem_of_abs_sub_le hS hn (edgeKernelProfile_nonneg _ _ _)
      (edgeKernelProfile_le_one _ _ _) hE' (hY s' hs')).2
    refine h1.trans ?_
    have hwn : 0 ≤ n * √(qLap Q (γ s) * qLap Q (γ s')) := by positivity
    have hsq : √(qLap Q (γ s) * qLap Q (γ s')) = √(qLap Q (γ s)) * √(qLap Q (γ s')) :=
      Real.sqrt_mul ha.le _
    have hbn : b = √n * √(qLap Q (γ s)) := Real.sqrt_mul hnR.le _
    have hwg : n * √(qLap Q (γ s) * qLap Q (γ s')) ≤ c * (b * deriv τ s' / deriv τ s) := by
      rw [← mul_div_assoc, le_div_iff₀ hτs, hsq, hbn, hc]
      have h2 := hR s' hs'
      calc n * (√(qLap Q (γ s)) * √(qLap Q (γ s'))) * deriv τ s
          = n * √(qLap Q (γ s)) * (√(qLap Q (γ s')) * deriv τ s) := by ring
        _ ≤ n * √(qLap Q (γ s)) * ((1 + ω) * (√(qLap Q (γ s)) * deriv τ s')) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by
            have e : (1 + ω) * √n * √(qLap Q (γ s)) * (√n * √(qLap Q (γ s)) * deriv τ s') =
                (1 + ω) * (√n * √n) * (√(qLap Q (γ s)) * √(qLap Q (γ s))) * deriv τ s' := by ring
            rw [e, Real.mul_self_sqrt hnR.le]; ring
    have hg0 : 0 ≤ b * deriv τ s' / deriv τ s := by positivity
    have hP2 : 0 ≤ P ^ 2 := sq_nonneg _
    have hη : P ^ 2 + 2 * E' + E' ^ 2 = P ^ 2 + η' := by rw [hη']; ring
    rw [hη, mul_add, ENNReal.ofReal_add (mul_nonneg hwn hP2) (mul_nonneg hwn hη0)]
    refine add_le_add ?_ ?_
    · rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_mul hc0]
      refine ENNReal.ofReal_le_ofReal ?_
      calc n * √(qLap Q (γ s) * qLap Q (γ s')) * P ^ 2 ≤
            c * (b * deriv τ s' / deriv τ s) * P ^ 2 := mul_le_mul_of_nonneg_right hwg hP2
        _ = c * (b * deriv τ s' / deriv τ s * P ^ 2) := by ring
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw s' hs') hη0)
  have hmeasA := measurableSet_angleNear hφ s r
  calc ∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η
      ≤ ∫⁻ s' in angleNear τ s r, (ENNReal.ofReal c * (ENNReal.ofReal (b * deriv τ s' / deriv τ s) *
        ENNReal.ofReal (edgeKernelProfile ξ η (b * (τ s - τ s') / deriv τ s) ^ 2)) +
          ENNReal.ofReal (W * η')) := setLIntegral_mono' hmeasA hpt
    _ = ENNReal.ofReal c * (∫⁻ s' in angleNear τ s r, ENNReal.ofReal (b * deriv τ s' / deriv τ s) *
        ENNReal.ofReal (edgeKernelProfile ξ η (b * (τ s - τ s') / deriv τ s) ^ 2)) +
          ENNReal.ofReal (W * η') * volume (angleNear τ s r) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ = ENNReal.ofReal c * (∫⁻ θ in Icc (-(b * r / deriv τ s)) (b * r / deriv τ s),
        ENNReal.ofReal (edgeKernelProfile ξ η θ ^ 2)) +
          ENNReal.ofReal (W * η') * volume (angleNear τ s r) := by
        rw [lintegral_angleNear_subst hφ hb0
          (fun θ => ENNReal.ofReal (edgeKernelProfile ξ η θ ^ 2))]
    _ ≤ _ := by
        rw [lintegral_profile_sq, ← mul_assoc, ← ENNReal.ofReal_mul hc0,
          show c * (1 / 4) = (1 + ω) * √n * √(qLap Q (γ s)) / 4 by rw [hc]; ring]
        refine add_le_add le_rfl ?_
        exact (mul_le_mul_right hV _).trans (ENNReal.ofReal_mul (mul_nonneg hW hη0)).ge

/-- The lower bound for the `s'`-integral of the integrand of `I_n` at fixed `s, ξ, η`. -/
theorem closeInner_ge (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ) {n : ℕ}
    (hn : 0 < n) {s ξ η r ω E' W V : ℝ} (hω : ω ≤ 1) (hE' : 0 ≤ E') (hW : 0 ≤ W)
    (hY : ∀ s' ∈ angleNear τ s r,
      |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
          (n * √(qLap Q (γ s) * qLap Q (γ s'))) -
        edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤ E')
    (hR : ∀ s' ∈ angleNear τ s r,
      (1 - ω) * (√(qLap Q (γ s)) * deriv τ s') ≤ √(qLap Q (γ s')) * deriv τ s)
    (hw : ∀ s' ∈ angleNear τ s r, n * √(qLap Q (γ s) * qLap Q (γ s')) ≤ W)
    (hV : volume (angleNear τ s r) ≤ ENNReal.ofReal V) :
    ENNReal.ofReal ((1 - ω) * √n * √(qLap Q (γ s)) / 4) *
        (∫⁻ θ in Icc (-(√(n * qLap Q (γ s)) * r / deriv τ s))
          (√(n * qLap Q (γ s)) * r / deriv τ s), ENNReal.ofReal (edgeIntegrand62 ξ η θ)) ≤
      (∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η) +
        ENNReal.ofReal (2 * W * E' * V) := by
  have ha := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have hτs := hφ.deriv_pos s
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set b := √(n * qLap Q (γ s))
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  set c : ℝ := (1 - ω) * √n * √(qLap Q (γ s)) with hc
  have hc0 : 0 ≤ c :=
    mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hpt : ∀ s' ∈ angleNear τ s r,
      ENNReal.ofReal c * (ENNReal.ofReal (b * deriv τ s' / deriv τ s) *
        ENNReal.ofReal (edgeKernelProfile ξ η (b * (τ s - τ s') / deriv τ s) ^ 2)) ≤
      edgeIntegrand Q ν γ K n s ξ s' η + ENNReal.ofReal (2 * W * E') := fun s' hs' => by
    have hτs' := hφ.deriv_pos s'
    set P := edgeKernelProfile ξ η (b * (τ s - τ s') / deriv τ s)
    have h1 := (edgeIntegrand_mem_of_abs_sub_le hS hn (edgeKernelProfile_nonneg _ _ _)
      (edgeKernelProfile_le_one _ _ _) hE' (hY s' hs')).1
    have hsq : √(qLap Q (γ s) * qLap Q (γ s')) = √(qLap Q (γ s)) * √(qLap Q (γ s')) :=
      Real.sqrt_mul ha.le _
    have hbn : b = √n * √(qLap Q (γ s)) := Real.sqrt_mul hnR.le _
    have hg0 : 0 ≤ b * deriv τ s' / deriv τ s := by positivity
    have hP2 : 0 ≤ P ^ 2 := sq_nonneg _
    have hgw : c * (b * deriv τ s' / deriv τ s) ≤ n * √(qLap Q (γ s) * qLap Q (γ s')) := by
      rw [← mul_div_assoc, div_le_iff₀ hτs, hsq, hbn, hc]
      have h2 := hR s' hs'
      calc (1 - ω) * √n * √(qLap Q (γ s)) * (√n * √(qLap Q (γ s)) * deriv τ s')
          = n * √(qLap Q (γ s)) * ((1 - ω) * (√(qLap Q (γ s)) * deriv τ s')) := by
            have e : (1 - ω) * √n * √(qLap Q (γ s)) * (√n * √(qLap Q (γ s)) * deriv τ s') =
                (1 - ω) * (√n * √n) * (√(qLap Q (γ s)) * √(qLap Q (γ s))) * deriv τ s' := by ring
            rw [e, Real.mul_self_sqrt hnR.le]; ring
        _ ≤ n * √(qLap Q (γ s)) * (√(qLap Q (γ s')) * deriv τ s) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have e1 : ENNReal.ofReal c * (ENNReal.ofReal (b * deriv τ s' / deriv τ s) *
        ENNReal.ofReal (P ^ 2)) = ENNReal.ofReal (c * (b * deriv τ s' / deriv τ s * P ^ 2)) := by
      rw [← ENNReal.ofReal_mul hg0, ← ENNReal.ofReal_mul hc0]
    rw [e1]
    calc ENNReal.ofReal (c * (b * deriv τ s' / deriv τ s * P ^ 2))
        ≤ ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 - 2 * E') +
            2 * W * E') := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right hgw hP2
          nlinarith [hw s' hs', mul_nonneg hE' hP2, mul_le_mul_of_nonneg_left (hw s' hs') hE']
      _ ≤ ENNReal.ofReal (n * √(qLap Q (γ s) * qLap Q (γ s')) * (P ^ 2 - 2 * E')) +
            ENNReal.ofReal (2 * W * E') := ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add h1 le_rfl
  have hmeasA := measurableSet_angleNear hφ s r
  calc ENNReal.ofReal ((1 - ω) * √n * √(qLap Q (γ s)) / 4) *
        (∫⁻ θ in Icc (-(b * r / deriv τ s)) (b * r / deriv τ s),
          ENNReal.ofReal (edgeIntegrand62 ξ η θ))
      = ENNReal.ofReal c * (∫⁻ θ in Icc (-(b * r / deriv τ s)) (b * r / deriv τ s),
          ENNReal.ofReal (edgeKernelProfile ξ η θ ^ 2)) := by
        rw [lintegral_profile_sq, ← mul_assoc, ← ENNReal.ofReal_mul hc0,
          show c * (1 / 4) = (1 - ω) * √n * √(qLap Q (γ s)) / 4 by rw [hc]; ring]
    _ = ∫⁻ s' in angleNear τ s r, ENNReal.ofReal c * (ENNReal.ofReal (b * deriv τ s' / deriv τ s) *
        ENNReal.ofReal (edgeKernelProfile ξ η (b * (τ s - τ s') / deriv τ s) ^ 2)) := by
        rw [lintegral_angleNear_subst hφ hb0
          (fun θ => ENNReal.ofReal (edgeKernelProfile ξ η θ ^ 2)),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ s' in angleNear τ s r, (edgeIntegrand Q ν γ K n s ξ s' η +
        ENNReal.ofReal (2 * W * E')) := setLIntegral_mono' hmeasA hpt
    _ = (∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η) +
        ENNReal.ofReal (2 * W * E') * volume (angleNear τ s r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        exact (mul_le_mul_right hV _).trans (ENNReal.ofReal_mul (by positivity)).ge

/-- After the `ξ, η`-integration: the upper bound for `edgeClose`. -/
theorem edgeClose_le_aux (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ) {n : ℕ}
    (hn : 0 < n) {s ε δ' r ω E' W V : ℝ} (hω : 0 ≤ ω) (hE' : 0 ≤ E') (hW : 0 ≤ W)
    (hY : ∀ ξ ∈ Ioo (-ε) δ', ∀ η ∈ Ioo δ' ε, ∀ s' ∈ angleNear τ s r,
      |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
          (n * √(qLap Q (γ s) * qLap Q (γ s'))) -
        edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤ E')
    (hR : ∀ s' ∈ angleNear τ s r,
      √(qLap Q (γ s')) * deriv τ s ≤ (1 + ω) * (√(qLap Q (γ s)) * deriv τ s'))
    (hw : ∀ s' ∈ angleNear τ s r, n * √(qLap Q (γ s) * qLap Q (γ s')) ≤ W)
    (hV : volume (angleNear τ s r) ≤ ENNReal.ofReal V) :
    edgeClose Q ν γ K τ n ε δ' r s ≤ ENNReal.ofReal ((1 + ω) * √n * √(qLap Q (γ s)) / 4) *
        edgeTriple (√(n * qLap Q (γ s)) * r / deriv τ s) ε δ' +
      ENNReal.ofReal (W * (2 * E' + E' ^ 2) * V) *
        (volume (Ioo (-ε) δ') * volume (Ioo δ' ε)) := by
  set c := ENNReal.ofReal ((1 + ω) * √n * √(qLap Q (γ s)) / 4)
  set e := ENNReal.ofReal (W * (2 * E' + E' ^ 2) * V)
  set Θ : ℝ → ℝ → ℝ≥0∞ := fun ξ η => ∫⁻ θ in Icc (-(√(n * qLap Q (γ s)) * r / deriv τ s))
    (√(n * qLap Q (γ s)) * r / deriv τ s), ENNReal.ofReal (edgeIntegrand62 ξ η θ)
  have hT : edgeTriple (√(n * qLap Q (γ s)) * r / deriv τ s) ε δ' =
      ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, Θ ξ η := rfl
  rw [hT]
  unfold edgeClose
  calc _ ≤ ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, (c * Θ ξ η + e) :=
        setLIntegral_mono' measurableSet_Ioo fun ξ hξ => setLIntegral_mono' measurableSet_Ioo
          fun η hη => closeInner_le hS hφ hn hω hE' hW (hY ξ hξ η hη) hR hw hV
    _ = ∫⁻ ξ in Ioo (-ε) δ', (c * (∫⁻ η in Ioo δ' ε, Θ ξ η) + e * volume (Ioo δ' ε)) := by
        refine lintegral_congr fun ξ => ?_
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ = (c * ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, Θ ξ η) +
          e * volume (Ioo δ' ε) * volume (Ioo (-ε) δ') := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ = _ := by ring

/-- After the `ξ, η`-integration: the lower bound for `edgeClose`. -/
theorem edgeClose_ge_aux (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ) {n : ℕ}
    (hn : 0 < n) {s ε δ' r ω E' W V : ℝ} (hω : ω ≤ 1) (hE' : 0 ≤ E') (hW : 0 ≤ W)
    (hY : ∀ ξ ∈ Ioo (-ε) δ', ∀ η ∈ Ioo δ' ε, ∀ s' ∈ angleNear τ s r,
      |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
          (n * √(qLap Q (γ s) * qLap Q (γ s'))) -
        edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤ E')
    (hR : ∀ s' ∈ angleNear τ s r,
      (1 - ω) * (√(qLap Q (γ s)) * deriv τ s') ≤ √(qLap Q (γ s')) * deriv τ s)
    (hw : ∀ s' ∈ angleNear τ s r, n * √(qLap Q (γ s) * qLap Q (γ s')) ≤ W)
    (hV : volume (angleNear τ s r) ≤ ENNReal.ofReal V) :
    ENNReal.ofReal ((1 - ω) * √n * √(qLap Q (γ s)) / 4) *
        edgeTriple (√(n * qLap Q (γ s)) * r / deriv τ s) ε δ' ≤
      edgeClose Q ν γ K τ n ε δ' r s + ENNReal.ofReal (2 * W * E' * V) *
        (volume (Ioo (-ε) δ') * volume (Ioo δ' ε)) := by
  set c := ENNReal.ofReal ((1 - ω) * √n * √(qLap Q (γ s)) / 4)
  set e := ENNReal.ofReal (2 * W * E' * V)
  set Θ : ℝ → ℝ → ℝ≥0∞ := fun ξ η => ∫⁻ θ in Icc (-(√(n * qLap Q (γ s)) * r / deriv τ s))
    (√(n * qLap Q (γ s)) * r / deriv τ s), ENNReal.ofReal (edgeIntegrand62 ξ η θ)
  have hT : edgeTriple (√(n * qLap Q (γ s)) * r / deriv τ s) ε δ' =
      ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, Θ ξ η := rfl
  rw [hT]
  unfold edgeClose
  calc c * (∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, Θ ξ η)
      = ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, (c * Θ ξ η) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε,
        ((∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η) + e) :=
        setLIntegral_mono' measurableSet_Ioo fun ξ hξ => setLIntegral_mono' measurableSet_Ioo
          fun η hη => closeInner_ge hS hφ hn hω hE' hW (hY ξ hξ η hη) hR hw hV
    _ = ∫⁻ ξ in Ioo (-ε) δ', ((∫⁻ η in Ioo δ' ε, ∫⁻ s' in angleNear τ s r,
          edgeIntegrand Q ν γ K n s ξ s' η) + e * volume (Ioo δ' ε)) := by
        refine lintegral_congr fun ξ => ?_
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ = (∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in angleNear τ s r,
          edgeIntegrand Q ν γ K n s ξ s' η) +
          e * volume (Ioo δ' ε) * volume (Ioo (-ε) δ') := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ = _ := by ring

/-- Rescaling by `(ofReal √n)⁻¹` (upper bounds). -/
theorem inv_mul_le_of_le {n : ℕ} (hn : 0 < n) {Y T : ℝ≥0∞} {c g : ℝ} (hc : 0 ≤ c)
    (h : Y ≤ ENNReal.ofReal (c * √n) * T + ENNReal.ofReal (√n * g)) :
    (ENNReal.ofReal √n)⁻¹ * Y ≤ ENNReal.ofReal c * T + ENNReal.ofReal g := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 : (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal √n = 1 :=
    ENNReal.inv_mul_cancel (by simpa using hs) ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal √n)⁻¹ * Y ≤ (ENNReal.ofReal √n)⁻¹ *
        (ENNReal.ofReal (c * √n) * T + ENNReal.ofReal (√n * g)) := mul_le_mul_right h _
    _ = ((ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal √n) * (ENNReal.ofReal c * T +
        ENNReal.ofReal g) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hs.le]; ring
    _ = _ := by rw [h1, one_mul]

/-- Rescaling by `(ofReal √n)⁻¹` (lower bounds). -/
theorem le_inv_mul_of_le {n : ℕ} (hn : 0 < n) {Y T : ℝ≥0∞} {c g : ℝ} (hc : 0 ≤ c)
    (h : ENNReal.ofReal (c * √n) * T ≤ Y + ENNReal.ofReal (√n * g)) :
    ENNReal.ofReal c * T ≤ (ENNReal.ofReal √n)⁻¹ * Y + ENNReal.ofReal g := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 : (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal √n = 1 :=
    ENNReal.inv_mul_cancel (by simpa using hs) ENNReal.ofReal_ne_top
  calc ENNReal.ofReal c * T = ((ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal √n) *
        (ENNReal.ofReal c * T) := by rw [h1, one_mul]
    _ = (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal (c * √n) * T) := by
        rw [ENNReal.ofReal_mul hc]; ring
    _ ≤ (ENNReal.ofReal √n)⁻¹ * (Y + ENNReal.ofReal (√n * g)) := mul_le_mul_right h _
    _ = (ENNReal.ofReal √n)⁻¹ * Y + ENNReal.ofReal g := by
        rw [mul_add, ENNReal.ofReal_mul hs.le, ← mul_assoc, h1, one_mul]

/-- The two bounds for `n^{-1/2} edgeClose`, given the pointwise hypotheses. -/
theorem edgeClose_bounds (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ) {n : ℕ}
    (hn : 0 < n) {s δ' ε ω E' a₁ m h D : ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hE' : 0 ≤ E') (hm : 0 < m) (hτm : ∀ t, m ≤ deriv τ t)
    (ha₁ : ∀ t, qLap Q (γ t) ≤ a₁) (hδ' : |δ'| ≤ |D|) (hε : 0 ≤ ε) (hrh : r / m < h)
    (hmod : ∀ t, |s - t| < h → (1 - ω) * (√(qLap Q (γ s)) * deriv τ t) ≤
        √(qLap Q (γ t)) * deriv τ s ∧ √(qLap Q (γ t)) * deriv τ s ≤
        (1 + ω) * (√(qLap Q (γ s)) * deriv τ t))
    (hY : ∀ ξ ∈ Ioo (-ε) δ', ∀ η ∈ Ioo δ' ε, ∀ s' ∈ angleNear τ s r,
      |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
          (n * √(qLap Q (γ s) * qLap Q (γ s'))) -
        edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤ E')
    (hnr : (n : ℝ) * r = √n * √(Real.log n)) (hrs : √(n * qLap Q (γ s)) * r / deriv τ s =
      √(qLap Q (γ s)) / deriv τ s * √(Real.log n)) :
    (ENNReal.ofReal √n)⁻¹ * edgeClose Q ν γ K τ n ε δ' r s ≤
        ENNReal.ofReal ((1 + ω) * √(qLap Q (γ s)) / 4) *
          edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) ε δ' +
        ENNReal.ofReal (2 * a₁ / m * (2 * E' + E' ^ 2) * √(Real.log n) * (ε + |D|) ^ 2) ∧
      ENNReal.ofReal ((1 - ω) * √(qLap Q (γ s)) / 4) *
          edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) ε δ' ≤
        (ENNReal.ofReal √n)⁻¹ * edgeClose Q ν γ K τ n ε δ' r s +
        ENNReal.ofReal (2 * a₁ / m * (2 * E' + E' ^ 2) * √(Real.log n) * (ε + |D|) ^ 2) := by
  have ha := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha₁0 : 0 ≤ a₁ := ha.le.trans (ha₁ s)
  have hrm : ∀ s' ∈ angleNear τ s r, |s' - s| ≤ r / m := fun s' hs' =>
    abs_sub_le_of_mem_angleNear hφ hm hτm hs'
  have hmodA : ∀ s' ∈ angleNear τ s r, (1 - ω) * (√(qLap Q (γ s)) * deriv τ s') ≤
      √(qLap Q (γ s')) * deriv τ s ∧ √(qLap Q (γ s')) * deriv τ s ≤
      (1 + ω) * (√(qLap Q (γ s)) * deriv τ s') := fun s' hs' =>
    hmod s' (by rw [abs_sub_comm]; exact (hrm s' hs').trans_lt hrh)
  have hw : ∀ s' ∈ angleNear τ s r, n * √(qLap Q (γ s) * qLap Q (γ s')) ≤ n * a₁ := by
    intro s' _
    refine mul_le_mul_of_nonneg_left ?_ hnR.le
    have h2 := hS.qLap_pos (γ s') (hS.range_eq ▸ mem_range_self s')
    calc √(qLap Q (γ s) * qLap Q (γ s')) ≤ √(a₁ * a₁) :=
          Real.sqrt_le_sqrt (mul_le_mul (ha₁ s) (ha₁ s') h2.le ha₁0)
      _ = a₁ := Real.sqrt_mul_self ha₁0
  have hV : volume (angleNear τ s r) ≤ ENNReal.ofReal (2 * r / m) := by
    refine (measure_mono (fun s' hs' => ?_ : angleNear τ s r ⊆ Icc (s - r / m) (s + r / m))).trans
      ?_
    · have := abs_le.1 (hrm s' hs')
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [Real.volume_Icc]
      exact le_of_eq (by congr 1; ring)
  have hvol : volume (Ioo (-ε) δ') * volume (Ioo δ' ε) ≤ ENNReal.ofReal ((ε + |D|) ^ 2) := by
    have h1 : volume (Ioo (-ε) δ') ≤ ENNReal.ofReal (ε + |D|) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self δ').trans hδ'])
    have h2 : volume (Ioo δ' ε) ≤ ENNReal.ofReal (ε + |D|) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (by linarith [(neg_le_abs δ').trans hδ'])
    refine (mul_le_mul' h1 h2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), sq]
  have hc1 : 0 ≤ (1 + ω) * √(qLap Q (γ s)) / 4 := by positivity
  have hc2 : 0 ≤ (1 - ω) * √(qLap Q (γ s)) / 4 :=
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
  have hdiv : (n : ℝ) * a₁ * (2 * E' + E' ^ 2) * (2 * r / m) * (ε + |D|) ^ 2 =
      √n * (2 * a₁ / m * (2 * E' + E' ^ 2) * √(Real.log n) * (ε + |D|) ^ 2) := by
    rw [show (n : ℝ) * a₁ * (2 * E' + E' ^ 2) * (2 * r / m) * (ε + |D|) ^ 2 =
      ((n : ℝ) * r) * (2 * a₁ / m * (2 * E' + E' ^ 2) * (ε + |D|) ^ 2) by ring, hnr]
    ring
  constructor
  · have hup := edgeClose_le_aux hS hφ hn (ω := ω) (E' := E') (W := n * a₁) (V := 2 * r / m)
      hω hE' (by positivity) hY (fun s' hs' => (hmodA s' hs').2) hw hV
    rw [hrs] at hup
    apply inv_mul_le_of_le hn hc1
    refine hup.trans (add_le_add (le_of_eq ?_) ?_)
    · congr 2; ring
    · calc ENNReal.ofReal (n * a₁ * (2 * E' + E' ^ 2) * (2 * r / m)) *
            (volume (Ioo (-ε) δ') * volume (Ioo δ' ε))
          ≤ ENNReal.ofReal (n * a₁ * (2 * E' + E' ^ 2) * (2 * r / m)) *
            ENNReal.ofReal ((ε + |D|) ^ 2) := mul_le_mul_right hvol _
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), hdiv]
  · have hlo := edgeClose_ge_aux hS hφ hn (ω := ω) (E' := E') (W := n * a₁) (V := 2 * r / m)
      hω1 hE' (by positivity) hY (fun s' hs' => (hmodA s' hs').1) hw hV
    rw [hrs] at hlo
    apply le_inv_mul_of_le hn hc2
    refine (le_of_eq (by congr 2; ring)).trans (hlo.trans (add_le_add le_rfl ?_))
    calc ENNReal.ofReal (2 * (n * a₁) * E' * (2 * r / m)) *
          (volume (Ioo (-ε) δ') * volume (Ioo δ' ε))
        ≤ ENNReal.ofReal (2 * (n * a₁) * E' * (2 * r / m)) *
          ENNReal.ofReal ((ε + |D|) ^ 2) := mul_le_mul_right hvol _
      _ = ENNReal.ofReal (2 * (n * a₁) * E' * (2 * r / m) * (ε + |D|) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← hdiv]
          have : 0 ≤ (n : ℝ) * a₁ * (2 * r / m) * (ε + |D|) ^ 2 := by positivity
          nlinarith [mul_nonneg this (sq_nonneg E')]

/-- Uniform closeness of the ratio `R(s, t) = √ΔQ(γ t) τ'(s) / (√ΔQ(γ s) τ'(t))` to `1`. -/
theorem exists_ratio_modulus (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    {ω : ℝ} (hω : 0 < ω) :
    ∃ h : ℝ, 0 < h ∧ ∀ s t : ℝ, |s - t| < h →
      (1 - ω) * (√(qLap Q (γ s)) * deriv τ t) ≤ √(qLap Q (γ t)) * deriv τ s ∧
        √(qLap Q (γ t)) * deriv τ s ≤ (1 + ω) * (√(qLap Q (γ s)) * deriv τ t) := by
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  obtain ⟨m, Mτ, hm, hmM⟩ := hφ.exists_deriv_bounds
  have hMτ : 0 < Mτ := lt_of_lt_of_le hm ((hmM 0).1.trans (hmM 0).2)
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  have hL := hS.length_pos
  have hu_cont : Continuous fun s => √(qLap Q (γ s)) :=
    Real.continuous_sqrt.comp hS.continuous_qLap
  have hu_per : Periodic (fun s => √(qLap Q (γ s))) L := fun s => by simp only [hS.periodic s]
  have hv_per := hφ.periodic_deriv
  have hv_cont := hφ.continuous_deriv
  set ε₀ : ℝ := ω * √a₀ * m / (Mτ + √a₁ + 1) with hε₀
  have hε₀0 : 0 < ε₀ := by
    have : 0 < √a₀ := Real.sqrt_pos.2 ha₀
    positivity
  obtain ⟨η₁, hη₁, h1⟩ := Periodic.exists_abs_sub_lt hL hu_per hu_cont hε₀0
  obtain ⟨η₂, hη₂, h2⟩ := Periodic.exists_abs_sub_lt hL hv_per hv_cont hε₀0
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s t hst => ?_⟩
  have e1 := h1 t s (by rw [abs_sub_comm]; exact hst.trans_le (min_le_left _ _))
  have e2 := h2 s t (hst.trans_le (min_le_right _ _))
  have hus : √a₀ ≤ √(qLap Q (γ s)) := Real.sqrt_le_sqrt (ha s).1
  have hus' : √(qLap Q (γ s)) ≤ √a₁ := Real.sqrt_le_sqrt (ha s).2
  have hvs := hmM s
  have hvt := hmM t
  have hbound : |√(qLap Q (γ t)) * deriv τ s - √(qLap Q (γ s)) * deriv τ t| ≤
      ω * (√(qLap Q (γ s)) * deriv τ t) := by
    have hk : (√(qLap Q (γ t)) - √(qLap Q (γ s))) * deriv τ s +
        √(qLap Q (γ s)) * (deriv τ s - deriv τ t) =
        √(qLap Q (γ t)) * deriv τ s - √(qLap Q (γ s)) * deriv τ t := by ring
    rw [← hk]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hm hvs.1),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h3 : |√(qLap Q (γ t)) - √(qLap Q (γ s))| * deriv τ s ≤ ε₀ * Mτ :=
      mul_le_mul e1.le hvs.2 (by linarith [hvs.1]) hε₀0.le
    have h4 : √(qLap Q (γ s)) * |deriv τ s - deriv τ t| ≤ √a₁ * ε₀ :=
      mul_le_mul hus' e2.le (abs_nonneg _) (Real.sqrt_nonneg _)
    have h5 : ε₀ * Mτ + √a₁ * ε₀ ≤ ω * √a₀ * m := by
      have : ε₀ * (Mτ + √a₁ + 1) = ω * √a₀ * m := by rw [hε₀]; field_simp
      nlinarith [hε₀0]
    have h6 : ω * √a₀ * m ≤ ω * (√(qLap Q (γ s)) * deriv τ t) := by
      have := mul_le_mul hus hvt.1 hm.le (Real.sqrt_nonneg _)
      nlinarith
    linarith
  rw [abs_le] at hbound
  constructor <;> nlinarith [hbound.1, hbound.2]

/-- The pure `ℝ≥0∞` bookkeeping at the end of the proof of Lemma 6.1. -/
theorem lemma61_finish {X T : ℝ≥0∞} {a b ω Λ e g : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hω0 : 0 < ω)
    (hω1 : ω ≤ 1 / 2) (hΛ : 0 ≤ Λ) (he : 0 < e) (hg0 : 0 ≤ g) (hg : g ≤ e / 2)
    (hωe : ω * (b * Λ) ≤ e) (hTΛ : T ≤ ENNReal.ofReal Λ)
    (hA : X ≤ ENNReal.ofReal ((1 + ω) * a / 4) * T + ENNReal.ofReal g)
    (hB : ENNReal.ofReal ((1 - ω) * a / 4) * T ≤ X + ENNReal.ofReal g) :
    X ≤ ENNReal.ofReal (a / 4) * T + ENNReal.ofReal e ∧
      ENNReal.ofReal (a / 4) * T ≤ X + ENNReal.ofReal e := by
  have hωT : ENNReal.ofReal (ω * a / 4) * T ≤ ENNReal.ofReal (e / 4) := by
    calc ENNReal.ofReal (ω * a / 4) * T
        ≤ ENNReal.ofReal (ω * a / 4) * ENNReal.ofReal Λ := mul_le_mul_right hTΛ _
      _ = ENNReal.ofReal (ω * a / 4 * Λ) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (e / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg hω0.le (mul_nonneg ha hΛ),
            mul_nonneg hω0.le (mul_nonneg (sub_nonneg.2 hab) hΛ)]
  have hsplit1 : ENNReal.ofReal ((1 + ω) * a / 4) =
      ENNReal.ofReal (a / 4) + ENNReal.ofReal (ω * a / 4) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hsplit2 : ENNReal.ofReal (a / 4) =
      ENNReal.ofReal ((1 - ω) * a / 4) + ENNReal.ofReal (ω * a / 4) := by
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (by linarith) ha) (by norm_num))
      (by positivity)]; congr 1; ring
  have herr : ENNReal.ofReal (e / 4) + ENNReal.ofReal g ≤ ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_add (by positivity) hg0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  constructor
  · calc X ≤ ENNReal.ofReal ((1 + ω) * a / 4) * T + ENNReal.ofReal g := hA
      _ = ENNReal.ofReal (a / 4) * T + (ENNReal.ofReal (ω * a / 4) * T + ENNReal.ofReal g) := by
          rw [hsplit1, add_mul, add_assoc]
      _ ≤ ENNReal.ofReal (a / 4) * T + (ENNReal.ofReal (e / 4) + ENNReal.ofReal g) :=
          add_le_add le_rfl (add_le_add hωT le_rfl)
      _ ≤ _ := add_le_add le_rfl herr
  · calc ENNReal.ofReal (a / 4) * T
        = ENNReal.ofReal ((1 - ω) * a / 4) * T + ENNReal.ofReal (ω * a / 4) * T := by
          rw [hsplit2, add_mul]
      _ ≤ (X + ENNReal.ofReal g) + ENNReal.ofReal (e / 4) := add_le_add hB hωT
      _ = X + (ENNReal.ofReal (e / 4) + ENNReal.ofReal g) := by ring
      _ ≤ _ := add_le_add le_rfl herr

/-- The step of the proof of Lemma 6.1 at fixed `n, s, δ'`. -/
theorem lemma61_step (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    {E D a₁ m h ω C' : ℝ} {n : ℕ} {C : ℝ} (hE : 0 < E) (hm : 0 < m) (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2)
    (hmM : ∀ t, m ≤ deriv τ t) (ha₁ : ∀ t, qLap Q (γ t) ≤ a₁) (hC' : C ≤ C') (hC'0 : 0 ≤ C')
    (hn0 : 0 < n) (hlog1 : 1 ≤ Real.log n) (h3 : √(Real.log n / n) / m < h)
    (hmod : ∀ s t : ℝ, |s - t| < h → (1 - ω) * (√(qLap Q (γ s)) * deriv τ t) ≤
        √(qLap Q (γ t)) * deriv τ s ∧ √(qLap Q (γ t)) * deriv τ s ≤
        (1 + ω) * (√(qLap Q (γ s)) * deriv τ t))
    (hcoord : ∀ s s' : ℝ, |τ s - τ s'| ≤ √(Real.log n / n) → ∀ ξ η : ℝ,
      |ξ| ≤ (E + |D|) * √(Real.log n) → |η| ≤ (E + |D|) * √(Real.log n) →
        |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
            (n * √(qLap Q (γ s) * qLap Q (γ s'))) -
          edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤
        C * Real.log n ^ 3 / √n)
    (s δ' : ℝ) (hδ' : |δ'| ≤ |D|) :
    (ENNReal.ofReal √n)⁻¹ * edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s ≤
        ENNReal.ofReal ((1 + ω) * √(qLap Q (γ s)) / 4) *
          edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' +
        ENNReal.ofReal (2 * a₁ / m * (2 * (C' * (Real.log n ^ 3 / √n)) +
          (C' * (Real.log n ^ 3 / √n)) ^ 2) * √(Real.log n) *
            (E * √(Real.log n) + |D|) ^ 2) ∧
      ENNReal.ofReal ((1 - ω) * √(qLap Q (γ s)) / 4) *
          edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' ≤
        (ENNReal.ofReal √n)⁻¹ *
            edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s +
        ENNReal.ofReal (2 * a₁ / m * (2 * (C' * (Real.log n ^ 3 / √n)) +
          (C' * (Real.log n ^ 3 / √n)) ^ 2) * √(Real.log n) *
            (E * √(Real.log n) + |D|) ^ 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsl : 1 ≤ √(Real.log n) := Real.one_le_sqrt.2 hlog1
  have hpos := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have hτs := hφ.deriv_pos s
  set r := √(Real.log n / n) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set E' := C' * (Real.log n ^ 3 / √n)
  have hE'0 : 0 ≤ E' := by positivity
  have hD1 : δ' ≤ |D| := (le_abs_self δ').trans hδ'
  have hD2 : -|D| ≤ δ' := by linarith [neg_abs_le δ']
  have hD3 : |D| ≤ |D| * √(Real.log n) := le_mul_of_one_le_right (abs_nonneg D) hsl
  have hE0 : 0 ≤ E * √(Real.log n) := by positivity
  have hY : ∀ ξ ∈ Ioo (-(E * √(Real.log n))) δ', ∀ η ∈ Ioo δ' (E * √(Real.log n)),
      ∀ s' ∈ angleNear τ s r,
      |‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ /
          (n * √(qLap Q (γ s) * qLap Q (γ s'))) -
        edgeKernelProfile ξ η (√(n * qLap Q (γ s)) * (τ s - τ s') / deriv τ s)| ≤ E' := by
    intro ξ hξ η hη s' hs'
    obtain ⟨hs1, hs2⟩ := hs'
    have hss : |τ s - τ s'| ≤ r := by
      rw [abs_le]; constructor <;> linarith
    have hξB : |ξ| ≤ (E + |D|) * √(Real.log n) := by
      rw [abs_le]
      constructor <;> nlinarith [hξ.1, hξ.2, abs_nonneg D, Real.sqrt_nonneg (Real.log n)]
    have hηB : |η| ≤ (E + |D|) * √(Real.log n) := by
      rw [abs_le]
      constructor <;> nlinarith [hη.1, hη.2, abs_nonneg D, Real.sqrt_nonneg (Real.log n)]
    refine (hcoord s s' hss ξ η hξB hηB).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hC' (by positivity)
  have hsr : √n * r = √(Real.log n) := by
    rw [hr, ← Real.sqrt_mul hnR.le]; congr 1; field_simp
  have hnr : (n : ℝ) * r = √n * √(Real.log n) := by
    rw [← hsr, ← mul_assoc, Real.mul_self_sqrt hnR.le]
  have hrs : √(n * qLap Q (γ s)) * r / deriv τ s = √(qLap Q (γ s)) / deriv τ s *
      √(Real.log n) := by
    rw [Real.sqrt_mul hnR.le, ← hsr]; field_simp
  exact edgeClose_bounds hS hφ hn0 (s := s) (δ' := δ') (ε := E * √(Real.log n))
    (ω := ω) (E' := E') (a₁ := a₁) (m := m) (h := h) (D := D) (r := r) hr0 hω0.le
    (by linarith) hE'0 hm hmM ha₁ hδ' hE0 h3 (fun t ht => hmod s t ht) hY hnr hrs

/-- The error term of Lemma 6.1 is small. -/
theorem lemma61_g_le {a₁ m E D C' e : ℝ} {n : ℕ} (ha₁ : 0 < a₁) (hm : 0 < m) (hE : 0 < E)
    (hC' : 0 ≤ C') (hlog1 : 1 ≤ Real.log n) (h4 : C' * (Real.log n ^ 3 / √n) ≤ 1)
    (h5 : 6 * a₁ / m * (E + |D|) ^ 2 * C' * (Real.log n ^ 5 / √n) ≤ e / 2) :
    2 * a₁ / m * (2 * (C' * (Real.log n ^ 3 / √n)) + (C' * (Real.log n ^ 3 / √n)) ^ 2) *
      √(Real.log n) * (E * √(Real.log n) + |D|) ^ 2 ≤ e / 2 := by
  have hlog0 : 0 ≤ Real.log n := by linarith
  have hsl : 1 ≤ √(Real.log n) := Real.one_le_sqrt.2 hlog1
  set E' := C' * (Real.log n ^ 3 / √n) with hE'
  have hE'0 : 0 ≤ E' := by positivity
  have hD3 : |D| ≤ |D| * √(Real.log n) := le_mul_of_one_le_right (abs_nonneg D) hsl
  have hK0 : 0 ≤ 2 * a₁ / m := by positivity
  have hη : 2 * E' + E' ^ 2 ≤ 3 * E' := by nlinarith [h4]
  have hsq : √(Real.log n) ≤ Real.log n :=
    Real.sqrt_le_iff.2 ⟨hlog0, by nlinarith⟩
  have hX : (E * √(Real.log n) + |D|) ^ 2 ≤ (E + |D|) ^ 2 * Real.log n := by
    have h1 : E * √(Real.log n) + |D| ≤ (E + |D|) * √(Real.log n) := by nlinarith
    calc (E * √(Real.log n) + |D|) ^ 2 ≤ ((E + |D|) * √(Real.log n)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (E + |D|) ^ 2 * Real.log n := by
          rw [mul_pow, Real.sq_sqrt hlog0]
  calc 2 * a₁ / m * (2 * E' + E' ^ 2) * √(Real.log n) * (E * √(Real.log n) + |D|) ^ 2
      ≤ 2 * a₁ / m * (3 * E') * Real.log n * ((E + |D|) ^ 2 * Real.log n) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hη hK0) hsq
          (Real.sqrt_nonneg _) (by positivity)) hX (by positivity) (by positivity)
    _ = 6 * a₁ / m * (E + |D|) ^ 2 * C' * (Real.log n ^ 5 / √n) := by
        rw [hE']; ring
    _ ≤ e / 2 := h5

/-- **Lemma 6.1** (p. 30, corrected: arc length, additive error; NOTEBOOK N-08, N-17), in the
normalised form: uniformly in `s` and in `|δ'| ≤ D`,
`n^{-1/2} I_n(s) = (√ΔQ(γ s)/4) · edgeTriple(c(s) √(log n), ε_n, δ') + o(1)`, with
`ε_n = E √(log n)` and `c(s) = √ΔQ(γ s) / τ'(s) = √ΔQ(z₀)/|φ'(z₀)|`. -/
theorem lemma61 (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h13 : EdgeKernelAsymptotics Q S ν φ K) {E : ℝ} (hE : 0 < E) (D : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s δ' : ℝ, |δ'| ≤ D →
      (ENNReal.ofReal √n)⁻¹ *
            edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s ≤
          ENNReal.ofReal (√(qLap Q (γ s)) / 4) *
              edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' +
            ENNReal.ofReal e ∧
        ENNReal.ofReal (√(qLap Q (γ s)) / 4) *
            edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' ≤
          (ENNReal.ofReal √n)⁻¹ *
              edgeClose Q ν γ K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s +
            ENNReal.ofReal e := by
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  obtain ⟨m, Mτ, hm, hmM⟩ := hφ.exists_deriv_bounds
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  have hsa₁ : 0 < √a₁ := Real.sqrt_pos.2 ha₁
  set Λ := edgeLimit (-|D|)
  have hΛ : 0 ≤ Λ := edgeLimit_nonneg _
  set ω : ℝ := min (1 / 2) (e / (√a₁ * Λ + 1)) with hω
  have hω0 : 0 < ω := lt_min (by norm_num) (by positivity)
  have hω1 : ω ≤ 1 / 2 := min_le_left _ _
  have hωe : ω * (√a₁ * Λ) ≤ e := by
    have h := min_le_right (1 / 2 : ℝ) (e / (√a₁ * Λ + 1))
    rw [← hω, le_div_iff₀ (by positivity)] at h
    nlinarith [mul_nonneg hω0.le (mul_nonneg hsa₁.le hΛ)]
  obtain ⟨h, hh0, hmod⟩ := exists_ratio_modulus hS hφ hω0
  obtain ⟨C, n₁, hcoord⟩ := lemma13_coord hS hφ h13 hm (fun s => (hmM s).1) (E + |D|)
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have e3 : ∀ᶠ n : ℕ in atTop, √(Real.log n / n) / m < h := by
    filter_upwards [tendsto_sqrt_log_div.eventually_lt_const (mul_pos hm hh0)] with n hn
    rw [div_lt_iff₀ hm]; linarith
  have e4 : ∀ᶠ n : ℕ in atTop, C' * (Real.log n ^ 3 / √n) ≤ 1 := by
    have := (tendsto_log_pow_div_sqrt 3).const_mul C'
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  have e5 : ∀ᶠ n : ℕ in atTop,
      6 * a₁ / m * (E + |D|) ^ 2 * C' * (Real.log n ^ 5 / √n) ≤ e / 2 := by
    have := (tendsto_log_pow_div_sqrt 5).const_mul (6 * a₁ / m * (E + |D|) ^ 2 * C')
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds (by positivity : 0 < e / 2))).mono fun n hn => hn.le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((e3.and (e4.and e5)).and
    (eventually_ge_atTop (max n₁ 3)))
  refine ⟨n₀, fun n hn s δ' hδ' => ?_⟩
  obtain ⟨⟨h3, h4, h5⟩, h6⟩ := hn₀ n hn
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans h6
  have hn3 : 3 ≤ n := (le_max_right _ _).trans h6
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnR]
    have := Real.exp_one_lt_d9
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hδ'D : |δ'| ≤ |D| := hδ'.trans (le_abs_self D)
  have hD2 : -|D| ≤ δ' := by linarith [neg_abs_le δ']
  obtain ⟨hA, hB⟩ := lemma61_step hS hφ (C := C) (C' := C') hE hm hω0 hω1 (fun t => (hmM t).1)
    (fun t => (ha t).2) (le_max_left _ _) hC'0 hn0 hlog1 h3 hmod (hcoord n hn1) s δ' hδ'D
  have hg := lemma61_g_le ha₁ hm hE hC'0 hlog1 h4 h5
  have hTΛ : edgeTriple (√(qLap Q (γ s)) / deriv τ s * √(Real.log n)) (E * √(Real.log n)) δ' ≤
      ENNReal.ofReal Λ :=
    (edgeTriple_le_edgeLimit _ _ _).trans (ENNReal.ofReal_le_ofReal (edgeLimit_antitone hD2))
  exact lemma61_finish (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (ha s).2) hω0 hω1 hΛ he
    (by positivity) hg hωe hTΛ hA hB

end CS
