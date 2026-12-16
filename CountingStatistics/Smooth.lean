/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Smooth.Transport
import CountingStatistics.Smooth.Majorant

/-!
# The smooth case (module M05)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, Lemmas 5.4, 5.6 and
Corollary 5.5 (pp. 23–26), for the Gaussian model energy, with the corrected constant
`1/(π√π)` (NOTEBOOK N-01).

With `r_n = M log n / √n`:
* `CS.gaussEnergy_smooth_le` (Lemma 5.6): for a locally Lipschitz coefficient `a > 0` and
  `g ∈ C¹_c` supported in a fixed compact `L`, uniformly in `g`,
  `n^{-1/2} G_n(g) ≤ (1/(π√π) + C/√n) ∫ |∇g| √a` and `n^{-1/2} G³_n(g) ≤ (C/√n) ∫ |∇g| √a`;
* `CS.tendsto_gaussEnergy_smooth` (Lemma 5.4): for a continuous coefficient `a > 0` and
  `g ∈ C²_c`, `n^{-1/2} G_n(g) → (1/(π√π)) ∫ |∇g| √a`.

No dominated convergence is used (cf. NOTEBOOK N-13): the upper bounds come from the transport
along segments (`Smooth/Transport.lean`) and the moments of the majorant kernel
(`Smooth/Majorant.lean`); the lower bound from a first-order Taylor bound and the Gaussian tail.
See `blueprint/M05_Smooth.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## The radius `r_n = M log n / √n` (`tendsto_radius` is in `Gaussian.lean`) -/

/-- `r_n ≥ 0` for `M ≥ 0` (`log n ≥ 0` for `n : ℕ`). -/
theorem radius_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ M * Real.log n / √n := by
  have := Real.log_natCast_nonneg n
  positivity

/-- `n r_n² = M² log² n` for `n ≥ 1`. -/
theorem natCast_mul_radius_sq {n : ℕ} (hn : 0 < n) (M : ℝ) :
    (n : ℝ) * (M * Real.log n / √n) ^ 2 = M ^ 2 * Real.log n ^ 2 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_pow, Real.sq_sqrt this.le]
  field_simp

/-- `e^{-c log² n} → 0` for `c > 0` (the Gaussian tail outside `|h| < r_n`). -/
theorem tendsto_exp_neg_mul_log_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(c * Real.log n ^ 2))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
  refine Tendsto.const_mul_atTop hc ?_
  exact (tendsto_pow_atTop two_ne_zero).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-! ## Setup: a measurable surrogate of the coefficient near `L` -/

/-- Setup for Lemma 5.6: near the compact `L ⊆ V`, a locally Lipschitz positive coefficient
agrees with a measurable function bounded below by `a₀ > 0` on `L`, which is `K`-Lipschitz at
scale `δ` around `L`. -/
theorem exists_lip_setup {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V) (hal : LocallyLipschitzOn V a)
    (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ ã : ℂ → ℝ, Measurable ã ∧
      (∀ z ∈ L, a₀ ≤ ã z) ∧ EqOn ã a (cthickening δ L) ∧
      ∀ v ∈ L, ∀ w, dist w v < δ → |ã w - ã v| ≤ K * dist w v := sorry

/-- Setup for Lemma 5.4: near the compact `L ⊆ V`, a continuous positive coefficient agrees with
a measurable function with bounds `a₀ ≤ ã ≤ a₁` on `L`, uniformly continuous at `L`. -/
theorem exists_cont_setup {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V) (ha : ContinuousOn a V)
    (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∃ ã : ℂ → ℝ, Measurable ã ∧
      (∀ z ∈ L, a₀ ≤ ã z ∧ ã z ≤ a₁) ∧ EqOn ã a (cthickening δ L) ∧
      ∀ ε > 0, ∃ η > 0, ∀ v ∈ L, ∀ w, dist w v < η → |ã w - ã v| ≤ ε := sorry

/-! ## Lemma 5.6: upper bounds for a Lipschitz coefficient (fixed `n`) -/

/-- Lemma 5.6 for fixed `n` and radius `r` (measurable Lipschitz coefficient):
`n^{-1/2} G_n(g) ≤ (1/(π√π) + C_L/(π√a₀ √n)) ∫ |∇g| √a`, `C_L = 24 K/a₀ + 4 (K/a₀)²`. -/
theorem gaussEnergy_le_lip {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ K r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hK : 0 ≤ K) (hr1 : r ≤ 1)
    (hKr : K * r ≤ a₀ / 2) (hlip : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ K * dist w v)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g ≤
      ENNReal.ofReal (1 / (π * √π) + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / (π * √a₀) / √n) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := sorry

/-- The `gaussEnergy3` part of Lemma 5.6 for fixed `n` and radius `r`:
`n^{-1/2} G³_n(g) ≤ (C₃/√n) ∫ |∇g| √a`. -/
theorem gaussEnergy3_le_lip {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ K r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hK : 0 ≤ K) (hr1 : r ≤ 1)
    (hKr : K * r ≤ a₀ / 2) (hlip : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ K * dist w v)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy3 a n r g ≤
      ENNReal.ofReal (((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ + 1 / √π +
          (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) / π / √n) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := sorry

/-- **Lemma 5.6** (corrected constant `1/(π√π)`, NOTEBOOK N-01), for the Gaussian model energy,
uniformly in `g ∈ C¹` supported in `L`; the second inequality bounds the relative error term
`G³_n` of (21) (with the `|z-w|` term of NOTEBOOK N-12), which is what is needed to make the
`(1 + O(1/√n))` of Lemma 5.3 rigorous. -/
theorem gaussEnergy_smooth_le {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hal : LocallyLipschitzOn V a) (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLV : L ⊆ V) (M : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ L →
        (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (1 / (π * √π) + C / √n) *
              ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ∧
          (ENNReal.ofReal √n)⁻¹ * gaussEnergy3 a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (C / √n) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := sorry

/-! ## Lemma 5.4: the limit for a continuous coefficient -/

/-- Upper bound for a coefficient which varies by at most `ε ≤ a₀/2` at scale `r` around
`tsupport g`: `n^{-1/2} G_n(g) ≤ ((1 + 2ε/a₀)⁴/(π√π)) ∫ |∇g| √a`. -/
theorem gaussEnergy_le_cont {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ ε r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hε : 0 ≤ ε)
    (hε' : ε ≤ a₀ / 2) (hcont : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ ε)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g ≤
      ENNReal.ofReal ((1 + 2 * ε / a₀) ^ 4 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := sorry

/-- Per-point lower bound behind `gaussEnergy_ge`: for every `w`,
`|∇g(w)| √a(w) √n/√π ≤ ∫_{|h|<r} |g(w+h) - g(w)| n² a(w)² e^{-n a(w)|h|²} dA(h)
  + 𝟙_{tsupport g}(w) B + |∇g(w)| √a(w) √n √(2π) e^{-n a₀ r²/2}`. -/
theorem enorm_fderiv_mul_le_setLIntegral_add {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ≥0}
    (hB : LipschitzWith B (fderiv ℝ g)) {a : ℂ → ℝ} {a₀ r : ℝ} (ha₀ : 0 < a₀)
    (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) (w : ℂ) :
    ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal (√n / √π) ≤
      ∫⁻ h in ball (0 : ℂ) r,
          ‖g (w + h) - g w‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA +
        ((tsupport g).indicator (fun _ => ENNReal.ofReal B) w +
          ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) *
            ENNReal.ofReal (√n * √(2 * π) * Real.exp (-(n * a₀ * r ^ 2 / 2)))) := sorry

/-- Lower bound (first-order Taylor expansion and Gaussian tail): if `Dg` is `B`-Lipschitz, then
`(1/(π√π)) ∫ |∇g| √a ≤ n^{-1/2} G_n(g) + (B/√n) |tsupport g|_{dA}
  + (√(2π)/π) e^{-n a₀ r²/2} ∫ |∇g| √a`. -/
theorem gaussEnergy_ge {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ≥0}
    (hB : LipschitzWith B (fderiv ℝ g)) {a : ℂ → ℝ} (ha : Measurable a) {a₀ r : ℝ}
    (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / (π * √π)) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ≤
      (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g + ENNReal.ofReal (B / √n) * dA (tsupport g) +
        ENNReal.ofReal (√(2 * π) / π * Real.exp (-(n * a₀ * r ^ 2 / 2))) *
          ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := sorry

/-- Squeeze in `ℝ≥0∞`: a lower bound `c ≤ X n + E n` with `E n → 0` and upper bounds
`X n ≤ (1 + u)⁴ c` for every `u ∈ (0, 1]` give `X n → c`. -/
theorem tendsto_of_le_add_of_le_mul {X E : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hE : Tendsto E atTop (𝓝 0)) (hlow : ∀ᶠ n in atTop, c ≤ X n + E n)
    (hup : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ᶠ n in atTop, X n ≤ ENNReal.ofReal ((1 + u) ^ 4) * c) :
    Tendsto X atTop (𝓝 c) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have hl : Tendsto (fun n => c - E n) atTop (𝓝 (c - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hE (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at hl
    rw [← hl.liminf_eq]
    exact liminf_le_liminf (hlow.mono fun n hn => tsub_le_iff_right.2 hn)
  · have hk : Tendsto (fun u : ℝ => ENNReal.ofReal ((1 + u) ^ 4) * c) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((1 + 0) ^ 4) * c)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
      exact ENNReal.tendsto_ofReal ((Continuous.tendsto (by fun_prop) 0).mono_left
        nhdsWithin_le_nhds)
    simp only [add_zero, one_pow, ENNReal.ofReal_one, one_mul] at hk
    refine ge_of_tendsto hk ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
    exact limsup_le_of_le (h := hup u hu.1 hu.2)

/-- Lemma 5.4 for a measurable coefficient which is bounded and uniformly continuous at
`tsupport g` (all hypotheses on `tsupport g` only). -/
theorem tendsto_gaussEnergy_smooth_aux {a : ℂ → ℝ} (ha : Measurable a) {a₀ a₁ : ℝ}
    (ha₀ : 0 < a₀) {g : ℂ → ℝ} (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z ∧ a z ≤ a₁)
    (hunif : ∀ ε > 0, ∃ η > 0, ∀ v ∈ tsupport g, ∀ w, dist w v < η → |a w - a v| ≤ ε)
    {M : ℝ} (hM : 0 < M) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z))) := sorry

/-- **Lemma 5.4 and Corollary 5.5** (corrected constant `1/(π√π)`, NOTEBOOK N-01) for the
Gaussian model energy: for a continuous coefficient `a > 0` on the open set `V` and `g ∈ C²_c`
with `tsupport g ⊆ V`, `n^{-1/2} G_n(g) → (1/(π√π)) ∫ |∇g| √a dx dy`. -/
theorem tendsto_gaussEnergy_smooth {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (ha : ContinuousOn a V) (hapos : ∀ z ∈ V, 0 < a z) {M : ℝ} (hM : 0 < M) {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z))) := sorry

end CS
