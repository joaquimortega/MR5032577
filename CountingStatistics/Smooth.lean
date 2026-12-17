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
      ∀ v ∈ L, ∀ w, dist w v < δ → |ã w - ã v| ≤ K * dist w v := by
  obtain ⟨δ, hδ, hδV⟩ := hL.exists_cthickening_subset_open hV hLV
  obtain ⟨K, hK⟩ := (hal.mono hδV).exists_lipschitzOnWith_of_compact hL.cthickening
  obtain ⟨a₀, a₁, ha₀, ã, hm, hb, heq⟩ := exists_measurable_eqOn hL.cthickening
    (hal.continuousOn.mono hδV) (fun z hz => hapos z (hδV hz))
  refine ⟨δ, hδ, a₀, ha₀, K, K.property, ã, hm, fun z _ => (hb z).1, heq, fun v hv w hw => ?_⟩
  have hw' : w ∈ cthickening δ L := mem_cthickening_of_dist_le w v δ L hv hw.le
  have hv' : v ∈ cthickening δ L := self_subset_cthickening L hv
  rw [heq hw', heq hv', ← Real.dist_eq]
  exact hK.dist_le_mul w hw' v hv'

/-- Setup for Lemma 5.4: near the compact `L ⊆ V`, a continuous positive coefficient agrees with
a measurable function with bounds `a₀ ≤ ã ≤ a₁` on `L`, uniformly continuous at `L`. -/
theorem exists_cont_setup {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V) (ha : ContinuousOn a V)
    (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∃ ã : ℂ → ℝ, Measurable ã ∧
      (∀ z ∈ L, a₀ ≤ ã z ∧ ã z ≤ a₁) ∧ EqOn ã a (cthickening δ L) ∧
      ∀ ε > 0, ∃ η > 0, ∀ v ∈ L, ∀ w, dist w v < η → |ã w - ã v| ≤ ε := by
  obtain ⟨δ, hδ, hδV⟩ := hL.exists_cthickening_subset_open hV hLV
  obtain ⟨a₀, a₁, ha₀, ã, hm, hb, heq⟩ := exists_measurable_eqOn hL.cthickening
    (ha.mono hδV) (fun z hz => hapos z (hδV hz))
  have hu := hL.cthickening.uniformContinuousOn_of_continuous (ContinuousOn.congr (ha.mono hδV) heq)
  refine ⟨δ, hδ, a₀, a₁, ha₀, ã, hm, fun z _ => hb z, heq, fun ε hε => ?_⟩
  obtain ⟨η₀, hη₀, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨min η₀ δ, lt_min hη₀ hδ, fun v hv w hw => ?_⟩
  have hw' : w ∈ cthickening δ L :=
    mem_cthickening_of_dist_le w v δ L hv (hw.le.trans (min_le_right _ _))
  rw [← Real.dist_eq]
  exact (h w hw' v (self_subset_cthickening L hv) (hw.trans_le (min_le_left _ _))).le

/-! ## Lemma 5.6: upper bounds for a Lipschitz coefficient (fixed `n`) -/

/-- Integrating a per-point bound `∫_{|h|<r} |Dg(v)h| ρ Φ ≤ |Dg(v)| √(a v) κ` over `v`
(`dA = dx dy/π`). -/
theorem lintegral_lintegral_ball_le {g : ℂ → ℝ} {a : ℂ → ℝ} {r κ : ℝ} {ρ : ℂ → ℝ≥0∞}
    {Φ : ℂ → ℂ → ℝ≥0∞}
    (hpt : ∀ v ∈ tsupport g, ∫⁻ h in ball (0 : ℂ) r, ‖fderiv ℝ g v h‖ₑ * (ρ h * Φ v h) ∂dA ≤
      ‖fderiv ℝ g v‖ₑ * ENNReal.ofReal √(a v) * ENNReal.ofReal κ) :
    ∫⁻ v, ∫⁻ h in ball (0 : ℂ) r, ‖fderiv ℝ g v h‖ₑ * (ρ h * Φ v h) ∂dA ∂dA ≤
      ENNReal.ofReal κ * ((ENNReal.ofReal π)⁻¹ *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)) := by
  calc ∫⁻ v, ∫⁻ h in ball (0 : ℂ) r, ‖fderiv ℝ g v h‖ₑ * (ρ h * Φ v h) ∂dA ∂dA
      ≤ ∫⁻ v, ‖fderiv ℝ g v‖ₑ * ENNReal.ofReal √(a v) * ENNReal.ofReal κ ∂dA := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ tsupport g
        · exact hpt v hv
        · rw [fderiv_of_notMem_tsupport ℝ hv]
          simp
    _ = ENNReal.ofReal κ * ((ENNReal.ofReal π)⁻¹ *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_dA, mul_comm]

/-- The constants: `(√n)⁻¹ · κ · π⁻¹ = κ / (π √n)`. -/
theorem inv_mul_ofReal_mul_inv_mul {n : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : 0 ≤ κ) (I : ℝ≥0∞) :
    (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal κ * ((ENNReal.ofReal π)⁻¹ * I)) =
      ENNReal.ofReal (κ / (π * √n)) * I := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
    div_eq_mul_inv, mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- Lemma 5.6 for fixed `n` and radius `r` (measurable Lipschitz coefficient):
`n^{-1/2} G_n(g) ≤ (1/(π√π) + C_L/(π√a₀ √n)) ∫ |∇g| √a`, `C_L = 24 K/a₀ + 4 (K/a₀)²`. -/
theorem gaussEnergy_le_lip {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ K r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hK : 0 ≤ K) (hr1 : r ≤ 1)
    (hKr : K * r ≤ a₀ / 2) (hlip : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ K * dist w v)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g ≤
      ENNReal.ofReal (1 / (π * √π) + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / (π * √a₀) / √n) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := by
  have hae : ∀ v ∈ tsupport g, ∀ h ∈ ball (0 : ℂ) r, ∀ w, dist w v ≤ ‖h‖ →
      |a w - a v| ≤ (fun h : ℂ => K * ‖h‖) h := fun v hv h hh w hw => by
    have hh' : ‖h‖ < r := by simpa using hh
    exact (hlip v hv w (hw.trans_lt hh')).trans (mul_le_mul_of_nonneg_left hw hK)
  have h1 := gaussEnergyW_le_majKernel hg ha ha₀ hbd (e := fun h : ℂ => K * ‖h‖)
    (by fun_prop) (fun h => by positivity) hae (ρ := fun _ => 1) measurable_const n
  rw [gaussEnergy_eq_gaussEnergyW]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hκ : 0 ≤ √n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀ := by positivity
  have h2 := lintegral_lintegral_ball_le (g := g) (a := a) (r := r)
    (κ := √n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) (ρ := fun _ => 1)
    (Φ := fun v h => ENNReal.ofReal (majKernel a₀ (a v) (K * ‖h‖) n h)) (fun v hv => by
      simpa only [one_mul] using lintegral_ball_majKernel_lip_le_sqrt (fderiv ℝ g v) ha₀
        (hbd v hv |>.trans le_rfl) hK hr1 hKr n)
  refine (mul_le_mul_right (h1.trans h2) _).trans (le_of_eq ?_)
  rw [inv_mul_ofReal_mul_inv_mul hn hκ]
  congr 2
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have : 0 < √a₀ := Real.sqrt_pos.2 ha₀
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  field_simp

/-- The `gaussEnergy3` part of Lemma 5.6 for fixed `n` and radius `r`:
`n^{-1/2} G³_n(g) ≤ (C₃/√n) ∫ |∇g| √a`. -/
theorem gaussEnergy3_le_lip {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ K r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hK : 0 ≤ K) (hr1 : r ≤ 1)
    (hKr : K * r ≤ a₀ / 2) (hlip : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ K * dist w v)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy3 a n r g ≤
      ENNReal.ofReal (((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ + 1 / √π +
          (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) / π / √n) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := by
  have hae : ∀ v ∈ tsupport g, ∀ h ∈ ball (0 : ℂ) r, ∀ w, dist w v ≤ ‖h‖ →
      |a w - a v| ≤ (fun h : ℂ => K * ‖h‖) h := fun v hv h hh w hw => by
    have hh' : ‖h‖ < r := by simpa using hh
    exact (hlip v hv w (hw.trans_lt hh')).trans (mul_le_mul_of_nonneg_left hw hK)
  have hρ : Measurable fun h : ℂ => ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3 + 1 / n) := by fun_prop
  have h1 := gaussEnergyW_le_majKernel hg ha ha₀ hbd (e := fun h : ℂ => K * ‖h‖)
    (by fun_prop) (fun h => by positivity) hae hρ n
  rw [gaussEnergy3_eq_gaussEnergyW]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hD : 0 ≤ (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀ := by positivity
  have : 0 ≤ (1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ := by positivity
  have hκ : 0 ≤ (1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ +
      1 / n * (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) := by positivity
  have h2 := lintegral_lintegral_ball_le (g := g) (a := a) (r := r)
    (κ := (1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ +
      1 / n * (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀))
    (ρ := fun h : ℂ => ENNReal.ofReal (‖h‖ + n * ‖h‖ ^ 3 + 1 / n))
    (Φ := fun v h => ENNReal.ofReal (majKernel a₀ (a v) (K * ‖h‖) n h)) (fun v hv =>
      lintegral_ball_majKernel_lip_weight3_le_sqrt (fderiv ℝ g v) ha₀ (hbd v hv) hK hr1 hKr n)
  refine (mul_le_mul_right (h1.trans h2) _).trans ?_
  rw [inv_mul_ofReal_mul_inv_mul hn hκ]
  gcongr ENNReal.ofReal ?_ * _
  have hsn : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left hn'.le]
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  have h1n : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn']; exact Nat.one_le_cast.2 hn
  have h3 : 1 / (n : ℝ) * (√n / √π) ≤ 1 / √π := by
    have : 1 / (n : ℝ) * √n ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hn']; linarith
    calc 1 / (n : ℝ) * (√n / √π) = (1 / (n : ℝ) * √n) / √π := by ring
      _ ≤ 1 / √π := by gcongr
  have h4 : 1 / (n : ℝ) * ((24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) ≤
      (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀ := mul_le_of_le_one_left hD h1n
  have hle : (1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ +
      1 / n * (√n / √π + (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) ≤
      (1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ + 1 / √π +
        (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀ := by
    rw [mul_add]; linarith
  exact (div_le_div_of_nonneg_right hle (by positivity)).trans (le_of_eq (div_div _ _ _).symm)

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
            ENNReal.ofReal (C / √n) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := by
  obtain ⟨δ, hδ, a₀, ha₀, K, hK, ã, hm, hbd, heq, hlip⟩ := exists_lip_setup hV hal hapos hL hLV
  set ρ₀ := min δ (min 1 (a₀ / (2 * (K + 1))))
  have hρ₀pos : 0 < ρ₀ := lt_min hδ (lt_min one_pos (by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((tendsto_radius M).eventually (ge_mem_nhds hρ₀pos)).and (eventually_ge_atTop 1))
  refine ⟨max ((24 * (K / a₀) + 4 * (K / a₀) ^ 2) / (π * √a₀))
    (((1 + K / a₀) ^ 2 * (4 + 16 / a₀) / √a₀ + 1 / √π +
      (24 * (K / a₀) + 4 * (K / a₀) ^ 2) / √a₀) / π), n₀, fun n hn g hg hgL => ?_⟩
  obtain ⟨hrρ, hn1⟩ := hn₀ n hn
  have hn0 : 0 < n := hn1
  set r := M * Real.log n / √n
  have hrδ : r ≤ δ := hrρ.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hrρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKr : K * r ≤ a₀ / 2 := by
    have h1 : r ≤ a₀ / (2 * (K + 1)) := hrρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc K * r ≤ K * (a₀ / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK
      _ = a₀ / 2 * (K / (K + 1)) := by field_simp
      _ ≤ a₀ / 2 * 1 := by
        gcongr
        rw [div_le_one (by linarith)]; linarith
      _ = a₀ / 2 := mul_one _
  have h' : EqOn a ã (tsupport g) := fun z hz =>
    (heq (self_subset_cthickening L (hgL hz))).symm
  have hbd' : ∀ z ∈ tsupport g, a₀ ≤ ã z := fun z hz => hbd z (hgL hz)
  have hlip' : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |ã w - ã v| ≤ K * dist w v :=
    fun v hv w hw => hlip v (hgL hv) w (hw.trans_le hrδ)
  rw [gaussEnergy_eq_of_eqOn_cthickening hrδ heq hgL, gaussEnergy3_eq_of_eqOn_cthickening hrδ
    heq hgL, lintegral_enorm_fderiv_congr h' volume]
  have : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  constructor
  · refine (gaussEnergy_le_lip hg hm ha₀ hbd' hK hr1 hKr hlip' hn0).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (gaussEnergy3_le_lip hg hm ha₀ hbd' hK hr1 hKr hlip' hn0).trans ?_
    gcongr
    exact le_max_right _ _

/-! ## Lemma 5.4: the limit for a continuous coefficient -/

/-- Upper bound for a coefficient which varies by at most `ε ≤ a₀/2` at scale `r` around
`tsupport g`: `n^{-1/2} G_n(g) ≤ ((1 + 2ε/a₀)⁴/(π√π)) ∫ |∇g| √a`. -/
theorem gaussEnergy_le_cont {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {a : ℂ → ℝ} (ha : Measurable a)
    {a₀ ε r : ℝ} (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hε : 0 ≤ ε)
    (hε' : ε ≤ a₀ / 2) (hcont : ∀ v ∈ tsupport g, ∀ w, dist w v < r → |a w - a v| ≤ ε)
    {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g ≤
      ENNReal.ofReal ((1 + 2 * ε / a₀) ^ 4 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := by
  have hae : ∀ v ∈ tsupport g, ∀ h ∈ ball (0 : ℂ) r, ∀ w, dist w v ≤ ‖h‖ →
      |a w - a v| ≤ (fun _ : ℂ => ε) h := fun v hv h hh w hw => by
    have hh' : ‖h‖ < r := by simpa using hh
    exact hcont v hv w (hw.trans_lt hh')
  have h1 := gaussEnergyW_le_majKernel hg ha ha₀ hbd (e := fun _ : ℂ => ε)
    measurable_const (fun _ => hε) hae (ρ := fun _ => 1) measurable_const n
  rw [gaussEnergy_eq_gaussEnergyW]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hκ : 0 ≤ (1 + 2 * ε / a₀) ^ 4 * (√n / √π) := by positivity
  have h2 := lintegral_lintegral_ball_le (g := g) (a := a) (r := r)
    (κ := (1 + 2 * ε / a₀) ^ 4 * (√n / √π)) (ρ := fun _ => 1)
    (Φ := fun v h => ENNReal.ofReal (majKernel a₀ (a v) ε n h)) (fun v hv => by
      simpa only [one_mul] using setLIntegral_ball_majKernel_const_le_sqrt (fderiv ℝ g v) ha₀
        (hbd v hv) hε hε' n r)
  refine (mul_le_mul_right (h1.trans h2) _).trans (le_of_eq ?_)
  rw [inv_mul_ofReal_mul_inv_mul hn hκ]
  congr 2
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  field_simp

/-- Truncated directional moment of the model kernel (lower bound):
`‖ℓ‖ √(n a(w))/√π ≤ ∫_{|h|<r} |ℓ(h)| k(w, w+h) dA(h) + ‖ℓ‖ √(2π) √(n a(w)) e^{-n a(w) r²/2}`. -/
theorem ofReal_le_setLIntegral_ball_modelKernel (ℓ : ℂ →L[ℝ] ℝ) {a : ℂ → ℝ} {n : ℕ}
    (hn : 0 < n) {w : ℂ} (hw : 0 < a w) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (‖ℓ‖ * √(n * a w) / √π) ≤
      ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA +
        ENNReal.ofReal (‖ℓ‖ * √(2 * π) * √(n * a w) * Real.exp (-(n * a w * r ^ 2 / 2))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb : 0 < (n : ℝ) * a w := mul_pos hn' hw
  have key := mul_le_mul_right (ofReal_le_setLIntegral_ball_abs_clm_mul_exp_dA ℓ hb hr)
    (ENNReal.ofReal (((n : ℝ) * a w) ^ 2))
  rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at key
  have h32 : ((n : ℝ) * a w) ^ (3 / 2 : ℝ) = (n : ℝ) * a w * √((n : ℝ) * a w) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs : 0 < √((n : ℝ) * a w) := Real.sqrt_pos.2 hb
  have hsq : √((n : ℝ) * a w) ^ 2 = (n : ℝ) * a w := Real.sq_sqrt hb.le
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have e1 : ((n : ℝ) * a w) ^ 2 * (‖ℓ‖ / (√π * ((n : ℝ) * a w) ^ (3 / 2 : ℝ))) =
      ‖ℓ‖ * √((n : ℝ) * a w) / √π := by
    rw [h32]; field_simp; rw [hsq]; ring
  have e2 : ((n : ℝ) * a w) ^ 2 * (‖ℓ‖ * √(2 * π) / ((n : ℝ) * a w) ^ (3 / 2 : ℝ) *
      Real.exp (-((n : ℝ) * a w * r ^ 2 / 2))) =
      ‖ℓ‖ * √(2 * π) * √((n : ℝ) * a w) * Real.exp (-(n * a w * r ^ 2 / 2)) := by
    rw [h32]; field_simp; rw [hsq]; ring
  rw [e1, e2] at key
  refine key.trans (add_le_add (le_of_eq ?_) le_rfl)
  refine setLIntegral_congr_fun measurableSet_ball fun h _ => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), modelKernel_add,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

/-- `∫ |h|² k(w, w+h) dA(h) = 1` for the model kernel. -/
theorem lintegral_norm_sq_mul_modelKernel_dA {a : ℂ → ℝ} {n : ℕ} (hn : 0 < n) {w : ℂ}
    (hw : 0 < a w) :
    ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2) * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA = 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb : 0 < (n : ℝ) * a w := mul_pos hn' hw
  have : ∀ h : ℂ, ENNReal.ofReal (‖h‖ ^ 2) * ENNReal.ofReal (modelKernel a n w (w + h)) =
      ENNReal.ofReal (((n : ℝ) * a w) ^ 2) *
        ENNReal.ofReal (‖h‖ ^ 2 * Real.exp (-(((n : ℝ) * a w) * ‖h‖ ^ 2))) := fun h => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      modelKernel_add]
    congr 1; ring
  simp_rw [this]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_norm_sq_mul_exp_dA hb,
    ← ENNReal.ofReal_mul (by positivity)]
  have : ((n : ℝ) * a w) ^ 2 * (1 / ((n : ℝ) * a w) ^ 2) = 1 := by field_simp
  rw [this, ENNReal.ofReal_one]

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
            ENNReal.ofReal (√n * √(2 * π) * Real.exp (-(n * a₀ * r ^ 2 / 2)))) := by
  by_cases hw : w ∈ tsupport g
  swap
  · rw [fderiv_of_notMem_tsupport ℝ hw, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero,
      zero_mul, zero_mul]
    exact zero_le
  set ℓ := fderiv ℝ g w
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx : a₀ ≤ a w := hbd w hw
  have hx0 : 0 < a w := ha₀.trans_le hx
  have hA := ofReal_le_setLIntegral_ball_modelKernel ℓ hn hx0 hr
  -- (b) rewriting the left side and the tail
  have hL : ENNReal.ofReal (‖ℓ‖ * √(n * a w) / √π) =
      ‖ℓ‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal (√n / √π) := by
    rw [← ofReal_norm_mul_sqrt_mul]
    congr 1
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]; ring
  have hT : ENNReal.ofReal (‖ℓ‖ * √(2 * π) * √(n * a w) * Real.exp (-(n * a w * r ^ 2 / 2))) ≤
      ‖ℓ‖ₑ * ENNReal.ofReal √(a w) *
        ENNReal.ofReal (√n * √(2 * π) * Real.exp (-(n * a₀ * r ^ 2 / 2))) := by
    rw [← ofReal_norm_mul_sqrt_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hE : Real.exp (-((n : ℝ) * a w * r ^ 2 / 2)) ≤ Real.exp (-((n : ℝ) * a₀ * r ^ 2 / 2)) := by
      apply Real.exp_le_exp.2
      have : (n : ℝ) * a₀ * r ^ 2 ≤ (n : ℝ) * a w * r ^ 2 := by gcongr
      linarith
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    calc ‖ℓ‖ * √(2 * π) * (√n * √(a w)) * Real.exp (-(n * a w * r ^ 2 / 2))
        = ‖ℓ‖ * √(a w) * (√n * √(2 * π) * Real.exp (-(n * a w * r ^ 2 / 2))) := by ring
      _ ≤ _ := by gcongr
  -- (c) Taylor bound
  have hpt : ∀ h : ℂ, ‖ℓ h‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ≤
      ‖g (w + h) - g w‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) +
        ENNReal.ofReal (B * ‖h‖ ^ 2) * ENNReal.ofReal (modelKernel a n w (w + h)) := by
    intro h
    rw [← add_mul]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _)
      (by positivity)]
    exact ENNReal.ofReal_le_ofReal (abs_fderiv_apply_le hg hB w h)
  have hker : Measurable fun h : ℂ => ENNReal.ofReal (modelKernel a n w (w + h)) :=
    ENNReal.measurable_ofReal.comp ((continuous_modelKernel a n w).comp (by fun_prop)).measurable
  have hI1 : ∫⁻ h in ball (0 : ℂ) r, ‖ℓ h‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA ≤
      ∫⁻ h in ball (0 : ℂ) r, ‖g (w + h) - g w‖ₑ * ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA
        + ENNReal.ofReal B := by
    calc _ ≤ ∫⁻ h in ball (0 : ℂ) r, (‖g (w + h) - g w‖ₑ *
            ENNReal.ofReal (modelKernel a n w (w + h)) +
          ENNReal.ofReal (B * ‖h‖ ^ 2) * ENNReal.ofReal (modelKernel a n w (w + h))) ∂dA :=
          lintegral_mono fun h => hpt h
      _ = _ + ∫⁻ h in ball (0 : ℂ) r, ENNReal.ofReal (B * ‖h‖ ^ 2) *
            ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA := by
          refine lintegral_add_right _ ?_
          exact (by fun_prop : Measurable fun h : ℂ => ENNReal.ofReal (B * ‖h‖ ^ 2)).mul hker
      _ ≤ _ + ∫⁻ h, ENNReal.ofReal (B * ‖h‖ ^ 2) *
            ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA := by
          exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
      _ = _ := by
          congr 1
          have : ∀ h : ℂ, ENNReal.ofReal (B * ‖h‖ ^ 2) *
              ENNReal.ofReal (modelKernel a n w (w + h)) =
              ENNReal.ofReal B * (ENNReal.ofReal (‖h‖ ^ 2) *
                ENNReal.ofReal (modelKernel a n w (w + h))) := fun h => by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg B)]; ring
          simp_rw [this]
          have hm : Measurable fun h : ℂ => ENNReal.ofReal (‖h‖ ^ 2) *
              ENNReal.ofReal (modelKernel a n w (w + h)) := Measurable.mul (by fun_prop) hker
          rw [lintegral_const_mul _ hm, lintegral_norm_sq_mul_modelKernel_dA hn hx0, mul_one]
  rw [indicator_of_mem hw, ← hL]
  calc ENNReal.ofReal (‖ℓ‖ * √(n * a w) / √π) ≤ _ := hA
    _ ≤ (∫⁻ h in ball (0 : ℂ) r, ‖g (w + h) - g w‖ₑ *
            ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA + ENNReal.ofReal B) +
          ‖ℓ‖ₑ * ENNReal.ofReal √(a w) *
            ENNReal.ofReal (√n * √(2 * π) * Real.exp (-(n * a₀ * r ^ 2 / 2))) :=
        add_le_add hI1 hT
    _ = _ := by ring

/-- Lower bound (first-order Taylor expansion and Gaussian tail): if `Dg` is `B`-Lipschitz, then
`(1/(π√π)) ∫ |∇g| √a ≤ n^{-1/2} G_n(g) + (B/√n) |tsupport g|_{dA}
  + (√(2π)/π) e^{-n a₀ r²/2} ∫ |∇g| √a`. -/
theorem gaussEnergy_ge {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ≥0}
    (hB : LipschitzWith B (fderiv ℝ g)) {a : ℂ → ℝ} (ha : Measurable a) {a₀ r : ℝ}
    (ha₀ : 0 < a₀) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / (π * √π)) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ≤
      (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n r g + ENNReal.ofReal (B / √n) * dA (tsupport g) +
        ENNReal.ofReal (√(2 * π) / π * Real.exp (-(n * a₀ * r ^ 2 / 2))) *
          ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) := by
  set I := ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  set T := √(n : ℝ) * √(2 * π) * Real.exp (-(n * a₀ * r ^ 2 / 2)) with hT
  have : 0 ≤ T := by positivity
  have hmeasD : Measurable fun w : ℂ => ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) := by fun_prop
  have hmeasS : Measurable fun w : ℂ => (tsupport g).indicator (fun _ => ENNReal.ofReal B) w +
      ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal T :=
    (measurable_const.indicator (isClosed_tsupport g).measurableSet).add
      (hmeasD.mul_const _)
  have hP : ∫⁻ w, ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal (√n / √π) ∂dA ≤
      gaussEnergy a n r g + (ENNReal.ofReal B * dA (tsupport g) +
        (ENNReal.ofReal π)⁻¹ * I * ENNReal.ofReal T) := by
    calc _ ≤ ∫⁻ w, (∫⁻ h in ball (0 : ℂ) r, ‖g (w + h) - g w‖ₑ *
            ENNReal.ofReal (modelKernel a n w (w + h)) ∂dA +
          ((tsupport g).indicator (fun _ => ENNReal.ofReal B) w +
            ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal T)) ∂dA :=
          lintegral_mono fun w => enorm_fderiv_mul_le_setLIntegral_add hg hB ha₀ hbd hr hn w
      _ = gaussEnergy a n r g + ∫⁻ w, ((tsupport g).indicator (fun _ => ENNReal.ofReal B) w +
            ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal T) ∂dA := by
          rw [lintegral_add_right _ hmeasS, gaussEnergy_eq]
      _ = _ := by
          congr 1
          rw [lintegral_add_left (measurable_const.indicator
            (isClosed_tsupport g).measurableSet), lintegral_indicator_const
            (isClosed_tsupport g).measurableSet, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            lintegral_dA]
  have hP' : ∫⁻ w, ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal √(a w) * ENNReal.ofReal (√n / √π) ∂dA =
      (ENNReal.ofReal π)⁻¹ * I * ENNReal.ofReal (√n / √π) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_dA]
  rw [hP'] at hP
  have hc : (ENNReal.ofReal √n)⁻¹ = ENNReal.ofReal (√n)⁻¹ :=
    (ENNReal.ofReal_inv_of_pos hsn).symm
  have hπ : (ENNReal.ofReal π)⁻¹ = ENNReal.ofReal π⁻¹ :=
    (ENNReal.ofReal_inv_of_pos Real.pi_pos).symm
  have key := mul_le_mul_right hP (ENNReal.ofReal (√n)⁻¹)
  rw [mul_add, mul_add, ← hc] at key
  have e1 : (ENNReal.ofReal √n)⁻¹ * ((ENNReal.ofReal π)⁻¹ * I * ENNReal.ofReal (√n / √π)) =
      ENNReal.ofReal (1 / (π * √π)) * I := by
    rw [hc, hπ]
    calc _ = (ENNReal.ofReal (√n)⁻¹ * ENNReal.ofReal π⁻¹ * ENNReal.ofReal (√n / √π)) * I := by
          ring
      _ = ENNReal.ofReal ((√n)⁻¹ * π⁻¹ * (√n / √π)) * I := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by congr 2; field_simp
  have e2 : (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal B * dA (tsupport g)) =
      ENNReal.ofReal (B / √n) * dA (tsupport g) := by
    rw [hc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have e3 : (ENNReal.ofReal √n)⁻¹ * ((ENNReal.ofReal π)⁻¹ * I * ENNReal.ofReal T) =
      ENNReal.ofReal (√(2 * π) / π * Real.exp (-(n * a₀ * r ^ 2 / 2))) * I := by
    rw [hc, hπ]
    calc _ = (ENNReal.ofReal (√n)⁻¹ * ENNReal.ofReal π⁻¹ * ENNReal.ofReal T) * I := by ring
      _ = ENNReal.ofReal ((√n)⁻¹ * π⁻¹ * T) * I := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by congr 2; rw [hT]; field_simp
  rw [e1, e2, e3] at key
  calc _ ≤ _ := key
    _ = _ := by ring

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

/-- The error terms of `gaussEnergy_ge` tend to `0` along `r_n = M log n/√n`. -/
theorem tendsto_error_term {B a₀ M : ℝ} (ha₀ : 0 < a₀) (hM : 0 < M) {D I : ℝ≥0∞} (hD : D ≠ ∞)
    (hI : I ≠ ∞) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (B / √n) * D +
      ENNReal.ofReal (√(2 * π) / π * Real.exp (-(n * a₀ * (M * Real.log n / √n) ^ 2 / 2))) * I)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => B / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1' : Tendsto (fun n : ℕ => ENNReal.ofReal (B / √(n : ℝ)) * D) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hD)
    simpa using this
  have h2 : Tendsto (fun n : ℕ => √(2 * π) / π *
      Real.exp (-(n * a₀ * (M * Real.log n / √n) ^ 2 / 2))) atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul_log_sq (c := a₀ * M ^ 2 / 2) (by positivity)).const_mul
      (√(2 * π) / π)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := natCast_mul_radius_sq hn M
    congr 2
    linear_combination (a₀ / 2) * this
  have h2' : Tendsto (fun n : ℕ => ENNReal.ofReal (√(2 * π) / π *
      Real.exp (-(n * a₀ * (M * Real.log n / √n) ^ 2 / 2))) * I) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (Or.inr hI)
    simpa using this
  simpa using h1'.add h2'

/-- Upper bound for large `n` (`gaussEnergy_le_cont` along `r_n → 0`). -/
theorem eventually_le_one_add_pow {a : ℂ → ℝ} (ha : Measurable a) {a₀ : ℝ} (ha₀ : 0 < a₀)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z)
    (hunif : ∀ ε > 0, ∃ η > 0, ∀ v ∈ tsupport g, ∀ w, dist w v < η → |a w - a v| ≤ ε)
    (M : ℝ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g ≤
      ENNReal.ofReal ((1 + u) ^ 4) * (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)) := by
  obtain ⟨η, hη, hη'⟩ := hunif (u * a₀ / 2) (by positivity)
  filter_upwards [(tendsto_radius M).eventually (gt_mem_nhds hη), eventually_ge_atTop 1]
    with n hrη hn
  refine (gaussEnergy_le_cont hg ha ha₀ hbd (by positivity) ?_
    (fun v hv w hw => hη' v hv w (hw.trans hrη)) hn).trans (le_of_eq ?_)
  · nlinarith
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [show 2 * (u * a₀ / 2) / a₀ = u by field_simp]
    ring

/-- Lemma 5.4 for a measurable coefficient which is bounded and uniformly continuous at
`tsupport g` (all hypotheses on `tsupport g` only). -/
theorem tendsto_gaussEnergy_smooth_aux {a : ℂ → ℝ} (ha : Measurable a) {a₀ a₁ : ℝ}
    (ha₀ : 0 < a₀) {g : ℂ → ℝ} (hbd : ∀ z ∈ tsupport g, a₀ ≤ a z ∧ a z ≤ a₁)
    (hunif : ∀ ε > 0, ∃ η > 0, ∀ v ∈ tsupport g, ∀ w, dist w v < η → |a w - a v| ≤ ε)
    {M : ℝ} (hM : 0 < M) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z))) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hIfin := lintegral_enorm_fderiv_mul_sqrt_lt_top hg1 hgc (a := a) (a₁ := a₁)
    (fun z hz => (hbd z hz).2)
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hgc.fderiv ℝ)
    (hg.fderiv_right (m := 1) (by norm_num)) one_ne_zero
  have hbd' : ∀ z ∈ tsupport g, a₀ ≤ a z := fun z hz => (hbd z hz).1
  refine tendsto_of_le_add_of_le_mul (E := fun n : ℕ => ENNReal.ofReal (B / √n) *
      dA (tsupport g) + ENNReal.ofReal (√(2 * π) / π *
        Real.exp (-(n * a₀ * (M * Real.log n / √n) ^ 2 / 2))) *
      ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z))
    (tendsto_error_term ha₀ hM hgc.isCompact.measure_lt_top.ne hIfin.ne) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine (gaussEnergy_ge hg1 hB ha ha₀ hbd' (radius_nonneg hM.le n) hn).trans (le_of_eq ?_)
    ring
  · intro u hu hu1
    exact eventually_le_one_add_pow ha ha₀ hg1 hbd' hunif M hu hu1

/-- **Lemma 5.4 and Corollary 5.5** (corrected constant `1/(π√π)`, NOTEBOOK N-01) for the
Gaussian model energy: for a continuous coefficient `a > 0` on the open set `V` and `g ∈ C²_c`
with `tsupport g ⊆ V`, `n^{-1/2} G_n(g) → (1/(π√π)) ∫ |∇g| √a dx dy`. -/
theorem tendsto_gaussEnergy_smooth {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (ha : ContinuousOn a V) (hapos : ∀ z ∈ V, 0 < a z) {M : ℝ} (hM : 0 < M) {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z))) := by
  obtain ⟨δ, hδ, a₀, a₁, ha₀, ã, hm, hbd, heq, hunif⟩ :=
    exists_cont_setup hV ha hapos hgc.isCompact hgV
  have h' : EqOn a ã (tsupport g) := fun z hz => (heq (self_subset_cthickening _ hz)).symm
  rw [lintegral_enorm_fderiv_congr h' volume]
  refine (tendsto_gaussEnergy_smooth_aux hm ha₀ hbd hunif hM hg hgc).congr' ?_
  filter_upwards [(tendsto_radius M).eventually (ge_mem_nhds hδ)] with n hn
  rw [gaussEnergy_eq_of_eqOn_cthickening hn heq subset_rfl n]

end CS
