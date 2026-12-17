/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Tube
import CountingStatistics.Kernel

/-!
# The near-edge part of the variance in the coordinates of Section 6

`blueprint/M12_EdgeTheorem.md` §5.

* `edgeNear K n A N = ∫_{A ∩ N} ∫_{Aᶜ ∩ N} |K_n|² dA dA`, the part of the variance (9) where both
  points lie in the near-edge region `N = S^{√2 ε_n}_{Q,n}` (`|ξ|, |η| < ε_n`).
* `edgeIntegrand`: `(nΔQ(γ s))^{-1/2} (nΔQ(γ s'))^{-1/2} |K_n(z, w)|²` with
  `z = γ s + n⃗ ξ/√(nΔQ(γ s))`, `w = γ s' + n⃗ η/√(nΔQ(γ s'))` — the integrand of `I_n` and `Ĩ_n`
  (p. 29–32) together with the Jacobian `(nΔQ)^{-1/2}` of `ρ = ξ/√(nΔQ)`.
* `edgeX` = `∫_0^L ∫_{-ε}^{δ'} ∫_0^L ∫_{δ'}^{ε} edgeIntegrand`; `edgeNear_bounds`:
  `(1 - κ_n)² edgeX ≤ π² edgeNear ≤ (1 + κ_n)² edgeX` (the curvature factor of the Jacobian,
  p. 30, `κ_n = K ε_n / √(n a₀)`).
* The split of the `s'`-integral at the angular distance `|τ(s) - τ(s')| = √(log n / n)`:
  `edgeClose` (the region of `I_n`, Lemma 6.1) and `edgeFar` (the region of `Ĩ_n`, Lemma 6.3),
  `edgeX_eq`.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- The part of the variance integral where both points lie in `N`. -/
noncomputable def edgeNear (K : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (A N : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in A ∩ N, ∫⁻ w in Aᶜ ∩ N, ‖K n z w‖ₑ ^ 2 ∂dA ∂dA

/-- The integrand of `I_n`, `Ĩ_n` in the coordinates `(s, ξ, s', η)`, including the Jacobians
`(nΔQ)^{-1/2}` of the scalings `ρ = ξ / √(nΔQ(γ s))`, `ρ' = η / √(nΔQ(γ s'))`. -/
noncomputable def edgeIntegrand (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (K : ℕ → ℂ → ℂ → ℂ)
    (n : ℕ) (s ξ s' η : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / √(n * qLap Q (γ s))) * ENNReal.ofReal (1 / √(n * qLap Q (γ s'))) *
    ‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ₑ ^ 2

/-- `∫_0^L ∫_{-ε}^{δ'} ∫_0^L ∫_{δ'}^{ε} edgeIntegrand dη ds' dξ ds`. -/
noncomputable def edgeX (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (K : ℕ → ℂ → ℂ → ℂ)
    (n : ℕ) (ε δ' : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ico 0 L, ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo δ' ε,
    edgeIntegrand Q ν γ K n s ξ s' η

/-- The parameters `s'` at angular distance `|τ(s') - τ(s)| ≤ r` from `s`, i.e.
`d(γ s, γ s') = |log(φ(γ s) conj φ(γ s'))| ≤ r` (p. 30). -/
def angleNear (τ : ℝ → ℝ) (s r : ℝ) : Set ℝ :=
  τ ⁻¹' Icc (τ s - r) (τ s + r)

/-- The region of `I_n` (Lemma 6.1): `d(z₀, w₀) ≤ r`. -/
noncomputable def edgeClose (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (K : ℕ → ℂ → ℂ → ℂ)
    (τ : ℝ → ℝ) (n : ℕ) (ε δ' r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in angleNear τ s r,
    edgeIntegrand Q ν γ K n s ξ s' η

/-- The region of `Ĩ_n` (Lemma 6.3): `d(z₀, w₀) > r`, `s'` in the window `(s - L/2, s + L/2]`. -/
noncomputable def edgeFar (Q : ℂ → ℝ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (K : ℕ → ℂ → ℂ → ℂ)
    (τ : ℝ → ℝ) (n : ℕ) (ε δ' r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
    edgeIntegrand Q ν γ K n s ξ s' η

theorem measurable_edgePoint (hS : EdgeGeometry Q S ν γ L) (n : ℕ) :
    Measurable fun p : ℝ × ℝ => edgePoint Q ν n (γ p.1) p.2 := by
  have hγ := hS.toIsEdgeParam
  have h : (fun p : ℝ × ℝ => edgePoint Q ν n (γ p.1) p.2) = fun p => γ p.1 +
      ((p.2 / √(n * qLap Q (γ p.1)) : ℝ) : ℂ) * (-I * deriv γ p.1) := by
    funext p; rw [edgePoint_eq, hγ.normal_eq]
  rw [h]
  have hq := hS.continuous_qLap
  have hg := hγ.differentiable.continuous
  have hd := hγ.contDiff_deriv.continuous
  have h1 : Measurable fun p : ℝ × ℝ => p.2 / √(n * qLap Q (γ p.1)) :=
    measurable_snd.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.mul (hq.measurable.comp measurable_fst)))
  exact (hg.comp continuous_fst).measurable.add
    ((Complex.measurable_ofReal.comp h1).mul (measurable_const.mul
      (hd.comp continuous_fst).measurable))

theorem measurable_edgeIntegrand (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (n : ℕ) :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ => edgeIntegrand Q ν γ K n p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hq := hS.continuous_qLap
  have hc : ∀ f : ℝ × ℝ × ℝ × ℝ → ℝ, Measurable f →
      Measurable fun p => ENNReal.ofReal (1 / √(n * qLap Q (γ (f p)))) := fun f hf =>
    ENNReal.measurable_ofReal.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.mul (hq.measurable.comp hf))))
  have hK' : Measurable fun p : ℝ × ℝ × ℝ × ℝ =>
      K n (edgePoint Q ν n (γ p.1) p.2.1) (edgePoint Q ν n (γ p.2.2.1) p.2.2.2) :=
    (hK n).comp (((measurable_edgePoint hS n).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk ((measurable_edgePoint hS n).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  exact ((hc (fun p => p.1) measurable_fst).mul (hc (fun p => p.2.2.1)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul (hK'.eNorm.pow_const 2)

theorem edgeIntegrand_periodic (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (s ξ η : ℝ) :
    Periodic (fun s' => edgeIntegrand Q ν γ K n s ξ s' η) L := fun s' => by
  simp only [edgeIntegrand, hS.periodic s']

/-- `|τ(s') - τ(s)| ≤ r` forces `|s' - s| ≤ r / m`. -/
theorem abs_sub_le_of_mem_angleNear (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) {s r s' : ℝ} (hs' : s' ∈ angleNear τ s r) :
    |s' - s| ≤ r / m := by
  have hd : Differentiable ℝ τ := hφ.contDiff.differentiable (by norm_num)
  obtain ⟨h1, h2⟩ := hs'
  rw [le_div_iff₀ hm]
  rcases le_total s s' with h | h
  · have := mul_sub_le_image_sub_of_le_deriv hd hτm h
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · have := mul_sub_le_image_sub_of_le_deriv hd hτm h
    rw [abs_of_nonpos (by linarith)]
    nlinarith

theorem measurableSet_angleNear (hφ : IsBoundaryAngle φ γ L τ) (s r : ℝ) :
    MeasurableSet (angleNear τ s r) :=
  measurableSet_Icc.preimage hφ.contDiff.continuous.measurable

/-- Measurability of the `s'`-integral of the integrand over a set `C`, as a function of
`(ξ, η)`. -/
theorem measurable_lintegral_edgeIntegrand (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (n : ℕ) (s : ℝ) (C : Set ℝ) :
    Measurable fun q : ℝ × ℝ => ∫⁻ s' in C, edgeIntegrand Q ν γ K n s q.1 s' q.2 := by
  have hg : Measurable fun p : (ℝ × ℝ) × ℝ => ((s, p.1.1, p.2, p.1.2) : ℝ × ℝ × ℝ × ℝ) := by
    fun_prop
  have h := (measurable_edgeIntegrand hS hK n).comp hg
  exact h.lintegral_prod_right' (ν := volume.restrict C)

/-- Same after the `η`-integral, as a function of `ξ`. -/
theorem measurable_lintegral_lintegral_edgeIntegrand (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (n : ℕ) (s : ℝ) (C J : Set ℝ) :
    Measurable fun ξ : ℝ => ∫⁻ η in J, ∫⁻ s' in C, edgeIntegrand Q ν γ K n s ξ s' η :=
  (measurable_lintegral_edgeIntegrand hS hK n s C).lintegral_prod_right' (ν := volume.restrict J)

/-- The area measure restricted to a set. -/
theorem lintegral_dA_restrict (X : Set ℂ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in X, f z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z in X, f z := by
  rw [dA, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- `π² edgeNear = ∫_{A ∩ N} ∫_{Aᶜ ∩ N} |K|²` with respect to Lebesgue measure. -/
theorem edgeNear_eq_lintegral (K : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (A N : Set ℂ) :
    ENNReal.ofReal π ^ 2 * edgeNear K n A N =
      ∫⁻ z in A ∩ N, ∫⁻ w in Aᶜ ∩ N, ‖K n z w‖ₑ ^ 2 := by
  have h1 : ENNReal.ofReal π * (ENNReal.ofReal π)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top
  unfold edgeNear
  simp only [lintegral_dA_restrict]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (by simpa using Real.pi_pos))]
  calc ENNReal.ofReal π ^ 2 * ((ENNReal.ofReal π)⁻¹ * ((ENNReal.ofReal π)⁻¹ *
        ∫⁻ z in A ∩ N, ∫⁻ w in Aᶜ ∩ N, ‖K n z w‖ₑ ^ 2))
      = (ENNReal.ofReal π * (ENNReal.ofReal π)⁻¹) * (ENNReal.ofReal π * (ENNReal.ofReal π)⁻¹) *
        ∫⁻ z in A ∩ N, ∫⁻ w in Aᶜ ∩ N, ‖K n z w‖ₑ ^ 2 := by ring
    _ = _ := by rw [h1, one_mul, one_mul]

/-- `∫_{A_n(δ)^c ∩ ...}`: membership of `edgePoint` in `A_n(δ)` and its complement. -/
theorem edgePoint_mem_dilation_iff (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hεr : ε / √(n * a₀) ≤ r) {δ : ℝ} (hδr : |δ| / √(2 * n * a₀) ≤ r)
    (s : ℝ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-ε) ε) (hne : ξ ≠ δ / √2) :
    (edgePoint Q ν n (γ s) ξ ∈ edgeDilation Q S ν n δ ↔ ξ ∈ Ioo (-ε) (δ / √2)) ∧
      (edgePoint Q ν n (γ s) ξ ∈ (edgeDilation Q S ν n δ)ᶜ ↔ ξ ∈ Ioo (δ / √2) ε) := by
  have hb0 : 0 < √(n * a₀) := Real.sqrt_pos.2 (by positivity)
  have hb : √(n * a₀) ≤ √(n * qLap Q (γ s)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ha s) (by positivity))
  have hξ' : |ξ| / √(n * qLap Q (γ s)) < r := by
    have h1 : |ξ| < ε := abs_lt.2 hξ
    calc |ξ| / √(n * qLap Q (γ s)) ≤ |ξ| / √(n * a₀) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hb0 hb
      _ < ε / √(n * a₀) := div_lt_div_of_pos_right h1 hb0
      _ ≤ r := hεr
  obtain ⟨h1, h2⟩ := edgePoint_mem_edgeDilation hS hr ha₀ ha hn hδr hξ'
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨fun _ => ⟨hξ.1, h⟩, fun _ => h1 h⟩, ⟨fun hc => absurd (h1 h) hc, fun hc => ?_⟩⟩
    exact absurd h (not_lt.2 hc.1.le)
  · refine ⟨⟨fun hm => absurd hm (h2 h), fun hm => absurd hm.2 (not_lt.2 h.le)⟩,
      ⟨fun _ => ⟨h, hξ.2⟩, fun _ => h2 h⟩⟩

/-- The Jacobian factor `|det DΨ(s, ξ/√(nΔQ(γ s)))|` of the coordinates `(s, ξ)`. -/
noncomputable def edgeDet (Q : ℂ → ℝ) (γ : ℝ → ℂ) (n : ℕ) (s ξ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(tubeDeriv γ ⟨s, ξ / √(n * qLap Q (γ s))⟩).det|

/-- The inner integral over `Aᶜ ∩ N` in the coordinates `(s', η)`. -/
theorem lintegral_compl_inter_edgeTube (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hεr : ε / √(n * a₀) ≤ r) {δ : ℝ}
    (hδε : |δ| / √2 < ε) (hδr : |δ| / √(2 * n * a₀) ≤ r) {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w in (edgeDilation Q S ν n δ)ᶜ ∩ edgeTube Q S ν n (√2 * ε), G w =
      ∫⁻ s in Ico 0 L, ∫⁻ η in Ioo (δ / √2) ε, ENNReal.ofReal (1 / √(n * qLap Q (γ s))) *
        edgeDet Q γ n s η * G (edgePoint Q ν n (γ s) η) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hlt : -ε < δ / √2 := by
    have : -(|δ| / √2) ≤ δ / √2 := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le δ) h2.le
    linarith
  refine lintegral_inter_edgeTube hS hr ha₀ ha hn hε hεr (measurableSet_edgeDilation hS n δ).compl
    measurableSet_Ioo (fun x hx => ⟨hlt.trans hx.1, hx.2⟩) (c := δ / √2)
    (fun s ξ hξ hne => (edgePoint_mem_dilation_iff hS hr ha₀ ha hn hεr hδr s hξ hne).2) hG

/-- The outer integral over `A ∩ N` in the coordinates `(s, ξ)`. -/
theorem lintegral_dilation_inter_edgeTube (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hεr : ε / √(n * a₀) ≤ r) {δ : ℝ}
    (hδε : |δ| / √2 < ε) (hδr : |δ| / √(2 * n * a₀) ≤ r) {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in edgeDilation Q S ν n δ ∩ edgeTube Q S ν n (√2 * ε), G z =
      ∫⁻ s in Ico 0 L, ∫⁻ ξ in Ioo (-ε) (δ / √2), ENNReal.ofReal (1 / √(n * qLap Q (γ s))) *
        edgeDet Q γ n s ξ * G (edgePoint Q ν n (γ s) ξ) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hlt : δ / √2 < ε := by
    have : δ / √2 ≤ |δ| / √2 := div_le_div_of_nonneg_right (le_abs_self δ) h2.le
    linarith
  refine lintegral_inter_edgeTube hS hr ha₀ ha hn hε hεr (measurableSet_edgeDilation hS n δ)
    measurableSet_Ioo (fun x hx => ⟨hx.1, hx.2.trans hlt⟩) (c := δ / √2)
    (fun s ξ hξ hne => (edgePoint_mem_dilation_iff hS hr ha₀ ha hn hεr hδr s hξ hne).1) hG

/-- Measurability of `z ↦ ∫_X |K_n(z, w)|² dw`. -/
theorem measurable_lintegral_kernel (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) (n : ℕ)
    (X : Set ℂ) : Measurable fun z : ℂ => ∫⁻ w in X, ‖K n z w‖ₑ ^ 2 := by
  have : Measurable fun p : ℂ × ℂ => ‖K n p.1 p.2‖ₑ ^ 2 := (hK n).eNorm.pow_const 2
  exact this.lintegral_prod_right' (ν := volume.restrict X)

/-- **The near part in coordinates, exact form**: `π² edgeNear` is the integral of
`J(s, ξ) J(s', η)` times the integrand of `edgeX`. -/
theorem edgeNear_eq_coord (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hεr : ε / √(n * a₀) ≤ r) {δ : ℝ} (hδε : |δ| / √2 < ε)
    (hδr : |δ| / √(2 * n * a₀) ≤ r) :
    ENNReal.ofReal π ^ 2 *
        edgeNear K n (edgeDilation Q S ν n δ) (edgeTube Q S ν n (√2 * ε)) =
      ∫⁻ s in Ico 0 L, ∫⁻ ξ in Ioo (-ε) (δ / √2), ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo (δ / √2) ε,
        edgeDet Q γ n s ξ * edgeDet Q γ n s' η * edgeIntegrand Q ν γ K n s ξ s' η := by
  rw [edgeNear_eq_lintegral, lintegral_dilation_inter_edgeTube hS hr ha₀ ha hn hε hεr hδε hδr
    (measurable_lintegral_kernel hK n _)]
  refine lintegral_congr fun s => lintegral_congr fun ξ => ?_
  have hG : Measurable fun w => ‖K n (edgePoint Q ν n (γ s) ξ) w‖ₑ ^ 2 :=
    ((hK n).comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2
  have hc : ENNReal.ofReal (1 / √(n * qLap Q (γ s))) * edgeDet Q γ n s ξ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_compl_inter_edgeTube hS hr ha₀ ha hn hε hεr hδε hδr hG,
    ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun s' => ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun η => ?_
  unfold edgeIntegrand
  ring

/-- `edgeIntegrand = ‖K‖² / (n √(ΔQ(γ s) ΔQ(γ s')))`. -/
theorem edgeIntegrand_eq (hS : EdgeGeometry Q S ν γ L) {n : ℕ} (hn : 0 < n) (s ξ s' η : ℝ) :
    edgeIntegrand Q ν γ K n s ξ s' η =
      ENNReal.ofReal (‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ ^ 2 /
        (n * √(qLap Q (γ s) * qLap Q (γ s')))) := by
  have h1 := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have h2 := hS.qLap_pos (γ s') (hS.range_eq ▸ mem_range_self s')
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : √(n * qLap Q (γ s)) * √(n * qLap Q (γ s')) = n * √(qLap Q (γ s) * qLap Q (γ s')) := by
    rw [← Real.sqrt_mul (by positivity), show n * qLap Q (γ s) * (n * qLap Q (γ s')) =
      n ^ 2 * (qLap Q (γ s) * qLap Q (γ s')) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hn'.le]
  unfold edgeIntegrand
  have hen := ofReal_norm (K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η))
  rw [← ENNReal.ofReal_mul (by positivity), ← hen, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 1 / √(n * qLap Q (γ s)) * (1 / √(n * qLap Q (γ s'))) *
      ‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ ^ 2 =
      ‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ ^ 2 /
        (√(n * qLap Q (γ s)) * √(n * qLap Q (γ s'))) by field_simp, key]

/-- Bounds for the Jacobian factor on the near-edge region `|ξ| < ε`. -/
theorem edgeDet_mem (hS : EdgeGeometry Q S ν γ L) {Kc : ℝ}
    (hKc : ∀ s, ‖deriv (deriv γ) s‖ ≤ Kc) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {ε : ℝ} (s : ℝ) {ξ : ℝ} (hξ : |ξ| < ε) :
    ENNReal.ofReal (1 - Kc * (ε / √(n * a₀))) ≤ edgeDet Q γ n s ξ ∧
      edgeDet Q γ n s ξ ≤ ENNReal.ofReal (1 + Kc * (ε / √(n * a₀))) := by
  have hK0 : 0 ≤ Kc := (norm_nonneg _).trans (hKc 0)
  have hb0 : 0 < √(n * a₀) := Real.sqrt_pos.2 (by positivity)
  have hb : √(n * a₀) ≤ √(n * qLap Q (γ s)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ha s) (by positivity))
  have hρ : |ξ / √(n * qLap Q (γ s))| ≤ ε / √(n * a₀) := by
    rw [abs_div, abs_of_pos (hb0.trans_le hb)]
    calc |ξ| / √(n * qLap Q (γ s)) ≤ |ξ| / √(n * a₀) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hb0 hb
      _ ≤ ε / √(n * a₀) := div_le_div_of_nonneg_right hξ.le hb0.le
  have h := abs_det_tubeDeriv_mem hS.toIsEdgeParam hKc (⟨s, ξ / √(n * qLap Q (γ s))⟩ : ℂ)
  have h2 : Kc * |ξ / √(n * qLap Q (γ s))| ≤ Kc * (ε / √(n * a₀)) :=
    mul_le_mul_of_nonneg_left hρ hK0
  exact ⟨ENNReal.ofReal_le_ofReal (by simp only at h; linarith [h.1]),
    ENNReal.ofReal_le_ofReal (by simp only at h; linarith [h.2])⟩

/-- **The near part in coordinates**, with the curvature factor of the Jacobian:
`(1 - κ)² edgeX ≤ π² edgeNear ≤ (1 + κ)² edgeX`, `κ = K ε / √(n a₀)`, for `A = A_n(δ)` and
`N = S^{√2 ε}_{Q,n}`. -/
theorem edgeNear_bounds (hS : EdgeGeometry Q S ν γ L)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {Kc : ℝ}
    (hKc : ∀ s, ‖deriv (deriv γ) s‖ ≤ Kc) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε / √(n * a₀) ≤ r) (hκ : Kc * (ε / √(n * a₀)) ≤ 1) {δ : ℝ} (hδε : |δ| / √2 < ε)
    (hδr : |δ| / √(2 * n * a₀) ≤ r) :
    ENNReal.ofReal ((1 - Kc * (ε / √(n * a₀))) ^ 2) * edgeX Q ν γ L K n ε (δ / √2) ≤
        ENNReal.ofReal π ^ 2 *
          edgeNear K n (edgeDilation Q S ν n δ) (edgeTube Q S ν n (√2 * ε)) ∧
      ENNReal.ofReal π ^ 2 * edgeNear K n (edgeDilation Q S ν n δ) (edgeTube Q S ν n (√2 * ε)) ≤
        ENNReal.ofReal ((1 + Kc * (ε / √(n * a₀))) ^ 2) * edgeX Q ν γ L K n ε (δ / √2) := by
  have hK0 : 0 ≤ Kc := (norm_nonneg _).trans (hKc 0)
  have h2 : (0 : ℝ) < √2 := by positivity
  have hδ1 : δ / √2 < ε := by
    have : δ / √2 ≤ |δ| / √2 := div_le_div_of_nonneg_right (le_abs_self δ) h2.le
    linarith
  have hδ2 : -ε < δ / √2 := by
    have : -(|δ| / √2) ≤ δ / √2 := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le δ) h2.le
    linarith
  have hκ0 : 0 ≤ Kc * (ε / √(n * a₀)) := by positivity
  have key : ∀ c : ℝ≥0∞, c ≠ ⊤ → c * edgeX Q ν γ L K n ε (δ / √2) =
      ∫⁻ s in Ico 0 L, ∫⁻ ξ in Ioo (-ε) (δ / √2), ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo (δ / √2) ε,
        c * edgeIntegrand Q ν γ K n s ξ s' η := fun c hc => by
    unfold edgeX
    simp only [lintegral_const_mul' _ _ hc]
  rw [edgeNear_eq_coord hS hK hr ha₀ ha hn hε hεr hδε hδr]
  have hJ := fun s ξ (hξ : |ξ| < ε) => edgeDet_mem hS hKc ha₀ ha hn s hξ
  constructor
  · rw [key _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => setLIntegral_mono' measurableSet_Ioo fun ξ hξ =>
      lintegral_mono fun s' => setLIntegral_mono' measurableSet_Ioo fun η hη => ?_
    have h1 := (hJ s ξ (abs_lt.2 ⟨hξ.1, hξ.2.trans hδ1⟩)).1
    have h3 := (hJ s' η (abs_lt.2 ⟨hδ2.trans hη.1, hη.2⟩)).1
    have hpr : ENNReal.ofReal ((1 - Kc * (ε / √(n * a₀))) ^ 2) ≤
        edgeDet Q γ n s ξ * edgeDet Q γ n s' η := by
      rw [sq, ENNReal.ofReal_mul (by linarith)]; exact mul_le_mul' h1 h3
    exact mul_le_mul_left hpr _
  · rw [key _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => setLIntegral_mono' measurableSet_Ioo fun ξ hξ =>
      lintegral_mono fun s' => setLIntegral_mono' measurableSet_Ioo fun η hη => ?_
    have h1 := (hJ s ξ (abs_lt.2 ⟨hξ.1, hξ.2.trans hδ1⟩)).2
    have h3 := (hJ s' η (abs_lt.2 ⟨hδ2.trans hη.1, hη.2⟩)).2
    have hpr : edgeDet Q γ n s ξ * edgeDet Q γ n s' η ≤
        ENNReal.ofReal ((1 + Kc * (ε / √(n * a₀))) ^ 2) := by
      rw [sq, ENNReal.ofReal_mul (by linarith)]; exact mul_le_mul' h1 h3
    exact mul_le_mul_left hpr _

/-- The split of the `s'`-integral for fixed `s, ξ`. -/
theorem lintegral_split_angleNear (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) (n : ℕ) {δ' ε r : ℝ} (hr : r / m < L / 2) (s ξ : ℝ) :
    ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo δ' ε, edgeIntegrand Q ν γ K n s ξ s' η =
      (∫⁻ η in Ioo δ' ε, ∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η) +
        ∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
          edgeIntegrand Q ν γ K n s ξ s' η := by
  have hL := hS.length_pos
  have hY := measurable_edgeIntegrand hS hK n
  have hCW : angleNear τ s r ⊆ Ioc (s - L / 2) (s + L / 2) := by
    intro s' hs'
    have := abs_sub_le_of_mem_angleNear hφ hm hτm hs'
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  have hF := fun η => edgeIntegrand_periodic hS (K := K) n s ξ η
  have hsplit : ∀ η : ℝ, ∫⁻ s' in Ico 0 L, edgeIntegrand Q ν γ K n s ξ s' η =
      (∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η) +
        ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
          edgeIntegrand Q ν γ K n s ξ s' η := fun η => by
    have h1 : ∫⁻ s' in Ico 0 L, edgeIntegrand Q ν γ K n s ξ s' η =
        ∫⁻ s' in Ioc (s - L / 2) (s + L / 2), edgeIntegrand Q ν γ K n s ξ s' η := by
      rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      have := lintegral_Ioc_eq_of_periodic hL (hF η) 0 (s - L / 2)
      rw [zero_add, show s - L / 2 + L = s + L / 2 by ring] at this
      exact this
    rw [h1, ← lintegral_inter_add_sdiff _ (Ioc (s - L / 2) (s + L / 2))
      (measurableSet_angleNear hφ s r), inter_eq_right.2 hCW]
  have hg : Measurable fun p : ℝ × ℝ => ((s, ξ, p.1, p.2) : ℝ × ℝ × ℝ × ℝ) := by fun_prop
  have hY' := hY.comp hg
  have hswap : ∫⁻ s' in Ico 0 L, ∫⁻ η in Ioo δ' ε, edgeIntegrand Q ν γ K n s ξ s' η =
      ∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ico 0 L, edgeIntegrand Q ν γ K n s ξ s' η :=
    lintegral_lintegral_swap hY'.aemeasurable
  have hg2 : Measurable fun η : ℝ => ((ξ, η) : ℝ × ℝ) := by fun_prop
  have hm1' := (measurable_lintegral_edgeIntegrand hS hK n s (angleNear τ s r)).comp hg2
  have hm1 : Measurable fun η : ℝ => ∫⁻ s' in angleNear τ s r,
      edgeIntegrand Q ν γ K n s ξ s' η := hm1'
  rw [hswap]
  rw [show (∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ico 0 L, edgeIntegrand Q ν γ K n s ξ s' η) =
    ∫⁻ η in Ioo δ' ε, ((∫⁻ s' in angleNear τ s r, edgeIntegrand Q ν γ K n s ξ s' η) +
      ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
        edgeIntegrand Q ν γ K n s ξ s' η) from lintegral_congr hsplit]
  exact lintegral_add_left hm1 _

/-- **The split of `edgeX`** into the regions of `I_n` and `Ĩ_n` (p. 30, 32; with the threshold
`√(log n / n)` on both sides, NOTEBOOK N-10). -/
theorem edgeX_eq (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (hK : ∀ n, Measurable fun x : ℂ × ℂ => K n x.1 x.2) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) (n : ℕ) {ε δ' r : ℝ} (hr : r / m < L / 2) :
    edgeX Q ν γ L K n ε δ' =
      ∫⁻ s in Ico 0 L, (edgeClose Q ν γ K τ n ε δ' r s + edgeFar Q ν γ L K τ n ε δ' r s) := by
  unfold edgeX
  refine lintegral_congr fun s => ?_
  unfold edgeClose edgeFar
  have hm2 := measurable_lintegral_lintegral_edgeIntegrand hS hK n s (angleNear τ s r)
    (Ioo δ' ε)
  rw [← lintegral_add_left hm2]
  exact lintegral_congr fun ξ => lintegral_split_angleNear hS hφ hK hm hτm n hr s ξ

end CS
