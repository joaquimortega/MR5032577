/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Curve

/-!
# Tubular coordinates around the boundary of the droplet (Theorem 1.2, corrected)

`blueprint/M12_EdgeTheorem.md` §3. The map `Ψ(s, ρ) = γ s + ρ ν(γ s)`, written on `ℂ` as
`tubeMap γ x = γ(Re x) - i (Im x) γ'(Re x)`:

* its derivative and Jacobian determinant, `|det DΨ(s, ρ)| = |1 + ρ κ(s)| ∈ [1 - K|ρ|, 1 + K|ρ|]`
  (`κ = Im(conj γ' γ'')` the curvature);
* injectivity on `ℝ/Lℤ × (-r, r)` for small `r` (`IsTubeRadius`, `exists_isTubeRadius`), which
  is the claim "`h_n` is a diffeomorphism … by the inverse function theorem" of p. 6;
* every point is `γ s + ρ ν(γ s)` with `|ρ| = dist(z, ∂S)` (nearest point);
* the change of variables `∫_{Ψ(D)} g = ∫_0^L ∫_{-r}^{r} |det DΨ| g∘Ψ`;
* the description of `edgeTube`, `edgeDilation` (11)–(12) in these coordinates, their
  measurability, and the coordinate formula for integrals over `B ∩ S^{√2 ε}_{Q,n}`
  (`lintegral_inter_edgeTube`), with the scaling `ρ = ξ / √(n ΔQ(γ s))`.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

/-! ## The tubular-coordinate map -/

/-- Tubular coordinates on `ℂ ≅ ℝ²`: `x ↦ γ(Re x) - i (Im x) γ'(Re x)`, which is
`γ s + ρ ν(γ s)` for `x = s + iρ` (`tubeMap_mk`). -/
noncomputable def tubeMap (γ : ℝ → ℂ) (x : ℂ) : ℂ :=
  γ x.re - I * (x.im : ℂ) * deriv γ x.re

/-- The derivative of `tubeMap γ` at `x = s + iρ`:
`h ↦ (Re h) (γ'(s) - iρ γ''(s)) + (Im h) (-i γ'(s))`. -/
noncomputable def tubeDeriv (γ : ℝ → ℂ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (deriv γ x.re - I * (x.im : ℂ) * deriv (deriv γ) x.re) +
    imCLM.smulRight (-I * deriv γ x.re)

theorem tubeMap_mk (hγ : IsEdgeParam S ν γ L) (s ρ : ℝ) :
    tubeMap γ ⟨s, ρ⟩ = γ s + (ρ : ℂ) * ν (γ s) := by
  rw [tubeMap, hγ.normal_eq]; ring

theorem hasFDerivAt_tubeMap (hγ : IsEdgeParam S ν γ L) (x : ℂ) :
    HasFDerivAt (tubeMap γ) (tubeDeriv γ x) x := by
  have h1 : HasFDerivAt (fun x : ℂ => γ x.re) (reCLM.smulRight (deriv γ x.re)) x :=
    (hγ.differentiable x.re).hasDerivAt.hasFDerivAt.comp x reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℂ => deriv γ x.re) (reCLM.smulRight (deriv (deriv γ) x.re)) x :=
    ((hγ.contDiff_deriv.differentiable (by norm_num)) x.re).hasDerivAt.hasFDerivAt.comp x
      reCLM.hasFDerivAt
  have h3 : HasFDerivAt (fun x : ℂ => ((x.im : ℝ) : ℂ)) (ofRealCLM.comp imCLM) x :=
    ofRealCLM.hasFDerivAt.comp x imCLM.hasFDerivAt
  have h4 := h1.sub ((h3.mul h2).const_mul I)
  convert h4 using 1
  · funext y; simp [tubeMap]; ring
  · refine ContinuousLinearMap.ext fun h => ?_
    simp [tubeDeriv]
    ring

theorem continuous_tubeMap (hγ : IsEdgeParam S ν γ L) : Continuous (tubeMap γ) := by
  have := hγ.differentiable.continuous
  have := hγ.contDiff_deriv.continuous
  unfold tubeMap
  fun_prop

/-- The determinant of `h ↦ (Re h) a + (Im h) b` is `Re a Im b - Im a Re b`. -/
theorem det_reCLM_smulRight_add_imCLM_smulRight (a b : ℂ) :
    (reCLM.smulRight a + imCLM.smulRight b : ℂ →L[ℝ] ℂ).det = a.re * b.im - a.im * b.re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- `det DΨ(s, ρ) = -(1 + ρ Im(conj γ'(s) γ''(s)))`. -/
theorem det_tubeDeriv (hγ : IsEdgeParam S ν γ L) (x : ℂ) :
    (tubeDeriv γ x).det = -(1 + x.im * (conj (deriv γ x.re) * deriv (deriv γ) x.re).im) := by
  rw [tubeDeriv, det_reCLM_smulRight_add_imCLM_smulRight]
  have h : (deriv γ x.re).re ^ 2 + (deriv γ x.re).im ^ 2 = 1 := by
    have := hγ.norm_deriv x.re
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at this
    nlinarith
  simp only [sub_re, sub_im, mul_re, mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_re, neg_im, Complex.conj_re, Complex.conj_im]
  nlinarith [h]

theorem continuous_det_tubeDeriv (hγ : IsEdgeParam S ν γ L) :
    Continuous fun x => (tubeDeriv γ x).det := by
  simp only [det_tubeDeriv hγ]
  have := hγ.differentiable.continuous
  have := hγ.contDiff_deriv.continuous
  have := hγ.contDiff_deriv.continuous_deriv le_rfl
  fun_prop

/-- `1 - K|ρ| ≤ |det DΨ(s, ρ)| ≤ 1 + K|ρ|` when `|γ''| ≤ K`. -/
theorem abs_det_tubeDeriv_mem (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s, ‖deriv (deriv γ) s‖ ≤ K) (x : ℂ) :
    1 - K * |x.im| ≤ |(tubeDeriv γ x).det| ∧ |(tubeDeriv γ x).det| ≤ 1 + K * |x.im| := by
  have hκ : |(conj (deriv γ x.re) * deriv (deriv γ) x.re).im| ≤ K := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hγ.norm_deriv, one_mul]
    exact hK _
  have h1 : |x.im * (conj (deriv γ x.re) * deriv (deriv γ) x.re).im| ≤ K * |x.im| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
  rw [det_tubeDeriv hγ, abs_neg]
  constructor
  · have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(x.im * (conj (deriv γ x.re) *
      deriv (deriv γ) x.re).im))
    rw [abs_neg] at this
    simp only [abs_one] at this
    rw [sub_neg_eq_add] at this
    linarith
  · have := abs_add_le (1 : ℝ) (x.im * (conj (deriv γ x.re) * deriv (deriv γ) x.re).im)
    rw [abs_one] at this
    linarith

/-! ## Injectivity of tubular coordinates -/

/-- `r` is an admissible radius for tubular coordinates: `S` lies on the side `ρ ≤ 0` of the
normal segments of length `r`, and `(s, ρ) ↦ γ s + ρ ν(γ s)` is injective on
`ℝ/Lℤ × (-r, r)`. -/
def IsTubeRadius (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L r : ℝ) : Prop :=
  0 < r ∧ (∀ s ρ : ℝ, |ρ| < r → (γ s + (ρ : ℂ) * ν (γ s) ∈ S ↔ ρ ≤ 0)) ∧
    ∀ s₁ s₂ ρ₁ ρ₂ : ℝ, |ρ₁| < r → |ρ₂| < r →
      γ s₁ + (ρ₁ : ℂ) * ν (γ s₁) = γ s₂ + (ρ₂ : ℂ) * ν (γ s₂) →
        ρ₁ = ρ₂ ∧ ∃ k : ℤ, s₂ = s₁ + k * L

theorem IsTubeRadius.mono {r r' : ℝ} (h : IsTubeRadius S ν γ L r) (hr' : 0 < r')
    (hle : r' ≤ r) : IsTubeRadius S ν γ L r' :=
  ⟨hr', fun s ρ hρ => h.2.1 s ρ (hρ.trans_le hle),
    fun s₁ s₂ ρ₁ ρ₂ h₁ h₂ => h.2.2 s₁ s₂ ρ₁ ρ₂ (h₁.trans_le hle) (h₂.trans_le hle)⟩

theorem norm_ge_of_add_three (A B C : ℂ) : ‖B‖ - ‖A‖ - ‖C‖ ≤ ‖A + B + C‖ := by
  have h := norm_sub_le (A + B + C - A) C
  have h2 := norm_sub_le (A + B + C) A
  rw [show A + B + C - A - C = B by ring] at h
  linarith

/-- The local estimate behind injectivity: with `h = |s₁ - s₂|`,
`|Ψ(s₁, ρ₁) - Ψ(s₂, ρ₂)| ≥ max(h, |ρ₁ - ρ₂|) - K h (h + |ρ₁|)`. -/
theorem IsEdgeParam.norm_tube_sub_ge (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) (s₁ s₂ ρ₁ ρ₂ : ℝ) :
    max |s₁ - s₂| |ρ₁ - ρ₂| - K * |s₁ - s₂| * (|s₁ - s₂| + |ρ₁|) ≤
      ‖(γ s₁ + (ρ₁ : ℂ) * ν (γ s₁)) - (γ s₂ + (ρ₂ : ℂ) * ν (γ s₂))‖ := by
  have e : (γ s₁ + (ρ₁ : ℂ) * ν (γ s₁)) - (γ s₂ + (ρ₂ : ℂ) * ν (γ s₂)) =
      (γ s₁ - γ s₂ - ((s₁ - s₂ : ℝ) : ℂ) * deriv γ s₂) +
      (((s₁ - s₂ : ℝ) : ℂ) * deriv γ s₂ + ((ρ₁ - ρ₂ : ℝ) : ℂ) * (-I * deriv γ s₂)) +
      (ρ₁ : ℂ) * (ν (γ s₁) - ν (γ s₂)) := by
    rw [hγ.normal_eq s₂]; push_cast; ring
  have hA := hγ.norm_sub_sub_le hK s₂ s₁
  have hB : max |s₁ - s₂| |ρ₁ - ρ₂| ≤
      ‖((s₁ - s₂ : ℝ) : ℂ) * deriv γ s₂ + ((ρ₁ - ρ₂ : ℝ) : ℂ) * (-I * deriv γ s₂)‖ := by
    have : ((s₁ - s₂ : ℝ) : ℂ) * deriv γ s₂ + ((ρ₁ - ρ₂ : ℝ) : ℂ) * (-I * deriv γ s₂) =
        deriv γ s₂ * (((s₁ - s₂ : ℝ) : ℂ) - ((ρ₁ - ρ₂ : ℝ) : ℂ) * I) := by ring
    rw [this, norm_mul, hγ.norm_deriv, one_mul]
    refine max_le ?_ ?_
    · simpa using Complex.abs_re_le_norm (((s₁ - s₂ : ℝ) : ℂ) - ((ρ₁ - ρ₂ : ℝ) : ℂ) * I)
    · simpa [abs_sub_comm ρ₂ ρ₁] using
        Complex.abs_im_le_norm (((s₁ - s₂ : ℝ) : ℂ) - ((ρ₁ - ρ₂ : ℝ) : ℂ) * I)
  have hC : ‖(ρ₁ : ℂ) * (ν (γ s₁) - ν (γ s₂))‖ ≤ |ρ₁| * (K * |s₁ - s₂|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [hγ.normal_eq, hγ.normal_eq, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hK _ _
  have h1 : K * (s₁ - s₂) ^ 2 = K * |s₁ - s₂| * |s₁ - s₂| := by
    rw [mul_assoc, ← sq, sq_abs]
  rw [e]
  have := norm_ge_of_add_three (γ s₁ - γ s₂ - ((s₁ - s₂ : ℝ) : ℂ) * deriv γ s₂)
    (((s₁ - s₂ : ℝ) : ℂ) * deriv γ s₂ + ((ρ₁ - ρ₂ : ℝ) : ℂ) * (-I * deriv γ s₂))
    ((ρ₁ : ℂ) * (ν (γ s₁) - ν (γ s₂)))
  nlinarith [h1]

/-- Shifting `s₂` by a multiple of `L` into the window `|s₁ - s₂'| ≤ L/2`. -/
theorem IsEdgeParam.exists_shift (hγ : IsEdgeParam S ν γ L) (s₁ s₂ : ℝ) :
    ∃ s₂' : ℝ, |s₁ - s₂'| ≤ L / 2 ∧ ∃ k : ℤ, s₂ = s₂' + k * L := by
  have hL := hγ.length_pos
  have hm := toIocMod_mem_Ioc hL (-L / 2) (s₂ - s₁)
  have hd := toIocMod_add_toIocDiv_zsmul hL (-L / 2) (s₂ - s₁)
  rw [zsmul_eq_mul] at hd
  refine ⟨s₁ + toIocMod hL (-L / 2) (s₂ - s₁), ?_, toIocDiv hL (-L / 2) (s₂ - s₁), by linarith⟩
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

/-- Injectivity of `Ψ` for nearby parameters, for the radius `r` of `exists_isTubeRadius`. -/
theorem IsEdgeParam.tube_injective_near (hγ : IsEdgeParam S ν γ L) {K c r : ℝ} (hK0 : 0 < K)
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) (hc : 0 < c)
    (hch : ∀ s s' : ℝ, |s - s'| ≤ L / 2 → c * |s - s'| ≤ ‖γ s - γ s'‖)
    (hr1 : r ≤ 1 / (4 * K)) (hr2 : 0 < r) (hr3 : r ≤ c * min (1 / (4 * K)) (L / 2) / 4)
    {s₁ s₂ ρ₁ ρ₂ : ℝ} (hρ₁ : |ρ₁| < r) (hρ₂ : |ρ₂| < r) (hs : |s₁ - s₂| ≤ L / 2)
    (heq : γ s₁ + (ρ₁ : ℂ) * ν (γ s₁) = γ s₂ + (ρ₂ : ℂ) * ν (γ s₂)) :
    ρ₁ = ρ₂ ∧ s₁ = s₂ := by
  have hL := hγ.length_pos
  set h₁ := min (1 / (4 * K)) (L / 2)
  have hh₁pos : 0 < h₁ := lt_min (by positivity) (by positivity)
  have hh₁K : h₁ ≤ 1 / (4 * K) := min_le_left _ _
  by_cases hfar : h₁ ≤ |s₁ - s₂|
  · exfalso
    have h1 : c * h₁ ≤ ‖γ s₁ - γ s₂‖ :=
      (mul_le_mul_of_nonneg_left hfar hc.le).trans (hch s₁ s₂ hs)
    have h2 : γ s₁ - γ s₂ = (ρ₂ : ℂ) * ν (γ s₂) - (ρ₁ : ℂ) * ν (γ s₁) := by
      linear_combination heq
    have h3 : ‖γ s₁ - γ s₂‖ ≤ |ρ₂| + |ρ₁| := by
      rw [h2]
      refine (_root_.norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hγ.norm_normal, hγ.norm_normal, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
    have : 0 < c * h₁ := mul_pos hc hh₁pos
    linarith
  · replace hfar := not_le.1 hfar
    have hK1 : K * h₁ ≤ 1 / 4 := by
      calc K * h₁ ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left hh₁K hK0.le
        _ = 1 / 4 := by field_simp
    have hKr : K * r ≤ 1 / 4 := by
      calc K * r ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left hr1 hK0.le
        _ = 1 / 4 := by field_simp
    have h := hγ.norm_tube_sub_ge hK s₁ s₂ ρ₁ ρ₂
    rw [heq, sub_self, norm_zero] at h
    have hh0 := abs_nonneg (s₁ - s₂)
    have hKh : K * |s₁ - s₂| * (|s₁ - s₂| + |ρ₁|) ≤ |s₁ - s₂| / 2 := by
      have : K * (|s₁ - s₂| + |ρ₁|) ≤ 1 / 2 := by nlinarith
      nlinarith
    have h0 : |s₁ - s₂| ≤ 0 := by
      have := le_max_left |s₁ - s₂| |ρ₁ - ρ₂|
      linarith
    have h00 : |ρ₁ - ρ₂| ≤ 0 := by
      have := le_max_right |s₁ - s₂| |ρ₁ - ρ₂|
      linarith
    exact ⟨by linarith [abs_nonpos_iff.1 h00], by linarith [abs_nonpos_iff.1 h0]⟩

/-- Tubular coordinates are injective on a thin tube (p. 6: "`h_n` is a diffeomorphism"). -/
theorem IsEdgeParam.exists_isTubeRadius (hγ : IsEdgeParam S ν γ L) :
    ∃ r : ℝ, IsTubeRadius S ν γ L r := by
  have hL := hγ.length_pos
  obtain ⟨K, hK0, -, hK⟩ := hγ.exists_deriv2_bound
  obtain ⟨c, hc, hch⟩ := hγ.exists_chord_ge
  obtain ⟨rs, hrs, hside⟩ := hγ.side
  set h₁ := min (1 / (4 * K)) (L / 2)
  have hh₁pos : 0 < h₁ := lt_min (by positivity) (by positivity)
  have hrpos : 0 < min rs (min (1 / (4 * K)) (c * h₁ / 4)) :=
    lt_min hrs (lt_min (by positivity) (div_pos (mul_pos hc hh₁pos) (by norm_num)))
  refine ⟨min rs (min (1 / (4 * K)) (c * h₁ / 4)), hrpos,
    fun s ρ hρ => hside s ρ (hρ.trans_le (min_le_left _ _)), ?_⟩
  intro s₁ s₂ ρ₁ ρ₂ hρ₁ hρ₂ heq
  obtain ⟨s₂', hs, k, rfl⟩ := hγ.exists_shift s₁ s₂
  have hγs : γ (s₂' + k * L) = γ s₂' := hγ.periodic.int_mul k s₂'
  rw [hγs] at heq
  obtain ⟨h1, h2⟩ := hγ.tube_injective_near hK0 hK hc hch
    ((min_le_right _ _).trans (min_le_left _ _)) hrpos
    ((min_le_right _ _).trans (min_le_right _ _)) hρ₁ hρ₂ hs heq
  exact ⟨h1, k, by rw [← h2]⟩

/-- Nearest point: every `z` is `γ s + ρ ν(γ s)` with `s ∈ [0, L)` and `|ρ| = dist(z, ∂S)`. -/
theorem IsEdgeParam.exists_coord (hγ : IsEdgeParam S ν γ L) (z : ℂ) :
    ∃ s ∈ Ico 0 L, ∃ ρ : ℝ, |ρ| = infDist z (frontier S) ∧ z = γ s + (ρ : ℂ) * ν (γ s) := by
  have hne : (frontier S).Nonempty := ⟨γ 0, hγ.range_eq ▸ mem_range_self 0⟩
  obtain ⟨y, hy, hdist⟩ := hγ.isCompact_frontier.exists_infDist_eq_dist hne z
  obtain ⟨s₀, hs₀, rfl⟩ : y ∈ γ '' Ico 0 L := hγ.image_Ico ▸ hy
  refine ⟨s₀, hs₀, ?_⟩
  have hmin : IsLocalMin (fun u => ‖z - γ u‖ ^ 2) s₀ := by
    refine IsMinOn.isLocalMin (s := univ) ?_ univ_mem
    intro u _
    have : dist z (γ s₀) ≤ dist z (γ u) :=
      hdist ▸ infDist_le_dist_of_mem (hγ.range_eq ▸ mem_range_self u)
    rw [dist_eq_norm, dist_eq_norm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hd : HasDerivAt (fun u => ‖z - γ u‖ ^ 2)
      (2 * inner ℝ (z - γ s₀) (-deriv γ s₀)) s₀ := by
    have := ((hasDerivAt_const s₀ z).sub (hγ.differentiable s₀).hasDerivAt).norm_sq
    simpa using this
  have h0 := hmin.hasDerivAt_eq_zero hd
  rw [Complex.inner] at h0
  have hre : (deriv γ s₀ * conj (z - γ s₀)).re = 0 := by
    simp only [neg_mul, Complex.neg_re] at h0
    linarith
  have hTT : deriv γ s₀ * conj (deriv γ s₀) = 1 := by
    rw [Complex.mul_conj', hγ.norm_deriv]; simp
  set c := deriv γ s₀ * conj (z - γ s₀) with hc
  have hcc : conj c = -c := Complex.ext (by simp [hre]) (by simp)
  have hcI : c = I * (c.im : ℂ) := Complex.ext (by simp [hre])
    (by simp)
  have hw : z - γ s₀ = (c.im : ℂ) * (-I * deriv γ s₀) := by
    have h1 : conj c = conj (deriv γ s₀) * (z - γ s₀) := by
      rw [hc, map_mul, Complex.conj_conj]
    have h2 : z - γ s₀ = conj c * deriv γ s₀ := by
      rw [h1, mul_assoc, mul_comm (z - γ s₀), ← mul_assoc, mul_comm _ (deriv γ s₀), hTT, one_mul]
    rw [h2, hcc]
    nth_rewrite 1 [hcI]
    ring
  refine ⟨c.im, ?_, ?_⟩
  · rw [hdist, dist_eq_norm, hw, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      hγ.norm_deriv, Complex.norm_real, Real.norm_eq_abs]
    simp
  · rw [hγ.normal_eq, ← hw]; ring

/-- Change of variables to tubular coordinates. -/
theorem lintegral_image_tubeMap (hγ : IsEdgeParam S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in tubeMap γ '' (Ico 0 L ×ℂ Ioo (-r) r), g z =
      ∫⁻ s in Ico 0 L, ∫⁻ ρ in Ioo (-r) r,
        ENNReal.ofReal |(tubeDeriv γ ⟨s, ρ⟩).det| * g (tubeMap γ ⟨s, ρ⟩) := by
  have hL := hγ.length_pos
  set D : Set ℂ := Ico 0 L ×ℂ Ioo (-r) r with hD
  have hDm : MeasurableSet D := (measurableSet_Ico.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)
  have hinj : InjOn (tubeMap γ) D := by
    intro x hx y hy hxy
    rw [hD, Complex.mem_reProdIm] at hx hy
    have h1 : tubeMap γ x = tubeMap γ y := hxy
    rw [← Complex.eta x, ← Complex.eta y] at h1
    simp only [tubeMap_mk hγ] at h1
    obtain ⟨him, k, hk⟩ := hr.2.2 _ _ _ _ (abs_lt.2 ⟨hx.2.1, hx.2.2⟩) (abs_lt.2 ⟨hy.2.1, hy.2.2⟩)
      h1
    have hk1 : (k : ℝ) * L < L := by linarith [hx.1.1, hy.1.2]
    have hk2 : -L < (k : ℝ) * L := by linarith [hx.1.2, hy.1.1]
    have hk3 : (k : ℝ) < 1 := by nlinarith
    have hk4 : (-1 : ℝ) < k := by nlinarith
    have hk0 : k = 0 := by
      have h5 : k < 1 := by exact_mod_cast hk3
      have h6 : -1 < k := by exact_mod_cast hk4
      omega
    subst hk0
    exact Complex.ext (by simpa using hk.symm) him
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hDm
    (fun x _ => (hasFDerivAt_tubeMap hγ x).hasFDerivWithinAt) hinj g]
  have hc : Measurable fun x : ℂ => ENNReal.ofReal |(tubeDeriv γ x).det| * g (tubeMap γ x) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.comp
      (continuous_det_tubeDeriv hγ)).measurable).mul (hg.comp (continuous_tubeMap hγ).measurable)
  rw [← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding]
  have hpre : measurableEquivRealProd.symm ⁻¹' D = Ico 0 L ×ˢ Ioo (-r) r := by
    ext p; simp [hD, Complex.mem_reProdIm]
  rw [hpre, Measure.volume_eq_prod]
  exact setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal
    |(tubeDeriv γ (measurableEquivRealProd.symm p)).det| *
    g (tubeMap γ (measurableEquivRealProd.symm p)))
    (hc.comp measurableEquivRealProd.symm.measurable).aemeasurable

/-- One-dimensional linear change of variables. -/
theorem lintegral_image_mul_left {c : ℝ} (hc : 0 < c) {I : Set ℝ} (hI : MeasurableSet I)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in (c * ·) '' I, f ρ = ENNReal.ofReal c * ∫⁻ ξ in I, f (c * ξ) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => c * x) (f' := fun _ => c) hI
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ hc.ne').injOn f, abs_of_pos hc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ## The tube `S^δ_{Q,n}` and the dilation `A_n(δ)` in tubular coordinates -/

theorem abs_div_mul_sqrt {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (ξ : ℝ) :
    |ξ / √(n * a)| * √(2 * n * a) = √2 * |ξ| := by
  have hb : 0 < √(n * a) := Real.sqrt_pos.2 (by positivity)
  have h : √(2 * n * a) = √2 * √(n * a) := by rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  rw [abs_div, abs_of_pos hb, h]
  field_simp

theorem edgePoint_eq (n : ℕ) (z₀ : ℂ) (ξ : ℝ) :
    edgePoint Q ν n z₀ ξ = z₀ + ((ξ / √(n * qLap Q z₀) : ℝ) : ℂ) * ν z₀ := by
  rw [edgePoint, mul_comm]

/-- `edgeTube` parametrised by arc length. -/
theorem edgeTube_eq (hγ : IsEdgeParam S ν γ L) (n : ℕ) (δ : ℝ) :
    edgeTube Q S ν n δ = {w | ∃ s t : ℝ, |t| < |δ| ∧
      w = γ s + ((t / √(2 * n * qLap Q (γ s)) : ℝ) : ℂ) * ν (γ s)} := by
  ext w
  constructor
  · rintro ⟨z, hz, t, ht, rfl⟩
    obtain ⟨s, rfl⟩ : z ∈ range γ := hγ.range_eq ▸ hz
    exact ⟨s, t, ht, by rw [mul_comm]⟩
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨γ s, hγ.range_eq ▸ mem_range_self s, t, ht, by rw [mul_comm]⟩

theorem edgeTube_mono {n : ℕ} {δ δ' : ℝ} (h : |δ| ≤ |δ'|) :
    edgeTube Q S ν n δ ⊆ edgeTube Q S ν n δ' := by
  rintro w ⟨z, hz, t, ht, rfl⟩
  exact ⟨z, hz, t, ht.trans_le h, rfl⟩

theorem measurableSet_edgeTube (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (δ : ℝ) :
    MeasurableSet (edgeTube Q S ν n δ) := by
  have hγ := hS.toIsEdgeParam
  set F : ℝ × ℝ → ℂ := fun p => γ p.1 +
    ((p.2 / √(2 * n * qLap Q (γ p.1)) : ℝ) : ℂ) * (-I * deriv γ p.1) with hF
  have hg := hγ.differentiable.continuous
  have hd := hγ.contDiff_deriv.continuous
  have hFc : Continuous F := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, div_zero]
      fun_prop
    · have : Continuous fun p : ℝ × ℝ => p.2 / √(2 * n * qLap Q (γ p.1)) :=
        continuous_snd.div (Real.continuous_sqrt.comp
          (continuous_const.mul (hS.continuous_qLap.comp continuous_fst)))
          (fun p => (Real.sqrt_pos.2 (by
            have := hS.qLap_pos (γ p.1) (hS.range_eq ▸ mem_range_self _)
            positivity)).ne')
      exact (hg.comp continuous_fst).add ((Complex.continuous_ofReal.comp this).mul
        (continuous_const.mul (hd.comp continuous_fst)))
  have hEq : edgeTube Q S ν n δ =
      ⋃ k : ℕ, F '' (Icc 0 L ×ˢ Icc (-|δ| + 1 / (k + 1)) (|δ| - 1 / (k + 1))) := by
    rw [edgeTube_eq hγ]
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_prod]
    constructor
    · rintro ⟨s, t, ht, rfl⟩
      obtain ⟨s₀, hs₀, k, rfl⟩ := hγ.exists_mem_Ico s
      have hper : γ (s₀ + k * L) = γ s₀ := hγ.periodic.int_mul k s₀
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
      refine ⟨j, (s₀, t), ⟨⟨hs₀.1, hs₀.2.le⟩, ?_, ?_⟩, ?_⟩
      · linarith [neg_abs_le t]
      · linarith [le_abs_self t]
      · simp only [hF, hper, hγ.normal_eq]
    · rintro ⟨k, ⟨s, t⟩, ⟨-, h1, h2⟩, rfl⟩
      refine ⟨s, t, ?_, by simp only [hF, hγ.normal_eq]⟩
      have : (0 : ℝ) < 1 / (k + 1) := by positivity
      rw [abs_lt]; constructor <;> linarith
  rw [hEq]
  exact MeasurableSet.iUnion fun k =>
    ((isCompact_Icc.prod isCompact_Icc).image hFc).measurableSet

theorem measurableSet_edgeDilation (hS : EdgeGeometry Q S ν γ L) (n : ℕ) (δ : ℝ) :
    MeasurableSet (edgeDilation Q S ν n δ) := by
  unfold edgeDilation
  split_ifs
  · exact hS.isClosed.measurableSet.union (measurableSet_edgeTube hS n δ)
  · exact hS.isClosed.measurableSet.diff (measurableSet_edgeTube hS n δ)

theorem sqrt_two_mul_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) : 0 < √(2 * n * a) :=
  Real.sqrt_pos.2 (by positivity)

/-- `|t / √(2 n a)| < |δ| / √(2 n a₀)` for `|t| < |δ|` and `a ≥ a₀ > 0`. -/
theorem abs_div_sqrt_lt {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) {n : ℕ} (hn : 0 < n) {t δ : ℝ}
    (ht : |t| < |δ|) : |t / √(2 * n * a)| < |δ| / √(2 * n * a₀) := by
  have h1 := sqrt_two_mul_pos ha₀ hn
  have h2 : √(2 * n * a₀) ≤ √(2 * n * a) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [abs_div, abs_of_pos (h1.trans_le h2)]
  calc |t| / √(2 * n * a) ≤ |t| / √(2 * n * a₀) :=
        div_le_div_of_nonneg_left (abs_nonneg _) h1 h2
    _ < |δ| / √(2 * n * a₀) := div_lt_div_of_pos_right ht h1

/-- Points of `S^δ_{Q,n}` are at distance `< |δ| / √(2 n a₀)` from `∂S`. -/
theorem infDist_lt_of_mem_edgeTube (hS : EdgeGeometry Q S ν γ L) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {δ : ℝ} {z : ℂ}
    (hz : z ∈ edgeTube Q S ν n δ) : infDist z (frontier S) < |δ| / √(2 * n * a₀) := by
  rw [edgeTube_eq hS.toIsEdgeParam] at hz
  obtain ⟨s, t, ht, rfl⟩ := hz
  refine (infDist_le_dist_of_mem (hS.range_eq ▸ mem_range_self s)).trans_lt ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hS.toIsEdgeParam.norm_normal, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_div_sqrt_lt ha₀ (ha s) hn ht

/-- Points at distance `< ε / √(n a₁)` from `∂S` lie in `S^{√2 ε}_{Q,n}`. -/
theorem mem_edgeTube_of_infDist_lt (hS : EdgeGeometry Q S ν γ L) {a₁ : ℝ}
    (ha : ∀ s, qLap Q (γ s) ≤ a₁) {n : ℕ} (hn : 0 < n) {ε : ℝ} {z : ℂ}
    (hz : infDist z (frontier S) < ε / √(n * a₁)) : z ∈ edgeTube Q S ν n (√2 * ε) := by
  have hγ := hS.toIsEdgeParam
  have ha₁ : 0 < a₁ := (hS.qLap_pos (γ 0) (hS.range_eq ▸ mem_range_self 0)).trans_le (ha 0)
  have hna : 0 < √(n * a₁) := Real.sqrt_pos.2 (by positivity)
  have hε : 0 < ε := by
    have := (infDist_nonneg).trans_lt hz
    exact (div_pos_iff_of_pos_right hna).1 this
  obtain ⟨s, -, ρ, hρ, rfl⟩ := hγ.exists_coord z
  have hs := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have hsq : 0 < √(2 * n * qLap Q (γ s)) := sqrt_two_mul_pos hs hn
  rw [edgeTube_eq hγ]
  refine ⟨s, ρ * √(2 * n * qLap Q (γ s)), ?_, by rw [mul_div_cancel_right₀ _ hsq.ne']⟩
  rw [abs_mul, abs_of_pos hsq, abs_of_pos (by positivity : 0 < √2 * ε), hρ]
  have h1 : √(2 * n * qLap Q (γ s)) ≤ √2 * √(n * a₁) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [ha s, (Nat.cast_pos.2 hn : (0 : ℝ) < n)])
  calc infDist (γ s + ↑ρ * ν (γ s)) (frontier S) * √(2 * n * qLap Q (γ s))
      ≤ infDist (γ s + ↑ρ * ν (γ s)) (frontier S) * (√2 * √(n * a₁)) :=
        mul_le_mul_of_nonneg_left h1 infDist_nonneg
    _ < ε / √(n * a₁) * (√2 * √(n * a₁)) :=
        mul_lt_mul_of_pos_right hz (by positivity)
    _ = √2 * ε := by field_simp

/-- Membership in `S^δ_{Q,n}` in tubular coordinates. -/
theorem mem_edgeTube_iff (hS : EdgeGeometry Q S ν γ L) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : |δ| / √(2 * n * a₀) ≤ r) {s ρ : ℝ} (hρ : |ρ| < r) :
    γ s + (ρ : ℂ) * ν (γ s) ∈ edgeTube Q S ν n δ ↔ |ρ| * √(2 * n * qLap Q (γ s)) < |δ| := by
  have hγ := hS.toIsEdgeParam
  have hs := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have hsq := sqrt_two_mul_pos hs hn
  rw [edgeTube_eq hγ]
  constructor
  · rintro ⟨s', t, ht, heq⟩
    have hρ' : |t / √(2 * n * qLap Q (γ s'))| < r :=
      (abs_div_sqrt_lt ha₀ (ha s') hn ht).trans_le hδ
    obtain ⟨h1, k, h2⟩ := hr.2.2 s s' ρ _ hρ hρ' heq
    have hper : qLap Q (γ s') = qLap Q (γ s) := by
      rw [h2]; exact hS.periodic_qLap.int_mul k s
    rw [h1, hper, abs_div, abs_of_pos hsq, div_mul_cancel₀ _ hsq.ne']
    exact ht
  · intro h
    refine ⟨s, ρ * √(2 * n * qLap Q (γ s)), ?_, by rw [mul_div_cancel_right₀ _ hsq.ne']⟩
    rwa [abs_mul, abs_of_pos hsq]

/-- Membership in `A_n(δ)` in the coordinates `ξ` of Lemma 1.3: `ξ < δ/√2` inside,
`ξ > δ/√2` outside (the value `ξ = δ/√2` is a null set). -/
theorem edgePoint_mem_edgeDilation (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ : |δ| / √(2 * n * a₀) ≤ r) {s ξ : ℝ}
    (hξ : |ξ| / √(n * qLap Q (γ s)) < r) :
    (ξ < δ / √2 → edgePoint Q ν n (γ s) ξ ∈ edgeDilation Q S ν n δ) ∧
      (δ / √2 < ξ → edgePoint Q ν n (γ s) ξ ∉ edgeDilation Q S ν n δ) := by
  have hs := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  have hb : 0 < √(n * qLap Q (γ s)) := Real.sqrt_pos.2 (by positivity)
  have hρ : |ξ / √(n * qLap Q (γ s))| < r := by rwa [abs_div, abs_of_pos hb]
  have hpt := edgePoint_eq (Q := Q) (ν := ν) n (γ s) ξ
  have hmemS : edgePoint Q ν n (γ s) ξ ∈ S ↔ ξ ≤ 0 := by
    rw [hpt, hr.2.1 s _ hρ, div_le_iff₀ hb, zero_mul]
  have hmemT : edgePoint Q ν n (γ s) ξ ∈ edgeTube Q S ν n δ ↔ √2 * |ξ| < |δ| := by
    rw [hpt, mem_edgeTube_iff hS hr ha₀ ha hn hδ hρ, abs_div_mul_sqrt hs hn]
  have h2 : 0 < √2 := by positivity
  unfold edgeDilation
  split_ifs with h0
  · rw [abs_of_nonneg h0] at hmemT
    constructor
    · intro h
      have h' : ξ * √2 < δ := (lt_div_iff₀ h2).1 h
      by_cases hξ : ξ ≤ 0
      · exact Or.inl (hmemS.2 hξ)
      · right
        rw [hmemT, abs_of_pos (not_le.1 hξ)]
        linarith
    · intro h hmem
      have h' : δ < ξ * √2 := (div_lt_iff₀ h2).1 h
      rcases hmem with hm | hm
      · have := hmemS.1 hm
        nlinarith
      · have h3 := hmemT.1 hm
        have hξ : 0 < ξ := by
          by_contra hneg
          nlinarith [not_lt.1 hneg]
        rw [abs_of_pos hξ] at h3
        linarith
  · have h0' := not_le.1 h0
    rw [abs_of_neg h0'] at hmemT
    constructor
    · intro h
      have h' : ξ * √2 < δ := (lt_div_iff₀ h2).1 h
      have hξ : ξ ≤ 0 := by nlinarith
      refine ⟨hmemS.2 hξ, fun hT => ?_⟩
      have h3 := hmemT.1 hT
      rw [abs_of_nonpos hξ] at h3
      linarith
    · intro h hmem
      have h' : δ < ξ * √2 := (div_lt_iff₀ h2).1 h
      by_cases hξ : ξ ≤ 0
      · refine hmem.2 (hmemT.2 ?_)
        rw [abs_of_nonpos hξ]
        linarith
      · exact hξ (hmemS.1 hmem.1) |>.elim

/-- `|√2 ε| / √(2 n a) = ε / √(n a)` for `ε > 0`. -/
theorem abs_sqrt_two_mul_div {ε a : ℝ} (hε : 0 < ε) {n : ℕ} :
    |√2 * ε| / √(2 * n * a) = ε / √(n * a) := by
  have h : √(2 * n * a) = √2 * √(n * a) := by rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  rw [h, abs_of_pos (by positivity), mul_div_mul_left _ _ (by positivity)]

/-- `N = S^{√2 ε}_{Q,n} ⊆ Ψ(Ico 0 L × (-r, r))`. -/
theorem edgeTube_subset_image_tubeMap (hS : EdgeGeometry Q S ν γ L) {r : ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε / √(n * a₀) ≤ r) :
    edgeTube Q S ν n (√2 * ε) ⊆ tubeMap γ '' (Ico 0 L ×ℂ Ioo (-r) r) := by
  have hγ := hS.toIsEdgeParam
  intro w hw
  rw [edgeTube_eq hγ] at hw
  obtain ⟨s, t, ht, rfl⟩ := hw
  obtain ⟨s₀, hs₀, k, rfl⟩ := hγ.exists_mem_Ico s
  have hper : γ (s₀ + k * L) = γ s₀ := hγ.periodic.int_mul k s₀
  have hρ := abs_div_sqrt_lt ha₀ (ha (s₀ + k * L)) hn ht
  rw [abs_sqrt_two_mul_div hε, abs_lt] at hρ
  refine ⟨⟨s₀, t / √(2 * n * qLap Q (γ (s₀ + k * L)))⟩, ?_, ?_⟩
  · rw [Complex.mem_reProdIm]
    exact ⟨hs₀, by linarith [hρ.1], by linarith [hρ.2]⟩
  · rw [tubeMap_mk hγ, hper]

/-- Steps 4-6 of `lintegral_inter_edgeTube` for a fixed `s`. -/
theorem lintegral_Ioo_tube_eq (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hεr : ε / √(n * a₀) ≤ r) {B : Set ℂ}
    {I : Set ℝ} (hI : MeasurableSet I) (hIε : I ⊆ Ioo (-ε) ε) {c : ℝ}
    (hBI : ∀ s ξ, ξ ∈ Ioo (-ε) ε → ξ ≠ c → (edgePoint Q ν n (γ s) ξ ∈ B ↔ ξ ∈ I))
    {G : ℂ → ℝ≥0∞} (s : ℝ) :
    ∫⁻ ρ in Ioo (-r) r, ENNReal.ofReal |(tubeDeriv γ ⟨s, ρ⟩).det| *
        (B ∩ edgeTube Q S ν n (√2 * ε)).indicator G (tubeMap γ ⟨s, ρ⟩) =
      ENNReal.ofReal (1 / √(n * qLap Q (γ s))) * ∫⁻ ξ in I,
        ENNReal.ofReal |(tubeDeriv γ ⟨s, ξ / √(n * qLap Q (γ s))⟩).det| *
          G (edgePoint Q ν n (γ s) ξ) := by
  have hγ := hS.toIsEdgeParam
  have hs := hS.qLap_pos (γ s) (hS.range_eq ▸ mem_range_self s)
  set b := √(n * qLap Q (γ s)) with hbdef
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb₀ : √(n * a₀) ≤ b := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ha s) (by positivity))
  have hbε : ε / b ≤ r :=
    (div_le_div_of_nonneg_left hε.le (Real.sqrt_pos.2 (by positivity)) hb₀).trans hεr
  set J : Set ℝ := (b⁻¹ * ·) '' Ioo (-ε) ε
  have hJeq : J = Ioo (b⁻¹ * -ε) (b⁻¹ * ε) := image_mul_left_Ioo (inv_pos.2 hb) _ _
  have hJsub : J ⊆ Ioo (-r) r := by
    rw [hJeq]
    intro ρ hρ
    have h1 : b⁻¹ * ε = ε / b := by rw [inv_mul_eq_div]
    rw [mul_neg, h1] at hρ
    exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hδ : |√2 * ε| / √(2 * n * a₀) ≤ r := by rw [abs_sqrt_two_mul_div hε]; exact hεr
  have hmemN : ∀ ρ ∈ Ioo (-r) r,
      tubeMap γ ⟨s, ρ⟩ ∈ edgeTube Q S ν n (√2 * ε) ↔ ρ ∈ J := by
    intro ρ hρ
    rw [tubeMap_mk hγ, mem_edgeTube_iff hS hr ha₀ ha hn hδ (abs_lt.2 hρ), hJeq,
      abs_of_pos (by positivity : 0 < √2 * ε)]
    have h2 : √(2 * n * qLap Q (γ s)) = √2 * b := by
      rw [hbdef, mul_assoc, Real.sqrt_mul (by norm_num)]
    have h3 : |ρ| * (√2 * b) < √2 * ε ↔ |ρ| < ε / b := by
      rw [lt_div_iff₀ hb, show |ρ| * (√2 * b) = √2 * (|ρ| * b) by ring]
      exact mul_lt_mul_iff_right₀ (by positivity)
    rw [h2, h3, abs_lt, mul_neg, inv_mul_eq_div]
    rfl
  have hind : ∀ x, x ∈ edgeTube Q S ν n (√2 * ε) →
      (B ∩ edgeTube Q S ν n (√2 * ε)).indicator G x = B.indicator G x := fun x hx => by
    by_cases hB : x ∈ B <;> simp [Set.indicator, hB, hx]
  have hind' : ∀ x, x ∉ edgeTube Q S ν n (√2 * ε) →
      (B ∩ edgeTube Q S ν n (√2 * ε)).indicator G x = 0 := fun x hx => by
    simp [Set.indicator, hx]
  set F : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal |(tubeDeriv γ ⟨s, ρ⟩).det| *
    B.indicator G (tubeMap γ ⟨s, ρ⟩) with hF
  have hJm : MeasurableSet J := by rw [hJeq]; exact measurableSet_Ioo
  have hstep1 : ∫⁻ ρ in Ioo (-r) r, ENNReal.ofReal |(tubeDeriv γ ⟨s, ρ⟩).det| *
      (B ∩ edgeTube Q S ν n (√2 * ε)).indicator G (tubeMap γ ⟨s, ρ⟩) = ∫⁻ ρ in J, F ρ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hJm]
    refine lintegral_congr fun ρ => ?_
    by_cases hρJ : ρ ∈ J
    · have hρ := hJsub hρJ
      rw [indicator_of_mem hρ, indicator_of_mem hρJ, hind _ ((hmemN ρ hρ).2 hρJ)]
    · by_cases hρ : ρ ∈ Ioo (-r) r
      · rw [indicator_of_mem hρ, indicator_of_notMem hρJ,
          hind' _ (fun h => hρJ ((hmemN ρ hρ).1 h)), mul_zero]
      · rw [indicator_of_notMem hρ, indicator_of_notMem hρJ]
  rw [hstep1, lintegral_image_mul_left (inv_pos.2 hb) measurableSet_Ioo F, one_div]
  congr 1
  have hFeq : ∀ ξ, F (b⁻¹ * ξ) = ENNReal.ofReal |(tubeDeriv γ ⟨s, ξ / b⟩).det| *
      B.indicator G (edgePoint Q ν n (γ s) ξ) := fun ξ => by
    simp only [hF]
    rw [tubeMap_mk hγ, inv_mul_eq_div, edgePoint_eq]
  simp only [hFeq]
  have hae : ∀ᵐ ξ ∂(volume.restrict (Ioo (-ε) ε)),
      ENNReal.ofReal |(tubeDeriv γ ⟨s, ξ / b⟩).det| * B.indicator G (edgePoint Q ν n (γ s) ξ) =
        I.indicator (fun ξ => ENNReal.ofReal |(tubeDeriv γ ⟨s, ξ / b⟩).det| *
          G (edgePoint Q ν n (γ s) ξ)) ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae ((Set.countable_singleton c).ae_notMem volume)] with ξ hξ hξc
    have := hBI s ξ hξ hξc
    by_cases hI' : ξ ∈ I
    · rw [indicator_of_mem hI', indicator_of_mem (this.2 hI')]
    · rw [indicator_of_notMem hI', indicator_of_notMem (fun h => hI' (this.1 h)), mul_zero]
  rw [lintegral_congr_ae hae, lintegral_indicator hI, Measure.restrict_restrict_of_subset hIε]

/-- **Integrals over the near-edge region in the coordinates `(s, ξ)`.** If `B` is described by
`ξ ∈ I` in the coordinates `ξ` of Lemma 1.3 (up to the point `ξ = c`), then
`∫_{B ∩ S^{√2 ε}_{Q,n}} G = ∫_0^L ∫_I (n ΔQ(γ s))^{-1/2} |det DΨ| G(z₀ + n⃗ ξ/√(nΔQ)) dξ ds`. -/
theorem lintegral_inter_edgeTube (hS : EdgeGeometry Q S ν γ L) {r : ℝ}
    (hr : IsTubeRadius S ν γ L r) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hεr : ε / √(n * a₀) ≤ r) {B : Set ℂ}
    (hB : MeasurableSet B) {I : Set ℝ} (hI : MeasurableSet I) (hIε : I ⊆ Ioo (-ε) ε) {c : ℝ}
    (hBI : ∀ s ξ, ξ ∈ Ioo (-ε) ε → ξ ≠ c → (edgePoint Q ν n (γ s) ξ ∈ B ↔ ξ ∈ I))
    {G : ℂ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z in B ∩ edgeTube Q S ν n (√2 * ε), G z =
      ∫⁻ s in Ico 0 L, ∫⁻ ξ in I,
        ENNReal.ofReal (1 / √(n * qLap Q (γ s))) *
          ENNReal.ofReal |(tubeDeriv γ ⟨s, ξ / √(n * qLap Q (γ s))⟩).det| *
            G (edgePoint Q ν n (γ s) ξ) := by
  have hγ := hS.toIsEdgeParam
  have hNm := measurableSet_edgeTube hS n (√2 * ε)
  have hBN := hB.inter hNm
  have hsub := edgeTube_subset_image_tubeMap hS (r := r) ha₀ ha hn hε hεr
  have h1 : ∫⁻ z in B ∩ edgeTube Q S ν n (√2 * ε), G z =
      ∫⁻ z in tubeMap γ '' (Ico 0 L ×ℂ Ioo (-r) r),
        (B ∩ edgeTube Q S ν n (√2 * ε)).indicator G z := by
    rw [lintegral_indicator hBN, Measure.restrict_restrict_of_subset
      ((inter_subset_right).trans hsub)]
  rw [h1, lintegral_image_tubeMap hγ hr (hG.indicator hBN)]
  refine lintegral_congr fun s => ?_
  rw [lintegral_Ioo_tube_eq hS hr ha₀ ha hn hε hεr hI hIε hBI s,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [mul_assoc]

end CS
