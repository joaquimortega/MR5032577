/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Curve
import CountingStatistics.EdgeTheorem.Profile

/-!
# The corrected Lemma 1.4 with the Szegő kernel (optional bridge)

`blueprint/M12_EdgeTheorem.md` §8. The corrected Lemma 1.4 of the paper (p. 9; NOTEBOOK N-07)
bounds `n^{-1/2} |𝒦_n(z, w)|` by `C_Q |𝒮(z, w)| (e^{-q(0)} + ∫_0^∞ t e^{-q})`, with the Szegő
kernel `𝒮(z, w) = (2π)⁻¹ √φ'(z) conj √φ'(w) / (φ(z) conj φ(w) - 1)` evaluated at the points
`z, w` off the boundary (`φ` continued analytically across `∂S`). `EdgeSzegoBound` states it
literally (for real `ξ, η`, and away from the singular set `φ(z) conj φ(w) = 1`, where Lean's
`x / 0 = 0` would make it false). The "second fact" of the proof of Lemma 6.3 (p. 33),
`|φ(z) conj φ(w) - 1| ≳ |φ(z₀) conj φ(w₀) - 1|` when the latter is `≥ A √(log n / n)`, turns it
into the base-point form `EdgeOffDiagonalBound` used by `theorem12_corrected`
(`edgeOffDiagonalBound_of_szego`); it needs `φ` holomorphic on a neighbourhood of `∂S`.
(`szegoNorm` and `EdgeSzegoBound` are statement-level definitions, in `Defs.lean`.)
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- `φ'(γ s) ν(γ s) = τ'(s) φ(γ s)`: the outward normal is mapped to the outward radial
direction (used in the second fact, p. 33). -/
theorem IsBoundaryAngle.deriv_mul_normal (hφ : IsBoundaryAngle φ γ L τ)
    (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    deriv φ (γ s) * ν (γ s) = ((deriv τ s : ℝ) : ℂ) * φ (γ s) := by
  have h := hφ.deriv_comp_eq hγ s
  rw [hγ.normal_eq]
  calc deriv φ (γ s) * (-I * deriv γ s) = -I * (deriv φ (γ s) * deriv γ s) := by ring
    _ = _ := by rw [h]; linear_combination (-((deriv τ s : ℝ) : ℂ) * φ (γ s)) * Complex.I_mul_I

/-- Taylor bound for `φ` near `∂S`: `|φ(z₀ + h) - φ(z₀) - φ'(z₀) h| ≤ C |h|²` and `|φ'| ≤ C` for
`z₀ ∈ ∂S`, `|h| ≤ r`. -/
theorem exists_taylor_bound_of_differentiableOn (hγ : IsEdgeParam S ν γ L) {V : Set ℂ}
    (hV : IsOpen V) (hSV : frontier S ⊆ V) (hφV : DifferentiableOn ℂ φ V) :
    ∃ r C : ℝ, 0 < r ∧ ∀ z₀ ∈ frontier S, ∀ h : ℂ, ‖h‖ ≤ r →
      ‖φ (z₀ + h) - φ z₀ - deriv φ z₀ * h‖ ≤ C * ‖h‖ ^ 2 ∧ ‖deriv φ (z₀ + h)‖ ≤ C := by
  obtain ⟨δ, hδ, hsub⟩ := hγ.isCompact_frontier.exists_cthickening_subset_open hV hSV
  have hW : IsCompact (cthickening δ (frontier S)) := hγ.isCompact_frontier.cthickening
  have hd1 : DifferentiableOn ℂ (deriv φ) V := hφV.deriv hV
  have hd2 : DifferentiableOn ℂ (deriv (deriv φ)) V := hd1.deriv hV
  obtain ⟨C₁, hC₁⟩ := hW.exists_bound_of_continuousOn
    ((hd1.continuousOn).mono hsub)
  obtain ⟨C₂, hC₂⟩ := hW.exists_bound_of_continuousOn
    ((hd2.continuousOn).mono hsub)
  have hC₂0 : 0 ≤ C₂ := by
    obtain ⟨z, hz⟩ : (frontier S).Nonempty := ⟨γ 0, hγ.range_eq ▸ mem_range_self 0⟩
    exact (norm_nonneg _).trans (hC₂ z (self_subset_cthickening _ hz))
  refine ⟨δ, max C₁ C₂, hδ, fun z₀ hz₀ h hh => ?_⟩
  have hball : closedBall z₀ δ ⊆ cthickening δ (frontier S) :=
    closedBall_subset_cthickening hz₀ δ
  have hdiff : ∀ z ∈ closedBall z₀ δ, DifferentiableAt ℂ φ z := fun z hz =>
    (hφV.differentiableAt (hV.mem_nhds (hsub (hball hz))))
  have hA : ∀ z ∈ closedBall z₀ δ, ‖deriv φ z - deriv φ z₀‖ ≤ C₂ * ‖z - z₀‖ := fun z hz =>
    convex_closedBall z₀ δ |>.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hd1.differentiableAt (hV.mem_nhds (hsub (hball hw)))))
      (fun w hw => hC₂ w (hball hw)) (mem_closedBall_self hδ.le) hz
  have hhB : z₀ + h ∈ closedBall z₀ δ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh
  refine ⟨?_, (hC₁ _ (hball hhB)).trans (le_max_left _ _)⟩
  set g : ℂ → ℂ := fun z => φ z - deriv φ z₀ * z with hg
  have hgd : ∀ z ∈ closedBall z₀ ‖h‖, HasDerivAt g (deriv φ z - deriv φ z₀) z := fun z hz => by
    have hz' : z ∈ closedBall z₀ δ := closedBall_subset_closedBall hh hz
    have := (hdiff z hz').hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv φ z₀))
    convert this using 1
    · funext y; simp [hg]
    · simp
  have hmv := convex_closedBall z₀ ‖h‖ |>.norm_image_sub_le_of_norm_deriv_le (f := g)
    (C := C₂ * ‖h‖) (fun z hz => (hgd z hz).differentiableAt)
    (fun z hz => by
      rw [(hgd z hz).deriv]
      refine (hA z (closedBall_subset_closedBall hh hz)).trans ?_
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hC₂0)
    (mem_closedBall_self (norm_nonneg h)) (y := z₀ + h) (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have e : g (z₀ + h) - g z₀ = φ (z₀ + h) - φ z₀ - deriv φ z₀ * h := by
    simp only [hg]; ring
  rw [e, add_sub_cancel_left] at hmv
  calc _ ≤ C₂ * ‖h‖ * ‖h‖ := hmv
    _ ≤ max C₁ C₂ * ‖h‖ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (norm_nonneg _)) (norm_nonneg _)

/-- First-order expansion of `φ` at `edgePoint`: `φ(z₀ + ν ρ) = φ(z₀)(1 + τ'(s) ρ) + O(ρ²)`. -/
theorem phi_edgePoint_expansion (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    {r C : ℝ} (hT : ∀ z₀ ∈ frontier S, ∀ h : ℂ, ‖h‖ ≤ r →
      ‖φ (z₀ + h) - φ z₀ - deriv φ z₀ * h‖ ≤ C * ‖h‖ ^ 2 ∧ ‖deriv φ (z₀ + h)‖ ≤ C)
    (n : ℕ) (s ξ : ℝ) (hρ : |ξ / √(n * qLap Q (γ s))| ≤ r) :
    ‖φ (edgePoint Q ν n (γ s) ξ) -
        φ (γ s) * (1 + ((deriv τ s : ℝ) : ℂ) * ((ξ / √(n * qLap Q (γ s)) : ℝ) : ℂ))‖ ≤
      C * (ξ / √(n * qLap Q (γ s))) ^ 2 := by
  have hγ := hS.toIsEdgeParam
  set ρ := ξ / √(n * qLap Q (γ s)) with hρdef
  have hn : ‖((ρ : ℝ) : ℂ) * ν (γ s)‖ = |ρ| := by
    rw [norm_mul, hγ.norm_normal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := (hT (γ s) (hS.range_eq ▸ mem_range_self s) (((ρ : ℝ) : ℂ) * ν (γ s))
    (hn ▸ hρ)).1
  rw [hn, sq_abs] at h
  have hmul := hφ.deriv_mul_normal hγ s
  have e : φ (γ s + ((ρ : ℝ) : ℂ) * ν (γ s)) - φ (γ s) *
      (1 + ((deriv τ s : ℝ) : ℂ) * (ρ : ℂ)) =
      φ (γ s + ((ρ : ℝ) : ℂ) * ν (γ s)) - φ (γ s) -
        deriv φ (γ s) * (((ρ : ℝ) : ℂ) * ν (γ s)) := by
    have : deriv φ (γ s) * (((ρ : ℝ) : ℂ) * ν (γ s)) =
        ((ρ : ℝ) : ℂ) * (((deriv τ s : ℝ) : ℂ) * φ (γ s)) := by
      rw [← hmul]; ring
    rw [this]; ring
  have hpt : edgePoint Q ν n (γ s) ξ = γ s + ((ρ : ℝ) : ℂ) * ν (γ s) := by
    rw [edgePoint, hρdef, mul_comm]
  rw [hpt, e]
  exact h

/-- `|u t - 1| ≥ √t |u - 1|` for `|u| = 1`, `t ≥ 0`. -/
theorem norm_mul_ofReal_sub_one_ge {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    √t * ‖u - 1‖ ≤ ‖u * t - 1‖ := by
  have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := hu
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at this
    nlinarith
  have h2 : ‖u * t - 1‖ ^ 2 = (t - 1) ^ 2 + t * ‖u - 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    nlinarith [h1]
  have h3 : (√t * ‖u - 1‖) ^ 2 = t * ‖u - 1‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht]
  rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (two_ne_zero)]
  nlinarith [sq_nonneg (t - 1)]

/-- The algebraic core of the "second fact": if `P = φ₁ t₁ + Rz`, `Q = φ₂ t₂ + Rw` with unimodular
`φ₁, φ₂`, real `t_i ∈ [1/2, 3/2]` and small remainders, then
`‖P conj Q - 1‖ ≥ ‖φ₁ conj φ₂ - 1‖/2 - (3C + C²) ϱ²`. -/
theorem conj_sub_one_ge_aux {φ₁ φ₂ P Q Rz Rw : ℂ} (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    {t₁ t₂ ϱ C : ℝ} (ht₁ : 1 / 2 ≤ t₁) (ht₁' : t₁ ≤ 3 / 2) (ht₂ : 1 / 2 ≤ t₂)
    (ht₂' : t₂ ≤ 3 / 2) (hP : P = φ₁ * t₁ + Rz) (hQ : Q = φ₂ * t₂ + Rw)
    (hRz : ‖Rz‖ ≤ C * ϱ ^ 2) (hRw : ‖Rw‖ ≤ C * ϱ ^ 2) (hϱ0 : 0 ≤ ϱ) (hϱ : ϱ ≤ 1)
    (hC : 0 ≤ C) :
    ‖φ₁ * conj φ₂ - 1‖ / 2 - (3 * C + C ^ 2) * ϱ ^ 2 ≤ ‖P * conj Q - 1‖ := by
  have hu : ‖φ₁ * conj φ₂‖ = 1 := by rw [norm_mul, Complex.norm_conj, hφ₁, hφ₂, one_mul]
  have ht : 0 ≤ t₁ * t₂ := by nlinarith
  have hsq : (1 / 2 : ℝ) ≤ √(t₁ * t₂) := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 := norm_mul_ofReal_sub_one_ge hu ht
  have hE : P * conj Q = φ₁ * conj φ₂ * ((t₁ * t₂ : ℝ) : ℂ) + (φ₁ * t₁ * conj Rw +
      Rz * conj φ₂ * t₂ + Rz * conj Rw) := by
    rw [hP, hQ]; simp only [map_add, map_mul, Complex.conj_ofReal]; push_cast; ring
  have hEn : ‖φ₁ * t₁ * conj Rw + Rz * conj φ₂ * t₂ + Rz * conj Rw‖ ≤ (3 * C + C ^ 2) * ϱ ^ 2 := by
    have a1 : ‖φ₁ * (t₁ : ℂ) * conj Rw‖ ≤ 3 / 2 * (C * ϱ ^ 2) := by
      rw [norm_mul, norm_mul, hφ₁, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj, abs_of_nonneg (by linarith)]
      exact mul_le_mul ht₁' hRw (norm_nonneg _) (by norm_num)
    have a2 : ‖Rz * conj φ₂ * (t₂ : ℂ)‖ ≤ 3 / 2 * (C * ϱ ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, hφ₂, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_comm]
      exact mul_le_mul ht₂' hRz (norm_nonneg _) (by norm_num)
    have a3 : ‖Rz * conj Rw‖ ≤ C ^ 2 * ϱ ^ 2 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖Rz‖ * ‖Rw‖ ≤ (C * ϱ ^ 2) * (C * ϱ ^ 2) :=
            mul_le_mul hRz hRw (norm_nonneg _) (by positivity)
        _ = C ^ 2 * ϱ ^ 2 * ϱ ^ 2 := by ring
        _ ≤ C ^ 2 * ϱ ^ 2 * 1 := by
            have : ϱ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ϱ]
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
    calc _ ≤ ‖φ₁ * (t₁ : ℂ) * conj Rw + Rz * conj φ₂ * (t₂ : ℂ)‖ + ‖Rz * conj Rw‖ := norm_add_le _ _
      _ ≤ (‖φ₁ * (t₁ : ℂ) * conj Rw‖ + ‖Rz * conj φ₂ * (t₂ : ℂ)‖) + ‖Rz * conj Rw‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ _ := by nlinarith
  have h2 : ‖φ₁ * conj φ₂ * ((t₁ * t₂ : ℝ) : ℂ) - 1‖ ≤
      ‖P * conj Q - 1‖ + ‖φ₁ * t₁ * conj Rw + Rz * conj φ₂ * t₂ + Rz * conj Rw‖ := by
    have : φ₁ * conj φ₂ * ((t₁ * t₂ : ℝ) : ℂ) - 1 = (P * conj Q - 1) -
        (φ₁ * t₁ * conj Rw + Rz * conj φ₂ * t₂ + Rz * conj Rw) := by rw [hE]; ring
    rw [this]
    exact norm_sub_le _ _
  have h3 : ‖φ₁ * conj φ₂ - 1‖ / 2 ≤ √(t₁ * t₂) * ‖φ₁ * conj φ₂ - 1‖ := by
    nlinarith [norm_nonneg (φ₁ * conj φ₂ - 1)]
  linarith

/-- Numerical thresholds for the "second fact" (`ϱ_n = |B| √(log n/n)/√a₀ → 0`). -/
theorem exists_small_params {r Mτ C' A a₀ : ℝ} (hr : 0 < r) (hMτ : 0 < Mτ) (hC' : 0 ≤ C')
    (hA : 0 < A) (ha₀ : 0 < a₀) (B : ℝ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      |B| * √(Real.log n / n) / √a₀ ≤ r ∧ |B| * √(Real.log n / n) / √a₀ ≤ 1 ∧
        Mτ * (|B| * √(Real.log n / n) / √a₀) ≤ 1 / 2 ∧
        C' * (|B| * √(Real.log n / n) / √a₀) ^ 2 ≤ A * √(Real.log n / n) / 4 := by
  have hϑ0 : 0 < √a₀ := Real.sqrt_pos.2 ha₀
  have hϑ2 : √a₀ ^ 2 = a₀ := Real.sq_sqrt ha₀.le
  have hB0 := abs_nonneg B
  have hc₁0 : 0 < min (min (r * √a₀ / (|B| + 1)) (√a₀ / (|B| + 1)))
      (min (√a₀ / (2 * (Mτ + 1) * (|B| + 1))) (A * a₀ / (4 * (C' + 1) * (|B| ^ 2 + 1)))) := by
    positivity
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (tendsto_sqrt_log_div.eventually_lt_const hc₁0)
  refine ⟨max n₁ 2, le_max_right _ _, fun n hn => ?_⟩
  have hκc := hn₁ n ((le_max_left _ _).trans hn)
  have hκ0 : 0 ≤ √(Real.log n / n) := Real.sqrt_nonneg _
  generalize √(Real.log n / n) = κ at hκc hκ0 ⊢
  have k1 : (|B| + 1) * κ ≤ r * √a₀ := by
    have := hκc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have k2 : (|B| + 1) * κ ≤ √a₀ := by
    have := hκc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have k3 : 2 * (Mτ + 1) * (|B| + 1) * κ ≤ √a₀ := by
    have := hκc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have k4 : 4 * (C' + 1) * (|B| ^ 2 + 1) * κ ≤ A * a₀ := by
    have := hκc.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hϑ0]; nlinarith
  · rw [div_le_iff₀ hϑ0]; nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ hϑ0]
    nlinarith [mul_nonneg hκ0 hB0]
  · rw [div_pow, mul_pow, hϑ2, ← mul_div_assoc, div_le_iff₀ ha₀]
    have : C' * |B| ^ 2 ≤ (C' + 1) * (|B| ^ 2 + 1) := by nlinarith [sq_nonneg |B|]
    nlinarith [mul_nonneg hκ0 hκ0, mul_le_mul_of_nonneg_right this (mul_nonneg hκ0 hκ0)]

/-- `|ξ/√(nΔQ(γ s))| ≤ |B| √(log n/n)/√a₀` for `|ξ| ≤ B √(log n)`. -/
theorem abs_div_sqrt_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) {B x : ℝ}
    (hx : |x| ≤ B * √(Real.log n)) :
    |x / √(n * qLap Q (γ t))| ≤ |B| * √(Real.log n / n) / √a₀ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hq := ha t
  have hb0 : 0 < √(n * a₀) := Real.sqrt_pos.2 (by positivity)
  have hb : √(n * a₀) ≤ √(n * qLap Q (γ t)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq hnR.le)
  have hsn : √(n * a₀) = √n * √a₀ := Real.sqrt_mul hnR.le _
  rw [abs_div, abs_of_pos (hb0.trans_le hb)]
  calc |x| / √(n * qLap Q (γ t)) ≤ |x| / √(n * a₀) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hb0 hb
    _ ≤ (|B| * √(Real.log n)) / (√n * √a₀) := by
        rw [hsn]
        refine div_le_div_of_nonneg_right (hx.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_div hlog.le]; field_simp

/-- The combination step of the "second fact". -/
theorem second_fact_combine {Mτ C ϱ X : ℝ} {n : ℕ} (s s' ξ η : ℝ)
    (hφn : ∀ t : ℝ, ‖φ (γ t)‖ = 1) (hτ0 : ∀ t, 0 < deriv τ t) (hτM : ∀ t, deriv τ t ≤ Mτ)
    (hC0 : 0 ≤ C) (hϱM : Mτ * ϱ ≤ 1 / 2) (hϱ1 : ϱ ≤ 1)
    (hρz : |ξ / √(n * qLap Q (γ s))| ≤ ϱ) (hρw : |η / √(n * qLap Q (γ s'))| ≤ ϱ)
    (ex1 : ‖φ (edgePoint Q ν n (γ s) ξ) - φ (γ s) *
      (1 + ((deriv τ s : ℝ) : ℂ) * ((ξ / √(n * qLap Q (γ s)) : ℝ) : ℂ))‖ ≤
        C * (ξ / √(n * qLap Q (γ s))) ^ 2)
    (ex2 : ‖φ (edgePoint Q ν n (γ s') η) - φ (γ s') *
      (1 + ((deriv τ s' : ℝ) : ℂ) * ((η / √(n * qLap Q (γ s')) : ℝ) : ℂ))‖ ≤
        C * (η / √(n * qLap Q (γ s'))) ^ 2)
    (hsmall : (3 * C + C ^ 2) * ϱ ^ 2 ≤ X / 4)
    (hX : X = ‖φ (γ s) * conj (φ (γ s')) - 1‖) :
    X / 4 ≤ ‖φ (edgePoint Q ν n (γ s) ξ) * conj (φ (edgePoint Q ν n (γ s') η)) - 1‖ := by
  have hϱ0 : 0 ≤ ϱ := (abs_nonneg _).trans hρz
  have hτϱ : ∀ (t ρ : ℝ), |ρ| ≤ ϱ → |deriv τ t * ρ| ≤ 1 / 2 := fun t ρ h => by
    rw [abs_mul, abs_of_pos (hτ0 t)]
    nlinarith [abs_nonneg ρ, hτ0 t, hτM t]
  have h1z := abs_le.1 (hτϱ s _ hρz)
  have h1w := abs_le.1 (hτϱ s' _ hρw)
  have hsqz : (ξ / √(n * qLap Q (γ s))) ^ 2 ≤ ϱ ^ 2 := by
    nlinarith [abs_nonneg (ξ / √(n * qLap Q (γ s))), sq_abs (ξ / √(n * qLap Q (γ s)))]
  have hsqw : (η / √(n * qLap Q (γ s'))) ^ 2 ≤ ϱ ^ 2 := by
    nlinarith [abs_nonneg (η / √(n * qLap Q (γ s'))), sq_abs (η / √(n * qLap Q (γ s')))]
  have hmain := conj_sub_one_ge_aux (φ₁ := φ (γ s)) (φ₂ := φ (γ s'))
    (P := φ (edgePoint Q ν n (γ s) ξ)) (Q := φ (edgePoint Q ν n (γ s') η))
    (Rz := φ (edgePoint Q ν n (γ s) ξ) - φ (γ s) *
      (1 + ((deriv τ s : ℝ) : ℂ) * ((ξ / √(n * qLap Q (γ s)) : ℝ) : ℂ)))
    (Rw := φ (edgePoint Q ν n (γ s') η) - φ (γ s') *
      (1 + ((deriv τ s' : ℝ) : ℂ) * ((η / √(n * qLap Q (γ s')) : ℝ) : ℂ)))
    (hφn s) (hφn s') (t₁ := 1 + deriv τ s * (ξ / √(n * qLap Q (γ s))))
    (t₂ := 1 + deriv τ s' * (η / √(n * qLap Q (γ s')))) (ϱ := ϱ) (C := C)
    (by linarith [h1z.1]) (by linarith [h1z.2]) (by linarith [h1w.1]) (by linarith [h1w.2])
    (by push_cast; ring) (by push_cast; ring)
    (ex1.trans (mul_le_mul_of_nonneg_left hsqz hC0))
    (ex2.trans (mul_le_mul_of_nonneg_left hsqw hC0)) hϱ0 hϱ1 hC0
  rw [← hX] at hmain
  linarith

/-- `‖φ'‖ ≤ C_T` at `edgePoint` when the displacement is at most `r`. -/
theorem norm_deriv_edgePoint_le (hS : EdgeGeometry Q S ν γ L) {r CT : ℝ}
    (hT : ∀ z₀ ∈ frontier S, ∀ h : ℂ, ‖h‖ ≤ r →
      ‖φ (z₀ + h) - φ z₀ - deriv φ z₀ * h‖ ≤ CT * ‖h‖ ^ 2 ∧ ‖deriv φ (z₀ + h)‖ ≤ CT)
    (n : ℕ) (s ξ : ℝ) (hρ : |ξ / √(n * qLap Q (γ s))| ≤ r) :
    ‖deriv φ (edgePoint Q ν n (γ s) ξ)‖ ≤ CT := by
  have hn : ‖((ξ / √(n * qLap Q (γ s)) : ℝ) : ℂ) * ν (γ s)‖ = |ξ / √(n * qLap Q (γ s))| := by
    rw [norm_mul, hS.toIsEdgeParam.norm_normal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpt : edgePoint Q ν n (γ s) ξ =
      γ s + ((ξ / √(n * qLap Q (γ s)) : ℝ) : ℂ) * ν (γ s) := by
    rw [edgePoint, mul_comm]
  rw [hpt]
  exact (hT (γ s) (hS.range_eq ▸ mem_range_self s) _ (hn ▸ hρ)).2

/-- **The second fact** of the proof of Lemma 6.3 (p. 33): for `|ξ|, |η| ≤ B √(log n)` and
`|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)`, `|φ(z) conj φ(w) - 1| ≥ ¼ |φ(z₀) conj φ(w₀) - 1|`. -/
theorem norm_mul_conj_sub_one_ge (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V) (hφV : DifferentiableOn ℂ φ V)
    {A B : ℝ} (hA : 0 < A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
      A * √(Real.log n / n) ≤ ‖φ z₀ * conj (φ w₀) - 1‖ → ∀ ξ η : ℝ,
        |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
          ‖φ z₀ * conj (φ w₀) - 1‖ / 4 ≤
            ‖φ (edgePoint Q ν n z₀ ξ) * conj (φ (edgePoint Q ν n w₀ η)) - 1‖ := by
  have hγ := hS.toIsEdgeParam
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  obtain ⟨m, Mτ, hm, hmM⟩ := hφ.exists_deriv_bounds
  obtain ⟨r, C, hr, hT⟩ := exists_taylor_bound_of_differentiableOn hγ hV hSV hφV
  have hC0 : 0 ≤ C := by
    obtain ⟨z, hz⟩ : (frontier S).Nonempty := ⟨γ 0, hγ.range_eq ▸ mem_range_self 0⟩
    exact (norm_nonneg _).trans (by simpa using (hT z hz 0 (by simp [hr.le])).2)
  have hMτ : 0 < Mτ := lt_of_lt_of_le hm ((hmM 0).1.trans (hmM 0).2)
  obtain ⟨n₁, hn₁2, hn₁⟩ := exists_small_params hr hMτ (by positivity : 0 ≤ 3 * C + C ^ 2) hA ha₀ B
  refine ⟨n₁, fun n hn z₀ hz₀ w₀ hw₀ hAz ξ η hξ hη => ?_⟩
  obtain ⟨s, rfl⟩ : z₀ ∈ range γ := hγ.range_eq ▸ hz₀
  obtain ⟨s', rfl⟩ : w₀ ∈ range γ := hγ.range_eq ▸ hw₀
  obtain ⟨hϱr, hϱ1, hϱM, hsmall⟩ := hn₁ n hn
  have ha' : ∀ t, a₀ ≤ qLap Q (γ t) := fun t => (ha t).1
  have hρz := abs_div_sqrt_le ha₀ ha' (hn₁2.trans hn) s hξ
  have hρw := abs_div_sqrt_le ha₀ ha' (hn₁2.trans hn) s' hη
  have hφn : ∀ t : ℝ, ‖φ (γ t)‖ = 1 := fun t => by
    rw [hφ.map_eq, Complex.norm_exp_ofReal_mul_I]
  have ex1 := phi_edgePoint_expansion hS hφ hT n s ξ (hρz.trans hϱr)
  have ex2 := phi_edgePoint_expansion hS hφ hT n s' η (hρw.trans hϱr)
  exact second_fact_combine s s' ξ η hφn hφ.deriv_pos (fun t => (hmM t).2) hC0 hϱM hϱ1 hρz hρw
    ex1 ex2 (hsmall.trans (by linarith [hAz])) rfl

/-- The literal corrected Lemma 1.4 implies its base-point form on the range of Lemma 6.3. -/
theorem edgeOffDiagonalBound_of_szego (hS : EdgeGeometry Q S ν γ L)
    (hφ : IsBoundaryAngle φ γ L τ) {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V)
    (hφV : DifferentiableOn ℂ φ V) (h : EdgeSzegoBound Q S ν φ K) :
    EdgeOffDiagonalBound Q S ν φ K := by
  intro A B hA
  have hγ := hS.toIsEdgeParam
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  have ha' : ∀ t, a₀ ≤ qLap Q (γ t) := fun t => (ha t).1
  obtain ⟨r, CT, hr, hT⟩ := exists_taylor_bound_of_differentiableOn hγ hV hSV hφV
  obtain ⟨C₁, n₁, h1⟩ := h B
  obtain ⟨n₂, h2⟩ := norm_mul_conj_sub_one_ge hS hφ hV hSV hφV (A := A) (B := B) hA
  obtain ⟨n₃, hn₃, h3⟩ := exists_small_params hr one_pos le_rfl hA ha₀ B
  have hCT0 : 0 ≤ CT := by
    obtain ⟨z, hz⟩ : (frontier S).Nonempty := ⟨γ 0, hγ.range_eq ▸ mem_range_self 0⟩
    exact (norm_nonneg _).trans (by simpa using (hT z hz 0 (by simp [hr.le])).2)
  refine ⟨max C₁ 0 * 2 * CT / π, max n₁ (max n₂ n₃), fun n hn z₀ hz₀ w₀ hw₀ hAz ξ η hξ hη => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨s, rfl⟩ : z₀ ∈ range γ := hγ.range_eq ▸ hz₀
  obtain ⟨s', rfl⟩ : w₀ ∈ range γ := hγ.range_eq ▸ hw₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (hn₃.trans hn3))
  set X := ‖φ (γ s) * conj (φ (γ s')) - 1‖
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hAz
  have h4 := h2 n hn2 (γ s) hz₀ (γ s') hw₀ hAz ξ η hξ hη
  have hne : φ (edgePoint Q ν n (γ s) ξ) * conj (φ (edgePoint Q ν n (γ s') η)) ≠ 1 := fun heq => by
    rw [heq, sub_self, norm_zero] at h4
    linarith
  have hK := h1 n hn1 (γ s) hz₀ (γ s') hw₀ ξ η hξ hη hne
  obtain ⟨hϱr, -⟩ := h3 n hn3
  have hρz := (abs_div_sqrt_le ha₀ ha' (hn₃.trans hn3) s hξ).trans hϱr
  have hρw := (abs_div_sqrt_le ha₀ ha' (hn₃.trans hn3) s' hη).trans hϱr
  have hd1 := norm_deriv_edgePoint_le hS hT n s ξ hρz
  have hd2 := norm_deriv_edgePoint_le hS hT n s' η hρw
  set Pz := edgePoint Q ν n (γ s) ξ
  set Pw := edgePoint Q ν n (γ s') η
  set ρ' := ‖φ Pz * conj (φ Pw) - 1‖ with hρ'
  have hρ'0 : X / 4 ≤ ρ' := h4
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'0
  have hsz : szegoNorm φ Pz Pw ≤ 2 * CT / (π * X) := by
    unfold szegoNorm
    have hnum : √‖deriv φ Pz‖ * √‖deriv φ Pw‖ ≤ CT := by
      calc _ ≤ √CT * √CT := mul_le_mul (Real.sqrt_le_sqrt hd1) (Real.sqrt_le_sqrt hd2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = CT := Real.mul_self_sqrt hCT0
    calc _ ≤ CT / (2 * π * ρ') := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ CT / (2 * π * (X / 4)) :=
          div_le_div_of_nonneg_left hCT0 (by positivity)
            (mul_le_mul_of_nonneg_left hρ'0 (by positivity))
      _ = 2 * CT / (π * X) := by field_simp; ring
  have hdec0 := edgeDecay_nonneg (‖deriv φ (γ s)‖ / (2 * √(qLap Q (γ s))))
    (‖deriv φ (γ s')‖ / (2 * √(qLap Q (γ s')))) ξ η
  have hsz0 : 0 ≤ szegoNorm φ Pz Pw := by unfold szegoNorm; positivity
  rw [div_le_iff₀ (Real.sqrt_pos.2 hnR)] at hK
  calc ‖K n Pz Pw‖ ≤ C₁ * szegoNorm φ Pz Pw * edgeDecay (‖deriv φ (γ s)‖ /
        (2 * √(qLap Q (γ s)))) (‖deriv φ (γ s')‖ / (2 * √(qLap Q (γ s')))) ξ η * √n := hK
    _ ≤ max C₁ 0 * (2 * CT / (π * X)) * edgeDecay (‖deriv φ (γ s)‖ /
        (2 * √(qLap Q (γ s)))) (‖deriv φ (γ s')‖ / (2 * √(qLap Q (γ s')))) ξ η * √n := by
        gcongr
        exact (le_max_left _ _)
    _ = _ := by field_simp

end CS
