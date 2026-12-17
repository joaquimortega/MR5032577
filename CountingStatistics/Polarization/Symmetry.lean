/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Polarization.Partial

/-!
# Hermitian symmetry of the polarization and the exponent of (15)

A polarization `Q₂` of a real function `Q` (`Q₂(z, z̄) = Q(z)`) is Hermitian symmetric:
`Q₂(z, w̄) = conj Q₂(w, z̄)` near the diagonal (identity theorem across the totally real plane
`{(z, z̄)}`, reduced to two one-variable identity theorems).  Consequently the real part of the
exponent of (15) is minus one half of a mixed second difference,
`Re Q₂(z, w̄) - Q(z)/2 - Q(w)/2 = -½ (Q₂(z, z̄) - Q₂(z, w̄) - Q₂(w, z̄) + Q₂(w, w̄))`,
and two applications of the mean value inequality give
`|Re Q₂(z, w̄) - Q(z)/2 - Q(w)/2 + ΔQ(w)|z - w|²/2| ≤ Λ |z - w|³`.

Blueprint: `blueprint/M04a_Polarization.md`, §§ 3.4–3.7.
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate

namespace CS

variable {F : ℂ × ℂ → ℂ}

/-- One-variable identity theorem across the real axis: a function holomorphic on the disc
`B(0, r)` that vanishes on the real diameter vanishes on the disc. -/
theorem eqOn_zero_of_forall_real {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball 0 r))
    (h0 : ∀ x : ℝ, |x| < r → f x = 0) : EqOn f 0 (ball 0 r) := by
  intro s hs
  have hr : 0 < r := pos_of_mem_ball hs
  refine (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 r).isPreconnected (mem_ball_self hr) ?_ hs
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set x : ℝ := min (ε / 2) (r / 2)
  have hxpos : 0 < x := lt_min (half_pos hε) (half_pos hr)
  have hxabs : |x| = x := abs_of_pos hxpos
  refine ⟨x, hεU ⟨?_, ?_⟩, h0 x ?_⟩
  · rw [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, hxabs]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · simpa using hxpos.ne'
  · rw [hxabs]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)

/-- Identity theorem across `ℝ² ⊆ ℂ²` for separately holomorphic functions on a bidisc: if
`G(s, t)` is holomorphic in each variable on `B(0, r)²` and vanishes at the real points, it
vanishes on the bidisc. -/
theorem eq_zero_of_forall_real₂ {G : ℂ → ℂ → ℂ} {r : ℝ}
    (h₁ : ∀ t ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun s => G s t) (ball 0 r))
    (h₂ : ∀ s ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (G s) (ball 0 r))
    (h₀ : ∀ x y : ℝ, |x| < r → |y| < r → G x y = 0) {s t : ℂ} (hs : s ∈ ball (0 : ℂ) r)
    (ht : t ∈ ball (0 : ℂ) r) : G s t = 0 := by
  have hreal : ∀ y : ℝ, |y| < r → ∀ s ∈ ball (0 : ℂ) r, G s y = 0 := by
    intro y hy s hs
    have hyb : (y : ℂ) ∈ ball (0 : ℂ) r := by
      rwa [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]
    exact eqOn_zero_of_forall_real (h₁ y hyb) (fun x hx => h₀ x y hx hy) hs
  exact eqOn_zero_of_forall_real (h₂ s hs) (fun y hy => hreal y hy s hs) ht

/-- **Hermitian symmetry of a polarization.** If `F` is holomorphic on the bidisc
`B((w, w̄), r)` and `F(z, z̄) = Q(z)` is real for `|z - w| < r`, then
`F(z, w̄) = conj F(w, z̄)` for `|z - w| < r`. -/
theorem polarization_conj_symm {Q : ℂ → ℝ} {w : ℂ} {r : ℝ}
    (hF : ∀ q ∈ ball (w, conj w) r, DifferentiableAt ℂ F q)
    (hdiag : ∀ z : ℂ, ‖z - w‖ < r → F (z, conj z) = Q z) {z : ℂ} (hz : ‖z - w‖ < r) :
    F (z, conj w) = conj (F (w, conj z)) := by
  let p : ℂ → ℂ → ℂ × ℂ := fun s t => (w + (s + I * t), conj w + (s - I * t))
  have hpmem : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ t ∈ ball (0 : ℂ) (r / 2),
      p s t ∈ ball (w, conj w) r := by
    intro s hs t ht
    rw [mem_ball_zero_iff] at hs ht
    rw [← ball_prod_same]
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖s + I * t‖ ≤ ‖s‖ + ‖I * t‖ := norm_add_le _ _
        _ = ‖s‖ + ‖t‖ := by rw [norm_mul, norm_I, one_mul]
        _ < r := by linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖s - I * t‖ ≤ ‖s‖ + ‖I * t‖ := norm_sub_le _ _
        _ = ‖s‖ + ‖t‖ := by rw [norm_mul, norm_I, one_mul]
        _ < r := by linarith
  have hconj_ball : ∀ s ∈ ball (0 : ℂ) (r / 2), conj s ∈ ball (0 : ℂ) (r / 2) := by
    intro s hs
    rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]
  have hd₁ : ∀ t ∈ ball (0 : ℂ) (r / 2), ∀ s ∈ ball (0 : ℂ) (r / 2),
      DifferentiableAt ℂ (fun s => F (p s t)) s := by
    intro t ht s hs
    refine (hF _ (hpmem s hs t ht)).comp (f := fun s => p s t) s ?_
    fun_prop
  have hd₂ : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ t ∈ ball (0 : ℂ) (r / 2),
      DifferentiableAt ℂ (fun t => F (p s t)) t := by
    intro s hs t ht
    refine (hF _ (hpmem s hs t ht)).comp (f := fun t => p s t) t ?_
    fun_prop
  let G : ℂ → ℂ → ℂ := fun s t => F (p s t) - conj (F (p (conj s) (conj t)))
  have hG₁ : ∀ t ∈ ball (0 : ℂ) (r / 2), DifferentiableOn ℂ (fun s => G s t) (ball 0 (r / 2)) := by
    intro t ht s hs
    have h2 := (hd₁ (conj t) (hconj_ball t ht) (conj s) (hconj_ball s hs)).conj_conj
    rw [conj_conj] at h2
    exact ((hd₁ t ht s hs).sub h2).differentiableWithinAt
  have hG₂ : ∀ s ∈ ball (0 : ℂ) (r / 2), DifferentiableOn ℂ (G s) (ball 0 (r / 2)) := by
    intro s hs t ht
    have h2 := (hd₂ (conj s) (hconj_ball s hs) (conj t) (hconj_ball t ht)).conj_conj
    rw [conj_conj] at h2
    exact ((hd₂ s hs t ht).sub h2).differentiableWithinAt
  have h₀ : ∀ x y : ℝ, |x| < r / 2 → |y| < r / 2 → G x y = 0 := by
    intro x y hx hy
    have hpxy : p x y = (w + (x + I * y), conj (w + (x + I * y))) := by
      simp only [p, map_add, map_mul, conj_ofReal, conj_I]
      ring_nf
    have hnorm : ‖w + (x + I * y) - w‖ < r := by
      rw [add_sub_cancel_left]
      calc ‖(x : ℂ) + I * y‖ ≤ ‖(x : ℂ)‖ + ‖I * y‖ := norm_add_le _ _
        _ = |x| + |y| := by rw [norm_mul, norm_I, one_mul, norm_real, norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        _ < r := by linarith
    simp only [G, conj_ofReal, hpxy, hdiag _ hnorm, sub_self]
  have hs : (z - w) / 2 ∈ ball (0 : ℂ) (r / 2) := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_two]
    linarith
  have ht : -I * (z - w) / 2 ∈ ball (0 : ℂ) (r / 2) := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_two, norm_mul, norm_neg, norm_I, one_mul]
    linarith
  have key := eq_zero_of_forall_real₂ hG₁ hG₂ h₀ hs ht
  have hp1 : p ((z - w) / 2) (-I * (z - w) / 2) = (z, conj w) := by
    simp only [p]
    refine Prod.ext ?_ ?_
    · ring_nf
      rw [I_sq]
      ring
    · ring_nf
      rw [I_sq]
      ring
  have hp2 : p (conj ((z - w) / 2)) (conj (-I * (z - w) / 2)) = (w, conj z) := by
    simp only [p, map_div₀, map_mul, map_neg, map_sub, conj_I, map_ofNat]
    refine Prod.ext ?_ ?_
    · ring_nf
      rw [I_sq]
      ring
    · ring_nf
      rw [I_sq]
      ring
  simp only [G, hp1, hp2] at key
  exact sub_eq_zero.1 key

/-- The real part of the exponent of (15) as a mixed second difference (uses the Hermitian
symmetry `F(z, w̄) = conj F(w, z̄)` and `F(z, z̄) = Q(z)`, `F(w, w̄) = Q(w)`). -/
theorem re_exponent_eq {Q : ℂ → ℝ} {z w : ℂ} (hzw : F (z, conj w) = conj (F (w, conj z)))
    (hz : F (z, conj z) = Q z) (hw : F (w, conj w) = Q w) :
    (((F (z, conj w)).re - Q z / 2 - Q w / 2 : ℝ) : ℂ) =
      -(F (z, conj z) - F (z, conj w) - F (w, conj z) + F (w, conj w)) / 2 := by
  have hre : (F (w, conj z)).re = (F (z, conj w)).re := by rw [hzw, conj_re]
  have him : (F (w, conj z)).im = -(F (z, conj w)).im := by rw [hzw, conj_im, neg_neg]
  apply Complex.ext
  · simp only [ofReal_re, neg_div, neg_re, div_ofNat_re, add_re, sub_re, hz, hw, hre]
    ring
  · simp only [ofReal_im, neg_div, neg_im, div_ofNat_im, add_im, sub_im, hz, hw, him]
    ring

/-- First mean value step for the mixed difference: for fixed `h`, the function
`k ↦ ∂_z F(z₀ + h, w₀ + k)` has derivative `B₀(z₀ + h, w₀ + k)`, which is `Λ (|h| + |k|)`-close
to `B₀(z₀, w₀)`. -/
theorem norm_deriv_fst_sub_le {z₀ w₀ : ℂ} {ρ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hF : ∀ q ∈ closedBall (z₀, w₀) ρ, AnalyticAt ℂ F q)
    (hlip : ∀ h k : ℂ, ‖h‖ ≤ ρ → ‖k‖ ≤ ρ →
      ‖polB0 F (z₀ + h) (w₀ + k) - polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖))
    {h k : ℂ} (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    ‖deriv (fun z' => F (z', w₀ + k)) (z₀ + h) - deriv (fun z' => F (z', w₀)) (z₀ + h)
        - k * polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖) * ‖k‖ := by
  set m := polB0 F z₀ w₀
  let φ : ℂ → ℂ := fun k' => deriv (fun z' => F (z', w₀ + k')) (z₀ + h) - k' * m
  have hmem : ∀ k' : ℂ, ‖k'‖ ≤ ‖k‖ → (z₀ + h, w₀ + k') ∈ closedBall (z₀, w₀) ρ := by
    intro k' hk'
    rw [← closedBall_prod_same]
    exact ⟨by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh,
      by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hk'.trans hk⟩
  have hderiv : ∀ k' ∈ closedBall (0 : ℂ) ‖k‖,
      HasDerivAt φ (polB0 F (z₀ + h) (w₀ + k') - m) k' := by
    intro k' hk'
    rw [mem_closedBall_zero_iff] at hk'
    exact (HasDerivAt.comp_const_add w₀ k' (hasDerivAt_polB0 (hF _ (hmem k' hk')))).sub
      (hasDerivAt_mul_const m)
  have hbound : ∀ k' ∈ closedBall (0 : ℂ) ‖k‖, ‖deriv φ k'‖ ≤ Λ * (‖h‖ + ‖k‖) := by
    intro k' hk'
    rw [(hderiv k' hk').deriv]
    rw [mem_closedBall_zero_iff] at hk'
    calc _ ≤ Λ * (‖h‖ + ‖k'‖) := hlip h k' hh (hk'.trans hk)
      _ ≤ Λ * (‖h‖ + ‖k‖) := by gcongr
  have hmvt := (convex_closedBall (0 : ℂ) ‖k‖).norm_image_sub_le_of_norm_deriv_le
    (fun k' hk' => (hderiv k' hk').differentiableAt) hbound
    (mem_closedBall_self (norm_nonneg k)) (by simp : k ∈ closedBall (0 : ℂ) ‖k‖)
  simp only [φ, add_zero, zero_mul, sub_zero] at hmvt
  calc _ = ‖deriv (fun z' => F (z', w₀ + k)) (z₀ + h) - k * m
        - deriv (fun z' => F (z', w₀)) (z₀ + h)‖ := by ring_nf
    _ ≤ _ := hmvt

/-- **The mixed second difference.** `F(z₀+h, w₀+k) - F(z₀+h, w₀) - F(z₀, w₀+k) + F(z₀, w₀)`
is `h k B₀(z₀, w₀)` up to `Λ (|h| + |k|) |h| |k|`. -/
theorem norm_mixedDiff_sub_le {z₀ w₀ : ℂ} {ρ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hF : ∀ q ∈ closedBall (z₀, w₀) ρ, AnalyticAt ℂ F q)
    (hlip : ∀ h k : ℂ, ‖h‖ ≤ ρ → ‖k‖ ≤ ρ →
      ‖polB0 F (z₀ + h) (w₀ + k) - polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖))
    {h k : ℂ} (hh : ‖h‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
    ‖F (z₀ + h, w₀ + k) - F (z₀ + h, w₀) - F (z₀, w₀ + k) + F (z₀, w₀)
        - h * k * polB0 F z₀ w₀‖ ≤ Λ * (‖h‖ + ‖k‖) * ‖h‖ * ‖k‖ := by
  set m := polB0 F z₀ w₀
  let χ : ℂ → ℂ := fun h' => F (z₀ + h', w₀ + k) - F (z₀ + h', w₀) - F (z₀, w₀ + k)
    + F (z₀, w₀) - h' * k * m
  have hmem : ∀ h' : ℂ, ‖h'‖ ≤ ‖h‖ → ∀ k' : ℂ, ‖k'‖ ≤ ‖k‖ →
      (z₀ + h', w₀ + k') ∈ closedBall (z₀, w₀) ρ := by
    intro h' hh' k' hk'
    rw [← closedBall_prod_same]
    exact ⟨by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh'.trans hh,
      by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hk'.trans hk⟩
  have hderiv : ∀ h' ∈ closedBall (0 : ℂ) ‖h‖, HasDerivAt χ
      (deriv (fun z' => F (z', w₀ + k)) (z₀ + h') - deriv (fun z' => F (z', w₀)) (z₀ + h')
        - k * m) h' := by
    intro h' hh'
    rw [mem_closedBall_zero_iff] at hh'
    have d1 : HasDerivAt (fun z' => F (z', w₀ + k)) (deriv (fun z' => F (z', w₀ + k)) (z₀ + h'))
        (z₀ + h') :=
      (TauCeti.hasDerivAt_slice_left
        (hF _ (hmem h' hh' k le_rfl)).differentiableAt).differentiableAt.hasDerivAt
    have hmem0 : (z₀ + h', w₀) ∈ closedBall (z₀, w₀) ρ := by
      simpa using hmem h' hh' 0 (by simp)
    have d2 : HasDerivAt (fun z' => F (z', w₀)) (deriv (fun z' => F (z', w₀)) (z₀ + h'))
        (z₀ + h') :=
      (TauCeti.hasDerivAt_slice_left (hF _ hmem0).differentiableAt).differentiableAt.hasDerivAt
    have d3 : HasDerivAt (fun h' : ℂ => h' * k * m) (k * m) h' := by
      simpa using ((hasDerivAt_id h').mul_const k).mul_const m
    exact ((((HasDerivAt.comp_const_add z₀ h' d1).sub
      (HasDerivAt.comp_const_add z₀ h' d2)).sub_const _).add_const _).sub d3
  have hbound : ∀ h' ∈ closedBall (0 : ℂ) ‖h‖, ‖deriv χ h'‖ ≤ Λ * (‖h‖ + ‖k‖) * ‖k‖ := by
    intro h' hh'
    rw [(hderiv h' hh').deriv]
    rw [mem_closedBall_zero_iff] at hh'
    calc _ ≤ Λ * (‖h'‖ + ‖k‖) * ‖k‖ := norm_deriv_fst_sub_le hΛ hF hlip (hh'.trans hh) hk
      _ ≤ Λ * (‖h‖ + ‖k‖) * ‖k‖ := by gcongr
  have hmvt := (convex_closedBall (0 : ℂ) ‖h‖).norm_image_sub_le_of_norm_deriv_le
    (fun h' hh' => (hderiv h' hh').differentiableAt) hbound
    (mem_closedBall_self (norm_nonneg h)) (by simp : h ∈ closedBall (0 : ℂ) ‖h‖)
  simp only [χ, add_zero, zero_mul, sub_zero] at hmvt
  calc _ = ‖F (z₀ + h, w₀ + k) - F (z₀ + h, w₀) - F (z₀, w₀ + k) + F (z₀, w₀) - h * k * m
        - (F (z₀, w₀ + k) - F (z₀, w₀) - F (z₀, w₀ + k) + F (z₀, w₀))‖ := by ring_nf
    _ ≤ Λ * (‖h‖ + ‖k‖) * ‖k‖ * ‖h‖ := hmvt
    _ = Λ * (‖h‖ + ‖k‖) * ‖h‖ * ‖k‖ := by ring

/-- **The real part of the exponent of (15).** For a polarization `F` of `Q` near `w`:
`|Re F(z, w̄) - Q(z)/2 - Q(w)/2 + ΔQ(w)|z - w|²/2| ≤ Λ |z - w|³` (with `ΔQ` the quarter
Laplacian `qLap`). -/
theorem abs_re_exponent_le {Q : ℂ → ℝ} {w : ℂ} {r Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hF : ∀ q ∈ closedBall (w, conj w) r, AnalyticAt ℂ F q)
    (hdiag : ∀ z : ℂ, ‖z - w‖ < r → F (z, conj z) = Q z)
    (hlip : ∀ h k : ℂ, ‖h‖ ≤ r → ‖k‖ ≤ r →
      ‖polB0 F (w + h) (conj w + k) - polB0 F w (conj w)‖ ≤ Λ * (‖h‖ + ‖k‖))
    (hB0 : polB0 F w (conj w) = qLap Q w) {z : ℂ} (hz : ‖z - w‖ < r) :
    |(F (z, conj w)).re - Q z / 2 - Q w / 2 + qLap Q w * ‖z - w‖ ^ 2 / 2| ≤
      Λ * ‖z - w‖ ^ 3 := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  have hball : ∀ q ∈ ball (w, conj w) r, DifferentiableAt ℂ F q := fun q hq =>
    (hF q (ball_subset_closedBall hq)).differentiableAt
  have hid := re_exponent_eq (polarization_conj_symm hball hdiag hz) (hdiag z hz)
    (hdiag w (by simpa using hr))
  have hmix := norm_mixedDiff_sub_le hΛ hF hlip (h := z - w) (k := conj (z - w)) hz.le
    (by rw [norm_conj]; exact hz.le)
  have e1 : w + (z - w) = z := by ring
  have e2 : conj w + conj (z - w) = conj z := by rw [map_sub]; ring
  have e3 : (z - w) * conj (z - w) = ((‖z - w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [e1, e2, e3, hB0, norm_conj] at hmix
  have key : (((F (z, conj w)).re - Q z / 2 - Q w / 2 + qLap Q w * ‖z - w‖ ^ 2 / 2 : ℝ) : ℂ) =
      -((F (z, conj z) - F (z, conj w) - F (w, conj z) + F (w, conj w))
        - ((‖z - w‖ ^ 2 : ℝ) : ℂ) * (qLap Q w : ℂ)) / 2 := by
    push_cast at hid ⊢
    linear_combination hid
  rw [← Real.norm_eq_abs, ← norm_real, key, norm_div, norm_neg, Complex.norm_two]
  calc _ ≤ Λ * (‖z - w‖ + ‖z - w‖) * ‖z - w‖ * ‖z - w‖ / 2 := by gcongr
    _ = Λ * ‖z - w‖ ^ 3 := by ring

end CS
