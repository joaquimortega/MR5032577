/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.ChartBasic
import CountingStatistics.Edge.Density
import CountingStatistics.BulkKernel.SubMean

/-!
# The remainder of the expansion is small near the boundary

Blueprint: `blueprint/M19_EdgeKernel.md`, 6.1. The remainder is `ζ^{n-N-1} Y(1/ζ)` with `Y`
holomorphic at `0`. Its weighted size is bounded on the circle `|ζ| = e^{-α/√n}` by the sub-mean
value inequality, and near the unit circle by the maximum principle.
-/

open MeasureTheory Metric Set Filter Complex
open scoped Topology Real

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν ψ Qh Eh Gh : ℂ → ℂ} {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ}

/-- The chart has a holomorphic inverse. -/
theorem IsExteriorChart.exists_inverse (h : IsExteriorChart S ν ψ ρ₀) :
    ∃ φ : ℂ → ℂ, ∀ ζ, ρ₀ < ‖ζ‖ → φ (ψ ζ) = ζ ∧ DifferentiableAt ℂ φ (ψ ζ) := by
  have hl := h.injOn.leftInvOn_invFunOn
  refine ⟨Function.invFunOn ψ {ζ | ρ₀ < ‖ζ‖}, fun ζ hζ => ⟨hl hζ, ?_⟩⟩
  have hev : ∀ᶠ ω in 𝓝 ζ, ρ₀ < ‖ω‖ := h.isOpen_domain.mem_nhds hζ
  have hmap := (h.hasStrictDerivAt hζ).map_nhds_eq (h.deriv_ne_zero hζ)
  have hc : ContinuousAt (Function.invFunOn ψ {ζ | ρ₀ < ‖ζ‖}) (ψ ζ) := by
    rw [ContinuousAt, hl hζ, ← hmap, tendsto_map'_iff]
    exact tendsto_id.congr' (hev.mono fun ω hω => (hl hω).symm)
  refine (HasDerivAt.of_local_left_inverse (f := ψ) (f' := deriv ψ ζ) hc ?_
    (h.deriv_ne_zero hζ) ?_).differentiableAt
  · rw [hl hζ]; exact (h.hasStrictDerivAt hζ).hasDerivAt
  · rw [← hmap, eventually_map]
    exact hev.mono fun ω hω => by rw [hl hω]

namespace Edge
namespace IsEdgeModel

/-- **The weighted sub-mean value inequality in the strip.** -/
theorem exists_subMean (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hQ : ContDiff ℝ 2 Q) (hψ : IsExteriorChart S ν ψ ρ₀) {χ : ℝ → ℝ} {v₂ v₃ : ℝ}
    (hχ : IsStripCutoff χ v₁ v₂ v₃) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f {ζ | Real.exp (-v₁) < ‖ζ‖} →
      IntegrableOn (fun p : ℝ × ℝ => ‖f (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p))
        (strip v₁) →
      ∀ ζ : ℂ, Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp (v₂ / 2) →
        ‖f ζ‖ ^ 2 * weight Q n (ψ ζ) ≤
          K * n * ∫ p in strip v₁, ‖f (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p) := by
  obtain ⟨φ, hφ⟩ := hψ.exists_inverse
  have hv₂ := hχ.v₂_pos
  have hv₂₁ : v₂ < v₁ := hχ.v₂_lt.trans hχ.v₃_lt
  have hρ₂ : ρ₀ < Real.exp (-v₂) := h.radius_lt.trans (Real.exp_lt_exp.2 (by linarith))
  have h21 : ∀ ζ : ℂ, Real.exp (-v₂) < ‖ζ‖ → Real.exp (-v₁) < ‖ζ‖ := fun ζ hζ =>
    (Real.exp_lt_exp.2 (by linarith)).trans hζ
  have hA : IsCompact {ζ : ℂ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2)} := by
    have : {ζ : ℂ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2)} =
        closedBall 0 (Real.exp (v₂ / 2)) ∩ {ζ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖} := by
      ext ζ; simp [and_comm]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hAv : ∀ ζ ∈ {ζ : ℂ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2)},
      Real.exp (-v₂) < ‖ζ‖ := fun ζ hζ => (Real.exp_lt_exp.2 (by linarith)).trans_le hζ.1
  have hK := hA.image_of_continuousOn (hψ.differentiableOn.continuousOn.mono
    fun ζ hζ => hρ₂.trans (hAv ζ hζ))
  have hU : IsOpen (outer ψ v₂) := hψ.isOpen_image (isOpen_lt continuous_const continuous_norm)
    fun ζ hζ => hρ₂.trans hζ
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU (image_mono hAv)
  obtain ⟨K, hK0, hsub⟩ := exists_norm_sq_mul_weight_le hQ hK
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((1 / δ) ^ 2)
  refine ⟨K * π, by positivity, max n₀ 1, le_max_right _ _, fun n hn f hf hfi ζ h1 h2 => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hr : 1 / √(n : ℝ) < δ := by
    rw [one_div_lt (by positivity) hδ]
    refine Real.lt_sqrt_of_sq_lt (hn₀.trans_le ?_)
    exact_mod_cast (le_max_left _ _).trans hn
  have hζK : ψ ζ ∈ ψ '' {ζ : ℂ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2)} :=
    ⟨ζ, ⟨h1, h2⟩, rfl⟩
  have hball : ball (ψ ζ) (1 / √n) ⊆ outer ψ v₂ :=
    ((ball_subset_ball hr.le).trans (ball_subset_thickening hζK δ)).trans hδU
  have hop : IsOpen {ζ : ℂ | Real.exp (-v₁) < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  have hg : DifferentiableOn ℂ (f ∘ φ) (outer ψ v₂) := by
    rintro _ ⟨ω, hω, rfl⟩
    obtain ⟨e1, e2⟩ := hφ ω (hρ₂.trans hω)
    refine (DifferentiableAt.comp _ ?_ e2).differentiableWithinAt
    rw [e1]
    exact (hf ω (h21 ω hω)).differentiableAt (hop.mem_nhds (h21 ω hω))
  have hd : ∀ ζ, Real.exp (-v₂) < ‖ζ‖ → DifferentiableAt ℂ ψ ζ := fun ζ hζ =>
    (hψ.analyticAt (hρ₂.trans hζ)).differentiableAt
  have hi : InjOn ψ {ζ | Real.exp (-v₂) < ‖ζ‖} := hψ.injOn.mono fun ζ hζ => hρ₂.trans hζ
  have hst : strip v₂ ⊆ strip v₁ := prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl
  have e : EqOn (fun p : ℝ × ℝ => π * (‖f (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p)))
      (fun p => (‖deriv ψ (eexp p.1 p.2)‖ ^ 2 * Real.exp (2 * p.1)) •
        (‖(f ∘ φ) (ψ (eexp p.1 p.2))‖ ^ 2 * weight Q n (ψ (eexp p.1 p.2)))) (strip v₂) :=
    fun p hp => by
      have hp1 : -v₂ < p.1 := hp.1
      simp only [Function.comp_apply, (hφ _ (hρ₂.trans (exp_lt_norm_eexp hp))).1,
        hχ.eq_one _ hp1.le, edgeDens, smul_eq_mul]
      field_simp
  have hI : IntegrableOn (fun z => ‖(f ∘ φ) z‖ ^ 2 * weight Q n z) (outer ψ v₂) := by
    rw [integrableOn_outer_iff hd hi]
    exact IntegrableOn.congr_fun ((hfi.mono_set hst).const_mul π) e measurableSet_strip
  have key := hsub n hn1 (ψ ζ) hζK (f ∘ φ) (hg.mono hball) (hI.mono_set hball)
  rw [Function.comp_apply, (hφ ζ (hρ₂.trans (hAv ζ ⟨h1, h2⟩))).1] at key
  refine key.trans ?_
  have h3 : ∫ z in ball (ψ ζ) (1 / √n), ‖(f ∘ φ) z‖ ^ 2 * weight Q n z ≤
      π * ∫ p in strip v₁, ‖f (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p) := by
    calc _ ≤ ∫ z in outer ψ v₂, ‖(f ∘ φ) z‖ ^ 2 * weight Q n z :=
          setIntegral_mono_set hI (.of_forall fun z => by
            simp only [Pi.zero_apply]; unfold weight; positivity) (.of_forall fun z hz => hball hz)
      _ = π * ∫ p in strip v₂, ‖f (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p) := by
          rw [setIntegral_outer hd hi, ← integral_const_mul]
          exact (setIntegral_congr_fun measurableSet_strip e).symm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hfi
            (.of_forall fun p => ?_) (.of_forall fun p hp => hst hp)) Real.pi_pos.le
          exact mul_nonneg (sq_nonneg _) (mul_nonneg (hχ.nonneg _) (edgeDens_nonneg _ _ _ _))
  calc _ ≤ K * n * (π * ∫ p in strip v₁,
        ‖f (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p)) := by gcongr
    _ = _ := by ring

/-- `|r|² e^{-nQ} = |H|² e^{-n𝔇 - 2(N+1)v}` for `H(s) = Y(s) e^{-n𝒬(s)/2}`. -/
theorem _root_.CS.Edge.norm_sq_edgeRem_mul_weight (Q : ℂ → ℝ) (ψ Qh Y : ℂ → ℂ) (n N : ℕ)
    (v θ : ℝ) :
    ‖edgeRem Y n N (eexp v θ)‖ ^ 2 * weight Q n (ψ (eexp v θ)) =
      ‖Y (eexp (-v) (-θ)) * cexp (-(n / 2 : ℝ) * Qh (eexp (-v) (-θ)))‖ ^ 2 *
        Real.exp (-(n * edgeD Q ψ Qh v θ) - 2 * (N + 1) * v) := by
  have e : (-((n / 2 : ℝ) : ℂ) * Qh (eexp (-v) (-θ))).re =
      -(n / 2 * (Qh (eexp (-v) (-θ))).re) := by
    rw [neg_mul, neg_re, re_ofReal_mul]
  rw [edgeRem, inv_eexp, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_eexp, norm_eexp,
    Complex.norm_exp, e, weight, edgeD, mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul]
  have : ∀ x y z w t A : ℝ, x + y + z = w + t → Real.exp x * Real.exp y * A * Real.exp z =
      A * Real.exp w * Real.exp t := fun x y z w t A hx => by
    have h1 : Real.exp x * Real.exp y * Real.exp z = Real.exp w * Real.exp t := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hx]
    linear_combination A * h1
  refine this _ _ _ _ _ _ ?_
  push_cast
  ring

/-- **The remainder near the boundary** (M19, 6.1). The constants `K, C₁` do not depend on the
number `N` of functions. -/
theorem exists_norm_sq_edgeRem_le (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hQ : ContDiff ℝ 2 Q) (hψ : IsExteriorChart S ν ψ ρ₀) {χ : ℝ → ℝ} {v₂ v₃ : ℝ}
    (hχ : IsStripCutoff χ v₁ v₂ v₃) :
    ∃ K C₁ : ℝ, 0 < K ∧ 0 < C₁ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (N : ℕ) (Y : ℂ → ℂ),
      DifferentiableOn ℂ Y (ball 0 R) →
      IntegrableOn (fun p : ℝ × ℝ => ‖edgeRem Y n N (eexp p.1 p.2)‖ ^ 2 *
        (χ p.1 * edgeDens Q ψ n p)) (strip v₁) →
      ∀ α : ℝ, 0 ≤ α → α / √n ≤ v₂ / 2 → ∀ v θ : ℝ, |v| ≤ α / √n →
        ‖edgeRem Y n N (eexp v θ)‖ ^ 2 * weight Q n (ψ (eexp v θ)) ≤
          K * n * Real.exp (C₁ * α ^ 2 - 2 * (N + 1) * (α / √n) + 2 * (N + 1) * |v|) *
            ∫ p in strip v₁, ‖edgeRem Y n N (eexp p.1 p.2)‖ ^ 2 *
              (χ p.1 * edgeDens Q ψ n p) := by
  obtain ⟨K, hK, n₀, hn₀, H⟩ := h.exists_subMean hQ hψ hχ
  have hv₂ := hχ.v₂_pos
  have hv₂₁ : v₂ < v₁ := hχ.v₂_lt.trans hχ.v₃_lt
  have hC : 0 ≤ C := (h.stripData.a₀_pos.le.trans (h.stripData.a_ge 0)).trans (h.stripData.a_le 0)
  refine ⟨K, 2 * C ^ 2 + C * v₁ + 1, hK, by have := h.stripData.v₁_pos; positivity, n₀, hn₀,
    fun n hn N Y hY hYi α hα hαn v θ hv => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn₀.trans hn
  set C₁ := 2 * C ^ 2 + C * v₁ + 1
  set β := α / √n with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ2 : n * β ^ 2 = α ^ 2 := by
    rw [hβ, div_pow, Real.sq_sqrt hn0.le]; field_simp
  set A := ∫ p in strip v₁, ‖edgeRem Y n N (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p)
  have hA0 : 0 ≤ A := integral_nonneg fun p =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hχ.nonneg _) (edgeDens_nonneg _ _ _ _))
  -- the upper bound of `𝔇`
  have hD : ∀ θ, edgeD Q ψ Qh (-β) θ ≤ C₁ * β ^ 2 := fun θ => by
    have h1 := (abs_le.1 (h.stripData.D_near (-β) θ (by
      rw [abs_neg, abs_of_nonneg hβ0]; linarith))).2
    rw [abs_neg, abs_of_nonneg hβ0] at h1
    have h2 : a θ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (h.stripData.a₀_pos.le.trans (h.stripData.a_ge θ)) (h.stripData.a_le θ) 2
    have h3 : C * β ^ 3 ≤ C * v₁ * β ^ 2 := by
      have : β ^ 3 ≤ v₁ * β ^ 2 := by nlinarith [sq_nonneg β]
      nlinarith
    nlinarith [sq_nonneg β]
  -- the remainder is differentiable
  have hrd : DifferentiableOn ℂ (edgeRem Y n N) {ζ | Real.exp (-v₁) < ‖ζ‖} := fun ζ hζ => by
    have h0 : ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hζ)
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ => ζ⁻¹) ζ := differentiableAt_inv h0
    have h2 : DifferentiableAt ℂ Y ζ⁻¹ :=
      hY.differentiableAt (isOpen_ball.mem_nhds (h.inv_mem_ball hζ))
    exact (((differentiableAt_id.pow n).mul (h1.pow (N + 1))).mul
      (h2.comp ζ h1)).differentiableWithinAt
  set H' : ℂ → ℂ := fun s => Y s * cexp (-(n / 2 : ℝ) * Qh s)
  set B := K * n * Real.exp (C₁ * α ^ 2 - 2 * (N + 1) * β) * A with hB
  have hB0 : 0 ≤ B := by positivity
  -- the bound on the circle
  have circ : ∀ s ∈ sphere (0 : ℂ) (Real.exp β), ‖H' s‖ ≤ √B := fun s hs => by
    have hs1 : ‖s‖ = Real.exp β := mem_sphere_zero_iff_norm.1 hs
    have hs0 : s ≠ 0 := norm_pos_iff.1 (hs1 ▸ Real.exp_pos _)
    obtain ⟨θ, -, hθ⟩ := exists_eexp (inv_ne_zero hs0)
    rw [norm_inv, hs1, ← Real.exp_neg, Real.log_exp] at hθ
    have hs2 : s = eexp (- -β) (-θ) := by rw [← inv_eexp, ← hθ, inv_inv]
    have h1 := H n hn (edgeRem Y n N) hrd hYi (eexp (-β) θ)
      (by rw [norm_eexp, Real.exp_le_exp]; linarith)
      (by rw [norm_eexp, Real.exp_le_exp]; linarith)
    rw [norm_sq_edgeRem_mul_weight Q ψ Qh Y n N (-β) θ, ← hs2] at h1
    refine Real.le_sqrt_of_sq_le ?_
    set P := Real.exp (-(n * edgeD Q ψ Qh (-β) θ) - 2 * (N + 1) * -β) with hP
    have h2 : 1 ≤ P * Real.exp (C₁ * α ^ 2 - 2 * (N + 1) * β) := by
      rw [hP, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left (hD θ) hn0.le
      rw [mul_left_comm, hβ2] at this
      linarith
    calc ‖H' s‖ ^ 2 ≤ ‖H' s‖ ^ 2 * (P * Real.exp (C₁ * α ^ 2 - 2 * (N + 1) * β)) :=
          le_mul_of_one_le_right (sq_nonneg _) h2
      _ = ‖H' s‖ ^ 2 * P * Real.exp (C₁ * α ^ 2 - 2 * (N + 1) * β) := by ring
      _ ≤ K * n * A * Real.exp (C₁ * α ^ 2 - 2 * (N + 1) * β) := by gcongr
      _ = B := by rw [hB]; ring
  -- the maximum principle
  have hsubR : closedBall (0 : ℂ) (Real.exp β) ⊆ ball 0 R :=
    closedBall_subset_ball ((Real.exp_lt_exp.2 (by linarith)).trans h.exp_lt)
  have hHd : DifferentiableOn ℂ H' (ball 0 R) :=
    hY.mul (h.differentiableOn_Qh.const_mul _).cexp
  have hmax : ∀ s ∈ closedBall (0 : ℂ) (Real.exp β), ‖H' s‖ ≤ √B := fun s hs => by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (Real.exp β))
      isBounded_ball ?_ (fun z hz => circ z ?_) ?_
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ (Real.exp_pos _).ne']
      exact hHd.mono hsubR
    · rwa [frontier_ball _ (Real.exp_pos _).ne'] at hz
    · rwa [closure_ball _ (Real.exp_pos _).ne']
  have hv' := abs_le.1 hv
  have h1 := hmax (eexp (-v) (-θ)) (by
    rw [mem_closedBall_zero_iff, norm_eexp, Real.exp_le_exp]; linarith)
  have h2 : ‖H' (eexp (-v) (-θ))‖ ^ 2 ≤ B := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [Real.sq_sqrt hB0] at this
  have hDv : 0 ≤ edgeD Q ψ Qh v θ := by
    refine le_trans ?_ (h.stripData.D_ge v θ (by linarith))
    have := h.stripData.c₀_pos
    positivity
  rw [norm_sq_edgeRem_mul_weight Q ψ Qh Y n N v θ]
  calc _ ≤ B * Real.exp (2 * (N + 1) * |v|) := by
        refine mul_le_mul h2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hB0
        have h3 : 0 ≤ n * edgeD Q ψ Qh v θ := by positivity
        have h4 : (0 : ℝ) ≤ 2 * (N + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le v) h4]
    _ = _ := by rw [hB, Real.exp_add]; ring

end IsEdgeModel
end Edge
end CS
