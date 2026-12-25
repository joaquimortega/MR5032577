/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import CountingStatistics.Foundations.WirtingerLaplacian

/-!
# The Lipschitz weight of the decay estimate

Blueprint: `blueprint/M18_BulkKernel.md`, §7: a `C²` function `G`, comparable with
`min(2d, |t|)`, equal to `2d` for `|t| ≥ d`, with `|∇G| ≤ C` and `|∂∂̄G| ≤ C √n`.
-/

open Metric Set Filter AnalysisToolkit
open scoped Topology ContDiff

namespace CS

/-- The cutoff in the variable `x = |t|²`: `1` for `x ≤ d²/4` and `0` for `x ≥ d²/2`. -/
noncomputable def cutSq (d x : ℝ) : ℝ := Real.smoothTransition (2 - 4 * x / d ^ 2)

theorem contDiff_two_cutSq (d : ℝ) : ContDiff ℝ 2 (cutSq d) :=
  (Real.smoothTransition.contDiff (n := 2)).comp (by fun_prop)

theorem contDiff_cutSq (d : ℝ) : ContDiff ℝ ∞ (cutSq d) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cutSq_eq_zero {d x : ℝ} (hd : 0 < d) (hx : d ^ 2 / 2 ≤ x) : cutSq d x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ 4 * x / d ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

theorem cutSq_eq_one {d x : ℝ} (hd : 0 < d) (hx : x ≤ d ^ 2 / 4) : cutSq d x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 4 * x / d ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  linarith

/-- The profile `β(x) = σ(x) (√(x + δ) - 2d) + 2d`, `δ = 1/n`. -/
noncomputable def decayProfile (d δ x : ℝ) : ℝ := cutSq d x * (√(x + δ) - 2 * d) + 2 * d

/-- The first derivative of the profile. -/
noncomputable def decayProfile' (d δ x : ℝ) : ℝ :=
  deriv (cutSq d) x * (√(x + δ) - 2 * d) + cutSq d x * (1 / (2 * √(x + δ)))

/-- The second derivative of the profile. -/
noncomputable def decayProfile'' (d δ x : ℝ) : ℝ :=
  deriv (deriv (cutSq d)) x * (√(x + δ) - 2 * d) + deriv (cutSq d) x * (1 / √(x + δ)) -
    cutSq d x * (1 / (4 * √(x + δ) * (x + δ)))

variable {d δ x : ℝ}

theorem hasDerivAt_sqrt_add (hx : 0 < x + δ) :
    HasDerivAt (fun x => √(x + δ)) (1 / (2 * √(x + δ))) x := by
  simpa using ((hasDerivAt_id x).add_const δ).sqrt hx.ne'

theorem hasDerivAt_decayProfile (hx : 0 < x + δ) :
    HasDerivAt (decayProfile d δ) (decayProfile' d δ x) x := by
  have h1 : HasDerivAt (cutSq d) (deriv (cutSq d) x) x :=
    ((contDiff_cutSq d).differentiable (by simp) x).hasDerivAt
  exact (h1.mul ((hasDerivAt_sqrt_add hx).sub_const (2 * d))).add_const (2 * d)

theorem hasDerivAt_decayProfile' (hx : 0 < x + δ) :
    HasDerivAt (decayProfile' d δ) (decayProfile'' d δ x) x := by
  have h1 : HasDerivAt (cutSq d) (deriv (cutSq d) x) x :=
    ((contDiff_cutSq d).differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (deriv (cutSq d)) (deriv (deriv (cutSq d)) x) x :=
    (((contDiff_infty_iff_deriv.1 (contDiff_cutSq d)).2).differentiable (by simp) x).hasDerivAt
  have h3 : HasDerivAt (fun x => 1 / (2 * √(x + δ)))
      (-(1 / (4 * √(x + δ) * (x + δ)))) x := by
    have := ((hasDerivAt_sqrt_add hx).const_mul 2).inv (by positivity)
    simp only [one_div]
    refine this.congr_deriv ?_
    have h4 : √(x + δ) ^ 2 = x + δ := Real.sq_sqrt hx.le
    field_simp
    nlinarith
  refine ((h2.mul ((hasDerivAt_sqrt_add hx).sub_const (2 * d))).add (h1.mul h3)).congr_deriv ?_
  rw [decayProfile'']
  field_simp
  ring

/-- `CS.exists_decayWeight` at a real level `ν` instead of a natural number `n`. -/
theorem exists_decayWeight_real {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → 16 / d ^ 2 ≤ ν → ∃ G : ℂ → ℝ, ContDiff ℝ 2 G ∧
      (∀ t, min (2 * d) ‖t‖ ≤ G t) ∧ (∀ t, G t ≤ 2 * d) ∧ (∀ t, d ≤ ‖t‖ → G t = 2 * d) ∧
      (∀ t, ‖t‖ ≤ 2 / √ν → G t ≤ 3 / √ν) ∧ (∀ t, ‖fderiv ℝ G t‖ ≤ C) ∧
      (∀ t, |ddbar G t| ≤ C * √ν) ∧ ∀ t, d ≤ ‖t‖ → ddbar G t = 0 := by
  -- bounds of the derivatives of the cutoff
  have hc1 : Continuous (deriv (cutSq d)) :=
    ((contDiff_infty_iff_deriv.1 (contDiff_cutSq d)).2).continuous
  have hc2 : Continuous (deriv (deriv (cutSq d))) :=
    ((contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 (contDiff_cutSq d)).2).2).continuous
  obtain ⟨S₁, hS₁⟩ := (isCompact_Icc (a := 0) (b := d ^ 2)).exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨S₂, hS₂⟩ := (isCompact_Icc (a := 0) (b := d ^ 2)).exists_bound_of_continuousOn
    hc2.continuousOn
  have h0m : (0 : ℝ) ∈ Icc 0 (d ^ 2) := ⟨le_rfl, by positivity⟩
  have hS₁0 : 0 ≤ S₁ := (norm_nonneg _).trans (hS₁ 0 h0m)
  have hS₂0 : 0 ≤ S₂ := (norm_nonneg _).trans (hS₂ 0 h0m)
  refine ⟨2 * (S₁ * (2 * d) * d + 1) + (S₁ * (2 * d) + 1) + d ^ 2 * (S₂ * (2 * d)) + d * S₁ + 1,
    by positivity, fun ν hn1 hnd => ?_⟩
  have hn0 : (0 : ℝ) < ν := by linarith
  have hsn : 1 ≤ √ν := Real.one_le_sqrt.2 hn1
  have hsn0 : 0 < √ν := by linarith
  set δ : ℝ := 1 / ν with hδ
  have hδ0 : 0 < δ := by positivity
  have hδd : δ ≤ d ^ 2 / 16 := by
    rw [hδ, div_le_div_iff₀ hn0 (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hnd
    linarith
  have hsδ : √δ = 1 / √ν := by rw [hδ, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hσ0 : ∀ x, 0 ≤ cutSq d x := fun x => Real.smoothTransition.nonneg _
  have hσ1 : ∀ x, cutSq d x ≤ 1 := fun x => Real.smoothTransition.le_one _
  -- facts for `x ≥ 0`
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < x + δ := fun x hx => by linarith
  have hlow : ∀ x : ℝ, 0 ≤ x → 1 / √ν ≤ √(x + δ) := fun x hx => by
    rw [← hsδ]; exact Real.sqrt_le_sqrt (by linarith)
  have hinv : ∀ x : ℝ, 0 ≤ x → 1 / √(x + δ) ≤ √ν := fun x hx => by
    have := hlow x hx
    rw [div_le_iff₀ (Real.sqrt_pos.2 (hpos x hx))]
    rw [div_le_iff₀ hsn0] at this
    linarith
  have hup : ∀ x : ℝ, x ≤ d ^ 2 → √(x + δ) ≤ 2 * d := fun x hx =>
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg d]⟩
  have habs : ∀ x : ℝ, x ≤ d ^ 2 → |√(x + δ) - 2 * d| ≤ 2 * d := fun x hx =>
    abs_le.2 ⟨by linarith [Real.sqrt_nonneg (x + δ)], by linarith [hup x hx]⟩
  have hsx : ∀ x : ℝ, 0 ≤ x → √x ≤ √(x + δ) := fun x _hx => Real.sqrt_le_sqrt (by linarith)
  -- the profile is constant for `x > d² / 2`
  have hconst : ∀ x : ℝ, d ^ 2 / 2 < x → decayProfile d δ =ᶠ[𝓝 x] fun _ => 2 * d := fun x hx => by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [decayProfile, cutSq_eq_zero hd hy.le]; ring
  have hd2 : d ^ 2 / 2 < d ^ 2 := by have : 0 < d ^ 2 := by positivity
                                     linarith
  -- bounds of the derivatives of the profile
  have hb1 : ∀ x : ℝ, 0 ≤ x → x ≤ d ^ 2 → |decayProfile' d δ x| ≤
      S₁ * (2 * d) + 1 / (2 * √(x + δ)) := fun x hx hxd => by
    rw [decayProfile']
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hS₁ x ⟨hx, hxd⟩) (habs x hxd) (abs_nonneg _) hS₁0
    · rw [abs_mul, abs_of_nonneg (hσ0 x), abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (hσ1 x)
  have hb2 : ∀ x : ℝ, 0 ≤ x → x ≤ d ^ 2 → |x * decayProfile'' d δ x| ≤
      d ^ 2 * (S₂ * (2 * d)) + d * S₁ + √ν := fun x hx hxd => by
    have hs := Real.sqrt_pos.2 (hpos x hx)
    have hxs : x / √(x + δ) ≤ √x := by
      rw [div_le_iff₀ hs]
      calc x = √x * √x := (Real.mul_self_sqrt hx).symm
        _ ≤ _ := by gcongr; linarith
    have hxd' : √x ≤ d := Real.sqrt_le_iff.2 ⟨hd.le, hxd⟩
    have e : x * decayProfile'' d δ x =
        x * (deriv (deriv (cutSq d)) x * (√(x + δ) - 2 * d)) +
          x / √(x + δ) * deriv (cutSq d) x -
          cutSq d x * (x / (x + δ) * (1 / √(x + δ)) / 4) := by
      rw [decayProfile'']; have := (hpos x hx).ne'; field_simp
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hx]
      exact mul_le_mul hxd (mul_le_mul (hS₂ x ⟨hx, hxd⟩) (habs x hxd) (abs_nonneg _) hS₂0)
        (by positivity) (by positivity)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hxs.trans hxd') (hS₁ x ⟨hx, hxd⟩) (abs_nonneg _) hd.le
    · have h1 : x / (x + δ) ≤ 1 := by rw [div_le_one (hpos x hx)]; linarith
      rw [abs_mul, abs_of_nonneg (hσ0 x), abs_of_nonneg (by positivity)]
      calc _ ≤ 1 * (1 * √ν / 4) := by
            gcongr
            · exact hσ1 x
            · exact hinv x hx
        _ ≤ √ν := by linarith
  set G : ℂ → ℝ := fun t => decayProfile d δ (‖t‖ ^ 2) with hG
  have hCD : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ 2 (decayProfile d δ) x := fun x hx =>
    ((contDiff_two_cutSq d).contDiffAt.mul
      (((contDiffAt_id.add contDiffAt_const).sqrt (hpos x hx).ne').sub contDiffAt_const)).add
        contDiffAt_const
  have hGc : ContDiff ℝ 2 G := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := decayProfile d δ) (f := fun t : ℂ => ‖t‖ ^ 2) t
      (hCD (‖t‖ ^ 2) (sq_nonneg _)) (contDiff_norm_sq ℝ).contDiffAt
  have hddG : ∀ t : ℂ, ddbar G t = decayProfile' d δ (‖t‖ ^ 2) +
      ‖t‖ ^ 2 * decayProfile'' d δ (‖t‖ ^ 2) := fun t => by
    have hx := hpos _ (sq_nonneg ‖t‖)
    have h1 : deriv (decayProfile d δ) =ᶠ[𝓝 (‖t‖ ^ 2)] decayProfile' d δ := by
      filter_upwards [lt_mem_nhds (show -δ < ‖t‖ ^ 2 by linarith)] with y hy
      exact (hasDerivAt_decayProfile (by linarith)).deriv
    rw [hG, ddbar_comp_norm_sq (hCD _ (sq_nonneg _)), h1.deriv_eq, h1.self_of_nhds,
      (hasDerivAt_decayProfile' hx).deriv]
  have hsqd : ∀ t : ℂ, d ≤ ‖t‖ → d ^ 2 / 2 < ‖t‖ ^ 2 := fun t ht => by
    have : d ^ 2 ≤ ‖t‖ ^ 2 := by gcongr
    linarith
  have hGev : ∀ t : ℂ, d ≤ ‖t‖ → G =ᶠ[𝓝 t] fun _ => 2 * d := fun t ht =>
    ((contDiff_norm_sq ℝ (E := ℂ) (n := 0)).continuous.tendsto t).eventually
      (hconst _ (hsqd t ht))
  have hdd0 : ∀ t : ℂ, d ≤ ‖t‖ → ddbar G t = 0 := fun t ht => by
    rw [ddbar, (InnerProductSpace.laplacian_congr_nhds (hGev t ht)).self_of_nhds]
    exact ddbar_const (2 * d) t
  refine ⟨G, hGc, fun t => ?_, fun t => ?_, fun t ht => (hGev t ht).self_of_nhds, fun t ht => ?_,
    fun t => ?_, fun t => ?_, hdd0⟩
  · -- lower bound
    have h1 := hsx (‖t‖ ^ 2) (sq_nonneg _)
    rw [Real.sqrt_sq (norm_nonneg _)] at h1
    have h2 := hσ0 (‖t‖ ^ 2)
    have h3 := hσ1 (‖t‖ ^ 2)
    have e : G t = cutSq d (‖t‖ ^ 2) * √(‖t‖ ^ 2 + δ) + (1 - cutSq d (‖t‖ ^ 2)) * (2 * d) := by
      simp only [hG, decayProfile]; ring
    rw [e]
    calc min (2 * d) ‖t‖ = cutSq d (‖t‖ ^ 2) * min (2 * d) ‖t‖ +
          (1 - cutSq d (‖t‖ ^ 2)) * min (2 * d) ‖t‖ := by ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h1) h2)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
  · -- upper bound
    rcases le_or_gt (‖t‖ ^ 2) (d ^ 2) with h | h
    · have h1 := hup _ h
      have h2 : cutSq d (‖t‖ ^ 2) * (√(‖t‖ ^ 2 + δ) - 2 * d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hσ0 _) (by linarith)
      simp only [hG, decayProfile]; linarith
    · have := (hconst (‖t‖ ^ 2) (hd2.trans h)).self_of_nhds
      exact this.le
  · -- near the origin
    have h1 : ‖t‖ ^ 2 ≤ 4 * δ := by
      calc ‖t‖ ^ 2 ≤ (2 / √ν) ^ 2 := by gcongr
        _ = 4 * δ := by rw [div_pow, Real.sq_sqrt hn0.le, hδ]; ring
    have h2 : G t = √(‖t‖ ^ 2 + δ) := by
      simp only [hG, decayProfile, cutSq_eq_one hd (show ‖t‖ ^ 2 ≤ d ^ 2 / 4 by linarith)]; ring
    rw [h2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hn0.le]
    calc _ ≤ 9 * δ := by linarith
      _ = _ := by rw [hδ]; ring
  · -- the gradient
    rcases le_or_gt d ‖t‖ with h | h
    · rw [(hGev t h).fderiv_eq, fderiv_const_apply, norm_zero]
      positivity
    · have hx := hpos _ (sq_nonneg ‖t‖)
      have hfd : HasFDerivAt G (decayProfile' d δ (‖t‖ ^ 2) • (2 • innerSL ℝ t : ℂ →L[ℝ] ℝ)) t :=
        HasDerivAt.comp_hasFDerivAt (h₂ := decayProfile d δ) (f := fun t : ℂ => ‖t‖ ^ 2) t
          (hasDerivAt_decayProfile hx) (hasStrictFDerivAt_norm_sq t).hasFDerivAt
      have h1 := hb1 (‖t‖ ^ 2) (sq_nonneg _) (by gcongr)
      have h2 : 1 / (2 * √(‖t‖ ^ 2 + δ)) * ‖t‖ ≤ 1 / 2 := by
        have h3 := hsx (‖t‖ ^ 2) (sq_nonneg _)
        rw [Real.sqrt_sq (norm_nonneg _)] at h3
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h4 : ‖(2 • innerSL ℝ t : ℂ →L[ℝ] ℝ)‖ ≤ 2 * ‖t‖ := by
        rw [two_smul, two_mul]
        exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm])
      rw [hfd.fderiv, norm_smul, Real.norm_eq_abs]
      calc _ ≤ (S₁ * (2 * d) + 1 / (2 * √(‖t‖ ^ 2 + δ))) * (2 * ‖t‖) := by gcongr
        _ = 2 * (S₁ * (2 * d) * ‖t‖ + 1 / (2 * √(‖t‖ ^ 2 + δ)) * ‖t‖) := by ring
        _ ≤ 2 * (S₁ * (2 * d) * d + 1) := by gcongr; linarith
        _ ≤ _ := by
          have h5 : 0 ≤ S₁ * (2 * d) := by positivity
          have h6 : 0 ≤ d ^ 2 * (S₂ * (2 * d)) := by positivity
          linarith
  · -- the Laplacian
    rcases le_or_gt (‖t‖ ^ 2) (d ^ 2) with h | h
    · rw [hddG]
      have h1 := hb1 _ (sq_nonneg ‖t‖) h
      have h2 := hb2 _ (sq_nonneg ‖t‖) h
      have h3 := hinv _ (sq_nonneg ‖t‖)
      have h4 : 1 / (2 * √(‖t‖ ^ 2 + δ)) ≤ √ν := by
        calc _ = 1 / √(‖t‖ ^ 2 + δ) / 2 := by ring
          _ ≤ √ν / 2 := by gcongr
          _ ≤ √ν := by linarith
      have h5 : 0 ≤ S₁ * (2 * d) := by positivity
      have h6 : 0 ≤ d ^ 2 * (S₂ * (2 * d)) := by positivity
      have h7 : 0 ≤ d * S₁ := by positivity
      have h8 : 0 ≤ S₁ * (2 * d) * d := by positivity
      refine (abs_add_le _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hsn h5, mul_le_mul_of_nonneg_left hsn h6,
        mul_le_mul_of_nonneg_left hsn h7, mul_nonneg h8 hsn0.le]
    · rw [hdd0 t (le_of_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h)), abs_zero]
      positivity

/-- **The weight of the decay estimate** (blueprint M18, §7). -/
theorem exists_decayWeight (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → 16 / d ^ 2 ≤ n → ∃ G : ℂ → ℝ, ContDiff ℝ 2 G ∧
      (∀ t, min (2 * d) ‖t‖ ≤ G t) ∧ (∀ t, G t ≤ 2 * d) ∧ (∀ t, d ≤ ‖t‖ → G t = 2 * d) ∧
      (∀ t, ‖t‖ ≤ 2 / √n → G t ≤ 3 / √n) ∧ (∀ t, ‖fderiv ℝ G t‖ ≤ C) ∧
      (∀ t, |ddbar G t| ≤ C * √n) ∧ ∀ t, d ≤ ‖t‖ → ddbar G t = 0 := by
  obtain ⟨C, hC, h⟩ := exists_decayWeight_real hd
  exact ⟨C, hC, fun n hn hnd => h n (by exact_mod_cast hn) hnd⟩

end CS
