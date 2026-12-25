/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Chart.Cone

/-!
# The exterior conformal map on the unit circle

`blueprint/M20_ExteriorChart.md`, E8 and E9. Let `S` be compact with `C²` boundary
(`CS.IsEdgeParam`) and let `ψ` be holomorphic on `{r < |ζ|}`, `r < 1`, a conformal map of
`{1 < |ζ|}` onto `Sᶜ`. Then `ψ` maps the unit circle bijectively onto `∂S`, `ψ' ≠ 0` there, and
`ν (ψ ζ) = ζ ψ'(ζ) / |ψ'(ζ)|` (`CS.IsEdgeParam.exteriorMap_boundary`).

The derivative does not vanish because `S` contains, near a boundary point, cones of opening
almost `π` (E7), while `ψ` maps a half disc outside the unit disc into `Sᶜ`.
-/

open Metric Set Filter Complex Bornology
open scoped Topology Real ComplexConjugate

namespace CS

variable {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {ψ : ℂ → ℂ}

namespace Edge

/-! ## Algebra of the leading coefficient -/

/-- `|1 + t w| > 1` if `t > 0` and `Re w > 0`. -/
theorem one_lt_norm_one_add_mul {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 < t) :
    1 < ‖1 + (t : ℂ) * w‖ := by
  refine lt_of_lt_of_le ?_ (re_le_norm _)
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith [mul_pos ht hw]

/-- If `Re (B w) ≥ 0` on the right half plane, then `B` is a nonnegative real number. -/
theorem im_eq_zero_of_forall_re_nonneg {B : ℂ} (h : ∀ w : ℂ, 0 < w.re → 0 ≤ (B * w).re) :
    B.im = 0 ∧ 0 ≤ B.re := by
  have h1 : 0 ≤ B.re := by simpa using h 1 (by simp)
  refine ⟨?_, h1⟩
  by_contra hB
  have := h ⟨1, (B.re + 1) / B.im⟩ (by simp)
  rw [mul_re, mul_div_cancel₀ _ hB] at this
  linarith

/-- If `m ≥ 2` and `Re (B w ^ m) ≥ 0` on the right half plane, then `B = 0`. -/
theorem eq_zero_of_forall_re_pow_nonneg {B : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ w : ℂ, 0 < w.re → 0 ≤ (B * w ^ m).re) : B = 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have key : ∀ θ : ℝ, |θ| < π → 0 ≤ B.re * Real.cos θ - B.im * Real.sin θ := fun θ hθ => by
    have h1 : |θ / m| < π / 2 := by
      rw [abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]
      nlinarith [Real.pi_pos]
    have h2 := h (exp ((θ / m : ℝ) * I)) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 h1).1], (abs_lt.1 h1).2⟩)
    rwa [← exp_natCast_mul, show (m : ℂ) * ((θ / m : ℝ) * I) = (θ : ℝ) * I by
      push_cast; field_simp, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at h2
  have hπ := Real.pi_pos
  have h0 := key 0 (by simpa using hπ)
  have h1 := key (π - π / 3) (by rw [abs_of_pos] <;> linarith)
  have h2 := key (-(π - π / 3)) (by rw [abs_neg, abs_of_pos] <;> linarith)
  rw [Real.cos_neg, Real.sin_neg] at h2
  rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h1 h2
  rw [Real.cos_zero, Real.sin_zero] at h0
  have h3 : 0 < √(3 : ℝ) := by positivity
  have hre : B.re = 0 := by linarith
  have him : B.im = 0 := by
    rw [hre] at h1 h2
    have e1 : B.im * √3 = 0 := by linarith
    exact (mul_eq_zero.1 e1).resolve_right h3.ne'
  exact Complex.ext hre him

end Edge

/-! ## The derivative and the normal (E8.2-5) -/

/-- The key inequality (M20, E8, (*)). If near `ζ₀`, `|ζ₀| = 1`,
`ψ ζ - ψ ζ₀ = (ζ - ζ₀) ^ m k(ζ)` with `k` continuous at `ζ₀`, `ψ ζ₀ ∈ ∂S` and `ψ` maps
`{1 < |ζ|}` into `Sᶜ`, then `Re (ζ₀ ^ m k(ζ₀) conj ν(ψ ζ₀) w ^ m) ≥ 0` for `Re w > 0`. -/
theorem IsEdgeParam.re_leadingCoeff_nonneg (h : IsEdgeParam S ν γ L) {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1)
    (ha : ψ ζ₀ ∈ frontier S) (hout : ∀ ζ : ℂ, 1 < ‖ζ‖ → ψ ζ ∉ S) {m : ℕ} {k : ℂ → ℂ}
    (hk : ContinuousAt k ζ₀)
    (hψ : ∀ᶠ ζ in 𝓝 ζ₀, ψ ζ - ψ ζ₀ = (ζ - ζ₀) ^ m * k ζ) {w : ℂ} (hw : 0 < w.re) :
    0 ≤ (ζ₀ ^ m * k ζ₀ * conj (ν (ψ ζ₀)) * w ^ m).re := by
  set n := ν (ψ ζ₀) with hn
  have hn1 : ‖n‖ = 1 := h.norm_normal_of_mem ha
  by_contra! hneg
  set b := ζ₀ ^ m * k ζ₀ * conj n * w ^ m with hb
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hneg; simp at hneg
  have hκ : 0 < -b.re / (2 * ‖b‖) := div_pos (by linarith) (by positivity)
  set e : ℝ → ℂ := fun t => ζ₀ * (1 + (t : ℂ) * w) with he
  have hec : Continuous e := by fun_prop
  have he0 : Tendsto e (𝓝[>] 0) (𝓝 ζ₀) := by
    have := hec.tendsto 0
    simp only [he, ofReal_zero, zero_mul, add_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hψc : ContinuousAt ψ ζ₀ := by
    have h1 : ContinuousAt (fun ζ => ψ ζ₀ + (ζ - ζ₀) ^ m * k ζ) ζ₀ := by fun_prop
    refine h1.congr ?_
    filter_upwards [hψ] with ζ hζ
    rw [← hζ]; ring
  have hF : Tendsto (fun t => ζ₀ ^ m * k (e t) * conj n * w ^ m) (𝓝[>] 0) (𝓝 b) :=
    (((hk.tendsto.comp he0).const_mul _).mul_const _).mul_const _
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (ζ₀ ^ m * k (e t) * conj n * w ^ m).re <
      -(-b.re / (2 * ‖b‖)) * ‖ζ₀ ^ m * k (e t) * conj n * w ^ m‖ := by
    refine ((continuous_re.tendsto b).comp hF).eventually_lt (hF.norm.const_mul _) ?_
    have : -(-b.re / (2 * ‖b‖)) * ‖b‖ = b.re / 2 := by field_simp
    rw [this]; linarith
  have hcone := (hψc.tendsto.comp he0).eventually (h.eventually_mem_of_re_lt ha hκ)
  obtain ⟨t, ht1, ht2, ht3, ht⟩ :=
    (hlt.and (hcone.and ((he0.eventually hψ).and self_mem_nhdsWithin))).exists
  have ht : 0 < t := ht
  refine hout (e t) ?_ (ht2 ?_)
  · rw [he]; simp only
    rw [norm_mul, hζ₀, one_mul]
    exact Edge.one_lt_norm_one_add_mul hw ht
  · have h1 : (ψ (e t) - ψ ζ₀) * conj n =
        ((t ^ m : ℝ) : ℂ) * (ζ₀ ^ m * k (e t) * conj n * w ^ m) := by
      rw [ht3, show e t - ζ₀ = t * (ζ₀ * w) by simp only [he]; ring]
      push_cast; ring
    have h2 : ‖ψ (e t) - ψ ζ₀‖ = t ^ m * ‖ζ₀ ^ m * k (e t) * conj n * w ^ m‖ := by
      have := congrArg norm h1
      rwa [norm_mul, norm_conj, hn1, mul_one, norm_mul, norm_real,
        Real.norm_of_nonneg (by positivity)] at this
    simp only [Function.comp_apply]
    rw [← hn, h1, h2, re_ofReal_mul, mul_left_comm]
    exact mul_lt_mul_of_pos_left ht1 (by positivity)

/-- **The derivative on the circle and the normal** (M20, E8, 2-5), at one point `ζ₀`. -/
theorem IsEdgeParam.deriv_ne_zero_and_normal_eq (h : IsEdgeParam S ν γ L) (hS : IsClosed S)
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) (hψ : AnalyticAt ℂ ψ ζ₀) (ha : ψ ζ₀ ∈ frontier S)
    (hout : ∀ ζ : ℂ, 1 < ‖ζ‖ → ψ ζ ∉ S) :
    deriv ψ ζ₀ ≠ 0 ∧ ν (ψ ζ₀) = ζ₀ * deriv ψ ζ₀ / (‖deriv ψ ζ₀‖ : ℂ) := by
  have hn1 : ‖ν (ψ ζ₀)‖ = 1 := h.norm_normal_of_mem ha
  have hζ0 : ζ₀ ≠ 0 := norm_pos_iff.1 (by rw [hζ₀]; exact one_pos)
  have hf : AnalyticAt ℂ (fun ζ => ψ ζ - ψ ζ₀) ζ₀ := hψ.sub analyticAt_const
  have hnc : ¬∀ᶠ ζ in 𝓝 ζ₀, ψ ζ - ψ ζ₀ = 0 := fun hc => by
    have h1 : Tendsto (fun t : ℝ => ζ₀ * (1 + (t : ℂ) * 1)) (𝓝[>] 0) (𝓝 ζ₀) := by
      have : Continuous fun t : ℝ => ζ₀ * (1 + (t : ℂ) * 1) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht⟩ := ((h1.eventually hc).and self_mem_nhdsWithin).exists
    refine hout _ ?_ (sub_eq_zero.1 ht1 ▸ hS.frontier_subset ha)
    rw [norm_mul, hζ₀, one_mul]
    exact Edge.one_lt_norm_one_add_mul (by simp) ht
  obtain ⟨m, k, hk, hk0, hψk⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnc
  simp only [smul_eq_mul] at hψk
  have hB : ζ₀ ^ m * k ζ₀ * conj (ν (ψ ζ₀)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hζ0) hk0) fun h0 => ?_
    rw [← norm_eq_zero, norm_conj, hn1] at h0
    exact one_ne_zero h0
  have key := fun (w : ℂ) (hw : 0 < w.re) =>
    h.re_leadingCoeff_nonneg hζ₀ ha hout hk.continuousAt hψk hw
  have hm0 : m ≠ 0 := fun h0 => hk0 (by
    have := hψk.self_of_nhds
    simpa [h0] using this.symm)
  have hm1 : m = 1 := by
    by_contra hne
    exact hB (Edge.eq_zero_of_forall_re_pow_nonneg (by omega) key)
  subst hm1
  simp only [pow_one] at key hB hψk
  have hder : deriv ψ ζ₀ = k ζ₀ := by
    have h1 : HasDerivAt (fun ζ => (ζ - ζ₀) * k ζ + ψ ζ₀)
        (1 * k ζ₀ + (ζ₀ - ζ₀) * deriv k ζ₀) ζ₀ :=
      (((hasDerivAt_id ζ₀).sub_const ζ₀).mul hk.differentiableAt.hasDerivAt).add_const _
    rw [sub_self, zero_mul, add_zero, one_mul] at h1
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hψk] with ζ hζ
    rw [← hζ]; ring
  rw [hder]
  refine ⟨hk0, ?_⟩
  obtain ⟨him, hre⟩ := Edge.im_eq_zero_of_forall_re_nonneg key
  set B := ζ₀ * k ζ₀ * conj (ν (ψ ζ₀)) with hBdef
  have hBn : B = (‖k ζ₀‖ : ℂ) := by
    have h1 : B = (B.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have h2 : ‖B‖ = ‖k ζ₀‖ := by rw [hBdef]; simp [hζ₀, hn1]
    rw [← h2, h1, norm_real, Real.norm_of_nonneg hre]
  have hν : ν (ψ ζ₀) * conj (ν (ψ ζ₀)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hn1]; simp
  have hkn : (‖k ζ₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hk0
  rw [eq_div_iff hkn, ← hBn, hBdef]
  linear_combination (ζ₀ * k ζ₀) * hν

/-! ## The image of the circle (E8.1) -/

/-- `ψ` maps the unit circle into `∂S` (M20, E8, 1). -/
theorem Edge.map_sphere_subset_frontier (hne : S.Nonempty)
    (hψ : ∀ ζ ∈ sphere (0 : ℂ) 1, ContinuousAt ψ ζ) (hout : ∀ ζ : ℂ, 1 < ‖ζ‖ → ψ ζ ∉ S)
    (hp : ∀ ε > 0, ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ → infDist (ψ ζ) S < ε) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : ψ ζ ∈ frontier S := by
  have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
  have he : Tendsto (fun t : ℝ => ζ * (1 + (t : ℂ) * 1)) (𝓝[>] 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ => ζ * (1 + (t : ℂ) * 1) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hψe := (hψ ζ hζ).tendsto.comp he
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < ‖ζ * (1 + (t : ℂ) * 1)‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_mul, hζ1, one_mul]
    exact Edge.one_lt_norm_one_add_mul (by simp) ht
  rw [frontier_eq_closure_inter_closure]
  refine ⟨?_, mem_closure_of_tendsto hψe (hgt.mono fun t ht => hout _ ht)⟩
  rw [mem_closure_iff_infDist_zero hne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
  rw [zero_add]
  obtain ⟨τ, hτ, hτ'⟩ := hp ε hε
  refine le_of_tendsto (((continuous_infDist_pt S).tendsto _).comp hψe) ?_
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖ζ * (1 + (t : ℂ) * 1)‖ < 1 + τ :=
    he.norm.eventually_lt_const (by rw [hζ1]; linarith)
  filter_upwards [hgt, hlt] with t h1 h2
  exact (hτ' _ h1 h2).le

/-- `ψ ζ → ∞` as `ζ → ∞`, if `ψ ζ / ζ` has a nonzero limit. -/
theorem Edge.tendsto_norm_atTop_of_div {c : ℂ} (hc : c ≠ 0)
    (ht : Tendsto (fun ζ => ψ ζ / ζ) (cobounded ℂ) (𝓝 c)) :
    Tendsto (fun ζ => ‖ψ ζ‖) (cobounded ℂ) atTop := by
  have h1 := ht.norm.pos_mul_atTop (norm_pos_iff.2 hc) (tendsto_norm_cobounded_atTop (E := ℂ))
  refine h1.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with ζ hζ
  rw [norm_div, div_mul_cancel₀ _ hζ.ne']

/-- Every point of `∂S` is attained on the unit circle (M20, E8, 1). -/
theorem Edge.frontier_subset_image_sphere (hS : IsClosed S)
    (hψ : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → ContinuousAt ψ ζ) (him : ψ '' {ζ | 1 < ‖ζ‖} = Sᶜ)
    (ht : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun ζ => ψ ζ / ζ) (cobounded ℂ) (𝓝 c)) :
    frontier S ⊆ ψ '' sphere 0 1 := by
  intro a ha
  obtain ⟨c, hc, ht⟩ := ht
  obtain ⟨M, -, hM⟩ := hasBasis_cobounded_norm.eventually_iff.1
    ((Edge.tendsto_norm_atTop_of_div hc ht).eventually_gt_atTop (‖a‖ + 1))
  set K : Set ℂ := closedBall 0 M ∩ {ζ | 1 ≤ ‖ζ‖}
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKi : IsCompact (ψ '' K) :=
    hKc.image_of_continuousOn fun ζ hζ => (hψ ζ hζ.2).continuousWithinAt
  have ha' : a ∈ closure Sᶜ := (frontier_eq_closure_inter_closure (s := S) ▸ ha).2
  have hmem : a ∈ closure (ψ '' K) := by
    rw [mem_closure_iff_nhds] at ha' ⊢
    intro t ht
    obtain ⟨z, ⟨hzt, hzb⟩, hzS⟩ := ha' (t ∩ ball a 1) (inter_mem ht (ball_mem_nhds a one_pos))
    obtain ⟨ζ, hζ, rfl⟩ := him ▸ hzS
    refine ⟨ψ ζ, hzt, ζ, ⟨?_, (show 1 < ‖ζ‖ from hζ).le⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    have h1 : ‖a‖ + 1 < ‖ψ ζ‖ := hM hlt.le
    have h2 : ‖ψ ζ - a‖ < 1 := by simpa [dist_eq_norm] using hzb
    have h3 := norm_sub_norm_le (ψ ζ) a
    linarith
  obtain ⟨ζ, hζ, rfl⟩ := hKi.isClosed.closure_eq ▸ hmem
  refine ⟨ζ, ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (not_lt.1 fun hlt => ?_) hζ.2
  have : ψ ζ ∈ Sᶜ := him ▸ mem_image_of_mem ψ hlt
  exact this (hS.frontier_subset ha)

/-! ## Injectivity on the circle (E9) -/

/-- The preimage near `ζ₀` of the normal segment at `ψ ζ₀` starts outside the unit disc
(M20, E9). -/
theorem Edge.exists_lift_normal {ζ₀ n : ℂ} (hζ₀ : ‖ζ₀‖ = 1) (hψ : AnalyticAt ℂ ψ ζ₀)
    (hd : deriv ψ ζ₀ ≠ 0) (hn : n = ζ₀ * deriv ψ ζ₀ / (‖deriv ψ ζ₀‖ : ℂ)) :
    ∃ e : ℝ → ℂ, Tendsto e (𝓝[>] 0) (𝓝 ζ₀) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < ‖e t‖ ∧ ψ (e t) = ψ ζ₀ + t * n := by
  have hs : HasStrictDerivAt ψ (deriv ψ ζ₀) ζ₀ := hψ.hasStrictDerivAt
  set g := hs.localInverse ψ _ ζ₀ hd
  have hg0 : g (ψ ζ₀) = ζ₀ := (hs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
  have hgr : ∀ᶠ y in 𝓝 (ψ ζ₀), ψ (g y) = y :=
    (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
  have hgd : HasDerivAt g (deriv ψ ζ₀)⁻¹ (ψ ζ₀) := (hs.to_localInverse hd).hasDerivAt
  have hN : 0 < ‖deriv ψ ζ₀‖ := norm_pos_iff.2 hd
  have hN' : (‖deriv ψ ζ₀‖ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set l : ℝ → ℂ := fun t => ψ ζ₀ + (t : ℂ) * n with hl
  have hl0 : l 0 = ψ ζ₀ := by simp [hl]
  have hld : HasDerivAt l n 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const n).const_add (ψ ζ₀)
    exact this.congr_deriv (by simp)
  have hed : HasDerivAt (g ∘ l) (ζ₀ / (‖deriv ψ ζ₀‖ : ℂ)) 0 := by
    have h1 := (hl0 ▸ hgd : HasDerivAt g (deriv ψ ζ₀)⁻¹ (l 0)).comp (0 : ℝ) hld
    convert h1 using 1
    rw [hn]; field_simp
  have he0 : (g ∘ l) 0 = ζ₀ := by rw [Function.comp_apply, hl0, hg0]
  have hsq : HasDerivAt (fun t => ‖(g ∘ l) t‖ ^ 2) (2 / ‖deriv ψ ζ₀‖) 0 := by
    have h1 := hed.norm_sq
    convert h1 using 1
    rw [he0, Complex.inner, div_mul_eq_mul_div, mul_conj, normSq_eq_norm_sq, hζ₀,
      ← ofReal_div, ofReal_re]
    ring
  refine ⟨g ∘ l, ?_, ?_⟩
  · have := hed.continuousAt.tendsto
    rw [he0] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hl' : Tendsto l (𝓝[>] 0) (𝓝 (ψ ζ₀)) := by
      have := hld.continuousAt.tendsto
      rw [hl0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hpos := hsq.tendsto_slope_zero_right.eventually_const_lt
      (show 0 < 2 / ‖deriv ψ ζ₀‖ by positivity)
    filter_upwards [hl'.eventually hgr, hpos, self_mem_nhdsWithin] with t h1 h2 ht
    refine ⟨?_, h1⟩
    have ht : 0 < t := ht
    rw [he0, hζ₀, zero_add, smul_eq_mul, one_pow] at h2
    have h3 := pos_of_mul_pos_right h2 (inv_pos.2 ht).le
    nlinarith [norm_nonneg ((g ∘ l) t)]

/-- **The exterior map on the unit circle** (M20, E8 and E9). Let `S` be compact with `C²`
boundary, and `ψ` holomorphic on `{r < |ζ|}`, `r < 1`, a conformal map of `{1 < |ζ|}` onto `Sᶜ`
which fixes `∞` and is proper. Then `ψ` is a bijection of the unit circle onto `∂S`, with
`ψ' ≠ 0` there, and `ζ ψ'(ζ) / |ψ'(ζ)|` is the outward normal at `ψ ζ`. -/
theorem IsEdgeParam.exteriorMap_boundary {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}
    (h : IsEdgeParam S ν γ L) (hS : IsCompact S) {ψ : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hd : DifferentiableOn ℂ ψ {ζ | r < ‖ζ‖}) (hi : InjOn ψ {ζ | 1 < ‖ζ‖})
    (him : ψ '' {ζ | 1 < ‖ζ‖} = Sᶜ)
    (ht : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun ζ => ψ ζ / ζ) (cobounded ℂ) (𝓝 c))
    (hp : ∀ ε > 0, ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ → infDist (ψ ζ) S < ε) :
    ψ '' sphere 0 1 = frontier S ∧ InjOn ψ (sphere 0 1) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, deriv ψ ζ ≠ 0 ∧
        ν (ψ ζ) = ζ * deriv ψ ζ / (‖deriv ψ ζ‖ : ℂ) := by
  have hSc := hS.isClosed
  have han : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → AnalyticAt ℂ ψ ζ := fun ζ hζ =>
    hd.analyticAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hr.trans_le hζ))
  have hout : ∀ ζ : ℂ, 1 < ‖ζ‖ → ψ ζ ∉ S := fun ζ hζ => by
    have : ψ ζ ∈ Sᶜ := him ▸ mem_image_of_mem ψ hζ
    exact this
  have hne : S.Nonempty := ⟨γ 0, hSc.frontier_subset (h.range_eq ▸ mem_range_self 0)⟩
  have hn : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖ζ‖ = 1 := fun ζ hζ => by simpa using hζ
  have hmaps : ∀ ζ ∈ sphere (0 : ℂ) 1, ψ ζ ∈ frontier S := fun ζ hζ =>
    Edge.map_sphere_subset_frontier hne (fun ζ hζ => (han ζ (hn ζ hζ).ge).continuousAt)
      hout hp hζ
  have hder : ∀ ζ ∈ sphere (0 : ℂ) 1, deriv ψ ζ ≠ 0 ∧
      ν (ψ ζ) = ζ * deriv ψ ζ / (‖deriv ψ ζ‖ : ℂ) := fun ζ hζ =>
    h.deriv_ne_zero_and_normal_eq hSc (hn ζ hζ) (han ζ (hn ζ hζ).ge) (hmaps ζ hζ) hout
  refine ⟨Subset.antisymm (image_subset_iff.2 hmaps)
    (Edge.frontier_subset_image_sphere hSc (fun ζ hζ => (han ζ hζ).continuousAt) him ht), ?_,
    hder⟩
  intro ζ₁ h₁ ζ₂ h₂ heq
  obtain ⟨e₁, he₁, hE₁⟩ := Edge.exists_lift_normal (hn ζ₁ h₁) (han ζ₁ (hn ζ₁ h₁).ge)
    (hder ζ₁ h₁).1 (hder ζ₁ h₁).2
  obtain ⟨e₂, he₂, hE₂⟩ := Edge.exists_lift_normal (hn ζ₂ h₂) (han ζ₂ (hn ζ₂ h₂).ge)
    (hder ζ₂ h₂).1 (hder ζ₂ h₂).2
  refine tendsto_nhds_unique (he₁.congr' ?_) he₂
  filter_upwards [hE₁, hE₂] with t h3 h4
  exact hi h3.1 h4.1 (by rw [h3.2, h4.2, heq])

end CS
