/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripDataModel
import CountingStatistics.Edge.Contact

/-!
# The strip data of a potential

Blueprint: `blueprint/M19_EdgeKernel.md`, 2.2, 2.3 and `reviews/rv21_M19_A.md`, §3. The main
result is `CS.Edge.exists_isEdgeModel`: a potential with the conditions of Theorem 1.2 has
auxiliary functions `𝒬, E, G₁` whose strip data satisfy `CS.Edge.IsStripData`.
-/

open Metric Set Filter Complex Bornology
open scoped Topology Real

namespace CS
namespace Edge

variable {Q : ℂ → ℝ} {ν ψ Qh Eh Gh Fh : ℂ → ℂ} {ρ₀ R v₀ v₁ : ℝ}

/-- `a(θ) = √ΔQ(ψ(e^{iθ})) |ψ'(e^{iθ})|` -/
noncomputable def edgeA (Q : ℂ → ℝ) (ψ : ℂ → ℂ) (θ : ℝ) : ℝ :=
  √(qLap Q (ψ (eexp 0 θ))) * ‖deriv ψ (eexp 0 θ)‖

/-- `ψ` maps the unit circle to `∂S`. -/
theorem apply_mem_frontier (h : EdgePotential Q ν ψ ρ₀) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ψ ζ ∈ frontier (droplet Q) :=
  h.chart.image_circle ▸ mem_image_of_mem ψ hζ

/-- The unit circle is in the domain of the chart. -/
theorem radius_lt_of_mem_sphere (h : EdgePotential Q ν ψ ρ₀) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : ρ₀ < ‖ζ‖ := by
  rw [mem_sphere_zero_iff_norm.1 hζ]; exact h.chart.radius_lt_one

/-- `ΔQ(ψ) > 0` on the unit circle. -/
theorem chartLap_pos (h : EdgePotential Q ν ψ ρ₀) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    0 < chartLap Q ψ ζ :=
  h.qLap_pos _ ((h.chart.apply_mem_iff (radius_lt_of_mem_sphere h hζ)).2
    (mem_sphere_zero_iff_norm.1 hζ).le)

/-- **The auxiliary functions** (M19, 2.2), on a common disc. -/
theorem exists_auxiliary (h : EdgePotential Q ν ψ ρ₀) :
    ∃ R : ℝ, 1 < R ∧ R ≤ ρ₀⁻¹ ∧ ∃ Qh Eh Gh : ℂ → ℂ, DifferentiableOn ℂ Qh (ball 0 R) ∧
      DifferentiableOn ℂ Eh (ball 0 R) ∧ DifferentiableOn ℂ Gh (ball 0 R) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (Qh ζ⁻¹).re = Q (ψ ζ) ∧
        (Eh ζ⁻¹).re = (Real.log (chartLap Q ψ ζ) - Real.log (chartJac ψ ζ)) * (1 / 4) ∧
        (Gh ζ⁻¹).re = -(1 / 4) * (chartLap Q ψ ζ * chartJac ψ ζ)⁻¹ := by
  have hψ : ∀ ζ ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ ψ ζ := fun ζ hζ =>
    h.chart.analyticAt (radius_lt_of_mem_sphere h hζ)
  have hq : ∀ ζ ∈ sphere (0 : ℂ) 1, AnalyticAt ℝ (chartLap Q ψ) ζ := fun ζ hζ =>
    analyticAt_chartLap (hψ ζ hζ) (h.analytic _ (apply_mem_frontier h hζ))
  have hp : ∀ ζ ∈ sphere (0 : ℂ) 1, AnalyticAt ℝ (chartJac ψ) ζ := fun ζ hζ =>
    analyticAt_chartJac (hψ ζ hζ)
  have hq0 := fun ζ hζ => chartLap_pos h (ζ := ζ) hζ
  have hp0 := fun ζ hζ => chartJac_pos h.chart (radius_lt_of_mem_sphere h (ζ := ζ) hζ)
  obtain ⟨R₁, hR₁, Qh, hQd, hQe⟩ := exists_differentiableOn_re_inv_eq
    (f := fun ζ => Q (ψ ζ)) fun ζ hζ =>
      (h.analytic _ (apply_mem_frontier h hζ)).comp (hψ ζ hζ).restrictScalars
  obtain ⟨R₂, hR₂, Eh, hEd, hEe⟩ := exists_differentiableOn_re_inv_eq
    (f := fun ζ => (Real.log (chartLap Q ψ ζ) - Real.log (chartJac ψ ζ)) * (1 / 4)) fun ζ hζ =>
      (((analyticAt_log (hq0 ζ hζ)).comp (hq ζ hζ)).fun_sub
        ((analyticAt_log (hp0 ζ hζ)).comp (hp ζ hζ))).fun_mul analyticAt_const
  obtain ⟨R₃, hR₃, Gh, hGd, hGe⟩ := exists_differentiableOn_re_inv_eq
    (f := fun ζ => -(1 / 4) * (chartLap Q ψ ζ * chartJac ψ ζ)⁻¹) fun ζ hζ =>
      analyticAt_const.fun_mul
        (((hq ζ hζ).fun_mul (hp ζ hζ)).fun_inv (mul_pos (hq0 ζ hζ) (hp0 ζ hζ)).ne')
  refine ⟨min (min R₁ R₂) (min R₃ ρ₀⁻¹), lt_min (lt_min hR₁ hR₂) (lt_min hR₃
    ((one_lt_inv₀ h.chart.radius_pos).2 h.chart.radius_lt_one)),
    (min_le_right _ _).trans (min_le_right _ _), Qh, Eh, Gh,
    hQd.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))),
    hEd.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))),
    hGd.mono (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))),
    fun ζ hζ => ⟨hQe ζ hζ, hEe ζ hζ, hGe ζ hζ⟩⟩

/-! ### The function `a` -/

/-- `a > 0`. -/
theorem edgeA_pos (h : EdgePotential Q ν ψ ρ₀) (θ : ℝ) : 0 < edgeA Q ψ θ :=
  mul_pos (Real.sqrt_pos.2 (chartLap_pos h (eexp_zero_mem_sphere θ)))
    (norm_pos_iff.2 (h.chart.deriv_ne_zero (radius_lt_of_mem_sphere h (eexp_zero_mem_sphere θ))))

/-- `a² = ΔQ(ψ) |ψ'|²` on the unit circle. -/
theorem edgeA_sq (h : EdgePotential Q ν ψ ρ₀) (θ : ℝ) :
    edgeA Q ψ θ ^ 2 = chartLap Q ψ (eexp 0 θ) * chartJac ψ (eexp 0 θ) := by
  have h1 : √(qLap Q (ψ (eexp 0 θ))) ^ 2 = chartLap Q ψ (eexp 0 θ) :=
    Real.sq_sqrt (chartLap_pos h (eexp_zero_mem_sphere θ)).le
  rw [edgeA, mul_pow, h1, chartJac]

/-- `a` has period `2π`. -/
theorem periodic_edgeA : Function.Periodic (edgeA Q ψ) (2 * π) := fun θ => by
  have : eexp 0 (θ + 2 * π) = eexp 0 θ := by
    rw [eexp, eexp, ← Complex.exp_periodic (((0 : ℝ) : ℂ) + θ * I)]
    push_cast
    ring_nf
  rw [edgeA, this, edgeA]

/-- `a` is of class `C¹`. -/
theorem contDiff_edgeA (h : EdgePotential Q ν ψ ρ₀) : ContDiff ℝ 1 (edgeA Q ψ) := by
  have he : edgeA Q ψ = fun θ => √(chartLap Q ψ (eexp 0 θ) * chartJac ψ (eexp 0 θ)) := by
    funext θ
    rw [← edgeA_sq h, Real.sqrt_sq (edgeA_pos h θ).le]
  rw [he, contDiff_iff_contDiffAt]
  intro θ
  have hζ := eexp_zero_mem_sphere θ
  have hψ := h.chart.analyticAt (radius_lt_of_mem_sphere h hζ)
  have h1 : AnalyticAt ℝ (fun ζ => chartLap Q ψ ζ * chartJac ψ ζ) (eexp 0 θ) :=
    (analyticAt_chartLap hψ (h.analytic _ (apply_mem_frontier h hζ))).fun_mul
      (analyticAt_chartJac hψ)
  have h2 : ContDiff ℝ 1 (eexp 0) := by
    unfold eexp
    exact (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).cexp
  refine ContDiffAt.sqrt (h1.contDiffAt.comp θ h2.contDiffAt) ?_
  rw [← edgeA_sq h]
  exact (pow_pos (edgeA_pos h θ) 2).ne'

/-- A continuous periodic function on `ℝ` is bounded. -/
theorem exists_abs_le_of_periodic_real {g : ℝ → ℝ} (hg : Continuous g)
    (hp : Function.Periodic g (2 * π)) : ∃ C : ℝ, 0 < C ∧ ∀ θ, |g θ| ≤ C := by
  obtain ⟨C, hC, h⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne' hg).exists_pos_norm_le
  exact ⟨C, hC, fun θ => h _ (mem_range_self θ)⟩

/-- Bounds of `a` and of its derivative, `a` being bounded below by `a₀ > 0`. -/
theorem exists_edgeA_bounds (h : EdgePotential Q ν ψ ρ₀) : ∃ a₀ a₁ a₂ : ℝ, 0 < a₀ ∧
    ∀ θ, a₀ ≤ edgeA Q ψ θ ∧ edgeA Q ψ θ ≤ a₁ ∧ |deriv (edgeA Q ψ) θ| ≤ a₂ := by
  have hc := contDiff_edgeA h
  have hp := periodic_edgeA (Q := Q) (ψ := ψ)
  obtain ⟨a₁, -, h1⟩ := exists_abs_le_of_periodic_real hc.continuous hp
  obtain ⟨a₂, -, h2⟩ := exists_abs_le_of_periodic_real (hc.continuous_deriv le_rfl) fun θ => by
    rw [← deriv_comp_add_const, show (fun x => edgeA Q ψ (x + 2 * π)) = edgeA Q ψ from funext hp]
  obtain ⟨b, hb, h3⟩ := exists_abs_le_of_periodic_real
    (hc.continuous.inv₀ fun θ => (edgeA_pos h θ).ne') fun θ => by
      rw [Pi.inv_apply, hp θ, Pi.inv_apply]
  refine ⟨b⁻¹, a₁, a₂, inv_pos.2 hb, fun θ => ⟨?_, (le_abs_self _).trans (h1 θ), h2 θ⟩⟩
  exact inv_le_of_inv_le₀ (edgeA_pos h θ) ((le_abs_self _).trans (h3 θ))

/-! ### The function `𝔇` -/

/-- The contact: `∂_v 𝔇(0, θ) = 0`. -/
theorem dre_modelD_eq_zero {θ C v' : ℝ} (hd : DifferentiableAt ℝ (modelD Q ψ Qh) (θ * I))
    (h0 : modelD Q ψ Qh (θ * I) = 0) (hv' : 0 < v')
    (hC : ∀ v θ : ℝ, 0 ≤ v → v ≤ v' → edgeD Q ψ Qh v θ ≤ C * v ^ 2)
    (hpos : ∀ v θ : ℝ, 0 < v → 0 < edgeD Q ψ Qh v θ) : dre (modelD Q ψ Qh) (θ * I) = 0 := by
  have h1 : HasDerivAt (fun x : ℝ => modelD Q ψ Qh (x + θ * I))
      (dre (modelD Q ψ Qh) (θ * I)) 0 := by
    have := hasDerivAt_dre (K := modelD Q ψ Qh) (v := 0) (θ := θ) (by simpa using hd)
    simpa using this
  have h2 := h1.tendsto_slope_zero_right
  simp only [zero_add, ofReal_zero, h0, sub_zero, smul_eq_mul] at h2
  have h3 : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => C * t) (𝓝 0) (𝓝 (C * 0)) := (continuous_const_mul C).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h2 (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [modelD_eq]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht)) (hpos t θ ht).le
  · filter_upwards [Ioo_mem_nhdsGT hv'] with t ht
    rw [modelD_eq, inv_mul_le_iff₀ ht.1]
    exact (hC t θ ht.1.le ht.2.le).trans_eq (by ring)

/-- (S1). -/
theorem exists_edgeD_near (h : EdgePotential Q ν ψ ρ₀)
    (hF : DifferentiableOn ℂ Qh (ball 0 R)) (hre : ∀ ζ ∈ sphere (0 : ℂ) 1, (Qh ζ⁻¹).re = Q (ψ ζ))
    (hstrip : ∀ l ∈ vstrip v₀, ρ₀ < ‖cexp l‖ ∧ ‖cexp (-l)‖ < R ∧ AnalyticAt ℝ Q (ψ (cexp l)))
    (hv₀ : 0 < v₀) (h01 : v₁ < v₀)
    (hcontact : (∃ C v' : ℝ, 0 < v' ∧ ∀ v θ : ℝ, 0 ≤ v → v ≤ v' →
      edgeD Q ψ Qh v θ ≤ C * v ^ 2) ∧ ∀ v θ : ℝ, 0 < v → 0 < edgeD Q ψ Qh v θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v θ : ℝ, |v| ≤ v₁ →
      |edgeD Q ψ Qh v θ - 2 * edgeA Q ψ θ ^ 2 * v ^ 2| ≤ C * |v| ^ 3 := by
  obtain ⟨⟨C, v', hv', hC⟩, hpos⟩ := hcontact
  have hK : AnalyticOnNhd ℝ (modelD Q ψ Qh) (vstrip v₀) := fun l hl =>
    analyticAt_modelD hF (h.chart.analyticAt (hstrip l hl).1) (hstrip l hl).2.2 (hstrip l hl).2.1
  have hmem : ∀ θ : ℝ, (θ * I : ℂ) ∈ vstrip v₀ := fun θ => by simpa [vstrip] using hv₀
  have hexp : ∀ θ : ℝ, cexp (θ * I) = eexp 0 θ := fun θ => by simp [eexp]
  have h0 : ∀ θ : ℝ, modelD Q ψ Qh (θ * I) = 0 := fun θ => by
    have h1 := modelD_eq (Q := Q) (ψ := ψ) Qh 0 θ
    rw [ofReal_zero, zero_add] at h1
    rw [h1, edgeD, ← inv_eexp, hre _ (eexp_zero_mem_sphere θ)]
    ring
  obtain ⟨C', hC', hb⟩ := exists_abs_sub_sq_le hK (periodic_modelD Qh) h01 h0 fun θ =>
    dre_modelD_eq_zero (hK _ (hmem θ)).differentiableAt (h0 θ) hv' hC hpos
  refine ⟨C', hC', fun v θ hv => ?_⟩
  have h1 := hb v θ hv
  have h2 : ‖cexp (θ * I)‖ = 1 := by simp [Complex.norm_exp]
  rw [modelD_eq, dre_dre_eq_laplacian hv₀ hK h0, laplacian_modelD hF
    (h.chart.analyticAt (hstrip _ (hmem θ)).1) h.contDiff.contDiffAt (hstrip _ (hmem θ)).2.1 h2,
    hexp, ← edgeA_sq h] at h1
  refine le_of_eq_of_le ?_ h1
  congr 1
  ring

/-- (S2) in real variables: the three ranges of `v`. -/
theorem exists_sq_div_le {a₀ η V m C v₁ : ℝ} (ha₀ : 0 < a₀) (hη : 0 < η) (hV : 0 < V) (hm : 0 < m)
    (hCv : C * v₁ ≤ a₀ ^ 2) (hC : 0 ≤ C) {D : ℝ → ℝ → ℝ} {a : ℝ → ℝ} (ha : ∀ θ, a₀ ≤ a θ)
    (hnear : ∀ v θ, |v| ≤ v₁ → |D v θ - 2 * a θ ^ 2 * v ^ 2| ≤ C * |v| ^ 3)
    (hmid : ∀ v θ, v₁ ≤ v → v ≤ V → m ≤ D v θ) (hfar : ∀ v θ, V ≤ v → η * v ≤ D v θ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v θ, -v₁ ≤ v → c₀ * v ^ 2 / (1 + |v|) ≤ D v θ := by
  set c₀ := min (a₀ ^ 2) (min η (m / V ^ 2)) with hc₀
  have hc : 0 < c₀ := lt_min (by positivity) (lt_min hη (by positivity))
  have h1 : c₀ ≤ a₀ ^ 2 := min_le_left _ _
  have h2 : c₀ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : c₀ * V ^ 2 ≤ m := by
    have := (min_le_right _ _).trans (min_le_right _ _) |> hc₀.trans_le
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨c₀, hc, fun v θ hv => ?_⟩
  have hv0 := abs_nonneg v
  have h4 : c₀ * v ^ 2 / (1 + |v|) ≤ c₀ * v ^ 2 :=
    div_le_self (by positivity) (by linarith)
  rcases le_or_gt |v| v₁ with h5 | h5
  · refine h4.trans ?_
    have h6 := (abs_le.1 (hnear v θ h5)).1
    have h7 : C * |v| ^ 3 ≤ a₀ ^ 2 * v ^ 2 := by
      have : C * |v| ≤ a₀ ^ 2 := (mul_le_mul_of_nonneg_left h5 hC).trans hCv
      calc C * |v| ^ 3 = C * |v| * v ^ 2 := by rw [← sq_abs v]; ring
        _ ≤ _ := by gcongr
    have h8 : a₀ ^ 2 * v ^ 2 ≤ a θ ^ 2 * v ^ 2 := by
      have := ha θ
      gcongr
    have h9 : c₀ * v ^ 2 ≤ a₀ ^ 2 * v ^ 2 := by gcongr
    linarith
  · have h6 : v₁ < v := by
      rcases lt_abs.1 h5 with h | h
      · exact h
      · linarith
    rcases le_or_gt v V with h7 | h7
    · have h0 : 0 ≤ v := by
        rcases le_or_gt 0 v with h | h
        · exact h
        · rw [abs_of_neg h] at h5; linarith
      refine (h4.trans ?_).trans (hmid v θ h6.le h7)
      exact le_trans (by gcongr) h3
    · refine le_trans ?_ (hfar v θ h7.le)
      have h0 : 0 < v := hV.trans h7
      rw [abs_of_pos h0, div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hη h0, mul_nonneg (sub_nonneg.2 h2) (sq_nonneg v)]

/-- A positive lower bound of `𝔇` for `v` in a compact interval of `(0, ∞)`. -/
theorem exists_le_edgeD_mid (h : EdgePotential Q ν ψ ρ₀) (hR : 1 < R)
    (hF : DifferentiableOn ℂ Qh (ball 0 R)) (hv₁ : 0 < v₁)
    (hpos : ∀ v θ : ℝ, 0 < v → 0 < edgeD Q ψ Qh v θ) (V : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ v θ : ℝ, v₁ ≤ v → v ≤ V → m ≤ edgeD Q ψ Qh v θ := by
  have hp : ∀ l : ℂ, 0 < l.re → 0 < modelD Q ψ Qh l := fun l hl => by
    rw [← re_add_im l, modelD_eq]
    exact hpos _ _ hl
  obtain ⟨M, hM, hb⟩ := exists_abs_le_of_periodic (K := fun l => (modelD Q ψ Qh l)⁻¹) (a := v₁)
    (b := V) (fun l hl => by
      have hl0 : 0 < l.re := hv₁.trans_le hl.1
      refine ((continuousAt_modelD h.contDiff.continuous hF (h.chart.analyticAt ?_) ?_).inv₀
        (hp l hl0).ne').continuousWithinAt
      · rw [Complex.norm_exp]
        exact h.chart.radius_lt_one.trans (Real.one_lt_exp_iff.2 hl0)
      · rw [Complex.norm_exp, neg_re]
        exact (Real.exp_lt_one_iff.2 (by linarith)).trans hR)
    (fun l => by simp only [periodic_modelD Qh l])
  refine ⟨(M + 1)⁻¹, by positivity, fun v θ hv hv' => ?_⟩
  have h1 := hpos v θ (hv₁.trans_le hv)
  have h2 := (le_abs_self _).trans (hb v θ hv hv')
  rw [modelD_eq] at h2
  exact inv_le_of_inv_le₀ h1 (h2.trans (by linarith))

/-- `Re F(e^{-l})` is bounded for `v ≥ -v₁`. -/
theorem exists_abs_reExpNeg_le (hF : DifferentiableOn ℂ Fh (ball 0 R)) (hR : Real.exp v₁ < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v θ : ℝ, -v₁ ≤ v → |reExpNeg Fh (v + θ * I)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp v₁)).exists_bound_of_continuousOn
    (hF.continuousOn.mono (closedBall_subset_ball hR))
  refine ⟨max M 0, le_max_right _ _, fun v θ hv => ?_⟩
  refine ((abs_re_le_norm _).trans (hM _ ?_)).trans (le_max_left _ _)
  rw [mem_closedBall_zero_iff, ← eexp_neg, norm_eexp, Real.exp_le_exp]
  linarith

/-- (S3) for all `v ≥ -v₁`. -/
theorem exists_edgeL_le (h : EdgePotential Q ν ψ ρ₀) (hF : DifferentiableOn ℂ Eh (ball 0 R))
    (hρ : ρ₀ < Real.exp (-v₁)) (hR : Real.exp v₁ < R) :
    ∃ C : ℝ, ∀ v θ : ℝ, -v₁ ≤ v → edgeL ψ Eh v θ ≤ C + 2 * |v| := by
  obtain ⟨M, -, hM⟩ := exists_abs_reExpNeg_le hF hR
  obtain ⟨B, -, hb⟩ := h.chart.exists_norm_deriv_le hρ
  refine ⟨2 * M + Real.log (B ^ 2), fun v θ hv => ?_⟩
  have h1 : Real.exp (-v₁) ≤ ‖cexp (v + θ * I)‖ := by
    rw [← eexp_eq, norm_eexp]; exact Real.exp_le_exp.2 hv
  have h2 : Real.log (chartJac ψ (cexp (v + θ * I))) ≤ Real.log (B ^ 2) :=
    Real.log_le_log (chartJac_pos h.chart (hρ.trans_le h1))
      (pow_le_pow_left₀ (norm_nonneg _) (hb _ h1) 2)
  have h3 := (le_abs_self _).trans (hM v θ hv)
  have h4 := le_abs_self v
  rw [← modelL_eq, modelL]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  linarith

/-- (S3) near `v = 0`. -/
theorem exists_edgeL_near (h : EdgePotential Q ν ψ ρ₀) (hF : DifferentiableOn ℂ Eh (ball 0 R))
    (hre : ∀ ζ ∈ sphere (0 : ℂ) 1,
      (Eh ζ⁻¹).re = (Real.log (chartLap Q ψ ζ) - Real.log (chartJac ψ ζ)) * (1 / 4))
    (hstrip : ∀ l ∈ vstrip v₀, ρ₀ < ‖cexp l‖ ∧ ‖cexp (-l)‖ < R ∧ AnalyticAt ℝ Q (ψ (cexp l)))
    (h01 : v₁ < v₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v θ : ℝ, |v| ≤ v₁ →
      |edgeL ψ Eh v θ - Real.log (edgeA Q ψ θ)| ≤ C * |v| := by
  obtain ⟨C, hC, hb⟩ := exists_abs_sub_le (fun l hl =>
    analyticAt_modelL h.chart hF (hstrip l hl).1 (hstrip l hl).2.1) (periodic_modelL Eh) h01
  refine ⟨C, hC, fun v θ hv => ?_⟩
  have h1 := hb v θ hv
  have hζ := eexp_zero_mem_sphere θ
  have h2 := modelL_eq (ψ := ψ) Eh 0 θ
  rw [ofReal_zero, zero_add] at h2
  have h3 := congrArg Real.log (edgeA_sq h θ)
  rw [Real.log_pow, Real.log_mul (chartLap_pos h hζ).ne'
    (chartJac_pos h.chart (radius_lt_of_mem_sphere h hζ)).ne'] at h3
  have h4 : edgeL ψ Eh 0 θ = Real.log (edgeA Q ψ θ) := by
    rw [edgeL, ← inv_eexp, hre _ hζ]
    change 2 * _ + Real.log (chartJac ψ (eexp 0 θ)) + 2 * 0 = _
    push_cast at h3
    linarith
  rwa [modelL_eq, h2, h4] at h1

/-- (S4) near `v = 0`. -/
theorem exists_edgeG_near (h : EdgePotential Q ν ψ ρ₀) (hF : DifferentiableOn ℂ Gh (ball 0 R))
    (hre : ∀ ζ ∈ sphere (0 : ℂ) 1,
      (Gh ζ⁻¹).re = -(1 / 4) * (chartLap Q ψ ζ * chartJac ψ ζ)⁻¹)
    (hstrip : ∀ l ∈ vstrip v₀, ρ₀ < ‖cexp l‖ ∧ ‖cexp (-l)‖ < R ∧ AnalyticAt ℝ Q (ψ (cexp l)))
    (h01 : v₁ < v₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v θ : ℝ, |v| ≤ v₁ →
      |edgeG Gh v θ + 1 / (2 * edgeA Q ψ θ ^ 2)| ≤ C * |v| := by
  obtain ⟨C, hC, hb⟩ := exists_abs_sub_le (fun l hl =>
    analyticAt_const.fun_mul (analyticAt_reExpNeg hF (hstrip l hl).2.1).2)
    (fun l => by simp only [periodic_reExpNeg Gh l]) h01 (K := fun l => 2 * reExpNeg Gh l)
  refine ⟨C, hC, fun v θ hv => ?_⟩
  have h1 := hb v θ hv
  have hζ := eexp_zero_mem_sphere θ
  have h2 := modelG_eq Gh 0 θ
  rw [ofReal_zero, zero_add] at h2
  have h4 : edgeG Gh 0 θ = -(1 / (2 * edgeA Q ψ θ ^ 2)) := by
    rw [edgeG, ← inv_eexp, hre _ hζ, ← edgeA_sq h]
    have := (edgeA_pos h θ).ne'
    field_simp
    norm_num
  rwa [modelG_eq, h2, h4, sub_neg_eq_add] at h1

/-- Continuity in `(v, θ)` of a function of `v + iθ`. -/
theorem continuousOn_uncurry {K : ℂ → ℝ} {F : ℝ → ℝ → ℝ} (hK : ∀ v θ : ℝ, K (v + θ * I) = F v θ)
    (hc : ∀ l : ℂ, -v₁ ≤ l.re → ContinuousAt K l) :
    ContinuousOn (Function.uncurry F) (Ici (-v₁) ×ˢ univ) := by
  have h1 : Function.uncurry F = K ∘ fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ) := by
    funext ⟨v, θ⟩
    exact (hK v θ).symm
  rw [h1]
  intro p hp
  have h2 : Continuous fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ) := by fun_prop
  exact (ContinuousAt.comp (hc _ (by simpa using hp.1)) h2.continuousAt).continuousWithinAt

/-- **The strip data of a potential** (M19, 2.3). -/
theorem exists_isEdgeModel {Q : ℂ → ℝ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ} (h : EdgePotential Q ν ψ ρ₀) :
    ∃ (Qh Eh Gh : ℂ → ℂ) (a : ℝ → ℝ) (R v₁ c₀ C a₀ a₂ : ℝ),
      Edge.IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂ := by
  obtain ⟨R, hR, hRρ, Qh, Eh, Gh, hQd, hEd, hGd, hre⟩ := exists_auxiliary h
  have hcon := exists_edgeD_le h hR hQd fun ζ hζ => (hre ζ hζ).1
  obtain ⟨v₀, hv₀, hst⟩ := exists_vstrip h hR
  obtain ⟨a₀, a₁, a₂, ha₀, ha⟩ := exists_edgeA_bounds h
  have h02 : v₀ / 2 < v₀ := half_lt_self hv₀
  obtain ⟨C₁, hC₁, hD⟩ := exists_edgeD_near h hQd (fun ζ hζ => (hre ζ hζ).1) hst hv₀ h02 hcon
  obtain ⟨C₂, -, hL⟩ := exists_edgeL_near h hEd (fun ζ hζ => (hre ζ hζ).2.1) hst h02
  obtain ⟨C₃, -, hG⟩ := exists_edgeG_near h hGd (fun ζ hζ => (hre ζ hζ).2.2) hst h02
  set v₁ := min (v₀ / 2) (a₀ ^ 2 / (C₁ + 1))
  have hv₁0 : 0 < v₁ := lt_min (by positivity) (by positivity)
  have h12 : v₁ ≤ v₀ / 2 := min_le_left _ _
  have hCv : C₁ * v₁ ≤ a₀ ^ 2 := by
    have : v₁ ≤ a₀ ^ 2 / (C₁ + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hs := hst ((-v₁ : ℝ) : ℂ) (by simpa [vstrip, abs_of_pos hv₁0] using h12.trans_lt h02)
  have hρ1 : ρ₀ < Real.exp (-v₁) := by simpa [Complex.norm_exp] using hs.1
  have hR1 : Real.exp v₁ < R := by simpa [Complex.norm_exp] using hs.2.1
  obtain ⟨η, V, hη, hV, hfar⟩ := exists_le_edgeD h hR hQd
  obtain ⟨m, hm, hmid⟩ := exists_le_edgeD_mid h hR hQd hv₁0 hcon.2 V
  obtain ⟨c₀, hc₀, hDge⟩ := exists_sq_div_le ha₀ hη hV hm hCv hC₁ (fun θ => (ha θ).1)
    (fun v θ hv => hD v θ (hv.trans h12)) hmid hfar
  obtain ⟨C₄, hC₄⟩ := exists_edgeL_le h hEd hρ1 hR1
  obtain ⟨C₅, -, hC₅⟩ := exists_abs_reExpNeg_le hGd hR1
  have e1 : ∀ l : ℂ, -v₁ ≤ l.re → ρ₀ < ‖cexp l‖ := fun l hl => by
    rw [Complex.norm_exp]; exact hρ1.trans_le (Real.exp_le_exp.2 hl)
  have e2 : ∀ l : ℂ, -v₁ ≤ l.re → ‖cexp (-l)‖ < R := fun l hl => by
    rw [Complex.norm_exp, neg_re]; exact (Real.exp_le_exp.2 (by linarith)).trans_lt hR1
  set C := max (max a₁ C₁) (max (max C₂ C₃) (max C₄ (2 * C₅)))
  have k1 : a₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have k3 : C₂ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have k4 : C₃ ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have k5 : C₄ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k6 : 2 * C₅ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨Qh, Eh, Gh, edgeA Q ψ, R, v₁, c₀, C, a₀, a₂, ?_, hρ1, hR1, hRρ, hQd, hEd, hGd,
    fun θ => rfl⟩
  exact
    { v₁_pos := hv₁0
      c₀_pos := hc₀
      a₀_pos := ha₀
      a_contDiff := contDiff_edgeA h
      a_periodic := periodic_edgeA
      a_ge := fun θ => (ha θ).1
      a_le := fun θ => (ha θ).2.1.trans k1
      a_deriv := fun θ => (ha θ).2.2
      D_cont := continuousOn_uncurry (modelD_eq Qh) fun l hl => continuousAt_modelD
        h.contDiff.continuous hQd (h.chart.analyticAt (e1 l hl)) (e2 l hl)
      L_cont := continuousOn_uncurry (modelL_eq Eh) fun l hl =>
        (analyticAt_modelL h.chart hEd (e1 l hl) (e2 l hl)).continuousAt
      G_cont := continuousOn_uncurry (K := fun l => 2 * reExpNeg Gh l) (modelG_eq Gh) fun l hl =>
        (analyticAt_const.fun_mul (analyticAt_reExpNeg hGd (e2 l hl)).2).continuousAt
      D_near := fun v θ hv => (hD v θ (hv.trans h12)).trans (by gcongr)
      D_ge := hDge
      L_near := fun v θ hv => (hL v θ (hv.trans h12)).trans (by gcongr)
      L_le := fun v θ hv => (hC₄ v θ hv).trans (by linarith)
      G_near := fun v θ hv => (hG v θ (hv.trans h12)).trans (by gcongr)
      G_le := fun v θ hv => by
        rw [← modelG_eq, abs_mul, abs_two]
        have := hC₅ v θ hv
        linarith }

end Edge
end CS
