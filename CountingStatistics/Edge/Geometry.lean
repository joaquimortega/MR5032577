/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.ChartBasic
import CountingStatistics.Equilibrium.Ginibre
import CountingStatistics.Obstacle.Ginibre

/-!
# The geometry of the droplet from its exterior chart

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 6-7.

The exterior chart `ψ` of `CS.IsExteriorChart` gives the boundary of `S` as a `C²` simple closed
curve parametrised by arc length (`CS.IsExteriorChart.exists_isEdgeParam`), hence the geometric
hypotheses of Theorem 1.2 (`CS.EdgePotential.exists_edgeGeometry`). The Ginibre potential
satisfies the conditions with `ψ(ζ) = ζ` (`CS.edgePotential_ginibre`).
-/

open Metric Set Filter Complex Bornology Asymptotics
open scoped Topology Real ComplexConjugate

namespace CS

namespace IsExteriorChart

variable {S : Set ℂ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ}

/-- The estimate behind the tubular description of `S`: if `d h = ρ u - e` with `|e|` small with
respect to `|h|`, then `|ζ + h| ≤ 1` exactly when `ρ ≤ 0`. -/
theorem norm_add_le_one_iff {ζ h u d e : ℂ} {ρ : ℝ} (hζ : ‖ζ‖ = 1) (hd : d ≠ 0)
    (hu : ‖u‖ = 1) (heq : d * h = ρ * u - e) (he : ‖e‖ ≤ ‖d‖ / 16 * ‖h‖)
    (hA : 3 / (4 * ‖d‖) ≤ (u * conj ζ / d).re) (hρ : |ρ| ≤ ‖d‖ / 16) :
    ‖ζ + h‖ ≤ 1 ↔ ρ ≤ 0 := by
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hh : ‖h‖ ≤ 2 * |ρ| / ‖d‖ := by
    have h1 : ‖d‖ * ‖h‖ ≤ |ρ| + ‖d‖ / 16 * ‖h‖ := by
      rw [← norm_mul, heq]
      refine (norm_sub_le _ _).trans (add_le_add ?_ he)
      rw [norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs]
    rw [le_div_iff₀ hd0]
    nlinarith [norm_nonneg h, mul_nonneg hd0.le (norm_nonneg h)]
  have hE : |(e * conj ζ / d).re| ≤ |ρ| / (8 * ‖d‖) := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_conj, hζ, mul_one, div_le_iff₀ hd0]
    refine he.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
    field_simp
    ring
  have hh2 : ‖h‖ ^ 2 ≤ |ρ| / (4 * ‖d‖) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 16 * |ρ| ≤ ‖d‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg ρ) hd0.le)]
  have hsq : ‖ζ + h‖ ^ 2 = 1 + 2 * (h * conj ζ).re + ‖h‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, hζ,
      show (ζ * conj h).re = (h * conj ζ).re by
        rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]]
    ring
  have hre : (h * conj ζ).re = ρ * (u * conj ζ / d).re - (e * conj ζ / d).re := by
    have : h = (ρ * u - e) / d := by rw [← heq, mul_div_cancel_left₀ _ hd]
    rw [this, ← Complex.re_ofReal_mul, ← Complex.sub_re]
    congr 1
    ring
  rw [← sq_le_one_iff₀ (norm_nonneg _), hsq, hre]
  set A := (u * conj ζ / d).re
  set E := (e * conj ζ / d).re
  have hE' := abs_le.1 hE
  have h8 : |ρ| / (8 * ‖d‖) = |ρ| / ‖d‖ / 8 := by ring
  have h4 : |ρ| / (4 * ‖d‖) = |ρ| / ‖d‖ / 4 := by ring
  have h34 : 3 / (4 * ‖d‖) = 3 / 4 / ‖d‖ := by ring
  rw [h8] at hE'
  rw [h4] at hh2
  rw [h34] at hA
  constructor
  · intro hle
    by_contra hρ0
    rw [not_le] at hρ0
    rw [abs_of_pos hρ0] at hE'
    have h1 : ρ * (3 / 4 / ‖d‖) ≤ ρ * A := mul_le_mul_of_nonneg_left hA hρ0.le
    have h2 : ρ * (3 / 4 / ‖d‖) = 3 / 4 * (ρ / ‖d‖) := by ring
    have : 0 < ρ / ‖d‖ := div_pos hρ0 hd0
    nlinarith [sq_nonneg ‖h‖]
  · intro hρ0
    rw [abs_of_nonpos hρ0] at hE' hh2
    have h1 : ρ * A ≤ ρ * (3 / 4 / ‖d‖) := mul_le_mul_of_nonpos_left hA hρ0
    have h2 : ρ * (3 / 4 / ‖d‖) = -(3 / 4) * (-ρ / ‖d‖) := by ring
    have : 0 ≤ -ρ / ‖d‖ := div_nonneg (neg_nonneg.2 hρ0) hd0.le
    nlinarith

/-- The description of `S` in tubular coordinates near one point of the unit circle. -/
theorem eventually_mem_iff (h : IsExteriorChart S ν ψ ρ₀) {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), ζ₀), ‖p.2‖ = 1 →
      (ψ p.2 + p.1 * (p.2 * deriv ψ p.2 / (‖deriv ψ p.2‖ : ℂ)) ∈ S ↔ p.1 ≤ 0) := by
  have hr : ρ₀ < ‖ζ₀‖ := hζ₀ ▸ h.radius_lt_one
  set d := deriv ψ ζ₀ with hd
  have hd0 : d ≠ 0 := h.deriv_ne_zero hr
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set n : ℂ → ℂ := fun ζ => ζ * deriv ψ ζ / (‖deriv ψ ζ‖ : ℂ) with hn
  have hsd : HasStrictDerivAt ψ d ζ₀ := h.hasStrictDerivAt hr
  have hdc : ContinuousAt (deriv ψ) ζ₀ := (h.analyticAt hr).deriv.continuousAt
  have hnc : ContinuousAt n ζ₀ :=
    (continuousAt_id.mul hdc).div (continuous_ofReal.continuousAt.comp hdc.norm)
      (ofReal_ne_zero.2 hdn.ne')
  have h2 : Tendsto (fun p : ℝ × ℂ => p.2) (𝓝 (0, ζ₀)) (𝓝 ζ₀) := continuous_snd.tendsto _
  have h1 : Tendsto (fun p : ℝ × ℂ => p.1) (𝓝 (0, ζ₀)) (𝓝 0) := continuous_fst.tendsto _
  set q : ℝ × ℂ → ℂ := fun p => ψ p.2 + p.1 * n p.2
  have hqt : Tendsto q (𝓝 (0, ζ₀)) (𝓝 (ψ ζ₀)) := by
    have := (hsd.hasDerivAt.continuousAt.tendsto.comp h2).add
      (((continuous_ofReal.tendsto 0).comp h1).mul (hnc.tendsto.comp h2))
    simpa using this
  set φ := hsd.localInverse ψ d ζ₀ hd0
  set w : ℝ × ℂ → ℂ := fun p => φ (q p)
  have hwt : Tendsto w (𝓝 (0, ζ₀)) (𝓝 ζ₀) :=
    (hsd.hasStrictFDerivAt_equiv hd0).localInverse_tendsto.comp hqt
  have hψw : ∀ᶠ p in 𝓝 ((0 : ℝ), ζ₀), ψ (w p) = q p :=
    hqt.eventually (hsd.hasStrictFDerivAt_equiv hd0).eventually_right_inverse
  have hest : ∀ᶠ p in 𝓝 ((0 : ℝ), ζ₀),
      ‖ψ (w p) - ψ p.2 - (w p - p.2) * d‖ ≤ ‖d‖ / 16 * ‖w p - p.2‖ := by
    have := hsd.hasStrictFDerivAt.isLittleO.def (show 0 < ‖d‖ / 16 by positivity)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      (hwt.prodMk_nhds h2).eventually this
  have hA : ∀ᶠ p in 𝓝 ((0 : ℝ), ζ₀), 3 / (4 * ‖d‖) < (n p.2 * conj p.2 / d).re := by
    have hc : ContinuousAt (fun ζ => (n ζ * conj ζ / d).re) ζ₀ :=
      continuous_re.continuousAt.comp
        ((hnc.mul continuous_conj.continuousAt).div_const d)
    have hval : (n ζ₀ * conj ζ₀ / d).re = 1 / ‖d‖ := by
      have : n ζ₀ * conj ζ₀ / d = ((1 / ‖d‖ : ℝ) : ℂ) := by
        have h1 : ζ₀ * conj ζ₀ = 1 := by rw [Complex.mul_conj', hζ₀]; simp
        have h2 : (‖d‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hdn.ne'
        simp only [hn, ← hd]
        push_cast
        field_simp
        linear_combination h1
      rw [this, ofReal_re]
    refine h2.eventually (hc.eventually_const_lt ?_)
    change 3 / (4 * ‖d‖) < (n ζ₀ * conj ζ₀ / d).re
    rw [hval, div_lt_div_iff₀ (by positivity) hdn]
    linarith
  have hρ : ∀ᶠ p in 𝓝 ((0 : ℝ), ζ₀), |p.1| ≤ ‖d‖ / 16 := by
    have : Tendsto (fun p : ℝ × ℂ => |p.1|) (𝓝 (0, ζ₀)) (𝓝 0) := by simpa using h1.abs
    exact this.eventually_le_const (by positivity)
  have hwU : ∀ᶠ p in 𝓝 ((0 : ℝ), ζ₀), ρ₀ < ‖w p‖ := hwt.norm.eventually_const_lt hr
  have hdz : ∀ᶠ p in 𝓝 ((0 : ℝ), ζ₀), deriv ψ p.2 ≠ 0 :=
    h2.eventually (hdc.eventually_ne hd0)
  filter_upwards [hψw, hest, hA, hρ, hwU, hdz] with p hp1 hp2 hp3 hp4 hp5 hp6 hp
  have hu : ‖n p.2‖ = 1 := by
    simp only [hn]
    rw [norm_div, norm_mul, hp, one_mul, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hp6)]
  change ψ p.2 + p.1 * n p.2 ∈ S ↔ p.1 ≤ 0
  rw [show ψ p.2 + p.1 * n p.2 = ψ (w p) from hp1.symm, h.apply_mem_iff hp5]
  have hwp : w p = p.2 + (w p - p.2) := by ring
  conv_lhs => rw [hwp]
  refine norm_add_le_one_iff (e := ψ (w p) - ψ p.2 - (w p - p.2) * d) hp hd0 hu ?_
    hp2 hp3.le hp4
  have : ψ (w p) = ψ p.2 + p.1 * n p.2 := hp1
  rw [this]
  ring

/-- The description of `S` in tubular coordinates, uniformly on the unit circle. -/
theorem exists_mem_iff (h : IsExteriorChart S ν ψ ρ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ ρ : ℝ, |ρ| < r →
      (ψ ζ + ρ * (ζ * deriv ψ ζ / (‖deriv ψ ζ‖ : ℂ)) ∈ S ↔ ρ ≤ 0) := by
  have := (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ρ ζ => ‖ζ‖ = 1 →
      (ψ ζ + ρ * (ζ * deriv ψ ζ / (‖deriv ψ ζ‖ : ℂ)) ∈ S ↔ ρ ≤ 0))
    fun ζ hζ => h.eventually_mem_iff (mem_sphere_zero_iff_norm.1 hζ)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨r, hr, fun ζ hζ ρ hρ => ?_⟩
  exact H (by rwa [dist_zero_right, Real.norm_eq_abs]) ζ (mem_sphere_zero_iff_norm.2 hζ) hζ

end IsExteriorChart

/-- The arc length of a smooth `T`-periodic speed `v > 0` has a `C²` inverse `σ`. -/
theorem exists_arcLength_inverse {v : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hv : ContDiff ℝ 1 v)
    (hpos : ∀ θ, 0 < v θ) (hper : Function.Periodic v T) :
    ∃ (σ : ℝ → ℝ) (L : ℝ), 0 < L ∧ σ 0 = 0 ∧ σ L = T ∧ StrictMono σ ∧
      Function.Surjective σ ∧ (∀ s, σ (s + L) = σ s + T) ∧ ContDiff ℝ 2 σ ∧
      ∀ s, HasDerivAt σ (v (σ s))⁻¹ s := by
  set ell : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..θ, v t with hell
  have hvc : Continuous v := hv.continuous
  have hd : ∀ θ, HasDerivAt ell (v θ) θ := fun θ => (hvc.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hmono : StrictMono ell := strictMono_of_hasDerivAt_pos hd hpos
  have h0 : ell 0 = 0 := intervalIntegral.integral_same
  set L := ell T with hL
  have hL0 : 0 < L := h0 ▸ hmono hT
  have hadd : ∀ θ, ell (θ + T) = ell θ + L := by
    intro θ
    have h1 := hper.intervalIntegral_add_eq θ 0
    rw [zero_add] at h1
    simp only [hell, hL, ← h1]
    exact (intervalIntegral.integral_add_adjacent_intervals (hvc.intervalIntegrable _ _)
      (hvc.intervalIntegrable _ _)).symm
  have hint : ∀ k : ℤ, ell (k * T) = k * L := by
    intro k
    have h1 := hper.intervalIntegral_add_zsmul_eq k 0
      (fun a b => hvc.intervalIntegrable a b)
    simpa [zsmul_eq_mul, hell, hL] using h1
  have hec : Continuous ell := continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt
  have hsurj : Function.Surjective ell := by
    intro y
    obtain ⟨k, hk⟩ := exists_int_gt (|y| / L)
    rw [div_lt_iff₀ hL0] at hk
    have h1 : ell ((-k : ℤ) * T) ≤ y := by
      rw [hint]; push_cast; linarith [neg_abs_le y]
    have h2 : y ≤ ell (k * T) := by
      rw [hint]; linarith [le_abs_self y]
    exact mem_range_of_exists_le_of_exists_ge hec ⟨_, h1⟩ ⟨_, h2⟩
  set e := hmono.orderIsoOfSurjective ell hsurj
  set σ : ℝ → ℝ := fun s => e.symm s
  have hright : ∀ s, ell (σ s) = s := fun s => e.apply_symm_apply s
  have hleft : ∀ θ, σ (ell θ) = θ := fun θ => e.symm_apply_apply θ
  have hσc : Continuous σ := e.symm.toHomeomorph.continuous
  have hσd : ∀ s, HasDerivAt σ (v (σ s))⁻¹ s := fun s =>
    (hd (σ s)).of_local_left_inverse hσc.continuousAt (hpos _).ne'
      (Eventually.of_forall hright)
  have hσdiff : Differentiable ℝ σ := fun s => (hσd s).differentiableAt
  have hderiv : deriv σ = fun s => (v (σ s))⁻¹ := funext fun s => (hσd s).deriv
  have hσ1 : ContDiff ℝ 1 σ :=
    contDiff_one_iff_deriv.2 ⟨hσdiff, hderiv ▸ (hvc.comp hσc).inv₀ fun s => (hpos _).ne'⟩
  have hσ2 : ContDiff ℝ 2 σ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hσdiff, by simp, hderiv ▸ (hv.comp hσ1).inv fun s => (hpos _).ne'⟩
  refine ⟨σ, L, hL0, ?_, hleft T, e.symm.strictMono, e.symm.surjective, fun s => ?_, hσ2, hσd⟩
  · simpa [h0] using hleft 0
  · conv_lhs => rw [← hright s, ← hadd, hleft]

/-- The boundary of a droplet with an exterior chart is a `C²` simple closed curve. -/
theorem IsExteriorChart.exists_isEdgeParam {S : Set ℂ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ}
    (h : IsExteriorChart S ν ψ ρ₀) : ∃ (γ : ℝ → ℂ) (L : ℝ), IsEdgeParam S ν γ L := by
  set z : ℝ → ℂ := circleMap 0 1 with hz
  have hzn : ∀ θ, ‖z θ‖ = 1 := fun θ => by rw [hz, norm_circleMap_zero, abs_one]
  have hzU : ∀ θ, ρ₀ < ‖z θ‖ := fun θ => (hzn θ).symm ▸ h.radius_lt_one
  have hzs : ContDiff ℝ 2 z := contDiff_circleMap 0 1
  have hψ2 : ∀ θ, ContDiffAt ℝ 2 ψ (z θ) := fun θ =>
    ((h.analyticAt (hzU θ)).contDiffAt (n := 2)).restrict_scalars ℝ
  have hdψ2 : ∀ θ, ContDiffAt ℝ 1 (deriv ψ) (z θ) := fun θ =>
    ((h.analyticAt (hzU θ)).deriv.contDiffAt (n := 1)).restrict_scalars ℝ
  set v : ℝ → ℝ := fun θ => ‖deriv ψ (z θ)‖ with hv
  have hvpos : ∀ θ, 0 < v θ := fun θ => norm_pos_iff.2 (h.deriv_ne_zero (hzU θ))
  have hvs : ContDiff ℝ 1 v := contDiff_iff_contDiffAt.2 fun θ =>
    ((hdψ2 θ).comp θ (hzs.of_le one_le_two).contDiffAt).norm ℝ (h.deriv_ne_zero (hzU θ))
  have hvper : Function.Periodic v (2 * π) := fun θ => by
    simp only [hv, hz, periodic_circleMap 0 1 θ]
  obtain ⟨σ, L, hL, hσ0, hσL, hσm, hσs, hσadd, hσ2, hσd⟩ :=
    exists_arcLength_inverse Real.two_pi_pos hvs hvpos hvper
  set c : ℝ → ℂ := fun θ => ψ (z θ) with hc
  have hcs : ContDiff ℝ 2 c := contDiff_iff_contDiffAt.2 fun θ => (hψ2 θ).comp θ hzs.contDiffAt
  have hcd : ∀ θ, HasDerivAt c (deriv ψ (z θ) * (z θ * I)) θ := fun θ =>
    (h.hasStrictDerivAt (hzU θ)).hasDerivAt.comp θ (hasDerivAt_circleMap 0 1 θ)
  have hγd : ∀ s, HasDerivAt (c ∘ σ)
      ((v (σ s))⁻¹ • (deriv ψ (z (σ s)) * (z (σ s) * I))) s := fun s =>
    (hcd (σ s)).scomp s (hσd s)
  have hν : ∀ s, ν ((c ∘ σ) s) =
      z (σ s) * deriv ψ (z (σ s)) / (‖deriv ψ (z (σ s))‖ : ℂ) := fun s =>
    h.normal_eq _ (mem_sphere_zero_iff_norm.2 (hzn _))
  refine ⟨c ∘ σ, L, ⟨hL, fun s => ?_, ?_, hcs.comp hσ2, fun s => ?_, ?_, fun s => ?_, ?_⟩⟩
  · simp only [Function.comp_apply, hc, hz, hσadd, periodic_circleMap 0 1 (σ s)]
  · intro a ha b hb hab
    have hmem : ∀ s ∈ Ico 0 L, σ s ∈ Ico 0 (2 * π) := fun s hs =>
      ⟨hσ0 ▸ hσm.monotone hs.1, hσL ▸ hσm hs.2⟩
    have h1 : z (σ a) = z (σ b) := h.injOn (hzU _) (hzU _) hab
    refine hσm.injective ?_
    refine injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) (a := 0) (b := 2 * π) one_ne_zero
      (by rw [sub_zero]) ?_ ?_ h1
    · exact hmem a ha
    · exact hmem b hb
  · rw [(hγd s).deriv, norm_smul, norm_mul, norm_mul, norm_I, mul_one, hzn, mul_one,
      norm_inv, Real.norm_of_nonneg (hvpos _).le]
    exact inv_mul_cancel₀ (hvpos (σ s)).ne'
  · rw [hσs.range_comp, ← h.image_circle]
    change range (ψ ∘ z) = _
    rw [range_comp, hz, range_circleMap, abs_one]
  · rw [hν, (hγd s).deriv, real_smul]
    simp only [hv, ofReal_inv]
    linear_combination (z (σ s) * deriv ψ (z (σ s)) * (‖deriv ψ (z (σ s))‖ : ℂ)⁻¹) * I_mul_I
  · obtain ⟨r, hr, H⟩ := h.exists_mem_iff
    refine ⟨r, hr, fun s ρ hρ => ?_⟩
    rw [hν]
    exact H _ (hzn _) ρ hρ

/-- The conditions of Theorem 1.2 on `Q` give the geometric hypotheses on the droplet. -/
theorem EdgePotential.exists_edgeGeometry {Q : ℂ → ℝ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ}
    (h : EdgePotential Q ν ψ ρ₀) :
    ∃ (γ : ℝ → ℂ) (L : ℝ), EdgeGeometry Q (droplet Q) ν γ L := by
  obtain ⟨γ, L, hγ⟩ := h.chart.exists_isEdgeParam
  have hsub : frontier (droplet Q) ⊆ droplet Q := h.chart.isClosed.frontier_subset
  have hcont : Continuous (qLap Q) := by
    have h2 := h.contDiff.continuous_iteratedFDeriv (m := 2) le_rfl
    have : Continuous (Laplacian.laplacian Q) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      fun_prop
    exact this.div_const 4
  exact ⟨γ, L, { hγ with
    isClosed := h.chart.isClosed
    continuousOn_qLap := hcont.continuousOn
    qLap_pos := fun z hz => h.qLap_pos z (hsub hz) }⟩

/-- The conditions hold for the Ginibre potential, with `ψ(ζ) = ζ`. -/
theorem edgePotential_ginibre : EdgePotential ginibreQ id id (1 / 2) where
  contDiff := contDiff_ginibreQ
  growth := ginibre_bulkPotential.growth
  analytic := analyticOnNhd_ginibreQ.mono (subset_univ _)
  qLap_pos z _ := by rw [qLap_ginibreQ]; exact one_pos
  predroplet_eq := by rw [predroplet_ginibreQ, droplet_ginibreQ]
  chart :=
    { radius_pos := by norm_num
      radius_lt_one := by norm_num
      differentiableOn := differentiableOn_id
      injOn := injOn_id _
      tendsto_div := by
        refine ⟨1, one_ne_zero, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [eventually_ne_cobounded (0 : ℂ)] with ζ hζ
        rw [id_eq, div_self hζ]
      image_exterior := by
        rw [image_id, droplet_ginibreQ]
        ext z
        simp
      image_circle := by
        rw [image_id, droplet_ginibreQ, frontier_closedBall _ one_ne_zero]
      normal_eq := fun ζ _ => by simp }

end CS
