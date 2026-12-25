/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Chart.Gradient
import CountingStatistics.Edge.Chart.SchwarzAux

/-!
# The one-sided Schwarz function of the droplet

Blueprint: `blueprint/M20_ExteriorChart.md`, E5 (with R1, R2, R4 of `reviews/rv22_M20.md`). Outside
the droplet `S` and near it there is a holomorphic `σ` with `σ(z) - z̄ → 0`, uniformly, as `z` tends
to `S` (`CS.Edge.exists_schwarzFunction`). It is `σ(z) = g(z, ∂s(z))`, where `s` is the potential of
the equilibrium measure and `g` is the inverse of `CS.exists_conj_eq_of_dz`. No regularity of
`∂S` is used.
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate

namespace CS

/-- `|∂u - ∂v| ≤ ‖∇u - ∇v‖`. -/
theorem norm_dzReal_sub_le (u v : ℂ → ℝ) (z : ℂ) :
    ‖dzReal u z - dzReal v z‖ ≤ ‖fderiv ℝ u z - fderiv ℝ v z‖ := by
  set D := fderiv ℝ u z - fderiv ℝ v z with hD
  have h : dzReal u z - dzReal v z = ((D 1 : ℝ) - I * (D I : ℝ)) / 2 := by
    simp only [dzReal, hD, _root_.sub_apply, ofReal_sub]
    ring
  have h1 : ‖((D 1 : ℝ) : ℂ)‖ ≤ ‖D‖ := by
    rw [norm_real]; simpa using D.le_opNorm 1
  have h2 : ‖I * ((D I : ℝ) : ℂ)‖ ≤ ‖D‖ := by
    rw [norm_mul, norm_I, one_mul, norm_real]; simpa using D.le_opNorm I
  rw [h, norm_div, RCLike.norm_ofNat]
  linarith [norm_sub_le ((D 1 : ℝ) : ℂ) (I * ((D I : ℝ) : ℂ))]

/-- `∂Q` is continuous for `Q ∈ C¹`. -/
theorem continuous_dzReal {Q : ℂ → ℝ} (hQ : ContDiff ℝ 1 Q) : Continuous (dzReal Q) := by
  unfold dzReal
  fun_prop

/-- A property which holds near each boundary point of the compact set `S`, outside `S`, holds
outside `S` at small distance of `S`. -/
theorem exists_forall_infDist_lt {S : Set ℂ} (hS : IsCompact S) (hne : S.Nonempty) {p : ℂ → Prop}
    (h : ∀ a ∈ frontier S, ∀ᶠ z in 𝓝[Sᶜ] a, p z) :
    ∃ δ > 0, ∀ z ∉ S, infDist z S < δ → p z := by
  have hK : IsCompact (frontier S) :=
    hS.of_isClosed_subset isClosed_frontier hS.isClosed.frontier_subset
  have h1 : ∀ᶠ z in 𝓝ˢ (frontier S), z ∈ Sᶜ → p z :=
    eventually_nhdsSet_iff_forall.2 fun a ha => eventually_nhdsWithin_iff.1 (h a ha)
  obtain ⟨U, hU, hKU, hUp⟩ := mem_nhdsSet_iff_exists.1 h1
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, fun z hz hd => hUp (hδU ?_) hz⟩
  obtain ⟨y, hy, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist (s := Sᶜ) (x := z) hz
    (by rw [Ne, compl_univ_iff]; exact hne.ne_empty)
  rw [compl_compl] at hyd
  rw [frontier_compl] at hy
  exact mem_thickening_iff.2 ⟨y, hy, hyd ▸ hd⟩

/-- **The one-sided Schwarz function** (blueprint M20, E5), for a compact set `S` and a harmonic
function `u` on `Sᶜ` whose gradient agrees with that of `Q` on `∂S`. -/
theorem exists_schwarzFunction_of_harmonic {Q u : ℂ → ℝ} {S : Set ℂ} (hS : IsCompact S)
    (hne : S.Nonempty) (hQ : ContDiff ℝ 1 Q) (han : AnalyticOnNhd ℝ Q (frontier S))
    (hpos : ∀ z ∈ frontier S, 0 < qLap Q z) (hu : InnerProductSpace.HarmonicOnNhd u Sᶜ)
    (hgrad : ∃ C : ℝ, ∀ z ∉ S, infDist z S ≤ 1 / 4 →
      ‖fderiv ℝ u z - fderiv ℝ Q z‖ ≤ C * infDist z S) :
    ∃ (δ : ℝ) (σ : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ σ {z | z ∉ S ∧ infDist z S < δ} ∧
      ∀ ε > 0, ∃ δ' > 0, ∀ z ∉ S, infDist z S < δ' → ‖σ z - conj z‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hgrad
  have hK : IsCompact (frontier S) :=
    hS.of_isClosed_subset isClosed_frontier hS.isClosed.frontier_subset
  obtain ⟨W, g, hW, hg, hgK⟩ := exists_conj_eq_of_dz hK han hpos
  -- `∂u` is holomorphic outside `S`, with the boundary values `∂Q`
  have hhol : ∀ z ∉ S, DifferentiableAt ℂ (dzReal u) z := fun z hz =>
    (HarmonicAt.differentiableAt_complex_partial (hu z hz)).div_const 2
  have hlim : ∀ a ∈ frontier S, Tendsto (fun z => (z, dzReal u z)) (𝓝[Sᶜ] a)
      (𝓝 (a, dzReal Q a)) := by
    intro a ha
    have h0 : infDist a S = 0 := infDist_zero_of_mem (hS.isClosed.frontier_subset ha)
    have hd : Tendsto (fun z => infDist z S) (𝓝[Sᶜ] a) (𝓝 0) :=
      h0 ▸ ((continuous_infDist_pt S).tendsto a).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun z => dzReal u z - dzReal Q z) (𝓝[Sᶜ] a) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hd.const_mul C)
      filter_upwards [self_mem_nhdsWithin, hd.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
        with z hz hz'
      exact (norm_dzReal_sub_le u Q z).trans (hC z hz hz')
    have h2 := h1.add (((continuous_dzReal hQ).tendsto a).mono_left nhdsWithin_le_nhds)
    simp only [sub_add_cancel, zero_add] at h2
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h2
  obtain ⟨δ, hδ, hδW⟩ := exists_forall_infDist_lt hS hne (p := fun z => (z, dzReal u z) ∈ W)
    fun a ha => (hlim a ha).eventually (hW.mem_nhds (hgK a ha).1)
  refine ⟨δ, fun z => g (z, dzReal u z), hδ, fun z hz => ?_, fun ε hε => ?_⟩
  · exact (((hg.differentiableAt (hW.mem_nhds (hδW z hz.1 hz.2))).comp z
      (differentiableAt_id.prodMk (hhol z hz.1)) :)).differentiableWithinAt
  · refine exists_forall_infDist_lt hS hne fun a ha => ?_
    obtain ⟨haW, hga⟩ := hgK a ha
    have h1 := ((hg.differentiableAt (hW.mem_nhds haW)).continuousAt.tendsto.comp (hlim a ha)).sub
      ((continuous_conj.tendsto a).mono_left nhdsWithin_le_nhds)
    rw [hga, sub_self] at h1
    exact (tendsto_zero_iff_norm_tendsto_zero.1 h1).eventually_le_const hε

/-- **The one-sided Schwarz function of the droplet** (blueprint M20, E5). For `Q ∈ C²` with the
growth (2), real analytic with `ΔQ > 0` near `∂S`, there is a holomorphic `σ` on a one-sided
neighbourhood of `∂S`, outside the droplet `S`, with `σ(z) - z̄ → 0` uniformly as `z → S`. -/
theorem Edge.exists_schwarzFunction {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (frontier (droplet Q)))
    (hpos : ∀ z ∈ frontier (droplet Q), 0 < qLap Q z) :
    ∃ (δ : ℝ) (σ : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ σ {z | z ∉ droplet Q ∧ infDist z (droplet Q) < δ} ∧
      ∀ ε > 0, ∃ δ' > 0, ∀ z ∉ droplet Q, infDist z (droplet Q) < δ' →
        ‖σ z - conj z‖ ≤ ε := by
  obtain ⟨hu, hgrad⟩ := Edge.exists_norm_fderiv_frostmanPot_sub_le hQ hg
  exact exists_schwarzFunction_of_harmonic (isCompact_droplet hQ.continuous.lowerSemicontinuous hg)
    (droplet_nonempty Q) (hQ.of_le one_le_two) han hpos hu hgrad

end CS
