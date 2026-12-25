/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Chart.Boundary
import CountingStatistics.Edge.Chart.CircleReflection
import CountingStatistics.Edge.Chart.RiemannMap
import CountingStatistics.Edge.Chart.Schwarz
import CountingStatistics.Edge.Chart.Topology

/-!
# The exterior chart of a droplet with `C²` boundary

Blueprint: `blueprint/M20_ExteriorChart.md`, E10. If `Q` is real analytic with `ΔQ > 0` near the
boundary of its droplet, and this boundary is a closed simple `C²` curve, then the conformal map of
the exterior of the disc onto the exterior of the droplet extends to a holomorphic injective
function beyond the unit circle.
-/

open Metric Set Filter Complex Bornology
open scoped Topology Real ComplexConjugate

namespace CS

/-- A holomorphic function on `{|ζ| > r}`, `r < 1`, injective on `{|ζ| ≥ 1}` with `ψ' ≠ 0` on the
circle and `ψ → ∞` at `∞`, is injective on a larger set `{|ζ| > ρ}`, `ρ < 1`. -/
theorem exists_injOn_larger {ψ : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hd : DifferentiableOn ℂ ψ {ζ | r < ‖ζ‖}) (hi : InjOn ψ {ζ | 1 ≤ ‖ζ‖})
    (hd0 : ∀ ζ ∈ sphere (0 : ℂ) 1, deriv ψ ζ ≠ 0)
    (ht : Tendsto ψ (cobounded ℂ) (cobounded ℂ)) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < 1 ∧ InjOn ψ {ζ | ρ < ‖ζ‖} := by
  have hop : IsOpen {ζ : ℂ | r < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  by_contra hcon
  push Not at hcon
  -- two sequences of different points with the same image, the first one approaching the disc
  have h1 : ∀ n : ℕ, ∃ x y : ℂ, max r (1 - 1 / (n + 1 : ℝ)) < ‖x‖ ∧ ‖x‖ < 1 ∧
      max r (1 - 1 / (n + 1 : ℝ)) < ‖y‖ ∧ x ≠ y ∧ ψ x = ψ y := fun n => by
    set b := max r (1 - 1 / (n + 1 : ℝ))
    have hb1 : b < 1 := max_lt hr (by
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith)
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_between hb1
    have := hcon ρ ((le_max_left _ _).trans_lt hρ1) hρ2
    simp only [InjOn, not_forall] at this
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := this
    have hx' : ρ < ‖x‖ := hx
    have hy' : ρ < ‖y‖ := hy
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact ⟨x, y, hρ1.trans hx', h, hρ1.trans hy', hne, hxy⟩
    · rcases lt_or_ge ‖y‖ 1 with h2 | h2
      · exact ⟨y, x, hρ1.trans hy', h2, hρ1.trans hx', fun e => hne e.symm, hxy.symm⟩
      · exact absurd (hi h h2 hxy) hne
  choose x y hx1 hx2 hy1 hne heq using h1
  have hlim : Tendsto (fun n : ℕ => 1 - 1 / (n + 1 : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  -- a limit of the first one, on the circle
  obtain ⟨p, -, φ, hφ, hxp⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := x) fun n => by rw [mem_closedBall_zero_iff]; exact (hx2 n).le
  have hp1 : ‖p‖ = 1 := by
    refine le_antisymm (le_of_tendsto hxp.norm (.of_forall fun n => (hx2 _).le)) ?_
    exact le_of_tendsto_of_tendsto (hlim.comp hφ.tendsto_atTop) hxp.norm
      (.of_forall fun n => ((le_max_right _ _).trans_lt (hx1 _)).le)
  have hpr : r < ‖p‖ := by rw [hp1]; exact hr
  have hψp : Tendsto (fun n => ψ (x (φ n))) atTop (𝓝 (ψ p)) :=
    ((hd p hpr).differentiableAt (hop.mem_nhds hpr)).continuousAt.tendsto.comp hxp
  -- the second one is bounded
  have hbd : ∃ B : ℝ, ∀ᶠ n in atTop, ‖y (φ n)‖ ≤ B := by
    have h2 : ∀ᶠ ζ in cobounded ℂ, ‖ψ p‖ + 1 < ‖ψ ζ‖ :=
      (tendsto_norm_atTop_iff_cobounded.2 ht).eventually_gt_atTop _
    obtain ⟨B, -, hB⟩ := hasBasis_cobounded_norm.eventually_iff.1 h2
    refine ⟨B, ?_⟩
    filter_upwards [hψp.norm.eventually_lt_const (lt_add_one ‖ψ p‖)] with n hn
    by_contra hc
    have h3 := hB (show B ≤ ‖y (φ n)‖ from (not_le.1 hc).le)
    rw [← heq (φ n)] at h3
    linarith
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  obtain ⟨p', -, φ', hφ', hyp⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq
    (x := fun n => y (φ (n + N))) fun n => by
      rw [mem_closedBall_zero_iff]; exact hN _ (Nat.le_add_left _ _)
  have hsub : Tendsto (fun n => φ (φ' n + N)) atTop atTop :=
    hφ.tendsto_atTop.comp ((tendsto_add_atTop_nat N).comp hφ'.tendsto_atTop)
  have hp'1 : 1 ≤ ‖p'‖ := le_of_tendsto_of_tendsto (hlim.comp hsub) hyp.norm
    (.of_forall fun n => ((le_max_right _ _).trans_lt (hy1 _)).le)
  have hp'r : r < ‖p'‖ := hr.trans_le hp'1
  have hxp' : Tendsto (fun n => x (φ (φ' n + N))) atTop (𝓝 p) :=
    hxp.comp ((tendsto_add_atTop_nat N).comp hφ'.tendsto_atTop)
  have hψ' : ψ p = ψ p' := by
    refine tendsto_nhds_unique
      (((hd p hpr).differentiableAt (hop.mem_nhds hpr)).continuousAt.tendsto.comp hxp') ?_
    refine (((hd p' hp'r).differentiableAt (hop.mem_nhds hp'r)).continuousAt.tendsto.comp
      hyp).congr fun n => ?_
    exact (heq _).symm
  have hpp : p = p' := hi hp1.ge hp'1 hψ'
  -- local injectivity at the limit
  have hs : HasStrictDerivAt ψ (deriv ψ p) p :=
    (hd.analyticAt (hop.mem_nhds hpr)).hasStrictDerivAt
  have hs' := hs.hasStrictFDerivAt_equiv (hd0 p (mem_sphere_zero_iff_norm.2 hp1))
  obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 p, InjOn ψ U :=
    ⟨_, (HasStrictFDerivAt.toOpenPartialHomeomorph ψ hs').open_source.mem_nhds
      (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hs'),
      (HasStrictFDerivAt.toOpenPartialHomeomorph ψ hs').injOn⟩
  rw [← hpp] at hyp
  obtain ⟨n, h2, h3⟩ := ((hxp'.eventually hU).and (hyp.eventually hU)).exists
  exact hne _ (hUi h2 h3 (heq _))

/-- **The exterior chart** (M20): if `Q` is real analytic with `ΔQ > 0` near the boundary of the
droplet and this boundary is a closed simple `C²` curve, the exterior conformal map extends beyond
the unit circle. -/
theorem exists_isExteriorChart {Q : ℂ → ℝ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}
    (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (frontier (droplet Q)))
    (hpos : ∀ z ∈ frontier (droplet Q), 0 < qLap Q z)
    (hγ : IsEdgeParam (droplet Q) ν γ L) :
    ∃ (ψ : ℂ → ℂ) (ρ₀ : ℝ), IsExteriorChart (droplet Q) ν ψ ρ₀ := by
  have hS : IsCompact (droplet Q) := isCompact_droplet hQ.continuous.lowerSemicontinuous hg
  obtain ⟨hc, hf, hi⟩ := hγ.isConnected_compl hS
  obtain ⟨ψ, hψd, hψi, hψim, hψt, hψp⟩ := exists_exterior_riemannMap hS hc hf hi
  obtain ⟨δ, σ, hδ, hσd, hσ⟩ := Edge.exists_schwarzFunction hQ hg han hpos
  obtain ⟨τ, hτ, hτδ⟩ := hψp δ hδ
  have hout : ∀ ζ : ℂ, 1 < ‖ζ‖ → ψ ζ ∉ droplet Q := fun ζ hζ => by
    have : ψ ζ ∈ (droplet Q)ᶜ := hψim ▸ mem_image_of_mem ψ hζ
    exact this
  have hop1 : IsOpen {ζ : ℂ | 1 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  -- the extension across the circle
  obtain ⟨F, r, hr0, hr1, hF, hFψ⟩ := Edge.exists_extension_circle (f := ψ) (g := fun ζ => σ (ψ ζ))
    (R := 1 + τ) (by linarith) (hψd.mono fun ζ hζ => hζ.1)
    (hσd.comp (hψd.mono fun ζ hζ => hζ.1) fun ζ hζ => ⟨hout ζ hζ.1, hτδ ζ hζ.1 hζ.2⟩)
    (fun ε hε => by
      obtain ⟨δ', hδ', h1⟩ := hσ ε hε
      obtain ⟨τ', hτ', h2⟩ := hψp δ' hδ'
      exact ⟨τ', hτ', fun ζ h3 h4 => h1 _ (hout ζ h3) (h2 ζ h3 h4)⟩)
  classical
  set Ψ : ℂ → ℂ := fun ζ => if 1 < ‖ζ‖ then ψ ζ else F ζ with hΨ
  have e1 : EqOn Ψ ψ {ζ | 1 < ‖ζ‖} := fun ζ (hζ : 1 < ‖ζ‖) => by simp [hΨ, hζ]
  have e2 : EqOn Ψ F {ζ | r < ‖ζ‖ ∧ ‖ζ‖ < 1 + τ} := fun ζ hζ => by
    by_cases h : 1 < ‖ζ‖
    · simp only [hΨ, h, ite_true]; exact (hFψ ⟨h, hζ.2⟩).symm
    · simp [hΨ, h]
  have hop2 : IsOpen {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1 + τ} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΨd : DifferentiableOn ℂ Ψ {ζ | r < ‖ζ‖} := fun ζ (hζ : r < ‖ζ‖) => by
    rcases lt_or_ge 1 ‖ζ‖ with h | h
    · exact (((hψd ζ h).differentiableAt (hop1.mem_nhds h)).congr_of_eventuallyEq
        (e1.eventuallyEq_of_mem (hop1.mem_nhds h))).differentiableWithinAt
    · have h' : ζ ∈ {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1 + τ} := ⟨hζ, by linarith⟩
      exact (((hF ζ h').differentiableAt (hop2.mem_nhds h')).congr_of_eventuallyEq
        (e2.eventuallyEq_of_mem (hop2.mem_nhds h'))).differentiableWithinAt
  have hΨi : InjOn Ψ {ζ | 1 < ‖ζ‖} := (e1.injOn_iff).2 hψi
  have hΨim : Ψ '' {ζ | 1 < ‖ζ‖} = (droplet Q)ᶜ := by rw [e1.image_eq, hψim]
  have hΨt : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun ζ => Ψ ζ / ζ) (cobounded ℂ) (𝓝 c) := by
    obtain ⟨c, hc0, hc⟩ := hψt
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 1] with ζ hζ
    rw [e1 hζ]
  have hΨp : ∀ ε > 0, ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ → infDist (Ψ ζ) (droplet Q) < ε :=
    fun ε hε => by
      obtain ⟨τ', h1, h2⟩ := hψp ε hε
      exact ⟨τ', h1, fun ζ h3 h4 => by rw [e1 h3]; exact h2 ζ h3 h4⟩
  obtain ⟨b1, b2, b3⟩ := hγ.exteriorMap_boundary hS hr1 hΨd hΨi hΨim hΨt hΨp
  -- injectivity on the closed exterior
  have hci : InjOn Ψ {ζ | 1 ≤ ‖ζ‖} := by
    have hmix : ∀ x y : ℂ, 1 < ‖x‖ → ‖y‖ = 1 → Ψ x ≠ Ψ y := fun x y hx hy he => by
      have h1 : Ψ y ∈ frontier (droplet Q) := b1 ▸ mem_image_of_mem Ψ
        (mem_sphere_zero_iff_norm.2 hy)
      have h2 : Ψ x ∈ (droplet Q)ᶜ := hΨim ▸ mem_image_of_mem Ψ hx
      exact h2 (he ▸ hS.isClosed.frontier_subset h1)
    intro x hx y hy hxy
    rcases (show 1 ≤ ‖x‖ from hx).lt_or_eq with h1 | h1 <;>
      rcases (show 1 ≤ ‖y‖ from hy).lt_or_eq with h2 | h2
    · exact hΨi h1 h2 hxy
    · exact absurd hxy (hmix x y h1 h2.symm)
    · exact absurd hxy.symm (hmix y x h2 h1.symm)
    · exact b2 (mem_sphere_zero_iff_norm.2 h1.symm) (mem_sphere_zero_iff_norm.2 h2.symm) hxy
  have hΨinf : Tendsto Ψ (cobounded ℂ) (cobounded ℂ) := by
    obtain ⟨c, hc0, hc⟩ := hΨt
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (hc.norm.pos_mul_atTop (norm_pos_iff.2 hc0)
      (tendsto_norm_cobounded_atTop (E := ℂ))).congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with ζ hζ
    rw [← norm_mul, div_mul_cancel₀ _ hζ]
  obtain ⟨ρ, hρ1, hρ2, hρi⟩ := exists_injOn_larger hr1 hΨd hci (fun ζ hζ => (b3 ζ hζ).1) hΨinf
  exact ⟨Ψ, ρ, hr0.trans hρ1, hρ2, hΨd.mono fun ζ (hζ : ρ < ‖ζ‖) => hρ1.trans hζ, hρi, hΨt, hΨim,
    b1, fun ζ hζ => (b3 ζ hζ).2⟩

end CS
