/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# The exterior Riemann map of a compact set

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 6-7.

Let `S ⊆ ℂ` be compact with connected complement, connected frontier and nonempty interior. There
is a conformal map `ψ` of `{1 < |ζ|}` onto `Sᶜ`, with a simple pole at infinity, and `ψ ζ`
approaches `S` uniformly as `|ζ| → 1`. The proof applies the Riemann mapping theorem to
`U = {0} ∪ {1 / (z - z₀) : z ∉ S}`, where `z₀` is an interior point of `S`.
-/

open Metric Set Filter Complex Bornology
open scoped Topology

namespace CS

/-- The image of `Sᶜ ∪ {∞}` under the inversion `z ↦ 1 / (z - z₀)`. -/
def invertedCompl (S : Set ℂ) (z₀ : ℂ) : Set ℂ := {ω | ω = 0 ∨ z₀ + ω⁻¹ ∉ S}

variable {S : Set ℂ} {z₀ : ℂ}

/-- The inverted complement as `{0}` with the image of `Sᶜ`. -/
theorem image_subset_invertedCompl : (fun z => (z - z₀)⁻¹) '' Sᶜ ⊆ invertedCompl S z₀ := by
  rintro _ ⟨z, hz, rfl⟩
  right
  simpa using hz

/-- `z₀ + 1 / ω` is continuous at each `ω ≠ 0`. -/
theorem continuousAt_add_inv {ω : ℂ} (hω : ω ≠ 0) : ContinuousAt (fun ω : ℂ => z₀ + ω⁻¹) ω :=
  continuousAt_const.add (continuousAt_inv₀ hω)

/-- The inverted complement is open. -/
theorem isOpen_invertedCompl (hS : IsCompact S) : IsOpen (invertedCompl S z₀) := by
  rw [isOpen_iff_mem_nhds]
  intro ω hω
  by_cases h0 : ω = 0
  · subst h0
    have h1 : Tendsto (fun ω : ℂ => z₀ + ω⁻¹) (𝓝[≠] 0) (cobounded ℂ) :=
      (tendsto_const_add_cobounded z₀).comp tendsto_inv₀_nhdsNE_zero
    have h2 : ∀ᶠ ω : ℂ in 𝓝[≠] 0, z₀ + ω⁻¹ ∈ Sᶜ := h1 (isBounded_def.1 hS.isBounded)
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · exact Or.inr (hw hw0)
  · have h1 : z₀ + ω⁻¹ ∈ Sᶜ := hω.resolve_left h0
    filter_upwards [(continuousAt_add_inv h0).eventually (hS.isClosed.isOpen_compl.mem_nhds h1)]
      with w hw using Or.inr hw

/-- The inverted complement is bounded when `z₀` is an interior point of `S`. -/
theorem isBounded_invertedCompl (hz : z₀ ∈ interior S) : IsBounded (invertedCompl S z₀) := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := r⁻¹)).subset fun ω hω => ?_
  rw [mem_closedBall_zero_iff]
  rcases hω with rfl | hω
  · simpa using hr.le
  · by_contra! h
    refine hω (interior_subset (hrS ?_))
    have h3 : ‖ω⁻¹‖ < r := by
      rw [norm_inv]; exact inv_lt_of_inv_lt₀ hr h
    simpa [mem_ball, dist_eq_norm] using h3

/-- The inverted complement is connected. -/
theorem isConnected_invertedCompl (hS : IsCompact S) (hc : IsConnected Sᶜ) (hz : z₀ ∈ S) :
    IsConnected (invertedCompl S z₀) := by
  have hne : ∀ z ∈ Sᶜ, z - z₀ ≠ 0 := fun z hzS h => hzS (sub_eq_zero.1 h ▸ hz)
  have h1 : IsConnected ((fun z => (z - z₀)⁻¹) '' Sᶜ) :=
    hc.image _ ((continuousOn_id.sub continuousOn_const).inv₀ hne)
  refine h1.subset_closure image_subset_invertedCompl fun ω hω => ?_
  by_cases h0 : ω = 0
  · subst h0
    have h2 : Tendsto (fun z : ℂ => (z - z₀)⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded z₀)
    have h3 : ∀ᶠ z in cobounded ℂ, z ∈ Sᶜ := isBounded_def.1 hS.isBounded
    exact mem_closure_of_tendsto h2 (h3.mono fun z hz => mem_image_of_mem _ hz)
  · exact subset_closure ⟨z₀ + ω⁻¹, hω.resolve_left h0, by simp⟩

/-- The frontier of the inverted complement is the image of the frontier of `S`. -/
theorem frontier_invertedCompl (hS : IsCompact S) (hz : z₀ ∈ interior S) :
    frontier (invertedCompl S z₀) = (fun z => (z - z₀)⁻¹) '' frontier S := by
  rw [(isOpen_invertedCompl hS).frontier_eq]
  apply Subset.antisymm
  · rintro ω ⟨hcl, hω⟩
    have h0 : ω ≠ 0 := fun h => hω (Or.inl h)
    have h1 : z₀ + ω⁻¹ ∈ S := by
      by_contra h
      exact hω (Or.inr h)
    refine ⟨z₀ + ω⁻¹, ?_, by simp⟩
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure h1, ?_⟩
    rw [mem_closure_iff_frequently] at hcl ⊢
    refine (continuousAt_add_inv h0).tendsto.frequently ?_
    exact (hcl.and_eventually (isOpen_ne.mem_nhds h0)).mono fun w hw => hw.1.resolve_left hw.2
  · rintro _ ⟨z, hzf, rfl⟩
    have h0 : z - z₀ ≠ 0 := fun h => hzf.2 (sub_eq_zero.1 h ▸ hz)
    have hzS : z ∈ S := hS.isClosed.frontier_subset hzf
    have hcl : z ∈ closure Sᶜ := by
      rw [frontier_eq_closure_inter_closure] at hzf
      exact hzf.2
    refine ⟨?_, ?_⟩
    · have h2 : ContinuousAt (fun z => (z - z₀)⁻¹) z :=
        (continuousAt_id.sub continuousAt_const).inv₀ h0
      exact closure_mono image_subset_invertedCompl
        (h2.continuousWithinAt.mem_closure_image hcl)
    · rintro (h | h)
      · exact h0 (inv_eq_zero.1 h)
      · exact h (by simpa using hzS)

/-- The inverted complement is simply connected. -/
theorem isSimplyConnected_invertedCompl (hS : IsCompact S) (hc : IsConnected Sᶜ)
    (hf : IsPreconnected (frontier S)) (hz : z₀ ∈ interior S) :
    IsSimplyConnected (invertedCompl S z₀) := by
  refine TauCeti.isSimplyConnected_of_isPreconnected_frontier (isOpen_invertedCompl hS)
    (isConnected_invertedCompl hS hc (interior_subset hz)) ?_ fun h => ?_
  · rw [frontier_invertedCompl hS hz]
    refine hf.image _ ((continuousOn_id.sub continuousOn_const).inv₀ fun z hzf h => ?_)
    have h' : z = z₀ := sub_eq_zero.1 h
    exact hzf.2 (h' ▸ hz)
  · refine NormedSpace.unbounded_univ ℂ ℂ ?_
    rw [← union_compl_self (invertedCompl S z₀)]
    exact (isBounded_invertedCompl hz).union h

/-- The Riemann map of the unit disc onto the inverted complement, with its behaviour at the
unit circle: `z₀ + 1 / g s` approaches `S` uniformly as `|s| → 1`. -/
theorem exists_bijOn_invertedCompl (hS : IsCompact S) (hc : IsConnected Sᶜ)
    (hf : IsPreconnected (frontier S)) (hz : z₀ ∈ interior S) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ BijOn g (ball 0 1) (invertedCompl S z₀) ∧
      g 0 = 0 ∧ deriv g 0 ≠ 0 ∧
      ∀ ε > 0, ∃ r < 1, ∀ s ∈ ball (0 : ℂ) 1, r < ‖s‖ → infDist (z₀ + (g s)⁻¹) S < ε := by
  have hUo := isOpen_invertedCompl (z₀ := z₀) hS
  have hUb := isBounded_invertedCompl hz
  obtain ⟨f, hfn, -⟩ := TauCeti.riemannMapping_normalized hUo
    (isSimplyConnected_invertedCompl hS hc hf hz)
    (fun h => NormedSpace.unbounded_univ ℂ ℂ (h ▸ hUb)) (Or.inl rfl : (0 : ℂ) ∈ invertedCompl S z₀)
  have hL := hfn.bijOn.injOn.leftInvOn_invFunOn
  have hR := hfn.bijOn.surjOn.rightInvOn_invFunOn
  have hgd : DifferentiableOn ℂ (Function.invFunOn f (invertedCompl S z₀)) (ball 0 1) := by
    have := DifferentiableOn.invFunOn hfn.differentiableOn hUo hfn.bijOn.injOn
    rwa [hfn.bijOn.image_eq] at this
  have hgb : BijOn (Function.invFunOn f (invertedCompl S z₀)) (ball 0 1) (invertedCompl S z₀) :=
    hfn.bijOn.symm ⟨hR, hL⟩
  have hb0 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  refine ⟨_, hgd, hgb, ?_, fun h => ?_, fun ε hε => ?_⟩
  · have := hL hfn.base_mem
    rwa [hfn.map_base] at this
  · exact TauCeti.not_injOn_of_deriv_eq_zero (hgd.analyticAt hb0) h hb0 hgb.injOn
  · have hVo : IsOpen {ω : ℂ | ω ≠ 0 ∧ infDist (z₀ + ω⁻¹) S < ε} := by
      rw [isOpen_iff_mem_nhds]
      rintro ω ⟨h0, h1⟩
      have h2 : ContinuousAt (fun ω : ℂ => infDist (z₀ + ω⁻¹) S) ω :=
        (continuous_infDist_pt S).continuousAt.comp (continuousAt_add_inv h0)
      filter_upwards [isOpen_ne.mem_nhds h0, h2.eventually_lt_const h1] with w hw hw' using
        ⟨hw, hw'⟩
    have hKU : {ω : ℂ | ω ≠ 0 ∧ infDist (z₀ + ω⁻¹) S < ε}ᶜ ⊆ invertedCompl S z₀ := by
      intro ω hω
      by_contra h
      have h' := not_or.1 h
      exact hω ⟨h'.1, by rw [infDist_zero_of_mem (not_not.1 h'.2)]; exact hε⟩
    have hK := isCompact_of_isClosed_isBounded hVo.isClosed_compl (hUb.subset hKU)
    have hfK := hK.image_of_continuousOn (hfn.differentiableOn.continuousOn.mono hKU)
    obtain ⟨r, hr, hrK⟩ := exists_lt_subset_ball hfK.isClosed
      ((image_mono hKU).trans hfn.bijOn.image_eq.subset)
    refine ⟨r, hr, fun s hs hrs => ?_⟩
    by_contra h
    have h1 := hrK (mem_image_of_mem f (show Function.invFunOn f (invertedCompl S z₀) s ∈
      {ω : ℂ | ω ≠ 0 ∧ infDist (z₀ + ω⁻¹) S < ε}ᶜ from fun h' => h h'.2))
    rw [hR hs, mem_ball_zero_iff] at h1
    exact absurd h1 hrs.not_gt

/-- **The exterior Riemann map.** If `S` is compact with connected complement, connected frontier
and nonempty interior, there is a holomorphic bijection `ψ` of `{1 < |ζ|}` onto `Sᶜ` with
`ψ ζ / ζ → c ≠ 0` at infinity, and `ψ ζ` approaches `S` uniformly as `|ζ| → 1`. -/
theorem exists_exterior_riemannMap {S : Set ℂ} (hS : IsCompact S) (hc : IsConnected Sᶜ)
    (hf : IsPreconnected (frontier S)) (hi : (interior S).Nonempty) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ {ζ | 1 < ‖ζ‖} ∧ InjOn ψ {ζ | 1 < ‖ζ‖} ∧
      ψ '' {ζ | 1 < ‖ζ‖} = Sᶜ ∧
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun ζ => ψ ζ / ζ) (cobounded ℂ) (𝓝 c)) ∧
      ∀ ε > 0, ∃ τ > 0, ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ → infDist (ψ ζ) S < ε := by
  obtain ⟨z₀, hz⟩ := hi
  obtain ⟨g, hgd, hgb, hg0, hg', hgS⟩ := exists_bijOn_invertedCompl hS hc hf hz
  have hne : ∀ ζ ∈ {ζ : ℂ | 1 < ‖ζ‖}, ζ ≠ 0 := fun ζ hζ h => by
    simp only [mem_ofPred_eq, h, norm_zero] at hζ
    linarith
  have hmap : MapsTo (fun ζ : ℂ => ζ⁻¹) {ζ | 1 < ‖ζ‖} (ball 0 1) := fun ζ hζ => by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hgne : ∀ s ∈ ball (0 : ℂ) 1, s ≠ 0 → g s ≠ 0 := fun s hs hs0 h =>
    hs0 (hgb.injOn hs h0 (h.trans hg0.symm))
  refine ⟨fun ζ => z₀ + (g ζ⁻¹)⁻¹, ?_, ?_, ?_, ⟨(deriv g 0)⁻¹, inv_ne_zero hg', ?_⟩, ?_⟩
  · exact (differentiableOn_const _).add ((hgd.comp (differentiableOn_id.inv hne) hmap).inv
      fun ζ hζ => hgne _ (hmap hζ) (inv_ne_zero (hne ζ hζ)))
  · intro ζ hζ ζ' hζ' h
    exact inv_injective (hgb.injOn (hmap hζ) (hmap hζ') (inv_injective (add_left_cancel h)))
  · apply Subset.antisymm
    · rintro _ ⟨ζ, hζ, rfl⟩
      exact (hgb.mapsTo (hmap hζ)).resolve_left (hgne _ (hmap hζ) (inv_ne_zero (hne ζ hζ)))
    · intro z hzS
      have hz0 : z - z₀ ≠ 0 := fun h => hzS (sub_eq_zero.1 h ▸ interior_subset hz)
      obtain ⟨s, hs, hsz⟩ := hgb.surjOn (image_subset_invertedCompl (mem_image_of_mem _ hzS))
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact inv_ne_zero hz0 (hsz.symm.trans hg0)
      refine ⟨s⁻¹, ?_, by simp [hsz]⟩
      rw [mem_ofPred_eq, norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hs0)).2 (mem_ball_zero_iff.1 hs)
  · have h1 : HasDerivAt g (deriv g 0) 0 :=
      (hgd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h2 : Tendsto (fun s : ℂ => z₀ * s + (slope g 0 s)⁻¹) (𝓝[≠] 0)
        (𝓝 (z₀ * 0 + (deriv g 0)⁻¹)) :=
      (((continuous_const_mul z₀).tendsto 0).mono_left nhdsWithin_le_nhds).add
        ((hasDerivAt_iff_tendsto_slope.1 h1).inv₀ hg')
    have h3 := h2.comp tendsto_inv₀_cobounded'
    rw [mul_zero, zero_add] at h3
    refine h3.congr fun ζ => ?_
    simp only [Function.comp_apply, slope_def_field, hg0, sub_zero, inv_div]
    ring
  · intro ε hε
    obtain ⟨r, hr, hrS⟩ := hgS ε hε
    have hr' : 0 < max r (1 / 2) := lt_max_of_lt_right (by norm_num)
    have hr1 : max r (1 / 2) < 1 := max_lt hr (by norm_num)
    refine ⟨(max r (1 / 2))⁻¹ - 1, sub_pos.2 ((one_lt_inv₀ hr').2 hr1), fun ζ hζ hζ' => ?_⟩
    refine hrS _ (hmap hζ) ((le_max_left r (1 / 2)).trans_lt ?_)
    rw [norm_inv]
    exact (lt_inv_comm₀ (one_pos.trans hζ) hr').1 (by linarith)

end CS
