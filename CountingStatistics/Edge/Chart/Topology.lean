/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Tube

/-!
# Topology of a compact set bounded by a `C²` curve

Blueprint: `blueprint/M20_ExteriorChart.md`, E1. If `S` is compact and `∂S` is parametrized by
`IsEdgeParam`, then `Sᶜ` is connected, `∂S` is preconnected and `S` has nonempty interior. Only
the tubular coordinates are used: every component of `Sᶜ` contains the outer half of the tube.
-/

open Metric Set
open scoped Topology Real

namespace CS

variable {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L r : ℝ}

/-- The boundary `∂S = range γ` is preconnected. -/
theorem IsEdgeParam.isPreconnected_frontier (h : IsEdgeParam S ν γ L) :
    IsPreconnected (frontier S) :=
  h.range_eq ▸ isPreconnected_range h.differentiable.continuous

/-- The outer half `{γ s + ρ ν(γ s) : 0 < ρ < r}` of a tube around `∂S`. -/
noncomputable def outerTube (γ : ℝ → ℂ) (r : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => tubeMap γ ⟨p.1, p.2⟩) '' (univ ×ˢ Ioo 0 r)

/-- The outer half of a tube is preconnected. -/
theorem IsEdgeParam.isPreconnected_outerTube (h : IsEdgeParam S ν γ L) (r : ℝ) :
    IsPreconnected (outerTube γ r) := by
  refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  have hc : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  exact (continuous_tubeMap h).comp hc

/-- The outer half of a tube lies outside `S`. -/
theorem IsEdgeParam.outerTube_subset_compl (h : IsEdgeParam S ν γ L)
    (hr : IsTubeRadius S ν γ L r) : outerTube γ r ⊆ Sᶜ := by
  rintro _ ⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩ hmem
  replace hmem : tubeMap γ ⟨s, ρ⟩ ∈ S := hmem
  rw [tubeMap_mk h] at hmem
  have := (hr.2.1 s ρ (by rw [abs_of_pos hρ.1]; exact hρ.2)).1 hmem
  exact not_le.2 hρ.1 this

/-- The outer half of a tube is nonempty. -/
theorem outerTube_nonempty (γ : ℝ → ℂ) (hr : 0 < r) :
    (outerTube γ r).Nonempty :=
  (univ_nonempty.prod (nonempty_Ioo.2 hr)).image _

/-- Every connected component of `Sᶜ` contains the outer half of the tube. -/
theorem IsEdgeParam.outerTube_subset_connectedComponentIn (h : IsEdgeParam S ν γ L)
    (hS : IsClosed S) (hr : IsTubeRadius S ν γ L r) {z : ℂ} (hz : z ∈ Sᶜ) :
    outerTube γ r ⊆ connectedComponentIn Sᶜ z := by
  set V := connectedComponentIn Sᶜ z with hV
  have hVo : IsOpen V := hS.isOpen_compl.connectedComponentIn
  have hVS : V ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hne : V ≠ univ := fun hu => by
    have h0 : γ 0 ∈ S := hS.frontier_subset (h.range_eq ▸ mem_range_self 0)
    exact hVS (hu ▸ mem_univ (γ 0)) h0
  obtain ⟨a, ha⟩ := nonempty_frontier_iff.2 ⟨⟨z, mem_connectedComponentIn hz⟩, hne⟩
  rw [hVo.frontier_eq] at ha
  have haS : a ∈ S := by
    by_contra haS
    obtain ⟨b, hbW, hbV⟩ := mem_closure_iff.1 ha.1 _
      (hS.isOpen_compl.connectedComponentIn (x := a)) (mem_connectedComponentIn haS)
    have e : connectedComponentIn Sᶜ a = V :=
      (connectedComponentIn_eq hbW).trans (connectedComponentIn_eq hbV).symm
    exact ha.2 (e ▸ mem_connectedComponentIn haS)
  have haf : a ∈ frontier S := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure haS, closure_mono hVS ha.1⟩
  obtain ⟨w, hwV, hwa⟩ := Metric.mem_closure_iff.1 ha.1 r hr.1
  obtain ⟨s, -, ρ, hρ, hw⟩ := h.exists_coord w
  have hρr : |ρ| < r := by
    rw [hρ]
    refine (infDist_le_dist_of_mem haf).trans_lt ?_
    rwa [dist_comm]
  have hρ0 : 0 < ρ := by
    by_contra hρ0
    exact hVS hwV (hw ▸ (hr.2.1 s ρ hρr).2 (not_lt.1 hρ0))
  have hwT : w ∈ outerTube γ r :=
    ⟨(s, ρ), ⟨mem_univ _, hρ0, (le_abs_self ρ).trans_lt hρr⟩, by
      rw [hw]; exact tubeMap_mk h s ρ⟩
  rw [hV, connectedComponentIn_eq hwV]
  exact (h.isPreconnected_outerTube r).subset_connectedComponentIn hwT
    (h.outerTube_subset_compl hr)

/-- A compact set bounded by a `C²` Jordan curve has nonempty interior. -/
theorem IsEdgeParam.interior_nonempty (h : IsEdgeParam S ν γ L)
    (hr : IsTubeRadius S ν γ L r) : (interior S).Nonempty := by
  have hr0 := hr.1
  have hρ : |-(r / 2)| < r := by
    rw [abs_neg, abs_of_pos (half_pos hr0)]; exact half_lt_self hr0
  set p := γ 0 + ((-(r / 2) : ℝ) : ℂ) * ν (γ 0) with hp
  have hpS : p ∈ S := (hr.2.1 0 _ hρ).2 (by linarith)
  refine ⟨p, ?_⟩
  by_contra hpi
  have hpf : p ∈ frontier S := ⟨subset_closure hpS, hpi⟩
  rw [← h.range_eq] at hpf
  obtain ⟨s, hs⟩ := hpf
  have e : γ 0 + ((-(r / 2) : ℝ) : ℂ) * ν (γ 0) = γ s + ((0 : ℝ) : ℂ) * ν (γ s) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero, hs, hp]
  have := (hr.2.2 0 s _ 0 hρ (by rwa [abs_zero]) e).1
  linarith

/-- E1: for a compact `S` with `C²` boundary, `Sᶜ` is connected, `∂S` is preconnected and the
interior of `S` is nonempty. -/
theorem IsEdgeParam.isConnected_compl {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}
    (h : IsEdgeParam S ν γ L) (hS : IsCompact S) :
    IsConnected Sᶜ ∧ IsPreconnected (frontier S) ∧ (interior S).Nonempty := by
  obtain ⟨r, hr⟩ := h.exists_isTubeRadius
  obtain ⟨t, ht⟩ := outerTube_nonempty γ hr.1
  have htS := h.outerTube_subset_compl hr ht
  have e : connectedComponentIn Sᶜ t = Sᶜ := by
    refine (connectedComponentIn_subset _ _).antisymm fun z hz => ?_
    have htz := h.outerTube_subset_connectedComponentIn hS.isClosed hr hz ht
    rw [← connectedComponentIn_eq htz]
    exact mem_connectedComponentIn hz
  exact ⟨⟨⟨t, htS⟩, e ▸ isPreconnected_connectedComponentIn⟩, h.isPreconnected_frontier,
    h.interior_nonempty hr⟩

end CS
