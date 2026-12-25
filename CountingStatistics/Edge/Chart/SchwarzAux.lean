/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Complexify
import CountingStatistics.Polarization.Symmetry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A holomorphic inverse near a compact set, and the polarized gradient

Blueprint: `blueprint/M20_ExteriorChart.md`, E5, points 2 and 3 (with R1, R2 of
`reviews/rv22_M20.md`). An analytic map which is injective on a compact set `K`, with invertible
derivative at the points of `K`, has a holomorphic left inverse near the image of `K`
(`CS.exists_differentiableOn_leftInverse`). It is applied to `(z, w) ↦ (z, ∂₁Q₂(z, w))`, where `Q₂`
is a polarization of `Q`: there is a holomorphic `g` near `{(a, ∂Q(a))}` with `g(a, ∂Q(a)) = ā`
(`CS.exists_conj_eq_of_dz`).
-/

open Metric Set Filter Complex
open scoped Topology ComplexConjugate

namespace CS

/-- **Inverse function theorem near a compact set.** If `f` is analytic at the points of the compact
set `K`, injective on `K`, and its derivative is invertible at the points of `K`, then `f` has a
differentiable left inverse on an open neighbourhood of `f(K)`. -/
theorem exists_differentiableOn_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E → E} {K : Set E} (hK : IsCompact K) (hinj : InjOn f K)
    (hf : ∀ q ∈ K, AnalyticAt ℂ f q) (hf' : ∀ q ∈ K, (fderiv ℂ f q).IsInvertible) :
    ∃ (W : Set E) (g : E → E), IsOpen W ∧ f '' K ⊆ W ∧ DifferentiableOn ℂ g W ∧
      ∀ q ∈ K, g (f q) = q := by
  have hloc : ∀ q ∈ K, ∃ u ∈ 𝓝 q, InjOn f u := by
    intro q hq
    obtain ⟨M, hM⟩ := hf' q hq
    have hs : HasStrictFDerivAt f (M : E →L[ℂ] E) q := hM ▸ (hf q hq).hasStrictFDerivAt
    exact ⟨_, (hs.toOpenPartialHomeomorph f).open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph f).injOn⟩
  obtain ⟨N₀, hN₀, hKN₀, hinj₀⟩ :=
    hinj.exists_isOpen_superset hK (fun q hq => (hf q hq).continuousAt) hloc
  set N : Set E := N₀ ∩ interior {q | AnalyticAt ℂ f q ∧ (fderiv ℂ f q).IsInvertible}
  have hNo : IsOpen N := hN₀.inter isOpen_interior
  have hKN : K ⊆ N := fun q hq => ⟨hKN₀ hq, mem_interior_iff_mem_nhds.2 <|
    (hf q hq).eventually_analyticAt.and
      ((hf q hq).fderiv.continuousAt.eventually (hf' q hq).eventually_nhds)⟩
  have hinjN : InjOn f N := hinj₀.mono inter_subset_left
  have hg : ∀ q ∈ N, Function.invFunOn f N (f q) = q := fun q hq => hinjN.leftInvOn_invFunOn hq
  have key : ∀ q ∈ N, f '' N ∈ 𝓝 (f q) ∧ DifferentiableAt ℂ (Function.invFunOn f N) (f q) := by
    intro q hq
    obtain ⟨ha, M, hM⟩ := interior_subset hq.2
    have hs : HasStrictFDerivAt f (M : E →L[ℂ] E) q := hM ▸ ha.hasStrictFDerivAt
    refine ⟨?_, (hs.to_local_left_inverse ?_).hasFDerivAt.differentiableAt⟩
    · rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (hNo.mem_nhds hq)
    · filter_upwards [hNo.mem_nhds hq] with y hy using hg y hy
  refine ⟨f '' N, Function.invFunOn f N, ?_, image_mono hKN, ?_, fun q hq => hg q (hKN hq)⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (key q hq).1
  · rintro _ ⟨q, hq, rfl⟩
    exact (key q hq).2.differentiableWithinAt

/-- The derivative `∂Q = ½(∂ₓQ - i∂ᵧQ)` of a real function. -/
noncomputable def dzReal (Q : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ Q z 1 : ℝ) - I * (fderiv ℝ Q z I : ℝ)) / 2

/-- If `F(z, z̄) = Q(z)` near `a`, then `∂₁F(a, ā) = ∂Q(a)`. -/
theorem fderiv_fst_eq_dzReal {F : ℂ × ℂ → ℂ} {Q : ℂ → ℝ} {a : ℂ}
    (hF : DifferentiableAt ℂ F (a, conj a)) (hQ : DifferentiableAt ℝ Q a)
    (h : ∀ᶠ z in 𝓝 a, F (z, conj z) = Q z) :
    fderiv ℂ F (a, conj a) (1, 0) = dzReal Q a := by
  have h1 : HasFDerivAt (fun z => F (antiDiag z))
      (((fderiv ℂ F (a, conj a)).restrictScalars ℝ).comp antiDiag) a :=
    HasFDerivAt.comp (g := F) a (hF.hasFDerivAt.restrictScalars ℝ) antiDiag.hasFDerivAt
  have h2 : HasFDerivAt (fun z => (Q z : ℂ)) (ofRealCLM.comp (fderiv ℝ Q a)) a :=
    ofRealCLM.hasFDerivAt.comp a hQ.hasFDerivAt
  have h3 := h1.unique (h2.congr_of_eventuallyEq h)
  have e1 := DFunLike.congr_fun h3 1
  have e2 := DFunLike.congr_fun h3 I
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    antiDiag_apply, map_one, conj_I, ofRealCLM_apply] at e1 e2
  set D := fderiv ℂ F (a, conj a)
  have d1 : D (1, 1) = D (1, 0) + D (0, 1) := by rw [← map_add]; simp
  have d2 : D (I, -I) = I * D (1, 0) - I * D (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_sub]; simp
  rw [dzReal, ← e1, ← e2, d1, d2]
  linear_combination (D (1, 0) / 2 - D (0, 1) / 2) * I_sq

/-- The derivative of `(z, w) ↦ (z, ∂₁F(z, w))` is invertible where `∂₂∂₁F ≠ 0`. -/
theorem isInvertible_fderiv_polarMap {F : ℂ × ℂ → ℂ} {z w : ℂ} (hF : AnalyticAt ℂ F (z, w))
    (h0 : polB0 F z w ≠ 0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1, fderiv ℂ F q (1, 0))) (z, w) ∧
    (fderiv ℂ (fun q : ℂ × ℂ => (q.1, fderiv ℂ F q (1, 0))) (z, w)).IsInvertible := by
  have hG : AnalyticAt ℂ (fun q : ℂ × ℂ => fderiv ℂ F q (1, 0)) (z, w) :=
    (ContinuousLinearMap.analyticAt (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))) _).comp
      hF.fderiv
  refine ⟨analyticAt_fst.prod hG, ?_⟩
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => fderiv ℂ F q (1, 0))
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).comp (fderiv ℂ (fderiv ℂ F) (z, w)))
      (z, w) :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).hasFDerivAt.comp (z, w)
      hF.fderiv.differentiableAt.hasFDerivAt
  rw [(hasFDerivAt_fst.prodMk h1).fderiv]
  set T := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).comp (fderiv ℂ (fderiv ℂ F) (z, w)))
  have hinj : Function.Injective (T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    have huv' : (u, fderiv ℂ (fderiv ℂ F) (z, w) (u, v) (1, 0)) = (0 : ℂ × ℂ) := huv
    obtain ⟨hu, hv⟩ := Prod.mk_eq_zero.1 huv'
    subst hu
    have : ((0 : ℂ), v) = v • ((0 : ℂ), (1 : ℂ)) := by simp
    rw [this, map_smul, _root_.smul_apply, ← polB0_eq_fderiv hF, smul_eq_mul] at hv
    simp [(mul_eq_zero.1 hv).resolve_right h0]
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext <;> rfl⟩

/-- **The polarized gradient solved for `z̄`** (blueprint M20, E5.2–3). If `Q` is analytic near the
compact set `K` and `ΔQ > 0` on `K`, there is a holomorphic `g`, defined near the set of the points
`(a, ∂Q(a))`, `a ∈ K`, with `g(a, ∂Q(a)) = ā` for `a ∈ K`. -/
theorem exists_conj_eq_of_dz {Q : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (han : AnalyticOnNhd ℝ Q K) (hpos : ∀ z ∈ K, 0 < qLap Q z) :
    ∃ (W : Set (ℂ × ℂ)) (g : ℂ × ℂ → ℂ), IsOpen W ∧ DifferentiableOn ℂ g W ∧
      ∀ a ∈ K, (a, dzReal Q a) ∈ W ∧ g (a, dzReal Q a) = conj a := by
  obtain ⟨ε, hε, V, -, F, hF, hdiag⟩ := exists_polarization (Q := Q) (U := {z | AnalyticAt ℝ Q z})
    (isOpen_analyticAt ℝ Q) (fun z hz => hz) hK han
  have hmem : ∀ a ∈ K, AnalyticAt ℂ F (a, conj a) := fun a ha =>
    hF _ (hdiag a ha a (by simpa using hε)).1
  have hev : ∀ a ∈ K, ∀ᶠ z in 𝓝 a, F (z, conj z) = Q z := fun a ha => by
    filter_upwards [ball_mem_nhds a hε] with z hz
    exact (hdiag a ha z (by rwa [mem_ball, dist_eq_norm] at hz)).2.2
  set f : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, fderiv ℂ F q (1, 0)) with hf
  have hfa : ∀ a ∈ K, f (a, conj a) = (a, dzReal Q a) := fun a ha => by
    rw [hf]
    exact congrArg (Prod.mk a)
      (fderiv_fst_eq_dzReal (hmem a ha).differentiableAt (han a ha).differentiableAt (hev a ha))
  have hinv : ∀ a ∈ K, AnalyticAt ℂ f (a, conj a) ∧ (fderiv ℂ f (a, conj a)).IsInvertible :=
    fun a ha => isInvertible_fderiv_polarMap (hmem a ha) (by
      rw [polB0_antiDiag_eq_qLap (hmem a ha) (hev a ha)]
      exact ofReal_ne_zero.2 (hpos a ha).ne')
  obtain ⟨W, g, hW, hKW, hg, hgf⟩ := exists_differentiableOn_leftInverse (f := f)
    (K := antiDiag '' K) (hK.image antiDiag.continuous)
    (by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hab
      have : a = b := congrArg Prod.fst hab
      rw [this])
    (by rintro _ ⟨a, ha, rfl⟩; exact (hinv a ha).1)
    (by rintro _ ⟨a, ha, rfl⟩; exact (hinv a ha).2)
  refine ⟨W, fun q => (g q).2, hW, hg.snd, fun a ha => ?_⟩
  rw [← hfa a ha]
  exact ⟨hKW ⟨_, mem_image_of_mem _ ha, rfl⟩,
    congrArg Prod.snd (hgf _ (mem_image_of_mem antiDiag ha))⟩

end CS
