/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.BoundedVariation.Slicing.Criterion
import TauCeti.Analysis.BoundedVariation.Weighted.ReducedBoundary
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# The weighted perimeter is the weighted length of the measure theoretic boundary: (24)

For a set `A` of finite perimeter contained in a compact subset of an open set `V` on which the
weight `ω ≥ 0` is positive and `C¹`, `[𝟙_A]^ω_BV = ∫_{∂_* A} ω dℋ¹` (equation (24) of the paper,
p. 13, quoted there from [Ambrosio–Fusco–Pallara, Thm 3.84] and De Giorgi). Blueprint:
`blueprint/M02b_Perimeter.md`.

The proof transports the statement to Tau Ceti's bounded variation library, `ℂ` being a
two-dimensional real inner product space:

* our divergence is the trace of the derivative (`CS.divergence_eq_trace`), so our unweighted
  variation is Tau Ceti's total variation on the whole plane
  (`CS.weightedVariation_one_eq_totalVariationOn`);
* the weight `ω` agrees on an open neighbourhood `U` of the compact set with `e^{-W}` for a global
  `C¹` function `W` (`CS.exists_contDiff_exp_neg_eq`), and for functions supported in a compact
  subset of `U` our weighted variation is Tau Ceti's weighted variation on `U` for the weight `W`
  (`CS.weightedVariation_eq_tauCeti_weightedVariation`);
* Tau Ceti's `TauCeti.weightedPerimeter_eq_lintegral_reducedBoundary` (weighted variation measure
  and De Giorgi's theorem `|D𝟙_A| = ℋ¹ ⌊ ∂^* A`) and Federer's theorem
  `TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary` give the integral over the essential
  boundary, which is our measure theoretic boundary
  (`CS.measureTheoreticBoundary_eq_essentialBoundary`: a circle is Lebesgue null).

The finite perimeter hypothesis of (24) is not needed: by Federer's criterion
(`TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter`) both sides are `∞` for
a set of infinite perimeter (`CS.weightedVariation_indicator_eq_lintegral`, blueprint Request R1).
-/

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology Real

namespace CS

/-! ### `ℂ` as a two-dimensional Euclidean space -/

/-- The divergence `∂ₓ (Re ψ) + ∂ᵧ (Im ψ)` is the trace of the real derivative, the divergence of
Tau Ceti (`TestFunction.divergenceCLM_apply`). -/
theorem divergence_eq_trace (ψ : ℂ → ℂ) (z : ℂ) :
    divergence ψ z = LinearMap.trace ℝ ℂ (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) := by
  rw [LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  simp [divergence, Complex.inner]

/-- On `ℂ`, the Euclidean Hausdorff measure of codimension one, `μHE[dim ℂ - 1]`, is the
one-dimensional Hausdorff measure `μH[1]` (`ℋ¹`). -/
theorem euclideanHausdorffMeasure_finrank_sub_one :
    (μHE[Module.finrank ℝ ℂ - 1] : Measure ℂ) = μH[1] := by
  rw [Complex.finrank_real_complex]
  exact Measure.euclideanHausdorffMeasure_one

/-- The measure theoretic boundary `∂_* A` of the paper (p. 5), defined with open balls, is Tau
Ceti's essential boundary, defined with closed balls: in `ℂ` a circle is Lebesgue null. -/
theorem measureTheoreticBoundary_eq_essentialBoundary (A : Set ℂ) :
    measureTheoreticBoundary A = TauCeti.essentialBoundary volume A := by
  have key : ∀ z : ℂ, (fun r : ℝ => volume (A ∩ ball z r) / volume (ball z r)) =
      fun r => volume (A ∩ closedBall z r) / volume (closedBall z r) := by
    intro z
    funext r
    rw [Measure.addHaar_closedBall_eq_addHaar_ball volume z r, measure_congr
      (Filter.EventuallyEqSet.rfl.inter (Measure.addHaar_closedBall_ae_eq_ball volume z r))]
  ext z
  rw [TauCeti.mem_essentialBoundary, TauCeti.mem_essentialInterior,
    TauCeti.mem_essentialExterior, TauCeti.HasDensityAt, TauCeti.HasDensityAt, ← key z]
  rfl

/-- The measure theoretic boundary lies in the closure. -/
theorem measureTheoreticBoundary_subset_closure (A : Set ℂ) :
    measureTheoreticBoundary A ⊆ closure A := by
  rw [measureTheoreticBoundary_eq_essentialBoundary]
  exact TauCeti.essentialBoundary_subset_frontier.trans frontier_subset_closure

/-! ### Comparison with Tau Ceti's variations -/

/-- The unweighted variation `[u]_BV` is Tau Ceti's total variation of `u` on the whole plane. -/
theorem weightedVariation_one_eq_totalVariationOn (u : ℂ → ℝ) :
    weightedVariation (fun _ => 1) u = TauCeti.totalVariationOn volume ⊤ u := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hψc => iSup_le fun hψ1 => ?_
    let φ : TestFunction (⊤ : Opens ℂ) ℂ (⊤ : ℕ∞) := ⟨ψ, hψ, hψc, subset_univ _⟩
    refine le_trans (le_of_eq ?_) (TauCeti.ofReal_integral_le_totalVariationOn φ hψ1)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [TestFunction.divergenceCLM_apply, divergence_eq_trace, mul_comm]
    rfl
  · refine TauCeti.totalVariationOn_le_iff.2 fun φ hφ => ?_
    refine le_iSup_of_le (φ : ℂ → ℂ) <| le_iSup_of_le φ.contDiff <|
      le_iSup_of_le φ.hasCompactSupport <| le_iSup_of_le hφ (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [TestFunction.divergenceCLM_apply, divergence_eq_trace, mul_comm]

/-- Tau Ceti's weighted variation on `U` for the density `e^{-W}` is at most ours for a weight
`ω ≥ 0` equal to `e^{-W}` on `U`: its test fields, supported in `U` and bounded by `e^{-W}`, are
admissible for `ω`. -/
theorem tauCeti_weightedVariation_le_weightedVariation {ω W : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z)
    (hW : ContDiff ℝ 1 W) {U : Opens ℂ} (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {u : ℂ → ℝ}
    (hu : LocallyIntegrableOn u U) :
    TauCeti.weightedVariation W U u ≤ weightedVariation ω u := by
  rw [TauCeti.weightedVariation_eq_iSup_norm_le_exp_neg hW hu]
  refine iSup₂_le fun Y hY => ?_
  have hYω : ∀ z, ‖Y z‖ ≤ ω z := by
    intro z
    by_cases hz : z ∈ U
    · rw [← hWU z hz]
      exact hY z
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (Y.tsupport_subset h)), norm_zero]
      exact hω0 z
  refine le_iSup_of_le (Y : ℂ → ℂ) <| le_iSup_of_le Y.contDiff <|
    le_iSup_of_le Y.hasCompactSupport <| le_iSup_of_le hYω (le_of_eq ?_)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [TestFunction.divergenceCLM_apply, divergence_eq_trace, mul_comm]

/-- Our weighted variation of a function supported in a compact subset `L` of `U` is at most Tau
Ceti's weighted variation on `U` for the density `e^{-W}`, if `e^{-W} = ω` on `U`: a field bounded
by `ω` is cut off near `L`. -/
theorem weightedVariation_le_tauCeti_weightedVariation {ω W : ℂ → ℝ} (hW : ContDiff ℝ 1 W)
    {U : Opens ℂ} (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) {u : ℂ → ℝ} (hu : LocallyIntegrableOn u U) (huL : Function.support u ⊆ L) :
    weightedVariation ω u ≤ TauCeti.weightedVariation W U u := by
  obtain ⟨χ, hχ, hχr, hχ1, -, hχU⟩ := hL.exists_contDiff_cutoff_eventuallyEq_one U.isOpen hLU
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hψc => iSup_le fun hψω => ?_
  have hφ : ContDiff ℝ 1 (fun z => χ z • ψ z) :=
    (hχ.of_le (by simp)).smul (hψ.of_le (by simp))
  have hφc : HasCompactSupport (fun z => χ z • ψ z) := hψc.smul_left (f := χ)
  have hφU : tsupport (fun z => χ z • ψ z) ⊆ U := (tsupport_smul_subset_left _ _).trans hχU
  have hφW : ∀ z, ‖χ z • ψ z‖ ≤ Real.exp (-W z) := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨h0, h1⟩ := hχr ⟨z, rfl⟩
      rw [hWU z hz, norm_smul, Real.norm_of_nonneg h0]
      calc χ z * ‖ψ z‖ ≤ 1 * ‖ψ z‖ := by gcongr
        _ ≤ ω z := by rw [one_mul]; exact hψω z
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hχU h)), zero_smul, norm_zero]
      exact (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_)
    (TauCeti.ofReal_integral_trace_fderiv_mul_le_weightedVariation hW hu hφ hφc hφU hφW)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : u z = 0
  · simp [hz]
  · have heq : (fun y => χ y • ψ y) =ᶠ[𝓝 z] ψ :=
      (hχ1 z (huL hz)).mono fun y hy => by simp [hy]
    dsimp only
    rw [divergence_eq_trace, heq.fderiv_eq, mul_comm]

/-- **The dictionary.** For `u` supported in a compact subset of the open set `U`, a weight
`ω ≥ 0` and a global `C¹` function `W` with `e^{-W} = ω` on `U`, our weighted variation `[u]^ω` is
Tau Ceti's weighted variation `V_μ(u; U)` for the density `e^{-W}`. -/
theorem weightedVariation_eq_tauCeti_weightedVariation {ω W : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z)
    (hW : ContDiff ℝ 1 W) {U : Opens ℂ} (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ U) {u : ℂ → ℝ} (hu : LocallyIntegrableOn u U)
    (huL : Function.support u ⊆ L) :
    weightedVariation ω u = TauCeti.weightedVariation W U u :=
  le_antisymm (weightedVariation_le_tauCeti_weightedVariation hW hWU hL hLU hu huL)
    (tauCeti_weightedVariation_le_weightedVariation hω0 hW hWU hu)

/-! ### The weight -/

/-- A weight that is positive and `C¹` on an open set `V` agrees, on an open neighbourhood `U` of
a compact subset `L` of `V`, with `e^{-W}` for a global `C¹` function `W`:
`W = -log (χ ω + 1 - χ)` for a smooth cutoff `χ` equal to `1` near `L` and supported in `V`. -/
theorem exists_contDiff_exp_neg_eq {ω : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ} (hL : IsCompact L)
    (hLV : L ⊆ V) :
    ∃ U : Opens ℂ, L ⊆ U ∧ ∃ W : ℂ → ℝ, ContDiff ℝ 1 W ∧ ∀ z ∈ U, Real.exp (-W z) = ω z := by
  obtain ⟨χ, hχ, hχr, hLχ, -, hχV⟩ := hL.exists_contDiff_cutoff hV hLV
  have h01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => hχr ⟨z, rfl⟩
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hω' : ContDiff ℝ 1 (fun z => χ z • ω z + (1 - χ z)) :=
    (hω.contDiff_smul_of_tsupport_subset hV hχ1.contDiffOn hχV).add (contDiff_const.sub hχ1)
  have hpos : ∀ z, 0 < χ z • ω z + (1 - χ z) := by
    intro z
    rw [smul_eq_mul]
    by_cases hz : z ∈ V
    · rcases (h01 z).2.lt_or_eq with h | h
      · have := mul_nonneg (h01 z).1 (hωpos z hz).le
        linarith
      · rw [h]
        linarith [hωpos z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hχV h))]
      norm_num
  refine ⟨⟨interior (χ ⁻¹' {1}), isOpen_interior⟩, hLχ,
    fun z => -Real.log (χ z • ω z + (1 - χ z)), (hω'.log fun z => (hpos z).ne').neg,
    fun z hz => ?_⟩
  have h1 : χ z = 1 := interior_subset hz
  rw [neg_neg, Real.exp_log (hpos z), h1]
  simp

/-! ### Equation (24) -/

/-- The integral of `e^{-W}` over the reduced boundary `∂^* A` against `μHE[1]` is the integral of
`ω` over the measure theoretic boundary `∂_* A` against `ℋ¹`, when `e^{-W} = ω` on the open set
`U` containing the closure of `A` (Federer's theorem: `∂^* A` and `∂_* A ∩ U` agree
`ℋ¹`-almost everywhere). -/
theorem setLIntegral_reducedBoundary_eq {ω W : ℂ → ℝ} {U : Opens ℂ}
    (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U)
    {A : Set ℂ} (hAL : A ⊆ L) (hu : LocallyIntegrableOn (A.indicator (1 : ℂ → ℝ)) U)
    (hfin : ∀ K, IsCompact K → K ⊆ U →
      ∃ U' : Opens ℂ, K ⊆ (U' : Set ℂ) ∧ TauCeti.totalVariationOn volume U' (A.indicator 1) ≠ ⊤) :
    ∫⁻ z in TauCeti.reducedBoundary volume U A, ENNReal.ofReal (Real.exp (-W z))
        ∂μHE[Module.finrank ℝ ℂ - 1] =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1] := by
  have hn : 2 ≤ Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]
  have hsub : TauCeti.essentialBoundary volume A ⊆ U :=
    TauCeti.essentialBoundary_subset_frontier.trans
      (frontier_subset_closure.trans ((closure_minimal hAL hL.isClosed).trans hLU))
  rw [setLIntegral_congr_fun TauCeti.measurableSet_reducedBoundary
      (fun z hz => by rw [hWU z (TauCeti.reducedBoundary_subset hz)]),
    ← setLIntegral_congr (TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary hn hu hfin),
    inter_eq_left.2 hsub, euclideanHausdorffMeasure_finrank_sub_one,
    measureTheoreticBoundary_eq_essentialBoundary]

/-- (24) in Tau Ceti's setting: a global `C¹` function `W` with `e^{-W} = ω` on an open
neighbourhood `U` of the compact set `L ⊇ A`, and `A` of locally finite perimeter in `U`. -/
theorem weightedVariation_indicator_eq_lintegral_of_exp_neg_eq {ω W : ℂ → ℝ}
    (hω0 : ∀ z, 0 ≤ ω z) (hW : ContDiff ℝ 1 W) {U : Opens ℂ}
    (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U)
    {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L)
    (hfin : ∀ K, IsCompact K → K ⊆ U →
      ∃ U' : Opens ℂ, K ⊆ (U' : Set ℂ) ∧ TauCeti.totalVariationOn volume U' (A.indicator 1) ≠ ⊤) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1] := by
  have hn : 2 ≤ Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]
  have hu : LocallyIntegrableOn (A.indicator (1 : ℂ → ℝ)) U :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hA).locallyIntegrableOn _
  change weightedVariation ω (A.indicator 1) = _
  rw [weightedVariation_eq_tauCeti_weightedVariation hω0 hW hWU hL hLU hu
    ((support_indicator_subset).trans hAL)]
  change TauCeti.weightedPerimeter W U A = _
  rw [TauCeti.weightedPerimeter_eq_lintegral_reducedBoundary hW hn hu hfin]
  exact setLIntegral_reducedBoundary_eq hWU hL hLU hAL hu hfin

/-- (24) for a set `A` of finite perimeter (De Giorgi, Federer), compactly contained in an open
set `V` on which the weight `ω ≥ 0` is positive and `C¹`. -/
theorem weightedVariation_indicator_eq_lintegral_of_ne_top {ω : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z)
    {V : Set ℂ} (hV : IsOpen V) (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L)
    (hper : weightedVariation (fun _ => 1) (A.indicator fun _ => 1) ≠ ⊤) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1] := by
  obtain ⟨U, hLU, W, hW, hWU⟩ := exists_contDiff_exp_neg_eq hV hω hωpos hL hLV
  refine weightedVariation_indicator_eq_lintegral_of_exp_neg_eq hω0 hW hWU hL hLU hA hAL
    fun K _ _ => ⟨⊤, by simp, ?_⟩
  rw [← weightedVariation_one_eq_totalVariationOn]
  exact hper

/-! ### Sets of infinite perimeter (blueprint, Request R1) -/

/-- If `[u]_BV = ∞` for `u` supported in a compact subset of `U`, then `[u]^ω = ∞` for every
weight `ω ≥ 0` equal on `U` to `e^{-W}`, `W` a global `C¹` function. -/
theorem weightedVariation_eq_top_of_weightedVariation_one_eq_top {ω W : ℂ → ℝ}
    (hω0 : ∀ z, 0 ≤ ω z) (hW : ContDiff ℝ 1 W) {U : Opens ℂ}
    (hWU : ∀ z ∈ U, Real.exp (-W z) = ω z) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U)
    {u : ℂ → ℝ} (hu : LocallyIntegrable u) (huL : Function.support u ⊆ L)
    (htop : weightedVariation (fun _ => 1) u = ⊤) :
    weightedVariation ω u = ⊤ := by
  rw [weightedVariation_eq_tauCeti_weightedVariation hω0 hW hWU hL hLU (hu.locallyIntegrableOn _)
    huL]
  obtain ⟨U', hLU', -, m, hm, hle⟩ :=
    TauCeti.exists_mul_totalVariationOn_le_weightedVariation hW hL hLU
  have h1 : TauCeti.totalVariationOn volume U' u = ⊤ := by
    rw [← TauCeti.weightedVariation_zero_weight, ← weightedVariation_eq_tauCeti_weightedVariation
      (ω := fun _ => 1) (W := 0) (fun _ => zero_le_one) contDiff_zero_fun (fun z _ => by simp)
      hL hLU' (hu.locallyIntegrableOn _) huL, htop]
  have h2 := hle u (hu.locallyIntegrableOn _)
  rw [h1, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hm)] at h2
  exact top_le_iff.1 h2

/-- **Federer's criterion, weighted form.** A measurable set `A ⊆ L` of infinite perimeter has
`∫_{∂_* A} ω dℋ¹ = ∞` for every weight `ω` continuous and positive on the compact set `L`. -/
theorem lintegral_measureTheoreticBoundary_eq_top {ω : ℂ → ℝ} {L : Set ℂ} (hL : IsCompact L)
    (hω : ContinuousOn ω L) (hωpos : ∀ z ∈ L, 0 < ω z) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) (htop : weightedVariation (fun _ => 1) (A.indicator fun _ => 1) = ⊤) :
    ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1] = ⊤ := by
  have hP : TauCeti.perimeter volume ⊤ A = ⊤ := by
    rw [TauCeti.perimeter_def, ← weightedVariation_one_eq_totalVariationOn]
    exact htop
  have hH : μH[1] (measureTheoreticBoundary A) = ⊤ := by
    have h := TauCeti.perimeter_le_euclideanHausdorffMeasure_essentialBoundary_inter ⊤
      hA.nullMeasurableSet
    rw [hP, Opens.coe_top, inter_univ, euclideanHausdorffMeasure_finrank_sub_one,
      ← measureTheoreticBoundary_eq_essentialBoundary] at h
    exact top_le_iff.1 h
  have hsub : measureTheoreticBoundary A ⊆ L :=
    (measureTheoreticBoundary_subset_closure A).trans (closure_minimal hAL hL.isClosed)
  obtain ⟨m, hm, hmω⟩ := hL.exists_forall_le' hω hωpos
  have hle : ∀ z, L.indicator (fun _ => ENNReal.ofReal m) z ≤ ENNReal.ofReal (ω z) := by
    intro z
    by_cases hz : z ∈ L
    · rw [indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (hmω z hz)
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine top_le_iff.1 ((le_of_eq ?_).trans (lintegral_mono hle))
  rw [lintegral_indicator_const hL.measurableSet, Measure.restrict_apply hL.measurableSet,
    inter_eq_right.2 hsub, hH, ENNReal.mul_top (ENNReal.ofReal_pos.2 hm).ne']

/-- **(24)** (NOTEBOOK N-20; sets of infinite perimeter by Federer's criterion): for a
measurable set `A` compactly contained in an open set `V` on which the weight `ω ≥ 0` is positive
and `C¹`, `[𝟙_A]^ω_BV = ∫_{∂_* A} ω dℋ¹` in `[0, ∞]`. -/
theorem weightedVariation_indicator_eq_lintegral {ω : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z) {V : Set ℂ}
    (hV : IsOpen V) (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1] := by
  by_cases hper : weightedVariation (fun _ => 1) (A.indicator fun _ => 1) ≠ ⊤
  · exact weightedVariation_indicator_eq_lintegral_of_ne_top hω0 hV hω hωpos hL hLV hA hAL hper
  rw [not_ne_iff] at hper
  obtain ⟨U, hLU, W, hW, hWU⟩ := exists_contDiff_exp_neg_eq hV hω hωpos hL hLV
  rw [weightedVariation_eq_top_of_weightedVariation_one_eq_top hω0 hW hWU hL hLU
      ((locallyIntegrable_const 1).indicator hA) ((support_indicator_subset).trans hAL) hper,
    lintegral_measureTheoreticBoundary_eq_top hL (hω.continuousOn.mono hLV)
      (fun z hz => hωpos z (hLV hz)) hA hAL hper]

end CS
