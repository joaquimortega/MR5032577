/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Jacobian
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# The singular normal matrices are null; σ-finiteness and measurability (module M17)

Through the finite frame cover (`CS.IsFramesCover`) every normal matrix is `Φ_W(λ, a)` with
`a` in a fixed bounded ball.  The chart is `C¹`, hence Lipschitz on bounded sets, so it maps
Lebesgue-null sets of the `(n² + n)`-dimensional parameter space to `μHE[n² + n]`-null sets
(step (iv)), and bounded sets to sets of finite measure (σ-finiteness).  On each image of the
patch the chart is a measurable embedding, which gives the a.e.-measurability of functions of the
eigenvalue multiset.

Blueprint: `blueprint/M17_MatrixModel.md` §4.7, §4.8.
-/

open MeasureTheory Set Polynomial Metric
open scoped ENNReal NNReal Matrix

namespace CS

noncomputable section

variable {n : ℕ}

/-! ## Invariance under unitary conjugation (F1) -/

theorem measurable_conjMap_prod :
    Measurable fun p : MatrixSpace n × Matrix.unitaryGroup (Fin n) ℂ => conjMap p.2 p.1 :=
  continuous_conjMap_prod.measurable

/-- **F1.** Unitary conjugation preserves `dM`. -/
theorem measurePreserving_conjMap (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (conjMap U) (normalMatrixVolume n) (normalMatrixVolume n) := by
  have h := (conjIsometryEquiv U).measurePreserving_euclideanHausdorffMeasure (n ^ 2 + n)
  have hpre : conjMap U ⁻¹' normalMatrices n = normalMatrices n :=
    Set.ext fun M => conjMap_mem_normalMatrices_iff U
  have := h.restrict_preimage (isClosed_normalMatrices n).measurableSet
  rwa [show ⇑(conjIsometryEquiv U) = conjMap U from rfl, hpre] at this

/-! ## Null sets of the parameter space -/

/-- The tuples with a repeated entry are Lebesgue-null in `ℂⁿ`. -/
theorem volume_setOf_not_injective :
    volume {z : Fin n → ℂ | ¬ Function.Injective z} = 0 := by
  sorry

/-- The parameters with a repeated eigenvalue are null in the parameter space. -/
theorem volume_setOf_not_injective_paramEig :
    volume {x : ParamSpace n | ¬ Function.Injective (paramEig x)} = 0 := by
  sorry

/-! ## Lipschitz images (iv) -/

/-- The chart is Lipschitz on every closed ball of the parameter space. -/
theorem exists_lipschitzOnWith_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (normalChart U) (closedBall (0 : ParamSpace n) R) :=
  (contDiff_normalChart U (k := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)

/-- The chart maps Lebesgue-null sets to `μHE[n² + n]`-null sets. -/
theorem euclideanHausdorffMeasure_normalChart_image_eq_zero (U : Matrix.unitaryGroup (Fin n) ℂ)
    {s : Set (ParamSpace n)} (hs : volume s = 0) :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (normalChart U '' s) = 0 := by
  sorry

/-- The chart maps closed balls to sets of finite `μHE[n² + n]`-measure. -/
theorem euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top
    (U : Matrix.unitaryGroup (Fin n) ℂ) (R : ℝ) :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (normalChart U '' closedBall 0 R) < ⊤ := by
  sorry

/-! ## The singular normal matrices (iv) -/

/-- The normal matrices with a repeated eigenvalue. -/
def singularNormalMatrices (n : ℕ) : Set (MatrixSpace n) :=
  {M | M ∈ normalMatrices n ∧ ¬ (toMatrix M).charpoly.Separable}

theorem mem_singularNormalMatrices {M : MatrixSpace n} :
    M ∈ singularNormalMatrices n ↔
      M ∈ normalMatrices n ∧ ¬ (toMatrix M).charpoly.Separable := Iff.rfl

/-- Every singular normal matrix is the image under a chart of the cover of a parameter with a
repeated eigenvalue. -/
theorem singularNormalMatrices_subset {r : ℝ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : IsFramesCover n r F) :
    singularNormalMatrices n ⊆
      ⋃ W ∈ F, normalChart W '' {x | ¬ Function.Injective (paramEig x)} := by
  sorry

/-- **(iv)** The normal matrices with a repeated eigenvalue are `μHE[n² + n]`-null. -/
theorem euclideanHausdorffMeasure_singularNormalMatrices :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (singularNormalMatrices n) = 0 := by
  obtain ⟨r, hr⟩ := exists_isGoodRadius n
  obtain ⟨F, hF⟩ := exists_isFramesCover hr
  refine measure_mono_null (singularNormalMatrices_subset hF) ?_
  exact (measure_biUnion_null_iff F.countable_toSet).2 fun W _ =>
    euclideanHausdorffMeasure_normalChart_image_eq_zero W volume_setOf_not_injective_paramEig

/-- `dM`-almost every matrix has distinct eigenvalues. -/
theorem ae_separable_normalMatrixVolume :
    ∀ᵐ M ∂normalMatrixVolume n, (toMatrix M).charpoly.Separable := by
  sorry

/-! ## σ-finiteness -/

/-- The normal matrices are covered by countably many chart images of closed balls. -/
theorem normalMatrices_subset_iUnion_closedBall {r : ℝ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : IsFramesCover n r F) :
    normalMatrices n ⊆ ⋃ W ∈ F, ⋃ R : ℕ, normalChart W '' closedBall 0 (R : ℝ) := by
  sorry

/-- `dM` is σ-finite. -/
theorem sigmaFinite_normalMatrixVolume : SigmaFinite (normalMatrixVolume n) := by
  sorry

instance : SigmaFinite (normalMatrixVolume n) := sigmaFinite_normalMatrixVolume

/-! ## Measurability of functions of the eigenvalues -/

/-- The image of the patch under a chart is Borel (Lusin–Souslin). -/
theorem measurableSet_normalChart_image {r : ℝ} (hr : IsGoodRadius n r)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : MeasurableSet (normalChart U '' patchSet n r) := by
  exact (measurableSet_patchSet n r).image_of_continuousOn_injOn
    (contDiff_normalChart U (k := 0)).continuous.continuousOn (injOn_normalChart hr U)

/-- On the image of the patch, `M ↦ G(spec M)` is measurable: it is
`Function.extend (patchSet.restrict Φ_U) (G ∘ ms ∘ paramEig) 0`. -/
theorem measurable_indicator_roots_normalChart_image {r : ℝ} (hr : IsGoodRadius n r)
    (U : Matrix.unitaryGroup (Fin n) ℂ) {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    Measurable ((normalChart U '' patchSet n r).indicator
      fun M => G (toMatrix M).charpoly.roots) := by
  sorry

/-- The separable normal matrices are covered by the chart images of the patch. -/
theorem separable_subset_iUnion_normalChart_image {r : ℝ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : IsFramesCover n r F) :
    {M | M ∈ normalMatrices n ∧ (toMatrix M).charpoly.Separable} ⊆
      ⋃ W ∈ F, normalChart W '' patchSet n r := by
  intro M hM
  obtain ⟨W, hW, x, hx, rfl⟩ := exists_normalChart_eq_of_separable hF hM.1 hM.2
  exact mem_biUnion hW (mem_image_of_mem _ hx)

/-- **Functions of the eigenvalue multiset are `dM`-a.e.-measurable.** -/
theorem aemeasurable_charpoly_roots {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    AEMeasurable (fun M => G (toMatrix M).charpoly.roots) (normalMatrixVolume n) := by
  sorry

end

end CS
