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

/-- A proper `ℝ`-submodule given as the kernel of a functional with a witness has Haar measure
zero. -/
theorem volume_ker_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (φ : E →ₗ[ℝ] ℂ) {v : E} (hv : φ v ≠ 0) :
    μ (LinearMap.ker φ : Set E) = 0 :=
  Measure.addHaar_submodule μ _ fun h => hv (by
    have : v ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
    exact this)

/-- The tuples with a repeated entry are Lebesgue-null in `ℂⁿ`. -/
theorem volume_setOf_not_injective :
    volume {z : Fin n → ℂ | ¬ Function.Injective z} = 0 := by
  have hsub : {z : Fin n → ℂ | ¬ Function.Injective z} ⊆ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
      (LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j : (Fin n → ℂ) →ₗ[ℝ] ℂ)) :
        Set (Fin n → ℂ)) := by
    intro z hz
    simp only [Function.Injective, not_forall] at hz
    obtain ⟨i, j, hij, hne⟩ := hz
    simp only [mem_iUnion]
    exact ⟨i, j, hne, by simpa [sub_eq_zero] using hij⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  refine volume_ker_eq_zero volume _ (v := Pi.single i 1) ?_
  simp [hij]

/-- The parameters with a repeated eigenvalue are null in the parameter space. -/
theorem volume_setOf_not_injective_paramEig :
    volume {x : ParamSpace n | ¬ Function.Injective (paramEig x)} = 0 := by
  let Pe : ParamSpace n →L[ℝ] (Fin n → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (paramEquiv n).toContinuousLinearMap
  have hsub : {x : ParamSpace n | ¬ Function.Injective (paramEig x)} ⊆ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
      (LinearMap.ker (((LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j : (Fin n → ℂ) →ₗ[ℝ] ℂ)).comp
        (Pe : ParamSpace n →ₗ[ℝ] (Fin n → ℂ))) : Set (ParamSpace n)) := by
    intro x hx
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨i, j, hij, hne⟩ := hx
    simp only [mem_iUnion]
    refine ⟨i, j, hne, ?_⟩
    simpa [Pe, sub_eq_zero] using hij
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  have hv : (((LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j : (Fin n → ℂ) →ₗ[ℝ] ℂ)).comp
        (Pe : ParamSpace n →ₗ[ℝ] (Fin n → ℂ))) (mkParam (Pi.single i 1) 0) = 1 := by
    change (Pi.single i (1 : ℂ) : Fin n → ℂ) i - (Pi.single i (1 : ℂ) : Fin n → ℂ) j = 1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero]
  exact volume_ker_eq_zero volume _ (v := mkParam (Pi.single i 1) 0) (by rw [hv]; exact one_ne_zero)

/-! ## Lipschitz images (iv) -/

/-- The chart is Lipschitz on every closed ball of the parameter space. -/
theorem exists_lipschitzOnWith_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (normalChart U) (closedBall (0 : ParamSpace n) R) :=
  (contDiff_normalChart U (k := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)

theorem euclideanHausdorffMeasure_paramSpace :
    (μHE[n ^ 2 + n] : Measure (ParamSpace n)) = volume := by
  have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ParamSpace n)
  rwa [finrank_paramSpace] at this

/-- The chart maps Lebesgue-null sets to `μHE[n² + n]`-null sets. -/
theorem euclideanHausdorffMeasure_normalChart_image_eq_zero (U : Matrix.unitaryGroup (Fin n) ℂ)
    {s : Set (ParamSpace n)} (hs : volume s = 0) :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (normalChart U '' s) = 0 := by
  have hsub : s ⊆ ⋃ R : ℕ, s ∩ closedBall 0 (R : ℝ) := fun x hx =>
    mem_iUnion.2 ⟨⌈‖x‖⌉₊, hx, by simpa using Nat.le_ceil _⟩
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_iUnion]
  refine measure_iUnion_null fun R => ?_
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_normalChart U (R : ℝ)
  have h1 := (hL.mono (inter_subset_right (s := s))).euclideanHausdorffMeasure_image_le (n ^ 2 + n)
  rw [euclideanHausdorffMeasure_paramSpace, measure_mono_null inter_subset_left hs,
    mul_zero] at h1
  exact nonpos_iff_eq_zero.1 h1

/-- The chart maps closed balls to sets of finite `μHE[n² + n]`-measure. -/
theorem euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top
    (U : Matrix.unitaryGroup (Fin n) ℂ) (R : ℝ) :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (normalChart U '' closedBall 0 R) < ⊤ := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_normalChart U R
  have h1 := hL.euclideanHausdorffMeasure_image_le (n ^ 2 + n)
  rw [euclideanHausdorffMeasure_paramSpace] at h1
  exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    measure_closedBall_lt_top)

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
  intro M hM
  obtain ⟨W, hW, x, -, rfl⟩ := exists_normalChart_eq hF hM.1
  refine mem_biUnion hW ⟨x, fun hinj => hM.2 ?_, rfl⟩
  have hnodup : (toMatrix (normalChart W x)).charpoly.roots.Nodup := by
    rw [roots_charpoly_normalChart]
    exact Fintype.nodup_map_univ_iff_injective.2 hinj
  exact (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
    (IsAlgClosed.splits _)).1 hnodup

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
  rw [normalMatrixVolume, ae_restrict_iff' (isClosed_normalMatrices n).measurableSet, ae_iff]
  refine measure_mono_null (fun M hM => ?_) euclideanHausdorffMeasure_singularNormalMatrices
  exact ⟨(not_imp.1 hM).1, (not_imp.1 hM).2⟩

/-! ## σ-finiteness -/

/-- The normal matrices are covered by countably many chart images of closed balls. -/
theorem normalMatrices_subset_iUnion_closedBall {r : ℝ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : IsFramesCover n r F) :
    normalMatrices n ⊆ ⋃ W ∈ F, ⋃ R : ℕ, normalChart W '' closedBall 0 (R : ℝ) := by
  intro M hM
  obtain ⟨W, hW, x, -, rfl⟩ := exists_normalChart_eq hF hM
  exact mem_biUnion hW (mem_iUnion.2 ⟨⌈‖x‖⌉₊, x, by simpa using Nat.le_ceil _, rfl⟩)

/-- `dM` is σ-finite. -/
theorem sigmaFinite_normalMatrixVolume : SigmaFinite (normalMatrixVolume n) := by
  obtain ⟨r, hr⟩ := exists_isGoodRadius n
  obtain ⟨F, hF⟩ := exists_isFramesCover hr
  refine Measure.sigmaFinite_of_countable (S := insert (normalMatrices n)ᶜ
    (⋃ W ∈ F, range fun R : ℕ => normalChart W '' closedBall 0 (R : ℝ))) ?_ ?_ ?_
  · exact Set.Countable.insert _
      (Set.Countable.biUnion F.countable_toSet fun W _ => Set.countable_range _)
  · intro t ht
    rcases ht with rfl | ht
    · rw [normalMatrixVolume,
        Measure.restrict_apply (isClosed_normalMatrices n).measurableSet.compl,
        Set.compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    · obtain ⟨W, -, R, rfl⟩ := mem_iUnion₂.1 ht
      exact (Measure.restrict_le_self _).trans_lt
        (euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top W (R : ℝ))
  · refine eq_univ_of_forall fun M => ?_
    by_cases hM : M ∈ normalMatrices n
    · obtain ⟨W, hW, hM'⟩ := mem_iUnion₂.1 (normalMatrices_subset_iUnion_closedBall hF hM)
      obtain ⟨R, hR⟩ := mem_iUnion.1 hM'
      exact ⟨_, Or.inr (mem_biUnion hW ⟨R, rfl⟩), hR⟩
    · exact ⟨_, Or.inl rfl, hM⟩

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
  have hemb : MeasurableEmbedding ((patchSet n r).domRestrict (normalChart U)) :=
    ContinuousOn.measurableEmbedding (measurableSet_patchSet n r)
      (contDiff_normalChart U (k := 0)).continuous.continuousOn (injOn_normalChart hr U)
  let f : patchSet n r → ℝ≥0∞ := fun x => G (Multiset.map (paramEig x.val) Finset.univ.val)
  have hf : Measurable f := hG.comp (continuous_paramEig.measurable.comp measurable_subtypeVal)
  have hext := hemb.measurable_extend hf (measurable_const (a := (0 : ℝ≥0∞)))
  convert hext using 1
  funext M
  by_cases hM : M ∈ normalChart U '' patchSet n r
  · obtain ⟨x, hx, rfl⟩ := hM
    rw [Set.indicator_of_mem (show normalChart U x ∈ normalChart U '' patchSet n r from
      ⟨x, hx, rfl⟩)]
    have := hemb.injective.extend_apply f (fun _ => (0 : ℝ≥0∞)) ⟨x, hx⟩
    refine Eq.trans ?_ this.symm
    simp only [f, roots_charpoly_normalChart]
  · rw [Set.indicator_of_notMem hM, Function.extend_apply' _ _ _ (by
      rintro ⟨y, hy⟩
      exact hM ⟨y.val, y.property, hy⟩)]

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
  obtain ⟨r, hr⟩ := exists_isGoodRadius n
  obtain ⟨F, hF⟩ := exists_isFramesCover hr
  have hmeas : Measurable fun M => ⨆ W ∈ F, (normalChart W '' patchSet n r).indicator
      (fun M => G (toMatrix M).charpoly.roots) M := by
    have := Measurable.biSup (F : Set (Matrix.unitaryGroup (Fin n) ℂ)) F.countable_toSet
      (fun W _ => measurable_indicator_roots_normalChart_image hr W hG)
    simpa only [Finset.mem_coe] using this
  refine hmeas.aemeasurable.congr ?_
  have hmem : ∀ᵐ M ∂normalMatrixVolume n, M ∈ normalMatrices n := by
    rw [normalMatrixVolume]
    exact ae_restrict_mem (isClosed_normalMatrices n).measurableSet
  filter_upwards [ae_separable_normalMatrixVolume (n := n), hmem] with M hs hn
  obtain ⟨W₀, hW₀, hM⟩ := mem_iUnion₂.1 (separable_subset_iUnion_normalChart_image hF ⟨hn, hs⟩)
  refine le_antisymm (iSup₂_le fun W _ => Set.indicator_le_self _ _ M) ?_
  exact le_iSup₂_of_le W₀ hW₀ (by rw [Set.indicator_of_mem hM])

end

end CS
