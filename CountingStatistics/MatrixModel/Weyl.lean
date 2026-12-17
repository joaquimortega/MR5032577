/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Cover
import CountingStatistics.Determinantal.Law
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# The patch integral computed twice (module M17, step (ii))

The patch `J = Φ_1(patchSet n r)` (distinct eigenvalues, angles in the good ball).

* By the area formula (Tau Ceti) and the Jacobian of `CS.normDet_fderiv_normalChart`,
  `∫_J G(spec M) dM = κ ∫_{ℂⁿ} G({z_i}) ∏_{i<j} |z_i - z_j|² dA^{⊗n}(z)` with a constant
  `κ ∈ (0, ∞)` (`CS.exists_setLIntegral_patch_eq`).
* By averaging over the unitary group with Haar probability (Tau Ceti), using the invariance of
  `dM` under unitary conjugation, `∫_J G(spec M) dM = q ∫ G(spec M) dM`, where
  `q = haarProb(patchFrames n r) ∈ (0, 1]` (`CS.setLIntegral_patch_eq_haar`).

Blueprint: `blueprint/M17_MatrixModel.md` §4.3 (C3–C5), §4.5.
-/

open MeasureTheory Set Polynomial Metric
open scoped ENNReal NNReal Matrix Real

namespace CS

noncomputable section

variable {n : ℕ}

/-! ## The patch and its frames -/

/-- The patch `J = Φ_1(patchSet n r)` of normal matrices with distinct eigenvalues. -/
def patch (n : ℕ) (r : ℝ) : Set (MatrixSpace n) := normalChart 1 '' patchSet n r

theorem patch_subset_normalMatrices (n : ℕ) (r : ℝ) : patch n r ⊆ normalMatrices n := by
  rintro _ ⟨x, -, rfl⟩
  exact normalChart_mem_normalMatrices 1 x

theorem measurableSet_patch {r : ℝ} (hr : IsGoodRadius n r) : MeasurableSet (patch n r) :=
  measurableSet_normalChart_image hr 1

/-- The frames `U` such that `U diag(λ) Uᴴ ∈ J` (for any distinct `λ`, C3). -/
def patchFrames (n : ℕ) (r : ℝ) : Set (Matrix.unitaryGroup (Fin n) ℂ) :=
  {U | ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    RowMonomial ((star (TauCeti.expStrictUpper a) * U : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)}

/-- **C3.** For distinct `λ`, `U diag(λ) Uᴴ ∈ J ⟺ U ∈ patchFrames n r`. -/
theorem conjMap_diagonal_mem_patch_iff {r : ℝ} {d : Fin n → ℂ}
    (hd : Function.Injective d) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    conjMap U (ofMatrix (Matrix.diagonal d)) ∈ patch n r ↔ U ∈ patchFrames n r := by
  constructor
  · rintro ⟨x, ⟨-, hxa⟩, hx⟩
    refine ⟨paramAngle x, hxa, ?_⟩
    have hmat := congrArg toMatrix hx
    rw [toMatrix_normalChart, toMatrix_conjMap, toMatrix_ofMatrix] at hmat
    simp only [one_mul] at hmat
    have hW := star_mul_conj_eq U (TauCeti.expStrictUpper (paramAngle x)) d (paramEig x) hmat.symm
    exact rowMonomial_of_isDiag_conj_diagonal _ hd (by rw [hW]; exact Matrix.isDiag_diagonal _)
  · rintro ⟨a, ha, hrow⟩
    set W : Matrix.unitaryGroup (Fin n) ℂ := star (TauCeti.expStrictUpper a) * U with hWdef
    have hX := isDiag_conj_diagonal_of_rowMonomial W hrow d
    set X := (W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin n) (Fin n) ℂ) with hXdef
    have hXd : X = Matrix.diagonal X.diag := (Matrix.IsDiag.diagonal_diag hX).symm
    have hroots : Multiset.map X.diag Finset.univ.val = Multiset.map d Finset.univ.val := by
      rw [← roots_charpoly_conj_diagonal W d, ← hXdef, hXd]
      have := roots_charpoly_conj_diagonal 1 X.diag
      simpa using this.symm
    have hμ : Function.Injective X.diag := by
      refine Fintype.nodup_map_univ_iff_injective.1 ?_
      rw [hroots]
      exact Fintype.nodup_map_univ_iff_injective.2 hd
    have hU : U = TauCeti.expStrictUpper a * W := by
      rw [hWdef, ← mul_assoc, Unitary.mul_star_self, one_mul]
    refine ⟨mkParam X.diag a, ⟨hμ, by simpa using ha⟩, ?_⟩
    apply toMatrix_injective
    rw [toMatrix_normalChart, toMatrix_conjMap, toMatrix_ofMatrix]
    simp only [paramEig_mkParam, paramAngle_mkParam, one_mul]
    rw [← hXd]
    conv_rhs => rw [hU]
    simp only [hXdef, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- **C4.** For `M ∈ N` with distinct eigenvalues the Haar mass of the frames conjugating `M` into
`J` is `q = haarProb(patchFrames n r)`. -/
theorem haarProb_setOf_conjMap_mem_patch {r : ℝ} {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) (hsep : (toMatrix M).charpoly.Separable) :
    TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) {U | conjMap U M ∈ patch n r} =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) := by
  obtain ⟨V, d, hV⟩ := exists_toMatrix_eq_conj_diagonal hM
  have hd : Function.Injective d := by
    refine Fintype.nodup_map_univ_iff_injective.1 ?_
    rw [← roots_charpoly_conj_diagonal V d, ← hV]
    exact Polynomial.nodup_roots hsep
  have hMeq : M = conjMap V (ofMatrix (Matrix.diagonal d)) := by
    apply toMatrix_injective
    rw [hV, toMatrix_conjMap, toMatrix_ofMatrix]
  have hset : {U | conjMap U M ∈ patch n r} = (fun U => U * V) ⁻¹' patchFrames n r := by
    ext U
    simp only [Set.mem_ofPred_eq, mem_preimage]
    rw [hMeq, ← conjMap_mul]
    exact conjMap_diagonal_mem_patch_iff hd (U * V)
  rw [hset]
  exact measure_preimage_mul_right _ V _

/-- **C5.** `q > 0`: `patchFrames n r` contains the open neighbourhood `O` of `1`. -/
theorem haarProb_patchFrames_pos {r : ℝ} (hr : IsGoodRadius n r) :
    0 < TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) := by
  obtain ⟨O, hO, h1, hOp⟩ := hr.nhds_one
  have hsub : O ⊆ patchFrames n r := fun U hU => by
    obtain ⟨a, ha, hd⟩ := hOp U hU
    refine ⟨a, ha, fun k i i' hi hi' => ?_⟩
    have e1 : k = i := by
      by_contra h
      exact hi (hd h)
    have e2 : k = i' := by
      by_contra h
      exact hi' (hd h)
    exact e1.symm.trans e2
  exact (hO.measure_pos _ ⟨1, h1⟩).trans_le (measure_mono hsub)

/-! ## The patch integral by Haar averaging -/

/-- **(ii), Haar side.** `∫_J G(spec M) dM = q ∫ G(spec M) dM`. -/
theorem setLIntegral_patch_eq_haar {r : ℝ} (hr : IsGoodRadius n r) {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    ∫⁻ M in patch n r, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) *
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n := by
  set μ := normalMatrixVolume n with hμ
  set ν := TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
  set q := ν (patchFrames n r) with hq
  let f : MatrixSpace n → ℝ≥0∞ := (patch n r).indicator fun M => G (toMatrix M).charpoly.roots
  have hf : AEMeasurable f μ :=
    (aemeasurable_charpoly_roots hG).indicator (measurableSet_patch hr)
  have h1 := lintegral_eq_lintegral_lintegral_of_measurePreserving (μ := μ) (ν := ν)
    (T := fun p : MatrixSpace n × Matrix.unitaryGroup (Fin n) ℂ => conjMap p.2 p.1)
    measurable_conjMap_prod.aemeasurable (ae_of_all _ fun U => measurePreserving_conjMap U) hf
  have h2 : ∀ M, ∫⁻ U, f (conjMap U M) ∂ν =
      G (toMatrix M).charpoly.roots * ν {U | conjMap U M ∈ patch n r} := fun M => by
    have hc : Measurable fun U : Matrix.unitaryGroup (Fin n) ℂ => conjMap U M :=
      (continuous_conjMap_prod.comp (continuous_const.prodMk continuous_id)).measurable
    have : (fun U => f (conjMap U M)) = {U | conjMap U M ∈ patch n r}.indicator
        fun _ => G (toMatrix M).charpoly.roots := by
      funext U
      by_cases hU : conjMap U M ∈ patch n r
      · simp only [f, indicator_of_mem hU, indicator_of_mem (show U ∈ {U | conjMap U M ∈ patch n r}
          from hU), charpoly_conjMap]
      · simp only [f, indicator_of_notMem hU, indicator_of_notMem (show U ∉
          {U | conjMap U M ∈ patch n r} from hU)]
    rw [this]
    exact lintegral_indicator_const ((measurableSet_patch hr).preimage hc) _
  have hae : ∀ᵐ M ∂μ, ∫⁻ U, f (conjMap U M) ∂ν = G (toMatrix M).charpoly.roots * q := by
    have hmem : ∀ᵐ M ∂μ, M ∈ normalMatrices n := by
      rw [hμ, normalMatrixVolume]
      exact ae_restrict_mem (isClosed_normalMatrices n).measurableSet
    filter_upwards [ae_separable_normalMatrixVolume (n := n), hmem] with M hs hn
    rw [h2 M, hq, haarProb_setOf_conjMap_mem_patch hn hs]
  rw [lintegral_indicator (measurableSet_patch hr)] at h1
  rw [h1, lintegral_congr_ae hae, lintegral_mul_const' _ _ (measure_ne_top _ _), mul_comm]

/-! ## The patch integral by the area formula -/

/-- **(ii), area side.** The area formula on the patch, with the Jacobian of
`CS.normDet_fderiv_normalChart`. -/
theorem setLIntegral_patch_eq_area {r : ℝ} (hr : IsGoodRadius n r)
    (g : MatrixSpace n → ℝ≥0∞) :
    ∫⁻ M in patch n r, g M ∂normalMatrixVolume n =
      ∫⁻ x in patchSet n r,
        ENNReal.ofReal (2 ^ n.choose 2 *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
              |(TauCeti.spectralAngularFDeriv (paramAngle x)).det|) * g (normalChart 1 x) := by
  have h1 : (normalMatrixVolume n).restrict (patch n r) =
      (μHE[Module.finrank ℝ (ParamSpace n)] : Measure (MatrixSpace n)).restrict (patch n r) := by
    rw [normalMatrixVolume, Measure.restrict_restrict (measurableSet_patch hr),
      Set.inter_eq_left.2 (patch_subset_normalMatrices n r), finrank_paramSpace]
  rw [h1]
  have h2 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul (U := ParamSpace n)
    (f := normalChart 1) (measurableSet_patchSet n r)
    (fun x _ => ((contDiff_normalChart 1 (k := 1)).differentiable one_ne_zero) x)
    (fun x hx => injective_fderiv_normalChart 1 hx.1 (hr.angular_det_ne_zero _ hx.2))
    (injOn_normalChart_one hr) g
  rw [patch, h2]
  exact setLIntegral_congr_fun (measurableSet_patchSet n r) fun x _ => by
    rw [normDet_fderiv_normalChart 1 x]

/-- The coordinate equivalence maps the volume of the parameter space to a positive finite
multiple of the product of the volumes of `ℂⁿ` and of the angles. -/
theorem exists_map_paramEquiv_volume (n : ℕ) :
    ∃ c₀ : ℝ≥0∞, c₀ ∈ Ioo 0 ⊤ ∧ (volume : Measure (ParamSpace n)).map (paramEquiv n) =
      c₀ • (volume : Measure (Fin n → ℂ)).prod
        (volume : Measure (TauCeti.FinStrictUpper n → ℂ)) := by
  have : ((volume : Measure (ParamSpace n)).map (paramEquiv n)).IsAddHaarMeasure :=
    (paramEquiv n).isAddHaarMeasure_map volume
  have : ((volume : Measure (Fin n → ℂ)).prod
      (volume : Measure (TauCeti.FinStrictUpper n → ℂ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨Measure.addHaarScalarFactor ((volume : Measure (ParamSpace n)).map (paramEquiv n))
      ((volume : Measure (Fin n → ℂ)).prod (volume : Measure (TauCeti.FinStrictUpper n → ℂ))),
    ⟨ENNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _),
      ENNReal.coe_lt_top⟩,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

/-- `k = ∫_B |det A_a| da ∈ (0, ∞)`. -/
theorem lintegral_angularJacobian_mem_Ioo {r : ℝ} (hr : IsGoodRadius n r) :
    ∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
      ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det| ∈ Ioo 0 ⊤ := by
  let j : (TauCeti.FinStrictUpper n → ℂ) → ℝ := fun a => |(TauCeti.spectralAngularFDeriv a).det|
  have hj : Continuous j := TauCeti.continuous_abs_det_spectralAngularFDeriv
  have hj₀ : 0 < j 0 := by
    simp [j, TauCeti.spectralAngularFDeriv_zero, ContinuousLinearMap.det_id]
  have hball : (0 : TauCeti.FinStrictUpper n → ℂ) ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r :=
    mem_ball_self hr.pos
  let s := ball (0 : TauCeti.FinStrictUpper n → ℂ) r ∩ {a | 0 < j a}
  have hs : IsOpen s := isOpen_ball.inter (isOpen_lt continuous_const hj)
  have hspos : 0 < volume s := hs.measure_pos volume ⟨0, hball, hj₀⟩
  refine ⟨?_, ?_⟩
  · rw [setLIntegral_pos_iff hj.measurable.ennreal_ofReal]
    exact hspos.trans_le (measure_mono fun a ha => ⟨(ENNReal.ofReal_pos.mpr ha.2).ne', ha.1⟩)
  · have hi : IntegrableOn j (ball 0 r) volume :=
      (hj.continuousOn.integrableOn_compact (isCompact_closedBall
        (0 : TauCeti.FinStrictUpper n → ℂ) r)).mono_set ball_subset_closedBall
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => abs_nonneg _)).mp
      hi.hasFiniteIntegral

/-- The Vandermonde weight vanishes at tuples with a repeated entry. -/
theorem prod_norm_sub_sq_eq_zero {z : Fin n → ℂ} (hz : ¬ Function.Injective z) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2 = 0 := by
  simp only [Function.Injective, not_forall] at hz
  obtain ⟨i, j, hij, hne⟩ := hz
  rcases lt_or_gt_of_ne hne with h | h
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 h)
      (by rw [← hij]; simp))
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_Ioi.2 h)
      (by rw [hij]; simp))

/-- A function of the parameters vanishing where the eigenvalues repeat has the same integral on
the patch and on the whole angular slab. -/
theorem setLIntegral_patchSet_eq_angle (r : ℝ) {F : ParamSpace n → ℝ≥0∞}
    (hF : ∀ x, ¬ Function.Injective (paramEig x) → F x = 0) :
    ∫⁻ x in patchSet n r, F x = ∫⁻ x in paramAngle ⁻¹' ball 0 r, F x := by
  have hT : MeasurableSet (paramAngle ⁻¹' ball (0 : TauCeti.FinStrictUpper n → ℂ) r) :=
    (isOpen_ball.preimage continuous_paramAngle).measurableSet
  rw [← lintegral_indicator (measurableSet_patchSet n r), ← lintegral_indicator hT]
  congr 1
  funext x
  by_cases h1 : x ∈ patchSet n r
  · rw [indicator_of_mem h1, indicator_of_mem
      (show x ∈ paramAngle ⁻¹' ball (0 : TauCeti.FinStrictUpper n → ℂ) r from h1.2)]
  · by_cases h2 : x ∈ paramAngle ⁻¹' ball (0 : TauCeti.FinStrictUpper n → ℂ) r
    · rw [indicator_of_notMem h1, indicator_of_mem h2]
      exact (hF x fun hinj => h1 ⟨hinj, h2⟩).symm
    · rw [indicator_of_notMem h1, indicator_of_notMem h2]

/-- Transport of the integral over an angular slab to the product of the coordinate spaces. -/
theorem setLIntegral_preimage_paramAngle {c₀ : ℝ≥0∞}
    (hc₀ : (volume : Measure (ParamSpace n)).map (paramEquiv n) =
      c₀ • (volume : Measure (Fin n → ℂ)).prod (volume : Measure (TauCeti.FinStrictUpper n → ℂ)))
    {B : Set (TauCeti.FinStrictUpper n → ℂ)} (hB : MeasurableSet B)
    {Φ : (Fin n → ℂ) × (TauCeti.FinStrictUpper n → ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x in paramAngle ⁻¹' B, Φ (paramEig x, paramAngle x) =
      c₀ * ∫⁻ p in (univ : Set (Fin n → ℂ)) ×ˢ B, Φ p ∂((volume : Measure (Fin n → ℂ)).prod
        (volume : Measure (TauCeti.FinStrictUpper n → ℂ))) := by
  have hS : MeasurableSet ((univ : Set (Fin n → ℂ)) ×ˢ B) := MeasurableSet.univ.prod hB
  have hT : paramAngle ⁻¹' B = paramEquiv n ⁻¹' ((univ : Set (Fin n → ℂ)) ×ˢ B) := by
    ext x
    simp [paramEquiv_apply]
  have h := setLIntegral_map hS hΦ (paramEquiv n).continuous.measurable (μ := volume)
  rw [hc₀, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← hT] at h
  exact h.symm

/-- The integral over the patch of the parameter space factorises (Tonelli), and the
non-injective `λ` are null. -/
theorem lintegral_patchSet_eq {r : ℝ} {c₀ : ℝ≥0∞}
    (hc₀ : (volume : Measure (ParamSpace n)).map (paramEquiv n) =
      c₀ • (volume : Measure (Fin n → ℂ)).prod (volume : Measure (TauCeti.FinStrictUpper n → ℂ)))
    {h : (Fin n → ℂ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in patchSet n r,
        ENNReal.ofReal (2 ^ n.choose 2 *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
              |(TauCeti.spectralAngularFDeriv (paramAngle x)).det|) * h (paramEig x) =
      c₀ * 2 ^ n.choose 2 * (∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
          ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det|) *
        ∫⁻ z, ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2) * h z := by
  have hΔ : Measurable fun z : Fin n → ℂ => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2 := by
    fun_prop
  have hdet : Measurable fun a : TauCeti.FinStrictUpper n → ℂ =>
      ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det| :=
    TauCeti.continuous_abs_det_spectralAngularFDeriv.measurable.ennreal_ofReal
  let f : (Fin n → ℂ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2) * h z
  let g : (TauCeti.FinStrictUpper n → ℂ) → ℝ≥0∞ := fun a =>
    2 ^ n.choose 2 * ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det|
  have hf : Measurable f := hΔ.ennreal_ofReal.mul hh
  have hg : Measurable g := hdet.const_mul _
  rw [setLIntegral_patchSet_eq_angle r fun x hx => by
    rw [prod_norm_sub_sq_eq_zero hx]; simp]
  have hF : ∀ x : ParamSpace n, ENNReal.ofReal (2 ^ n.choose 2 *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
        |(TauCeti.spectralAngularFDeriv (paramAngle x)).det|) * h (paramEig x) =
      (fun p : (Fin n → ℂ) × (TauCeti.FinStrictUpper n → ℂ) => f p.1 * g p.2)
        (paramEig x, paramAngle x) := fun x => by
    simp only [f, g]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    ring
  have key := setLIntegral_preimage_paramAngle
    (Φ := fun p : (Fin n → ℂ) × (TauCeti.FinStrictUpper n → ℂ) => f p.1 * g p.2) hc₀
    (B := ball (0 : TauCeti.FinStrictUpper n → ℂ) r) isOpen_ball.measurableSet
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  rw [setLIntegral_congr_fun ((isOpen_ball.preimage continuous_paramAngle).measurableSet)
    (fun x _ => hF x), key, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable, lintegral_const_mul _ hdet]
  ring

/-- `volume = π^n dA^{⊗n}` on `ℂⁿ`. -/
theorem volume_pi_eq_smul_pi_dA (n : ℕ) :
    (volume : Measure (Fin n → ℂ)) = ENNReal.ofReal π ^ n • Measure.pi fun _ : Fin n => dA := by
  have hπ0 : ENNReal.ofReal π ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hv : (volume : Measure ℂ) = ENNReal.ofReal π • dA := by
    rw [dA, smul_smul, ENNReal.mul_inv_cancel hπ0 ENNReal.ofReal_ne_top, one_smul]
  rw [volume_pi]
  refine Measure.pi_eq fun t _ => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  simp_rw [hv, smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **(ii), area side, assembled.** There is `κ ∈ (0, ∞)` such that
`∫_J G(spec M) dM = κ ∫ G({z_i}) ∏_{i<j} |z_j - z_i|² dA^{⊗n}(z)` for all `G`. -/
theorem exists_setLIntegral_patch_eq {r : ℝ} (hr : IsGoodRadius n r) :
    ∃ κ : ℝ≥0∞, κ ∈ Ioo 0 ⊤ ∧ ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M in patch n r, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          κ * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA) := by
  obtain ⟨c₀, hc₀, hmap⟩ := exists_map_paramEquiv_volume n
  have hk := lintegral_angularJacobian_mem_Ioo hr
  set k := ∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det|
  have h2 : (2 : ℝ≥0∞) ^ n.choose 2 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hπ : ENNReal.ofReal π ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  refine ⟨c₀ * 2 ^ n.choose 2 * k * ENNReal.ofReal π ^ n,
    ⟨ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos hc₀.1.ne' h2).ne' hk.1.ne').ne' hπ,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hc₀.2
        (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)) hk.2)
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩, fun G hG => ?_⟩
  rw [setLIntegral_patch_eq_area hr]
  simp_rw [roots_charpoly_normalChart]
  rw [lintegral_patchSet_eq hmap hG, volume_pi_eq_smul_pi_dA, lintegral_smul_measure, smul_eq_mul,
    mul_assoc (c₀ * 2 ^ n.choose 2 * k)]
  congr 2
  refine lintegral_congr fun z => ?_
  rw [mul_comm,
    ENNReal.ofReal_prod_of_nonneg fun i _ => Finset.prod_nonneg fun j _ => by positivity]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end

end CS
