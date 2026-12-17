/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Normalization
import CountingStatistics.OrthoPolys

/-!
# The random normal matrix model (1) and its eigenvalue law (3) (module M17)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 2, displays (1)–(3).

The project starts from the eigenvalue law (3) (`CS.eigenvalueLaw`).  This file states that (3)
is the law of the eigenvalues of the random normal matrix model (1):

  `d𝒫_n(M) = 𝒵_n⁻¹ e^{-n Tr Q(M)} dM` on the normal `n × n` matrices,

where `dM` is the Riemannian volume of the manifold of normal matrices for the metric induced by
`ℂ^{n²}`, and `Tr Q(M)` is the sum of `Q` over the eigenvalues of `M`.

## The model

* `ℂ^{n×n}` is `CS.MatrixSpace n = EuclideanSpace ℂ (Fin n × Fin n)`: the norm is the Frobenius
  norm and the real inner product `Re tr (X Yᴴ)` is the standard metric of `ℂ^{n²} = ℝ^{2n²}`.
  `CS.toMatrix` reads a point as a matrix.
* `CS.normalMatrices n`: the `M` with `M Mᴴ = Mᴴ M`.
* `dM = CS.normalMatrixVolume n`: the `(n² + n)`-dimensional Euclidean Hausdorff measure
  `μHE[n² + n]` of `ℂ^{n²}` restricted to the normal matrices.  The normal matrices with distinct
  eigenvalues form an embedded submanifold of real dimension `n² + n`, whose Riemannian volume for
  the induced metric is `μHE[n² + n]` restricted to it (Tau Ceti,
  `TauCeti.map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_inner_mfderiv`); the
  normal matrices with a repeated eigenvalue are `μHE[n² + n]`-null.  See
  `blueprint/M17_MatrixModel.md` §1.3, §4.6, §4.7 for this faithfulness argument; in
  coordinates `dM = normDet(DΦ) dλ da` (`CS.setLIntegral_patch_eq_area`).
* `Tr Q(M) = CS.traceQ Q M`: the sum of `Q` over the roots of the characteristic polynomial,
  counted with multiplicity.
* `𝒫_n = CS.matrixModel Q n = 𝒵_n⁻¹ • dM.withDensity e^{-n Tr Q}`, `𝒵_n = CS.matrixModelZ Q n`.

## Main statements

* `CS.normalMatrixVolume_eq_restrict_separable`: the normal matrices with a repeated eigenvalue
  are null for `dM`.
* `CS.exists_lintegral_normalMatrixVolume_eq`: the Weyl integration formula for normal matrices,
  `∫_N G(spec M) dM = c_n ∫_{ℂⁿ} G({z_i}) ∏_{i<j} |z_i - z_j|² dA^{⊗n}(z)` for every function `G`
  of the eigenvalue multiset, with a constant `c_n ∈ (0, ∞)`.
* `CS.lintegral_charpoly_roots_matrixModel`: the eigenvalue point process of `𝒫_n` is that of
  `eigenvalueLaw Q n`.
* `CS.matrixModelZ_pos`, `CS.matrixModelZ_lt_top`, `CS.isProbabilityMeasure_matrixModel`:
  `0 < 𝒵_n < ∞` under the growth condition (2).
* `CS.numberVariance_eq_evariance_eigenvalueCount`: `numberVariance Q n A`, defined from (3), is
  the variance of the number of eigenvalues in `A` of a random matrix with law (1).
* `CS.lintegral_comp_enumeration_matrixModel`: the same law identity for permutation-invariant
  `F : ℂⁿ → [0, ∞]` evaluated at any enumeration of the eigenvalues.

The proofs of the statements are assembled here from the helpers of
`CountingStatistics/MatrixModel/*.lean`.

Blueprint: `blueprint/M17_MatrixModel.md`.
-/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal Matrix

namespace CS

noncomputable section

/-! The definitions (`CS.MatrixSpace`, …, `CS.eigenvalueCount`) are in
`CountingStatistics/MatrixModel/Basic.lean`. -/

/-! ## Main statements -/

/-- **The singular normal matrices are null.**  The normal matrices with a repeated eigenvalue
(non-separable characteristic polynomial) are `μHE[n² + n]`-null, so `dM` is the
`(n² + n)`-dimensional Hausdorff measure of the manifold of normal matrices with distinct
eigenvalues, i.e. its Riemannian volume for the metric induced by `ℂ^{n²}`
(`blueprint/M17_MatrixModel.md` §1.3, step (iv)). -/
theorem normalMatrixVolume_eq_restrict_separable (n : ℕ) :
    normalMatrixVolume n = (μHE[n ^ 2 + n] : Measure (MatrixSpace n)).restrict
      {M | M ∈ normalMatrices n ∧ (toMatrix M).charpoly.Separable} := by
  have hnull : (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (normalMatrices n \
      {M | M ∈ normalMatrices n ∧ (toMatrix M).charpoly.Separable}) = 0 :=
    measure_mono_null (t := singularNormalMatrices n)
      (fun M hM => mem_singularNormalMatrices.2 ⟨hM.1, fun h => hM.2 ⟨hM.1, h⟩⟩)
      euclideanHausdorffMeasure_singularNormalMatrices
  have hsub : {M | M ∈ normalMatrices n ∧ (toMatrix M).charpoly.Separable} ⊆ normalMatrices n :=
    fun M hM => hM.1
  rw [normalMatrixVolume]
  exact Measure.restrict_congr_set
    (ae_eq_set.2 ⟨hnull, by rw [Set.sdiff_eq_empty.2 hsub, measure_empty]⟩)

/-- **Weyl integration formula for normal matrices.**  There is a constant `c_n ∈ (0, ∞)` such
that for every function `G` of the multiset of eigenvalues that is measurable on `ℂⁿ / S_n`
(i.e. `z ↦ G({z_1, …, z_n})` is measurable),

  `∫_N G(spec M) dM = c_n ∫_{ℂⁿ} G({z_1, …, z_n}) ∏_{i<j} |z_i - z_j|² dA(z_1) ⋯ dA(z_n)`.

This is the computation behind "the eigenvalues are distributed as (3)" (paper, p. 2, quoting
Chau–Zaboronsky [20]). -/
theorem exists_lintegral_normalMatrixVolume_eq (n : ℕ) :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          c * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA) := by
  obtain ⟨r, hr⟩ := exists_isGoodRadius n
  obtain ⟨κ, hκ, hpatch⟩ := exists_setLIntegral_patch_eq hr
  have hq := haarProb_patchFrames_pos hr
  have hqt : TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) ≠ ⊤ :=
    measure_ne_top _ _
  refine ⟨(TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r))⁻¹ * κ,
    ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hqt) hκ.1.ne',
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hq) hκ.2⟩, fun G hG => ?_⟩
  rw [mul_assoc, ← hpatch G hG, setLIntegral_patch_eq_haar hr hG, ← mul_assoc,
    ENNReal.inv_mul_cancel hq.ne' hqt, one_mul]

/-- **The eigenvalues of the random normal matrix model (1) are distributed as (3)** (paper,
p. 2).  For every function `G` of the multiset of eigenvalues that is measurable on `ℂⁿ / S_n`,
the expectation of `G(spec M)` under `𝒫_n` equals that of `G({z_1, …, z_n})` under
`eigenvalueLaw Q n`.  Equivalently, for every measurable `F : ℂⁿ → [0, ∞]` invariant under
permutations of the coordinates, `𝔼_{𝒫_n} F(λ(M)) = ∫ F d(eigenvalueLaw Q n)` for any
enumeration `λ(M)` of the eigenvalues (take `G({z_i}) = F(z)`).  No growth condition is needed:
if `𝒵_n = ∞` both measures are zero. -/
theorem lintegral_charpoly_roots_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    (G : Multiset ℂ → ℝ≥0∞)
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    ∫⁻ M, G (toMatrix M).charpoly.roots ∂matrixModel Q n =
      ∫⁻ z, G (Multiset.map z Finset.univ.val) ∂eigenvalueLaw Q n := by
  obtain ⟨c, hc, hW⟩ := exists_lintegral_normalMatrixVolume_eq n
  have hZ := matrixModelZ_eq_mul hQ hW
  have hw := measurable_exp_traceQ_multiset hQ n
  have hwm : AEMeasurable (fun M => ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M)))))
      (normalMatrixVolume n) :=
    aemeasurable_charpoly_roots (G := fun s => ENNReal.ofReal (Real.exp (-(n * (s.map Q).sum)))) hw
  have hGm := aemeasurable_charpoly_roots hG
  have hprod := hW (fun s => ENNReal.ofReal (Real.exp (-(n * (s.map Q).sum))) * G s) (hw.mul hG)
  rw [matrixModel, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hwm hGm,
    eigenvalueLaw, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_jointDensity hQ n).ennreal_ofReal hG]
  simp only [Pi.mul_apply, traceQ] at hprod ⊢
  have hcc : ∀ a x : ℝ≥0∞, c⁻¹ * a * (c * x) = a * x := fun a x => by
    rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hc.1.ne' hc.2.ne, one_mul]
  rw [hprod, hZ, smul_eq_mul, smul_eq_mul, ENNReal.mul_inv (Or.inl hc.1.ne') (Or.inl hc.2.ne),
    hcc]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [ofReal_jointDensity_eq]
  ring

/-- The normalising constant of (1) is positive. -/
theorem matrixModelZ_pos {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) : 0 < matrixModelZ Q n := by
  obtain ⟨c, hc, hW⟩ := exists_lintegral_normalMatrixVolume_eq n
  rw [matrixModelZ_eq_mul hQ hW]
  exact ENNReal.mul_pos hc.1.ne' (lintegral_jointDensity_pos hQ n).ne'

/-- Under the growth condition (2), `liminf Q(z) / log |z|² > 1` (paper, p. 2), the normalising
constant of (1) is finite. -/
theorem matrixModelZ_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : matrixModelZ Q n < ⊤ := by
  obtain ⟨c, hc, hW⟩ := exists_lintegral_normalMatrixVolume_eq n
  rw [matrixModelZ_eq_mul hQ.measurable hW]
  exact ENNReal.mul_lt_top hc.2 (lintegral_jointDensity_pos_lt_top hQ hgrowth n).2

/-- Under the growth condition (2), (1) is a probability measure. -/
theorem isProbabilityMeasure_matrixModel {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsProbabilityMeasure (matrixModel Q n) := by
  constructor
  rw [matrixModel, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (matrixModelZ_pos hQ.measurable n).ne'
    (matrixModelZ_lt_top hQ hgrowth n).ne

/-- Integrals of functions of the eigenvalue count under (1) are integrals of the same functions
of the linear statistic `𝔛_n(𝟙_A)` under (3). -/
theorem lintegral_comp_eigenvalueCount_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ M, φ (eigenvalueCount A (toMatrix M)) ∂matrixModel Q n =
      ∫⁻ z, φ (linearStatistic (A.indicator fun _ => 1) z) ∂eigenvalueLaw Q n := by
  classical
  have key := lintegral_charpoly_roots_matrixModel hQ n
    (fun s => φ ((s.filter (· ∈ A)).card : ℝ)) (by
      simp only [card_filter_map_eq_linearStatistic]
      exact hφ.comp (measurable_linearStatistic_indicator hA))
  simp only [card_filter_map_eq_linearStatistic] at key
  exact key

/-- The eigenvalue count is a.e.-measurable for (1). -/
theorem aemeasurable_eigenvalueCount_matrixModel (Q : ℂ → ℝ) (n : ℕ) {A : Set ℂ}
    (hA : MeasurableSet A) :
    AEMeasurable (fun M => (eigenvalueCount A (toMatrix M) : ℝ)) (matrixModel Q n) := by
  classical
  have h := aemeasurable_charpoly_roots (n := n)
    (G := fun s => ENNReal.ofReal ((s.filter (· ∈ A)).card : ℝ)) (by
      simp only [card_filter_map_eq_linearStatistic]
      exact (measurable_linearStatistic_indicator hA).ennreal_ofReal)
  have h' : AEMeasurable (fun M => (eigenvalueCount A (toMatrix M) : ℝ))
      (normalMatrixVolume n) :=
    h.ennreal_toReal.congr (ae_of_all _ fun M => ENNReal.toReal_ofReal (Nat.cast_nonneg _))
  exact h'.mono_ac ((withDensity_absolutelyContinuous _ _).smul_left _)

/-- The mean eigenvalue count under (1) is the mean of `𝔛_n(𝟙_A)` under (3). -/
theorem integral_eigenvalueCount_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    ∫ M, (eigenvalueCount A (toMatrix M) : ℝ) ∂matrixModel Q n =
      ∫ z, linearStatistic (A.indicator fun _ => 1) z ∂eigenvalueLaw Q n := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun M => Nat.cast_nonneg _)
      (aemeasurable_eigenvalueCount_matrixModel Q n hA).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => linearStatistic_indicator_nonneg A z)
      (measurable_linearStatistic_indicator hA).aestronglyMeasurable,
    lintegral_comp_eigenvalueCount_matrixModel hQ n hA ENNReal.measurable_ofReal]

/-- **The number variance is the variance of the eigenvalue count of the matrix model.**
`numberVariance Q n A`, defined from the eigenvalue law (3), is the variance of the number
`N_A^{(n)}` of eigenvalues in `A` of a random normal matrix with law (1) (paper, p. 4: "the
variance of `N_A^{(n)}` is called the number variance"). -/
theorem numberVariance_eq_evariance_eigenvalueCount {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    numberVariance Q n A =
      ProbabilityTheory.evariance (fun M => (eigenvalueCount A (toMatrix M) : ℝ))
        (matrixModel Q n) := by
  rw [numberVariance, ProbabilityTheory.evariance, ProbabilityTheory.evariance,
    integral_eigenvalueCount_matrixModel hQ n hA]
  exact (lintegral_comp_eigenvalueCount_matrixModel hQ n hA
    (φ := fun t => ‖t - ∫ z, linearStatistic (A.indicator fun _ => 1) z ∂eigenvalueLaw Q n‖ₑ ^ 2)
    (by fun_prop)).symm

/-- **The permutation-invariant form of the main theorem.**  For every measurable
`F : ℂⁿ → [0, ∞]` invariant under permutations of the coordinates and every enumeration `e` of the
eigenvalues (with multiplicity; one exists, `CS.exists_eigenvalue_enumeration`),
`𝔼_{𝒫_n} F(e(M)) = ∫ F d(eigenvalueLaw Q n)`. -/
theorem lintegral_comp_enumeration_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {F : (Fin n → ℂ) → ℝ≥0∞} (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), F (z ∘ σ) = F z)
    {e : MatrixSpace n → Fin n → ℂ}
    (he : ∀ M, Multiset.map (e M) Finset.univ.val = (toMatrix M).charpoly.roots) :
    ∫⁻ M, F (e M) ∂matrixModel Q n = ∫⁻ z, F z ∂eigenvalueLaw Q n := by
  classical
  let G : Multiset ℂ → ℝ≥0∞ := fun s =>
    if h : ∃ z : Fin n → ℂ, Multiset.map z Finset.univ.val = s then F h.choose else 0
  have hGz : ∀ z : Fin n → ℂ, G (Multiset.map z Finset.univ.val) = F z := by
    intro z
    have h : ∃ z' : Fin n → ℂ, Multiset.map z' Finset.univ.val = Multiset.map z Finset.univ.val :=
      ⟨z, rfl⟩
    simp only [G, dite_eq_left h]
    obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq h.choose_spec.symm
    rw [hσ, hsymm]
  have hGM : ∀ M, G (toMatrix M).charpoly.roots = F (e M) := fun M => by rw [← he M, hGz]
  have hGm : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val) := by
    simpa only [hGz] using hF
  have key := lintegral_charpoly_roots_matrixModel hQ n G hGm
  simpa only [hGM, hGz] using key

end

end CS
