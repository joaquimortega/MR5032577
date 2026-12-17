/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Analysis.Matrix.Frobenius

/-!
# The random normal matrix model (1): definitions (module M17)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 2, display (1).

The definitions of the matrix model (moved verbatim from `CountingStatistics/MatrixModel.lean`,
which keeps the pinned statements), and unitary conjugation `CS.conjMap` on `ℂ^{n×n}`.
Blueprint: `blueprint/M17_MatrixModel.md` §3, §6 (helpers 1, 2, 16).
-/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal Matrix

namespace CS

noncomputable section

/-! ## The matrix model -/

/-- The space `ℂ^{n×n}` of complex `n × n` matrices, as the Euclidean space `ℂ^{n²}`: its norm
is the Frobenius norm `(∑ |M_ij|²)^{1/2}` and its real inner product `Re ∑ X_ij conj(Y_ij)` is
the standard metric of `ℂ^{n²}` (paper, p. 2). -/
abbrev MatrixSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n × Fin n)

/-- The matrix `[M_ij]` of a point `M` of `ℂ^{n×n}`. -/
def toMatrix {n : ℕ} (M : MatrixSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => M (i, j)

/-- The normal matrices `M Mᴴ = Mᴴ M` (paper, p. 2). -/
def normalMatrices (n : ℕ) : Set (MatrixSpace n) :=
  {M | toMatrix M * (toMatrix M)ᴴ = (toMatrix M)ᴴ * toMatrix M}

/-- `Tr Q(M)`: the sum of `Q` over the eigenvalues of `M` (the roots of its characteristic
polynomial, counted with multiplicity), paper p. 2. For a normal matrix
`M = U diag(λ) Uᴴ` this is `∑_i Q(λ_i)`. -/
def traceQ (Q : ℂ → ℝ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (M.charpoly.roots.map Q).sum

/-- The volume `dM` of (1) on the normal matrices: the `(n² + n)`-dimensional Euclidean
Hausdorff measure of `ℂ^{n²}`, restricted to the normal matrices.  On the normal matrices with
distinct eigenvalues, an embedded submanifold of real dimension `n² + n`, this is the Riemannian
volume of the metric induced by `ℂ^{n²}`; the normal matrices with a repeated eigenvalue are
null (`blueprint/M17_MatrixModel.md` §2). -/
def normalMatrixVolume (n : ℕ) : Measure (MatrixSpace n) :=
  (μHE[n ^ 2 + n] : Measure (MatrixSpace n)).restrict (normalMatrices n)

/-- The normalising constant `𝒵_n = ∫ e^{-n Tr Q(M)} dM` of (1). -/
def matrixModelZ (Q : ℂ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ M, ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M)))) ∂normalMatrixVolume n

/-- The random normal matrix model (1): `d𝒫_n(M) = 𝒵_n⁻¹ e^{-n Tr Q(M)} dM` on the normal
matrices.  (If `𝒵_n = ∞` this is the zero measure; under the growth condition (2),
`0 < 𝒵_n < ∞`, `CS.isProbabilityMeasure_matrixModel`.) -/
def matrixModel (Q : ℂ → ℝ) (n : ℕ) : Measure (MatrixSpace n) :=
  (matrixModelZ Q n)⁻¹ • (normalMatrixVolume n).withDensity fun M =>
    ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M))))

open Classical in
/-- The number `N_A(M)` of eigenvalues of `M` in `A`, counted with multiplicity. -/
def eigenvalueCount (A : Set ℂ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  (M.charpoly.roots.filter (· ∈ A)).card

/-! ## Matrices and points of `ℂ^{n×n}` -/

/-- The point of `ℂ^{n×n}` with matrix `A` (inverse of `CS.toMatrix`). -/
def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : MatrixSpace n :=
  WithLp.toLp 2 fun p => A p.1 p.2

@[simp] theorem toMatrix_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    toMatrix (ofMatrix A) = A := rfl

@[simp] theorem ofMatrix_toMatrix {n : ℕ} (M : MatrixSpace n) : ofMatrix (toMatrix M) = M := rfl

theorem toMatrix_injective {n : ℕ} : Function.Injective (toMatrix (n := n)) :=
  fun M M' h => by rw [← ofMatrix_toMatrix M, h, ofMatrix_toMatrix]

theorem toMatrix_add {n : ℕ} (M M' : MatrixSpace n) :
    toMatrix (M + M') = toMatrix M + toMatrix M' := rfl

theorem toMatrix_smul {n : ℕ} (c : ℝ) (M : MatrixSpace n) :
    toMatrix (c • M) = c • toMatrix M := rfl

theorem ofMatrix_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ofMatrix (A + B) = ofMatrix A + ofMatrix B := rfl

theorem ofMatrix_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ofMatrix (c • A) = c • ofMatrix A := rfl

/-- The Frobenius norm: `‖M‖² = ∑_{i,j} |M_ij|²`. -/
theorem norm_sq_eq_sum_toMatrix {n : ℕ} (M : MatrixSpace n) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, ‖toMatrix M i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- The real inner product of `ℂ^{n×n}`: `⟪M, M'⟫ = Re ∑_{i,j} conj(M_ij) M'_ij`. -/
theorem real_inner_eq_sum_toMatrix {n : ℕ} (M M' : MatrixSpace n) :
    inner ℝ M M' = ∑ i, ∑ j, (star (toMatrix M i j) * toMatrix M' i j).re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.inner, mul_comm]
  rfl

theorem continuous_toMatrix {n : ℕ} : Continuous (toMatrix (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact PiLp.continuous_apply 2 _ (i, j)

theorem continuous_ofMatrix {n : ℕ} : Continuous (ofMatrix (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  exact (continuous_apply p.2).comp (continuous_apply p.1)

/-- The normal matrices form a closed set. -/
theorem isClosed_normalMatrices (n : ℕ) : IsClosed (normalMatrices n) := by
  exact isClosed_eq (continuous_toMatrix.matrix_mul continuous_toMatrix.matrix_conjTranspose)
    (continuous_toMatrix.matrix_conjTranspose.matrix_mul continuous_toMatrix)

/-! ## Unitary conjugation -/

/-- Unitary conjugation `M ↦ U M Uᴴ` on `ℂ^{n×n}`. -/
def conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) : MatrixSpace n :=
  ofMatrix ((U : Matrix (Fin n) (Fin n) ℂ) * toMatrix M * star (U : Matrix (Fin n) (Fin n) ℂ))

@[simp] theorem toMatrix_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    toMatrix (conjMap U M) =
      (U : Matrix (Fin n) (Fin n) ℂ) * toMatrix M * star (U : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem conjMap_one {n : ℕ} (M : MatrixSpace n) : conjMap 1 M = M := by
  apply toMatrix_injective
  simp [conjMap]

theorem conjMap_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    conjMap (U * V) M = conjMap U (conjMap V M) := by
  apply toMatrix_injective
  simp [conjMap, Matrix.mul_assoc, star_mul]

theorem conjMap_star_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    conjMap (star U) (conjMap U M) = M := by
  rw [← conjMap_mul]
  simp [conjMap_one]

theorem conjMap_conjMap_star {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    conjMap U (conjMap (star U) M) = M := by
  rw [← conjMap_mul]
  simp [conjMap_one]

/-- Unitary conjugation preserves the Frobenius norm. -/
theorem norm_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    ‖conjMap U M‖ = ‖M‖ := by
  have hu : star (U : Matrix (Fin n) (Fin n) ℂ) * U = 1 := Matrix.UnitaryGroup.star_mul_self U
  have key : Matrix.trace (toMatrix (conjMap U M) * (toMatrix (conjMap U M))ᴴ) =
      Matrix.trace (toMatrix M * (toMatrix M)ᴴ) := by
    simp only [toMatrix_conjMap, ← Matrix.star_eq_conjTranspose, star_mul, star_star,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)) (U : Matrix (Fin n) (Fin n) ℂ),
      hu, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hu,
      Matrix.mul_one]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_toMatrix,
    norm_sq_eq_sum_toMatrix, ← Matrix.re_trace_mul_conjTranspose_self,
    ← Matrix.re_trace_mul_conjTranspose_self, key]

theorem conjMap_sub {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M M' : MatrixSpace n) :
    conjMap U M - conjMap U M' = conjMap U (M - M') := by
  apply toMatrix_injective
  change toMatrix (conjMap U M) - toMatrix (conjMap U M') = toMatrix (conjMap U (M - M'))
  simp only [toMatrix_conjMap]
  change _ = _ * (toMatrix M - toMatrix M') * _
  rw [Matrix.mul_sub, Matrix.sub_mul]

/-- Unitary conjugation preserves the Frobenius norm, hence is an isometry. -/
theorem isometry_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Isometry (conjMap U) := by
  refine Isometry.of_dist_eq fun M M' => ?_
  rw [dist_eq_norm, dist_eq_norm, conjMap_sub, norm_conjMap]

/-- Unitary conjugation as an isometry equivalence of `ℂ^{n×n}`. -/
def conjIsometryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MatrixSpace n ≃ᵢ MatrixSpace n where
  toFun := conjMap U
  invFun := conjMap (star U)
  left_inv := conjMap_star_conjMap U
  right_inv := conjMap_conjMap_star U
  isometry_toFun := isometry_conjMap U

/-- Unitary conjugation maps normal matrices to normal matrices. -/
theorem conjMap_mem_normalMatrices {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) : conjMap U M ∈ normalMatrices n := by
  simp only [normalMatrices, mem_ofPred_eq, toMatrix_conjMap] at hM ⊢
  have hu : star (U : Matrix (Fin n) (Fin n) ℂ) * U = 1 := Matrix.UnitaryGroup.star_mul_self U
  simp only [← Matrix.star_eq_conjTranspose, star_mul, star_star] at hM ⊢
  calc (U : Matrix (Fin n) (Fin n) ℂ) * toMatrix M * star (U : Matrix (Fin n) (Fin n) ℂ) *
        ((U : Matrix (Fin n) (Fin n) ℂ) *
          (star (toMatrix M) * star (U : Matrix (Fin n) (Fin n) ℂ)))
      = U * (toMatrix M * star (toMatrix M)) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star _) (U : Matrix (Fin n) (Fin n) ℂ), hu, Matrix.one_mul]
    _ = _ := by
        rw [hM]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star _) (U : Matrix (Fin n) (Fin n) ℂ), hu, Matrix.one_mul]

theorem conjMap_mem_normalMatrices_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    {M : MatrixSpace n} : conjMap U M ∈ normalMatrices n ↔ M ∈ normalMatrices n :=
  ⟨fun h => by simpa only [conjMap_star_conjMap] using conjMap_mem_normalMatrices (star U) h,
    conjMap_mem_normalMatrices U⟩

/-- The characteristic polynomial is invariant under unitary conjugation. -/
theorem charpoly_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    (toMatrix (conjMap U M)).charpoly = (toMatrix M).charpoly := by
  have h := Matrix.charpoly_unitary_conj (toMatrix M) (star U)
  simpa [conjMap] using h

theorem continuous_conjMap_prod {n : ℕ} :
    Continuous fun p : MatrixSpace n × Matrix.unitaryGroup (Fin n) ℂ => conjMap p.2 p.1 := by
  unfold conjMap
  refine continuous_ofMatrix.comp ?_
  have hU : Continuous fun p : MatrixSpace n × Matrix.unitaryGroup (Fin n) ℂ =>
      ((p.2 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
    continuous_subtypeVal.comp continuous_snd
  exact (hU.matrix_mul (continuous_toMatrix.comp continuous_fst)).matrix_mul hU.star

end

end CS
