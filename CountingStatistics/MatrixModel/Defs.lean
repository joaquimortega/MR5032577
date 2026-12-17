/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# The random normal matrix model (1): statement-level definitions (module M17)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 2, display (1).

The definitions occurring in the statements about the matrix model.  This file imports only
`CountingStatistics.Defs` (hence `Mathlib`), so that the statements can be checked over `Defs.lean`
alone.  Blueprint: `blueprint/M17_MatrixModel.md` §3.
-/

open MeasureTheory Metric Set Filter Polynomial
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate ComplexOrder Real Matrix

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
null (`blueprint/M17_MatrixModel.md` §1.3, §4.6, §4.7; `setLIntegral_patch_eq_area` shows that in
coordinates `dM = normDet(DΦ) dλ da`, with `normDet = √det g` the Riemannian density). -/
def normalMatrixVolume (n : ℕ) : Measure (MatrixSpace n) :=
  (μHE[n ^ 2 + n] : Measure (MatrixSpace n)).restrict (normalMatrices n)

/-- The normalising constant `𝒵_n = ∫ e^{-n Tr Q(M)} dM` of (1). -/
def matrixModelZ (Q : ℂ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ M, ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M)))) ∂normalMatrixVolume n

/-- The random normal matrix model (1): `d𝒫_n(M) = 𝒵_n⁻¹ e^{-n Tr Q(M)} dM` on the normal
matrices.  (If `𝒵_n = ∞` this is the zero measure; for continuous `Q` satisfying (2),
`0 < 𝒵_n < ∞`, `CS.isProbabilityMeasure_matrixModel`.) -/
def matrixModel (Q : ℂ → ℝ) (n : ℕ) : Measure (MatrixSpace n) :=
  (matrixModelZ Q n)⁻¹ • (normalMatrixVolume n).withDensity fun M =>
    ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M))))

open Classical in
/-- The number `N_A(M)` of eigenvalues of `M` in `A`, counted with multiplicity. -/
def eigenvalueCount (A : Set ℂ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  (M.charpoly.roots.filter (· ∈ A)).card

end

end CS
