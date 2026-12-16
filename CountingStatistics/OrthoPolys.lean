/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.OrthoPolys.Moments
import CountingStatistics.OrthoPolys.Cholesky
import CountingStatistics.Determinantal.Law

/-!
# Existence and uniqueness of the planar orthonormal polynomials (module M14)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 2–3.

The paper (p. 3) uses "the" orthonormal polynomials `p_j` of degree `j` with positive leading
coefficient for `e^{-nQ} dA`.  Here we prove that they exist and are unique (for `j < n`, which is
all that (5) uses; NOTEBOOK N-24), so that the main theorems need no orthonormal system as a
parameter.

* **Dictionary.** A family `p_0, …, p_{n-1}` is an orthonormal system (`CS.IsOrthonormalPolys`)
  iff its coefficient matrix `A` (`CS.coeffMatrix`) is lower triangular with positive diagonal and
  `A S Aᴴ = 1`, `S = CS.momentMatrix Q n` (`CS.isOrthonormalPolys_polysOfCoeff`,
  `CS.IsOrthonormalPolys.coeffMatrix_mul_mul_conjTranspose`).
* **Existence** iff `S` is positive definite (`CS.exists_isOrthonormalPolys_iff`), in particular
  under the growth condition (2) for continuous `Q` (`CS.exists_isOrthonormalPolys`): the inverse
  Cholesky factor of `S` (Gram–Schmidt of the monomials, `CS.ldlCoeff`).
* **Uniqueness** (`CS.eq_of_isOrthonormalPolys`): two orthonormal systems agree for `j < n`
  (uniqueness of the inverse Cholesky factor), hence define the same correlation kernel
  (`CS.corrKernel_eq_of_isOrthonormalPolys`).
* **The canonical system** `CS.orthoPolys Q n` (any orthonormal system, chosen; by uniqueness its
  members `j < n` are determined), with `CS.isOrthonormalPolys_orthoPolys` under (2), and the
  corollaries for `CS.BulkPotential`.
* **Normalisation.** `Z_n = ∫ jointDensity Q n ∈ (0, ∞)` and the eigenvalue law (3) is a
  probability measure under (2) (`CS.isProbabilityMeasure_eigenvalueLaw_of_growth`).

See `blueprint/M14_OrthoPolys.md`.
-/

open MeasureTheory Polynomial Matrix
open scoped ENNReal ComplexConjugate ComplexOrder

namespace CS

variable {Q : ℂ → ℝ} {n : ℕ}

/-! ## The dictionary between orthonormal systems and inverse Cholesky factors -/

/-- If `A` is lower triangular with positive diagonal and `A S Aᴴ = 1`, the polynomials with
coefficient rows `A j` form an orthonormal system.  (No integrability hypothesis: `A S Aᴴ = 1`
makes `S` positive definite, hence the moments exist, `CS.integrable_moment_of_posDef`.) -/
theorem isOrthonormalPolys_polysOfCoeff {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsLowerTriangular) (hpos : ∀ j, 0 < A j j) (h1 : A * momentMatrix Q n * Aᴴ = 1) :
    IsOrthonormalPolys Q n (polysOfCoeff A) := by
  have hS := integrable_moment_of_posDef (posDef_of_mul_mul_conjTranspose_eq_one h1)
  have hlt : ∀ J : Fin n, ∀ i, J < i → A J i = 0 := fun _ _ h => hA h
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj k hk => ?_, fun j hj k hk => ?_⟩
  · rw [polysOfCoeff_of_lt A hj, natDegree_rowPoly (hpos ⟨j, hj⟩).ne' (hlt _)]
  · rw [polysOfCoeff_of_lt A hj, leadingCoeff_rowPoly (hpos ⟨j, hj⟩).ne' (hlt _)]
    exact hpos _
  · rw [polysOfCoeff_of_lt A hj, polysOfCoeff_of_lt A hk]
    exact integrable_rowPoly_mul_conj_mul_weight hS _ _
  · rw [polysOfCoeff_of_lt A hj, polysOfCoeff_of_lt A hk,
      integral_rowPoly_mul_conj_mul_weight hS, ← mul_mul_conjTranspose_apply, h1, Matrix.one_apply]
    simp [Fin.ext_iff]

/-- The leading coefficients of an orthonormal system make its coefficient matrix invertible. -/
theorem IsOrthonormalPolys.isUnit_det_coeffMatrix {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) : IsUnit (coeffMatrix n p).det := by
  rw [det_of_isLowerTriangular _ (isLowerTriangular_coeffMatrix hp.natDegree_eq),
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [coeffMatrix_apply_self hp.natDegree_eq]
    exact (hp.leadingCoeff_pos j j.isLt).ne'

/-- The monomials in terms of an orthonormal system: `z^i = ∑_j (A⁻¹)_{ij} p_j(z)` for `i < n`,
`A` the coefficient matrix. -/
theorem IsOrthonormalPolys.pow_eq_sum {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (i : Fin n) (z : ℂ) :
    z ^ (i : ℕ) = ∑ j : Fin n, (coeffMatrix n p)⁻¹ i j * (p j).eval z := by
  have hev : ∀ j : Fin n, (p j).eval z = ∑ l : Fin n, coeffMatrix n p j l * z ^ (l : ℕ) :=
    fun j => by
      rw [← eval_rowPoly, rowPoly_coeffMatrix j (by rw [hp.natDegree_eq j j.isLt]; exact j.isLt)]
  simp_rw [hev, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, nonsing_inv_mul _ hp.isUnit_det_coeffMatrix,
    Matrix.one_apply]
  simp

/-- An orthonormal system forces the moments `i, k < n` to exist. -/
theorem IsOrthonormalPolys.integrable_moment {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (i k : Fin n) :
    Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA := by
  set B := (coeffMatrix n p)⁻¹
  have hpt : ∀ z : ℂ, z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ) =
      ∑ j : Fin n, ∑ l : Fin n, (B i j * conj (B k l)) *
        ((p j).eval z * conj ((p l).eval z) * (weight Q n z : ℂ)) := fun z => by
    rw [← map_pow, hp.pow_eq_sum i z, hp.pow_eq_sum k z, map_sum, Finset.sum_mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
    ring
  simp_rw [hpt]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    (hp.integrable j j.isLt l l.isLt).const_mul _

/-- The coefficient matrix `A` of an orthonormal system satisfies `A S Aᴴ = 1`. -/
theorem IsOrthonormalPolys.coeffMatrix_mul_mul_conjTranspose {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) :
    coeffMatrix n p * momentMatrix Q n * (coeffMatrix n p)ᴴ = 1 := by
  ext j k
  rw [mul_mul_conjTranspose_apply, ← integral_rowPoly_mul_conj_mul_weight hp.integrable_moment,
    rowPoly_coeffMatrix j (by rw [hp.natDegree_eq j j.isLt]; exact j.isLt),
    rowPoly_coeffMatrix k (by rw [hp.natDegree_eq k k.isLt]; exact k.isLt),
    hp.orthonormal j j.isLt k k.isLt, Matrix.one_apply]
  simp [Fin.ext_iff]

/-- If an orthonormal system exists, the moment matrix is positive definite. -/
theorem IsOrthonormalPolys.posDef_momentMatrix {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) :
    (momentMatrix Q n).PosDef :=
  posDef_of_mul_mul_conjTranspose_eq_one hp.coeffMatrix_mul_mul_conjTranspose

/-- If the moment matrix is positive definite, an orthonormal system exists (the rows of the
inverse Cholesky factor of `S`: Gram–Schmidt of the monomials). -/
theorem exists_isOrthonormalPolys_of_posDef (h : (momentMatrix Q n).PosDef) :
    ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p := by
  obtain ⟨A, hA, hpos, h1⟩ := exists_isLowerTriangular_mul_mul_conjTranspose_eq_one h
  exact ⟨polysOfCoeff A, isOrthonormalPolys_polysOfCoeff hA hpos h1⟩

/-- **Existence criterion**: an orthonormal system `p_0, …, p_{n-1}` for `e^{-nQ} dA` exists iff
the moment matrix is positive definite. -/
theorem exists_isOrthonormalPolys_iff :
    (∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p) ↔ (momentMatrix Q n).PosDef :=
  ⟨fun ⟨_, hp⟩ => hp.posDef_momentMatrix, exists_isOrthonormalPolys_of_posDef⟩

/-! ## Uniqueness -/

/-- **Uniqueness** (p. 3): two orthonormal systems for `e^{-nQ} dA` (degree `j`, positive leading
coefficient) agree for `j < n`. -/
theorem eq_of_isOrthonormalPolys {p q : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (hq : IsOrthonormalPolys Q n q) {j : ℕ} (hj : j < n) : p j = q j := by
  have hpos : ∀ {r : ℕ → ℂ[X]}, IsOrthonormalPolys Q n r → ∀ i, 0 < coeffMatrix n r i i :=
    fun hr i => by
      rw [coeffMatrix_apply_self hr.natDegree_eq]
      exact hr.leadingCoeff_pos i i.isLt
  have hAB := eq_of_isLowerTriangular_of_mul_mul_conjTranspose_eq_one
    (isLowerTriangular_coeffMatrix hp.natDegree_eq) (isLowerTriangular_coeffMatrix hq.natDegree_eq)
    (hpos hp) (hpos hq) hp.coeffMatrix_mul_mul_conjTranspose hq.coeffMatrix_mul_mul_conjTranspose
  have hjn : ∀ {r : ℕ → ℂ[X]}, IsOrthonormalPolys Q n r → (r j).natDegree < n := fun hr => by
    rw [hr.natDegree_eq j hj]
    exact hj
  calc p j = rowPoly (coeffMatrix n p ⟨j, hj⟩) :=
        (rowPoly_coeffMatrix (p := p) ⟨j, hj⟩ (hjn hp)).symm
    _ = rowPoly (coeffMatrix n q ⟨j, hj⟩) := by rw [hAB]
    _ = q j := rowPoly_coeffMatrix (p := q) ⟨j, hj⟩ (hjn hq)

/-- The correlation kernel (5) does not depend on the choice of the orthonormal system. -/
theorem corrKernel_eq_of_isOrthonormalPolys {p q : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (hq : IsOrthonormalPolys Q n q) : corrKernel Q n p = corrKernel Q n q := by
  funext z w
  unfold corrKernel
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [eq_of_isOrthonormalPolys hp hq (Finset.mem_range.1 hj)]

/-! ## The canonical orthonormal polynomials -/

open Classical in
/-- **The orthonormal polynomials** `p_j = p_{n,j}` of degree `j` with positive leading
coefficient for `e^{-nQ} dA` (p. 3): an orthonormal system, chosen; by
`CS.eq_of_isOrthonormalPolys` its members `j < n` do not depend on the choice.  Junk value `0`
if no orthonormal system exists (i.e. if the moment matrix is not positive definite); the members
`j ≥ n` are unspecified. -/
noncomputable def orthoPolys (Q : ℂ → ℝ) (n : ℕ) : ℕ → ℂ[X] :=
  if h : ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p then h.choose else fun _ => 0

/-- `orthoPolys Q n` is an orthonormal system as soon as one exists. -/
theorem isOrthonormalPolys_orthoPolys_of_exists (h : ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p) :
    IsOrthonormalPolys Q n (orthoPolys Q n) := by
  rw [orthoPolys, dite_eq_left h]
  exact h.choose_spec

/-- `orthoPolys Q n` is an orthonormal system if the moment matrix is positive definite. -/
theorem isOrthonormalPolys_orthoPolys_of_posDef (h : (momentMatrix Q n).PosDef) :
    IsOrthonormalPolys Q n (orthoPolys Q n) :=
  isOrthonormalPolys_orthoPolys_of_exists (exists_isOrthonormalPolys_of_posDef h)

/-- Every orthonormal system is the canonical one (for `j < n`). -/
theorem IsOrthonormalPolys.orthoPolys_eq {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    {j : ℕ} (hj : j < n) : orthoPolys Q n j = p j :=
  eq_of_isOrthonormalPolys (isOrthonormalPolys_orthoPolys_of_exists ⟨p, hp⟩) hp hj

/-- The correlation kernel of any orthonormal system is that of the canonical one. -/
theorem IsOrthonormalPolys.corrKernel_orthoPolys {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) : corrKernel Q n (orthoPolys Q n) = corrKernel Q n p :=
  corrKernel_eq_of_isOrthonormalPolys (isOrthonormalPolys_orthoPolys_of_exists ⟨p, hp⟩) hp

/-! ## Existence under the growth condition (2) -/

/-- **Existence** (p. 3): for continuous `Q` with the growth condition (2) there is an
orthonormal system `p_0, …, p_{n-1}` for `e^{-nQ} dA`, for every `n`. -/
theorem exists_isOrthonormalPolys (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p :=
  exists_isOrthonormalPolys_of_posDef (posDef_momentMatrix hQ hgrowth n)

/-- For continuous `Q` with the growth condition (2), `orthoPolys Q n` is the orthonormal system
of p. 3, for every `n`. -/
theorem isOrthonormalPolys_orthoPolys (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsOrthonormalPolys Q n (orthoPolys Q n) :=
  isOrthonormalPolys_orthoPolys_of_exists (exists_isOrthonormalPolys hQ hgrowth n)

/-- The canonical correlation kernels form a reproducing family (p. 10). -/
theorem isReproducingFamily_corrKernel_orthoPolys (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsReproducingFamily (fun n => corrKernel Q n (orthoPolys Q n)) :=
  isReproducingFamily_corrKernel hQ (isOrthonormalPolys_orthoPolys hQ hgrowth)

/-! ## The normalisation constant `Z_n` -/

/-- With an orthonormal system, `0 < Z_n < ∞` (`Z_n = n! |∏_j lc(p_j)|⁻²`). -/
theorem IsOrthonormalPolys.lintegral_jointDensity_pos_lt_top {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) :
    0 < ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) ∧
      ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) < ⊤ := by
  rw [lintegral_jointDensity hp]
  exact ⟨ENNReal.ofReal_pos.2 (div_pos (Nat.cast_pos.2 n.factorial_pos)
    (sq_norm_prod_leadingCoeff_pos hp)), ENNReal.ofReal_lt_top⟩

/-- **`Z_n ∈ (0, ∞)`** (p. 2, after (3): "`Z_n > 0` is the normalization constant"): for
continuous `Q` with the growth condition (2), the normalisation constant of (3) is positive and
finite, for every `n`. -/
theorem lintegral_jointDensity_pos_lt_top (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) :
    0 < ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) ∧
      ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) < ⊤ :=
  (isOrthonormalPolys_orthoPolys hQ hgrowth n).lintegral_jointDensity_pos_lt_top

/-- For continuous `Q` with the growth condition (2), the eigenvalue law (3) is a probability
measure, for every `n`. -/
theorem isProbabilityMeasure_eigenvalueLaw_of_growth (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsProbabilityMeasure (eigenvalueLaw Q n) :=
  isProbabilityMeasure_eigenvalueLaw (isOrthonormalPolys_orthoPolys hQ hgrowth n)

/-! ## Corollaries for the potentials of Theorem 1.1 -/

/-- The potential of Theorem 1.1 has the orthonormal system `orthoPolys Q n`, for every `n`. -/
theorem BulkPotential.isOrthonormalPolys_orthoPolys {Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) (n : ℕ) : IsOrthonormalPolys Q n (orthoPolys Q n) :=
  CS.isOrthonormalPolys_orthoPolys hQ.contDiff.continuous hQ.growth n

/-- The canonical correlation kernels of the potential of Theorem 1.1 form a reproducing
family. -/
theorem BulkPotential.isReproducingFamily_corrKernel_orthoPolys {Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    IsReproducingFamily (fun n => corrKernel Q n (orthoPolys Q n)) :=
  CS.isReproducingFamily_corrKernel_orthoPolys hQ.contDiff.continuous hQ.growth

/-- For the potential of Theorem 1.1 the eigenvalue law (3) is a probability measure. -/
theorem BulkPotential.isProbabilityMeasure_eigenvalueLaw {Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) (n : ℕ) : IsProbabilityMeasure (eigenvalueLaw Q n) :=
  CS.isProbabilityMeasure_eigenvalueLaw_of_growth hQ.contDiff.continuous hQ.growth n

end CS
