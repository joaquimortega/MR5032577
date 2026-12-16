/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel

/-!
# Orthonormal polynomials: coefficient rows and the moment matrix (module M14)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 3.

A polynomial of degree `< n` is identified with its coefficient row `a : Fin n → ℂ`
(`CS.rowPoly a = ∑_{i<n} a_i X^i`), and a family `p_0, …, p_{n-1}` with the matrix of its rows
(`CS.coeffMatrix n p`, and conversely `CS.polysOfCoeff A`).  With the moment matrix
`S_{ik} = ∫ z^i conj(z)^k e^{-nQ(z)} dA(z)` (`CS.momentMatrix Q n`) the weighted inner product of
two rows is the bilinear form `a ⬝ᵥ (S *ᵥ star b)` (`CS.integral_rowPoly_mul_conj_mul_weight`),
provided the moments exist.  Hence the Gram matrix of the family `polysOfCoeff A` is `A S Aᴴ`.

See `blueprint/M14_OrthoPolys.md`.
-/

open MeasureTheory Polynomial Matrix
open scoped ComplexConjugate ComplexOrder

namespace CS

/-! ## Polynomials with a given coefficient row -/

/-- The polynomial `∑_{i<n} a_i X^i` with coefficient row `a : Fin n → ℂ`. -/
noncomputable def rowPoly {n : ℕ} (a : Fin n → ℂ) : ℂ[X] :=
  ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- `(∑_{i<n} a_i X^i)(z) = ∑_{i<n} a_i z^i`. -/
theorem eval_rowPoly {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    (rowPoly a).eval z = ∑ i : Fin n, a i * z ^ (i : ℕ) := by
  simp [rowPoly, eval_finsetSum]

/-- The coefficients of `rowPoly a` of index `< n` are the entries of `a`. -/
theorem coeff_rowPoly {n : ℕ} (a : Fin n → ℂ) (i : Fin n) : (rowPoly a).coeff i = a i := by
  simp only [rowPoly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
  simp

/-- The coefficients of `rowPoly a` of index `≥ n` vanish. -/
theorem coeff_rowPoly_of_le {n : ℕ} (a : Fin n → ℂ) {l : ℕ} (hl : n ≤ l) :
    (rowPoly a).coeff l = 0 := by
  simp only [rowPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

/-- A nonzero row gives a nonzero polynomial. -/
theorem rowPoly_ne_zero {n : ℕ} {a : Fin n → ℂ} (ha : a ≠ 0) : rowPoly a ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  intro h
  exact hi (by rw [← coeff_rowPoly a i, h, coeff_zero, Pi.zero_apply])

/-- If `a_j ≠ 0` and `a_i = 0` for `i > j`, then `rowPoly a` has degree `j`. -/
theorem natDegree_rowPoly {n : ℕ} {a : Fin n → ℂ} {j : Fin n} (hj : a j ≠ 0)
    (hlt : ∀ i, j < i → a i = 0) : (rowPoly a).natDegree = j := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_)
    (by rw [coeff_rowPoly]; exact hj)
  rcases lt_or_ge N n with hNn | hNn
  · rw [show N = ((⟨N, hNn⟩ : Fin n) : ℕ) from rfl, coeff_rowPoly]
    exact hlt _ (Fin.lt_def.2 hN)
  · exact coeff_rowPoly_of_le a hNn

/-- If `a_j ≠ 0` and `a_i = 0` for `i > j`, then the leading coefficient of `rowPoly a` is
`a_j`. -/
theorem leadingCoeff_rowPoly {n : ℕ} {a : Fin n → ℂ} {j : Fin n} (hj : a j ≠ 0)
    (hlt : ∀ i, j < i → a i = 0) : (rowPoly a).leadingCoeff = a j := by
  rw [leadingCoeff, natDegree_rowPoly hj hlt, coeff_rowPoly]

/-! ## Families of polynomials and their coefficient matrices -/

/-- The family of polynomials whose `j`-th member (`j < n`) has coefficient row `A j`; junk value
`0` for `j ≥ n`. -/
noncomputable def polysOfCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) : ℂ[X] :=
  if hj : j < n then rowPoly (A ⟨j, hj⟩) else 0

/-- The members `j < n` of `polysOfCoeff A`. -/
theorem polysOfCoeff_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {j : ℕ} (hj : j < n) :
    polysOfCoeff A j = rowPoly (A ⟨j, hj⟩) :=
  dite_eq_left hj

/-- The coefficient matrix `[coeff (p j) i]_{j,i<n}` of a family of polynomials. -/
noncomputable def coeffMatrix (n : ℕ) (p : ℕ → ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j i => (p j).coeff i

/-- A polynomial of degree `< n` is the `rowPoly` of its row in the coefficient matrix. -/
theorem rowPoly_coeffMatrix {n : ℕ} {p : ℕ → ℂ[X]} (j : Fin n) (hj : (p j).natDegree < n) :
    rowPoly (coeffMatrix n p j) = p j := by
  conv_rhs => rw [as_sum_range' (p j) n hj]
  simp only [rowPoly, coeffMatrix, Matrix.of_apply, C_mul_X_pow_eq_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i => monomial i ((p j).coeff i)) n

/-- If `deg p_j = j` for `j < n`, the coefficient matrix is lower triangular. -/
theorem isLowerTriangular_coeffMatrix {n : ℕ} {p : ℕ → ℂ[X]}
    (hdeg : ∀ j < n, (p j).natDegree = j) : (coeffMatrix n p).IsLowerTriangular := by
  intro i j hij
  simp only [OrderDual.toDual_lt_toDual] at hij
  exact coeff_eq_zero_of_natDegree_lt (by rw [hdeg i i.isLt]; exact hij)

/-- If `deg p_j = j`, the diagonal of the coefficient matrix carries the leading coefficients. -/
theorem coeffMatrix_apply_self {n : ℕ} {p : ℕ → ℂ[X]} (hdeg : ∀ j < n, (p j).natDegree = j)
    (j : Fin n) : coeffMatrix n p j j = (p j).leadingCoeff := by
  rw [coeffMatrix, Matrix.of_apply, leadingCoeff, hdeg j j.isLt]

/-! ## The moment matrix -/

/-- The moment matrix `S_{ik} = ∫ z^i conj(z)^k e^{-nQ(z)} dA(z)`, `i, k < n`, of the weight
`e^{-nQ} dA` (a Bochner integral: `0` if the moment does not exist). -/
noncomputable def momentMatrix (Q : ℂ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => ∫ z, z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ) ∂dA

/-- The moment matrix is Hermitian (no integrability needed: `∫ conj f = conj ∫ f`). -/
theorem isHermitian_momentMatrix (Q : ℂ → ℝ) (n : ℕ) : (momentMatrix Q n).IsHermitian := by
  refine IsHermitian.ext fun i k => ?_
  simp only [momentMatrix, Matrix.of_apply, Complex.star_def, ← integral_conj, map_mul, map_pow,
    Complex.conj_conj, Complex.conj_ofReal]
  congr 1
  funext z
  ring

/-- Pointwise expansion of the integrand of the inner product of two rows. -/
theorem eval_rowPoly_mul_conj_mul_weight (Q : ℂ → ℝ) {n : ℕ} (a b : Fin n → ℂ) (z : ℂ) :
    (rowPoly a).eval z * conj ((rowPoly b).eval z) * (weight Q n z : ℂ) =
      ∑ i : Fin n, ∑ k : Fin n,
        a i * conj (b k) * (z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) := by
  rw [eval_rowPoly, eval_rowPoly, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow]
  ring

/-- If the moments `i, k < n` exist, the inner product integrand of two rows is integrable. -/
theorem integrable_rowPoly_mul_conj_mul_weight {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (a b : Fin n → ℂ) :
    Integrable (fun z => (rowPoly a).eval z * conj ((rowPoly b).eval z) * (weight Q n z : ℂ))
      dA := by
  simp_rw [eval_rowPoly_mul_conj_mul_weight]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hS i k).const_mul _

/-- If the moments `i, k < n` exist, the weighted inner product of two rows is
`∫ (∑ a_i z^i) conj(∑ b_k z^k) e^{-nQ} dA = a ⬝ᵥ (S *ᵥ star b)`. -/
theorem integral_rowPoly_mul_conj_mul_weight {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (a b : Fin n → ℂ) :
    ∫ z, (rowPoly a).eval z * conj ((rowPoly b).eval z) * (weight Q n z : ℂ) ∂dA =
      a ⬝ᵥ (momentMatrix Q n *ᵥ star b) := by
  simp_rw [eval_rowPoly_mul_conj_mul_weight]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hS i k).const_mul _]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, Complex.star_def, momentMatrix,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hS i k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  ring

/-- The entries of `A S Aᴴ`: `(A S Aᴴ)_{jk} = A_j ⬝ᵥ (S *ᵥ star A_k)`. -/
theorem mul_mul_conjTranspose_apply {m : Type*} [Fintype m] (A S : Matrix m m ℂ) (j k : m) :
    (A * S * Aᴴ) j k = A j ⬝ᵥ (S *ᵥ star (A k)) := by
  rw [mul_mul_apply]
  congr 2

end CS
