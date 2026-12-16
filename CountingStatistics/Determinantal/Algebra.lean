/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Algebraic lemmas for the determinantal structure (module M01b)

Pure algebra used in `CountingStatistics/Determinantal.lean`:

* `CS.sum_sum_sign_mul_prod`: `∑_{σ,τ} sgn σ sgn τ ∏_i M_{σ i, τ i} = n! det M` (the
  combinatorial core of Andreief's identity);
* `CS.det_eval_eq_prod_leadingCoeff_mul`: `det [p_j(z_i)] = (∏_j lc(p_j)) ∏_{i<j} (z_j - z_i)`
  when `deg p_j = j` (Vandermonde);
* the first two coefficients of `det (1 + X • M)`: `CS.coeff_zero_det_one_add_X_smul`,
  Mathlib's `Matrix.coeff_det_one_add_X_smul_one` (the trace), and
  `CS.two_mul_coeff_two_det_one_add_X_smul` (`2 c₂ = (tr M)² - tr (M²)`);
* the expansion and the first two coefficients of `∏_i (1 + a_i X)`.

See `blueprint/M01b_Determinantal.md`.
-/

open Polynomial Matrix Finset

namespace CS

variable {R : Type*} [CommRing R]

/-! ## Andreief's identity: the permutation sum -/

/-- The combinatorial core of Andreief's identity:
`∑_{σ, τ} sgn σ sgn τ ∏_i M (σ i) (τ i) = n! · det M`. -/
theorem sum_sum_sign_mul_prod {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, M (σ i) (τ i) =
      (n.factorial : R) * M.det := by
  have key : ∀ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, M (σ i) (τ i) =
        M.det := by
    intro σ
    rw [← det_transpose, det_apply', ← Equiv.sum_comp (Equiv.mulRight σ)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hσ : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hprod : ∏ i, M (σ i) ((ρ * σ) i) = ∏ i, Mᵀ (ρ i) i :=
      Equiv.prod_comp σ (fun j => M j (ρ j))
    rw [Equiv.coe_mulRight, hprod, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    linear_combination (((Equiv.Perm.sign ρ : ℤ) : R) * ∏ i, Mᵀ (ρ i) i) * hσ
  rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ## Vandermonde -/

/-- **Vandermonde.** If `deg p_j = j` for `j < n`, then
`det [p_j(z_i)]_{i,j<n} = (∏_{j<n} lc(p_j)) ∏_{i<j} (z_j - z_i)`. -/
theorem det_eval_eq_prod_leadingCoeff_mul {n : ℕ} (p : ℕ → R[X])
    (hdeg : ∀ j < n, (p j).natDegree = j) (z : Fin n → R) :
    det (of fun i j : Fin n => (p j).eval (z i)) =
      (∏ j : Fin n, (p j).leadingCoeff) * ∏ i : Fin n, ∏ j ∈ Ioi i, (z j - z i) := by
  have hle : ∀ j : Fin n, (p j).natDegree ≤ j := fun j => (hdeg j j.isLt).le
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials z
      (fun j : Fin n => p j) hle, det_mul, det_vandermonde,
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular _ hle),
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [of_apply, leadingCoeff, hdeg j j.isLt]

/-! ## The coefficients of `det (1 + X • M)` -/

section DetCoeff

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Evaluating `det (1 + X • M)` at `t` gives `det (1 + t • M)`. -/
theorem eval_det_one_add_X_smul (M : Matrix m m R) (t : R) :
    (det (1 + (X : R[X]) • M.map C)).eval t = det (1 + t • M) := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> ring

/-- The constant coefficient of `det (1 + X • M)` is `1`. -/
theorem coeff_zero_det_one_add_X_smul (M : Matrix m m R) :
    (det (1 + (X : R[X]) • M.map C)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_det_one_add_X_smul, zero_smul, add_zero, det_one]

/-- The `X²` coefficient of `det (1 + X • M)` is even in `M` (it is the sum of the `2 × 2`
principal minors). -/
theorem coeff_two_det_one_add_X_smul_neg (M : Matrix m m R) :
    (det (1 + (X : R[X]) • (-M).map C)).coeff 2 = (det (1 + (X : R[X]) • M.map C)).coeff 2 := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors, coeff_det_one_add_X_smul_eq_sum_minors]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [submatrix_neg, Pi.neg_apply, det_neg, Fintype.card_coe,
    (Finset.mem_powersetCard.mp hs).2]
  norm_num

/-- `det (1 + X M) det (1 - X M) = det (1 - X² M²)`, written with `Polynomial.expand`. -/
theorem det_one_add_X_smul_mul_neg (M : Matrix m m R) :
    det (1 + (X : R[X]) • M.map C) * det (1 + (X : R[X]) • (-M).map C) =
      expand R 2 (det (1 + (X : R[X]) • (-(M * M)).map C)) := by
  have hneg : ∀ N : Matrix m m R, (-N).map C = -(N.map C) :=
    fun N => Matrix.ext fun i j => by simp
  have h3 : (expand R 2).mapMatrix (1 + (X : R[X]) • (-(M * M)).map C) =
      1 + (X : R[X]) ^ 2 • (-(M * M)).map C := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [← det_mul, AlgHom.map_det, h3, hneg, hneg, Matrix.map_mul]
  congr 1
  simp only [mul_add, add_mul, one_mul, mul_one, smul_neg, mul_neg, smul_mul_smul_comm, sq]
  abel

/-- The `X²` coefficient of `det (1 + X • M)`: `2 c₂ = (tr M)² - tr (M²)`. -/
theorem two_mul_coeff_two_det_one_add_X_smul (M : Matrix m m R) :
    2 * (det (1 + (X : R[X]) • M.map C)).coeff 2 = trace M ^ 2 - trace (M * M) := by
  have h : (det (1 + (X : R[X]) • M.map C) * det (1 + (X : R[X]) • (-M).map C)).coeff 2 =
      (expand R 2 (det (1 + (X : R[X]) • (-(M * M)).map C))).coeff 2 := by
    rw [det_one_add_X_smul_mul_neg]
  rw [show (2 : ℕ) = 1 * 2 from rfl, coeff_expand_mul (by norm_num),
    coeff_det_one_add_X_smul_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (1 * 2 : ℕ) = 2 from rfl] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_self, Nat.sub_zero, show (2 - 1 : ℕ) = 1 from rfl, coeff_zero_det_one_add_X_smul,
    coeff_det_one_add_X_smul_one, coeff_two_det_one_add_X_smul_neg, trace_neg] at h
  linear_combination h

end DetCoeff

/-! ## The polynomial `∏_i (1 + a_i X)` -/

section ProdCoeff

variable {ι : Type*}

/-- Expansion of `∏_{i ∈ s} (1 + a_i X)` over the subsets of `s`. -/
theorem prod_one_add_X_mul_C (s : Finset ι) (a : ι → R) :
    ∏ i ∈ s, (1 + X * C (a i)) = ∑ S ∈ s.powerset, C (∏ i ∈ S, a i) * X ^ S.card := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod, mul_comm]

variable [Fintype ι]

/-- `∏_i (1 + a_i X) = det (1 + X • diag a)`. -/
theorem prod_one_add_X_mul_C_eq_det [DecidableEq ι] (a : ι → R) :
    ∏ i, (1 + X * C (a i)) = det (1 + (X : R[X]) • (diagonal a).map C) := by
  have h : 1 + (X : R[X]) • (diagonal a).map C = diagonal fun i => 1 + X * C (a i) := by
    ext i j
    by_cases h : i = j <;> simp [diagonal, h]
  rw [h, det_diagonal]

/-- The `X` coefficient of `∏_i (1 + a_i X)` is `∑_i a_i`. -/
theorem coeff_one_prod_one_add_X_mul_C (a : ι → R) :
    (∏ i, (1 + X * C (a i))).coeff 1 = ∑ i, a i := by
  classical
  rw [prod_one_add_X_mul_C_eq_det, coeff_det_one_add_X_smul_one, trace_diagonal]

/-- The `X²` coefficient of `∏_i (1 + a_i X)`: `2 e₂(a) = (∑ a_i)² - ∑ a_i²`. -/
theorem two_mul_coeff_two_prod_one_add_X_mul_C (a : ι → R) :
    2 * (∏ i, (1 + X * C (a i))).coeff 2 = (∑ i, a i) ^ 2 - ∑ i, a i ^ 2 := by
  classical
  rw [prod_one_add_X_mul_C_eq_det, two_mul_coeff_two_det_one_add_X_smul, trace_diagonal,
    diagonal_mul_diagonal, trace_diagonal]
  simp only [sq]

end ProdCoeff

end CS
