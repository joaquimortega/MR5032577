/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The inverse Cholesky factor of a positive definite matrix (module M14)

Pure linear algebra over `ℂ` behind the existence and uniqueness of the orthonormal polynomials.
For a positive definite `S : Matrix (Fin n) (Fin n) ℂ`:

* **existence**: there is a lower triangular `A` with positive diagonal and `A S Aᴴ = 1`, namely
  `A = D^{-1/2} L⁻¹` from Mathlib's LDL decomposition `L⁻¹ S L⁻ᴴ = D` (`CS.ldlCoeff`); the
  diagonal of `L⁻¹` is `1` and `D > 0` by Tau Ceti (`LDL.lowerInv_apply_diag`,
  `LDL.diagEntries_pos`).  The rows of `L⁻¹` are the Gram–Schmidt orthogonalisation of the
  standard basis for the inner product `⟨x, y⟩ = yᴴ S x`;
* **uniqueness**: such an `A` is unique
  (`CS.eq_of_isLowerTriangular_of_mul_mul_conjTranspose_eq_one`): if `B` is another one,
  `V = B A⁻¹` is lower triangular with positive diagonal and `V Vᴴ = 1`, hence
  `V = 1` (the complex form of Tau Ceti's
  `Matrix.IsLowerTriangular.eq_one_of_mul_transpose_self_eq_one`);
* conversely, `A S Aᴴ = 1` alone forces `S` to be positive definite
  (`CS.posDef_of_mul_mul_conjTranspose_eq_one`).

See `blueprint/M14_OrthoPolys.md`.
-/

open Matrix
open scoped ComplexOrder

namespace CS

variable {n : ℕ}

/-! ## Uniqueness -/

/-- A lower triangular complex matrix with positive diagonal and `V Vᴴ = 1` is the identity. -/
theorem eq_one_of_isLowerTriangular_of_mul_conjTranspose_self_eq_one
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V.IsLowerTriangular) (hpos : ∀ i, 0 < V i i)
    (h : V * Vᴴ = 1) : V = 1 := by
  ext i j
  induction j using WellFoundedLT.induction generalizing i with
  | _ j ih =>
    have hcol (i : Fin n) : (V * Vᴴ) i j = V i j * star (V j j) := by
      simp only [Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_eq_single j (fun k _ hkj => ?_) (by simp)
      rcases hkj.lt_or_gt with hk | hk
      · rw [ih k hk j, one_apply_ne hk.ne', star_zero, mul_zero]
      · rw [hV hk, star_zero, mul_zero]
    have hjj : V j j = 1 := by
      obtain ⟨hre, him⟩ := Complex.pos_iff.1 (hpos j)
      have hVjj : V j j = ((V j j).re : ℂ) := Complex.ext rfl (by simp [← him])
      have h1 : V j j * star (V j j) = 1 := by rw [← hcol, h, one_apply_eq]
      rw [hVjj, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_one] at h1
      rcases mul_self_eq_one_iff.1 (Complex.ofReal_injective h1) with h2 | h2
      · rw [hVjj, h2, Complex.ofReal_one]
      · linarith
    obtain rfl | hij := eq_or_ne i j
    · rw [one_apply_eq, hjj]
    · have h' := hcol i
      rw [h, one_apply_ne hij, hjj, star_one, mul_one] at h'
      rw [one_apply_ne hij, h']

/-- `A S Aᴴ = 1` forces `det A` to be a unit. -/
theorem isUnit_det_of_mul_mul_conjTranspose_eq_one {A S : Matrix (Fin n) (Fin n) ℂ}
    (h : A * S * Aᴴ = 1) : IsUnit A.det := by
  have h' := congrArg det h
  rw [det_mul, det_mul, det_one, mul_assoc] at h'
  exact IsUnit.of_mul_eq_one _ h'

/-- `A S Aᴴ = 1` gives `S = A⁻¹ (A⁻¹)ᴴ`. -/
theorem eq_inv_mul_conjTranspose_inv_of_mul_mul_conjTranspose_eq_one
    {A S : Matrix (Fin n) (Fin n) ℂ} (h : A * S * Aᴴ = 1) : S = A⁻¹ * (A⁻¹)ᴴ := by
  have hA := isUnit_det_of_mul_mul_conjTranspose_eq_one h
  have hAH : IsUnit Aᴴ.det := by rw [det_conjTranspose]; exact hA.star
  calc S = (A⁻¹ * A) * S * (Aᴴ * Aᴴ⁻¹) := by
          rw [nonsing_inv_mul A hA, mul_nonsing_inv Aᴴ hAH, Matrix.one_mul, Matrix.mul_one]
    _ = A⁻¹ * (A * S * Aᴴ) * Aᴴ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A⁻¹)ᴴ := by rw [h, Matrix.mul_one, conjTranspose_nonsing_inv]

/-- `A S Aᴴ = 1` forces `S` to be positive definite. -/
theorem posDef_of_mul_mul_conjTranspose_eq_one {A S : Matrix (Fin n) (Fin n) ℂ}
    (h : A * S * Aᴴ = 1) : S.PosDef := by
  have hA := isUnit_det_of_mul_mul_conjTranspose_eq_one h
  have hU : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det A).2 hA)
  rw [eq_inv_mul_conjTranspose_inv_of_mul_mul_conjTranspose_eq_one h]
  have := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := (1 : Matrix (Fin n) (Fin n) ℂ))
    hU).2 PosDef.one
  simpa [star_eq_conjTranspose] using this

/-- **Uniqueness of the inverse Cholesky factor**: two lower triangular matrices `A`, `B` with
positive diagonals and `A S Aᴴ = 1 = B S Bᴴ` are equal. -/
theorem eq_of_isLowerTriangular_of_mul_mul_conjTranspose_eq_one
    {A B S : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular)
    (hApos : ∀ i, 0 < A i i) (hBpos : ∀ i, 0 < B i i) (hAS : A * S * Aᴴ = 1)
    (hBS : B * S * Bᴴ = 1) : A = B := by
  have hAdet := isUnit_det_of_mul_mul_conjTranspose_eq_one hAS
  let := invertibleOfIsUnitDet A hAdet
  have hAinv : A⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hA
  have hVpos : ∀ i, 0 < (B * A⁻¹) i i := fun i => by
    rw [mul_apply_diag_of_isLowerTriangular hB hAinv i,
      eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isLowerTriangular hA i)]
    exact mul_pos (hBpos i) (RCLike.inv_pos.2 (hApos i))
  have hVV : B * A⁻¹ * (B * A⁻¹)ᴴ = 1 := by
    calc B * A⁻¹ * (B * A⁻¹)ᴴ = B * (A⁻¹ * (A⁻¹)ᴴ) * Bᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← eq_inv_mul_conjTranspose_inv_of_mul_mul_conjTranspose_eq_one hAS, hBS]
  have hV1 := eq_one_of_isLowerTriangular_of_mul_conjTranspose_self_eq_one (hB.mul hAinv) hVpos hVV
  calc A = 1 * A := (Matrix.one_mul A).symm
    _ = B * A⁻¹ * A := by rw [hV1]
    _ = B := by rw [Matrix.mul_assoc, nonsing_inv_mul A hAdet, Matrix.mul_one]

/-! ## Existence: the normalised LDL factor -/

/-- The inverse Cholesky factor `A = D^{-1/2} L⁻¹` of a positive definite `S`, where
`L⁻¹ S (L⁻¹)ᴴ = D` is Mathlib's LDL decomposition (`LDL.diag_eq_lowerInv_conj`). -/
noncomputable def ldlCoeff {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun j => (((√(LDL.diagEntries hS j).re)⁻¹ : ℝ) : ℂ)) * LDL.lowerInv hS

/-- `D^{-1/2} L⁻¹` is lower triangular. -/
theorem isLowerTriangular_ldlCoeff {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    (ldlCoeff hS).IsLowerTriangular :=
  (blockTriangular_diagonal _).mul (LDL.isLowerTriangular_lowerInv hS)

/-- The diagonal of `D^{-1/2} L⁻¹` is `D^{-1/2}` (the diagonal of `L⁻¹` is `1`). -/
theorem ldlCoeff_apply_self {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) (j : Fin n) :
    ldlCoeff hS j j = (((√(LDL.diagEntries hS j).re)⁻¹ : ℝ) : ℂ) := by
  rw [ldlCoeff, diagonal_mul, LDL.lowerInv_apply_diag, mul_one]

/-- The diagonal of `D^{-1/2} L⁻¹` is positive. -/
theorem ldlCoeff_apply_self_pos {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) (j : Fin n) :
    0 < ldlCoeff hS j j := by
  rw [ldlCoeff_apply_self]
  exact Complex.zero_lt_real.2
    (inv_pos.2 (Real.sqrt_pos.2 (Complex.pos_iff.1 (LDL.diagEntries_pos hS j)).1))

/-- `A S Aᴴ = D^{-1/2} D D^{-1/2} = 1` for `A = D^{-1/2} L⁻¹`. -/
theorem ldlCoeff_mul_mul_conjTranspose {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    ldlCoeff hS * S * (ldlCoeff hS)ᴴ = 1 := by
  set d : Fin n → ℂ := fun j => (((√(LDL.diagEntries hS j).re)⁻¹ : ℝ) : ℂ) with hd
  have hc : ∀ j, d j * LDL.diagEntries hS j * star (d j) = 1 := fun j => by
    obtain ⟨hre, him⟩ := Complex.pos_iff.1 (LDL.diagEntries_pos hS j)
    set r := (LDL.diagEntries hS j).re
    have hD : LDL.diagEntries hS j = (r : ℂ) := Complex.ext rfl (by simp [r, ← him])
    have h : (√r)⁻¹ * r * (√r)⁻¹ = 1 := by
      have h0 := (Real.sqrt_pos.2 hre).ne'
      field_simp
      exact (Real.sq_sqrt hre.le).symm
    simp only [hd, hD, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast h
  calc ldlCoeff hS * S * (ldlCoeff hS)ᴴ
      = diagonal d * (LDL.lowerInv hS * S * (LDL.lowerInv hS)ᴴ) * (diagonal d)ᴴ := by
        simp only [ldlCoeff, d, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [← LDL.diag_eq_lowerInv_conj, LDL.diag, diagonal_conjTranspose, diagonal_mul_diagonal,
          diagonal_mul_diagonal, ← diagonal_one]
        exact congrArg diagonal (funext fun j => by simpa [Pi.star_apply] using hc j)

/-- **Existence of the inverse Cholesky factor**: a positive definite `S` admits a lower
triangular `A` with positive diagonal and `A S Aᴴ = 1`. -/
theorem exists_isLowerTriangular_mul_mul_conjTranspose_eq_one {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerTriangular ∧ (∀ j, 0 < A j j) ∧ A * S * Aᴴ = 1 :=
  ⟨ldlCoeff hS, isLowerTriangular_ldlCoeff hS, ldlCoeff_apply_self_pos hS,
    ldlCoeff_mul_mul_conjTranspose hS⟩

end CS
