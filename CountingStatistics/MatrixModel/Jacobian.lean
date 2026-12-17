/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Chart
import TauCeti.Analysis.Calculus.FDeriv.Unitary
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The Jacobian of the normal chart (module M17, step (i))

In the moving frame `W = U E(a)` the differential of the normal chart at `x = (λ, a)` is

  `DΦ_U(x) = κ_W ∘ L_λ ∘ S_a`,

where `S_a = ι⁻¹ ∘ (id × A_a) ∘ ι` (`A_a = TauCeti.spectralAngularFDeriv a`),
`L_λ(μ, ξ) = diag(μ) + ∑_{i<j} (λ_j - λ_i)(ξ_ij E_ij + conj(ξ_ij) E_ji)` (`CS.gapLinear`) and
`κ_W` is unitary conjugation.  `L_λ† L_λ` is diagonal with entries `1` and `2|λ_j - λ_i|²`,
so `normDet L_λ = 2^{n(n-1)/2} ∏_{i<j} |λ_i - λ_j|²` and

  `normDet DΦ_U(x) = 2^{n(n-1)/2} ∏_{i<j} |λ_i - λ_j|² |det A_a|`.

Blueprint: `blueprint/M17_MatrixModel.md` §4.4.
-/

open MeasureTheory Set Polynomial Metric
open scoped ENNReal NNReal Matrix

namespace CS

noncomputable section

variable {n : ℕ}

/-! ## The linear maps of the factorisation -/

/-- The off-diagonal part of `L_λ`: the matrix with entries `(λ_l - λ_k) ξ_kl` above the
diagonal, `(λ_k - λ_l) conj(ξ_lk)` below it, and `0` on it. -/
def angularMatrix (d : Fin n → ℂ) (ξ : TauCeti.FinStrictUpper n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l =>
    if h : k < l then (d l - d k) * ξ ⟨(k, l), h⟩
    else if h' : l < k then (d k - d l) * star (ξ ⟨(l, k), h'⟩) else 0

theorem angularMatrix_add (d : Fin n → ℂ) (ξ η : TauCeti.FinStrictUpper n → ℂ) :
    angularMatrix d (ξ + η) = angularMatrix d ξ + angularMatrix d η := by
  ext k l
  simp only [angularMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, star_add]
  split_ifs <;> ring

theorem angularMatrix_smul (d : Fin n → ℂ) (c : ℝ) (ξ : TauCeti.FinStrictUpper n → ℂ) :
    angularMatrix d (c • ξ) = c • angularMatrix d ξ := by
  ext k l
  simp only [angularMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
    Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  split_ifs <;> ring

theorem paramEig_add (v w : ParamSpace n) : paramEig (v + w) = paramEig v + paramEig w := rfl

theorem paramAngle_add (v w : ParamSpace n) :
    paramAngle (v + w) = paramAngle v + paramAngle w := rfl

theorem paramEig_smul (c : ℝ) (v : ParamSpace n) : paramEig (c • v) = c • paramEig v := rfl

theorem paramAngle_smul (c : ℝ) (v : ParamSpace n) : paramAngle (c • v) = c • paramAngle v :=
  rfl

/-- `L_λ : (μ, ξ) ↦ diag(μ) + angularMatrix λ ξ` (blueprint §4.4). -/
def gapLinear (d : Fin n → ℂ) : ParamSpace n →ₗ[ℝ] MatrixSpace n where
  toFun v := ofMatrix (Matrix.diagonal (paramEig v) + angularMatrix d (paramAngle v))
  map_add' v w := by
    apply toMatrix_injective
    ext i j
    simp only [toMatrix_add, toMatrix_ofMatrix, paramEig_add, paramAngle_add, angularMatrix_add,
      Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    apply toMatrix_injective
    ext i j
    simp only [toMatrix_smul, toMatrix_ofMatrix, paramEig_smul, paramAngle_smul,
      angularMatrix_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Pi.smul_apply, RingHom.id_apply, smul_add]
    split_ifs <;> simp

/-- `x ↦ (λ, (2|λ_j - λ_i|² ξ_ij)_{i<j})` on the angular factor. -/
def gapScale (d : Fin n → ℂ) :
    (TauCeti.FinStrictUpper n → ℂ) →L[ℝ] (TauCeti.FinStrictUpper n → ℂ) :=
  ContinuousLinearMap.pi fun ij : TauCeti.FinStrictUpper n =>
    (2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2) • ContinuousLinearMap.proj (R := ℝ) ij

/-- The Gram operator `L_λ† L_λ = ι⁻¹ ∘ (id × gapScale λ) ∘ ι`. -/
def gapGram (d : Fin n → ℂ) : ParamSpace n →L[ℝ] ParamSpace n :=
  (paramEquiv n).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap (gapScale d)) ∘L
      (paramEquiv n).toContinuousLinearMap

/-- `S_a = ι⁻¹ ∘ (id × A_a) ∘ ι`, the angular differential acting on the angular coordinates. -/
def angularShear (a : TauCeti.FinStrictUpper n → ℂ) : ParamSpace n →L[ℝ] ParamSpace n :=
  (paramEquiv n).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap (TauCeti.spectralAngularFDeriv a)) ∘L
      (paramEquiv n).toContinuousLinearMap

/-- Unitary conjugation `κ_W` as a real-linear map of `ℂ^{n×n}`. -/
def conjLinear (W : Matrix.unitaryGroup (Fin n) ℂ) : MatrixSpace n →ₗ[ℝ] MatrixSpace n where
  toFun := conjMap W
  map_add' M M' := by
    simp only [conjMap, toMatrix_add, Matrix.mul_add, Matrix.add_mul, ofMatrix_add]
  map_smul' c M := by
    simp only [conjMap, toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, ofMatrix_smul,
      RingHom.id_apply]

/-! ## The derivative in the moving frame -/

/-- The derivative `K(b)` of the relative frame `c ↦ E(a)ᴴ E(c)` at `c = a` in the direction
`b`; it is skew-Hermitian and its strict upper entries are `A_a b`. -/
def relFrameDeriv (a b : TauCeti.FinStrictUpper n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fderiv ℝ (fun c => (TauCeti.relativeFrame a c : Matrix (Fin n) (Fin n) ℂ)) a b

/-- The commutator `K D - D K` with `D = diag(λ)` is `angularMatrix λ (A_a b)`. -/
theorem relFrameDeriv_commutator (a b : TauCeti.FinStrictUpper n → ℂ) (d : Fin n → ℂ) :
    relFrameDeriv a b * Matrix.diagonal d - Matrix.diagonal d * relFrameDeriv a b =
      angularMatrix d (TauCeti.spectralAngularFDeriv a b) := by
  sorry

/-- The algebraic identity behind the moving frame:
`Φ_U(y) = κ_{U E(a)}(R(y) diag(λ_y) R(y)ᴴ)`, `R(y) = E(a)ᴴ E(a_y)`, `a = paramAngle x`. -/
theorem normalChart_eq_conjMap_relative (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x y : ParamSpace n) :
    normalChart U y = conjMap (U * TauCeti.expStrictUpper (paramAngle x))
      (ofMatrix (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ)
        (TauCeti.relativeFrame (paramAngle x) (paramAngle y)) (Matrix.diagonal (paramEig y)))) := by
  sorry

/-- The derivative of `y ↦ R(y) diag(λ_y) R(y)ᴴ` at `x` (where `R(x) = 1`) is `L_λ ∘ S_a`
(`HasFDerivAt.unitary_conj_of_eq_one` and `CS.relFrameDeriv_commutator`). -/
theorem hasFDerivAt_relative (x : ParamSpace n) :
    HasFDerivAt (fun y : ParamSpace n => ofMatrix (Unitary.conjStarAlgAut ℝ
        (Matrix (Fin n) (Fin n) ℂ) (TauCeti.relativeFrame (paramAngle x) (paramAngle y))
          (Matrix.diagonal (paramEig y))))
      (LinearMap.toContinuousLinearMap (gapLinear (paramEig x)) ∘L angularShear (paramAngle x))
      x := by
  sorry

/-- **The differential of the normal chart**: `DΦ_U(x) = κ_W ∘ L_λ ∘ S_a`, `W = U E(a)`. -/
theorem hasFDerivAt_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    HasFDerivAt (normalChart U)
      (LinearMap.toContinuousLinearMap
          ((conjLinear (U * TauCeti.expStrictUpper (paramAngle x))).comp
            (gapLinear (paramEig x))) ∘L angularShear (paramAngle x)) x := by
  sorry

/-! ## The normal Jacobian -/

/-- The real inner product of the parameter space in coordinates. -/
theorem real_inner_paramSpace (v w : ParamSpace n) :
    inner ℝ v w = ∑ i, (star (paramEig v i) * paramEig w i).re +
      ∑ ij, (star (paramAngle v ij) * paramAngle w ij).re := by
  sorry

/-- The Frobenius pairing of two angular matrices:
`Re ∑_{k,l} conj(A_kl) B_kl = ∑_{i<j} 2|λ_j - λ_i|² Re(conj ξ_ij η_ij)`. -/
theorem sum_re_star_angularMatrix_mul (d : Fin n → ℂ) (ξ η : TauCeti.FinStrictUpper n → ℂ) :
    ∑ k, ∑ l, (star (angularMatrix d ξ k l) * angularMatrix d η k l).re =
      ∑ ij : TauCeti.FinStrictUpper n,
        2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2 * (star (ξ ij) * η ij).re := by
  sorry

/-- The Frobenius pairing of a diagonal and an angular matrix vanishes (disjoint supports). -/
theorem sum_re_star_diagonal_mul_angularMatrix (μ : Fin n → ℂ) (d : Fin n → ℂ)
    (η : TauCeti.FinStrictUpper n → ℂ) :
    ∑ k, ∑ l, (star (Matrix.diagonal μ k l) * angularMatrix d η k l).re = 0 := by
  sorry

/-- The Frobenius pairing of an angular and a diagonal matrix vanishes (disjoint supports). -/
theorem sum_re_star_angularMatrix_mul_diagonal (d : Fin n → ℂ) (ξ : TauCeti.FinStrictUpper n → ℂ)
    (μ : Fin n → ℂ) :
    ∑ k, ∑ l, (star (angularMatrix d ξ k l) * Matrix.diagonal μ k l).re = 0 := by
  sorry

/-- `⟪L_λ v, L_λ w⟫ = ⟪(gapGram λ) v, w⟫`. -/
theorem inner_gapLinear (d : Fin n → ℂ) (v w : ParamSpace n) :
    inner ℝ (gapLinear d v) (gapLinear d w) = inner ℝ (gapGram d v) w := by
  sorry

/-- `L_λ† L_λ = gapGram λ`. -/
theorem adjoint_comp_gapLinear (d : Fin n → ℂ) :
    (LinearMap.adjoint (gapLinear d)) ∘ₗ gapLinear d =
      (gapGram d : ParamSpace n →ₗ[ℝ] ParamSpace n) := by
  sorry

/-- `det (gapGram λ) = ∏_{i<j} (2|λ_j - λ_i|²)²`. -/
theorem det_gapGram (d : Fin n → ℂ) :
    (gapGram d).det = ∏ ij : TauCeti.FinStrictUpper n, (2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2) ^ 2 := by
  sorry

/-- `normDet L_λ = 2^{n(n-1)/2} ∏_{i<j} |λ_j - λ_i|²`. -/
theorem normDet_gapLinear (d : Fin n → ℂ) :
    (gapLinear d).normDet =
      2 ^ n.choose 2 * ∏ ij : TauCeti.FinStrictUpper n, ‖d ij.val.2 - d ij.val.1‖ ^ 2 := by
  sorry

/-- `|det S_a| = |det A_a|`. -/
theorem det_angularShear (a : TauCeti.FinStrictUpper n → ℂ) :
    (angularShear a).det = (TauCeti.spectralAngularFDeriv a).det := by
  sorry

/-- Unitary conjugation preserves the norm. -/
theorem norm_conjLinear (W : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    ‖conjLinear W M‖ = ‖M‖ := by
  exact norm_conjMap W M

/-- Composing with the isometry `κ_W` does not change `normDet`. -/
theorem normDet_conjLinear_comp (W : Matrix.unitaryGroup (Fin n) ℂ)
    (L : ParamSpace n →ₗ[ℝ] MatrixSpace n) :
    ((conjLinear W).comp L).normDet = L.normDet := by
  sorry

/-- A product over the strictly increasing pairs is a product over `i` and `j ∈ Ioi i`. -/
theorem prod_finStrictUpper_eq_prod_Ioi {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    ∏ ij : TauCeti.FinStrictUpper n, f ij.val.1 ij.val.2 =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
  sorry

/-- **(i) The Jacobian of the normal chart**:
`normDet DΦ_U(x) = 2^{n(n-1)/2} ∏_{i<j} |λ_j - λ_i|² |det A_a|`. -/
theorem normDet_fderiv_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    (fderiv ℝ (normalChart U) x : ParamSpace n →ₗ[ℝ] MatrixSpace n).normDet =
      2 ^ n.choose 2 * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
        |(TauCeti.spectralAngularFDeriv (paramAngle x)).det| := by
  sorry

/-- The differential of the chart is injective at a point with distinct eigenvalues and
invertible angular differential. -/
theorem injective_fderiv_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) {x : ParamSpace n}
    (hx : Function.Injective (paramEig x))
    (ha : (TauCeti.spectralAngularFDeriv (paramAngle x)).det ≠ 0) :
    Function.Injective (fderiv ℝ (normalChart U) x) := by
  sorry

end

end CS
