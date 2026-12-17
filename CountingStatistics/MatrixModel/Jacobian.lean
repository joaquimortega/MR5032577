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
  ext k l
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy k l with h | h | h
  · have hA := TauCeti.spectralAngularFDeriv_apply a b ⟨(k, l), h⟩
    simp only [angularMatrix, Matrix.of_apply, h, dite_true]
    rw [hA]
    dsimp only
    simp only [relFrameDeriv]
    ring
  · subst h
    simp [angularMatrix, mul_comm]
  · have hA := TauCeti.spectralAngularFDeriv_apply a b ⟨(l, k), h⟩
    have hst := congrFun (congrFun (TauCeti.star_fderiv_relativeFrame a b) k) l
    rw [Matrix.star_apply, Matrix.neg_apply] at hst
    simp only [angularMatrix, Matrix.of_apply, not_lt.2 h.le, h, dite_true, dite_false]
    rw [hA]
    dsimp only
    simp only [relFrameDeriv]
    rw [hst]
    ring

/-- The algebraic identity behind the moving frame:
`Φ_U(y) = κ_{U E(a)}(R(y) diag(λ_y) R(y)ᴴ)`, `R(y) = E(a)ᴴ E(a_y)`, `a = paramAngle x`. -/
theorem normalChart_eq_conjMap_relative (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x y : ParamSpace n) :
    normalChart U y = conjMap (U * TauCeti.expStrictUpper (paramAngle x))
      (ofMatrix (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ)
        (TauCeti.relativeFrame (paramAngle x) (paramAngle y)) (Matrix.diagonal (paramEig y)))) := by
  apply toMatrix_injective
  have hu : (TauCeti.expStrictUpper (paramAngle x) : Matrix (Fin n) (Fin n) ℂ) *
      star (TauCeti.expStrictUpper (paramAngle x) : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (TauCeti.expStrictUpper (paramAngle x)).property
  have hc : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      (TauCeti.expStrictUpper (paramAngle x) : Matrix (Fin n) (Fin n) ℂ) *
        (star (TauCeti.expStrictUpper (paramAngle x) : Matrix (Fin n) (Fin n) ℂ) * X) = X :=
    fun X => by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [toMatrix_normalChart, toMatrix_conjMap, toMatrix_ofMatrix, Unitary.conjStarAlgAut_apply,
    TauCeti.coe_relativeFrame]
  simp only [Submonoid.coe_mul, star_mul, star_star, Matrix.mul_assoc, hc]

theorem toMatrix_gapLinear (d : Fin n → ℂ) (v : ParamSpace n) :
    toMatrix (gapLinear d v) = Matrix.diagonal (paramEig v) + angularMatrix d (paramAngle v) :=
  rfl

theorem paramEig_symm (p : (Fin n → ℂ) × (TauCeti.FinStrictUpper n → ℂ)) :
    paramEig ((paramEquiv n).symm p) = p.1 := by
  have h := (paramEquiv n).apply_symm_apply p
  rw [paramEquiv_apply] at h
  exact congrArg Prod.fst h

theorem paramAngle_symm (p : (Fin n → ℂ) × (TauCeti.FinStrictUpper n → ℂ)) :
    paramAngle ((paramEquiv n).symm p) = p.2 := by
  have h := (paramEquiv n).apply_symm_apply p
  rw [paramEquiv_apply] at h
  exact congrArg Prod.snd h

theorem paramEig_gapGram (d : Fin n → ℂ) (v : ParamSpace n) :
    paramEig (gapGram d v) = paramEig v := by
  simp [gapGram, paramEig_symm]

theorem paramAngle_gapGram (d : Fin n → ℂ) (v : ParamSpace n) (ij : TauCeti.FinStrictUpper n) :
    paramAngle (gapGram d v) ij = ((2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2 : ℝ) : ℂ) *
      paramAngle v ij := by
  simp [gapGram, paramAngle_symm, gapScale, Complex.real_smul]

theorem paramEig_angularShear (a : TauCeti.FinStrictUpper n → ℂ) (v : ParamSpace n) :
    paramEig (angularShear a v) = paramEig v := by
  simp [angularShear, paramEig_symm]

theorem paramAngle_angularShear (a : TauCeti.FinStrictUpper n → ℂ) (v : ParamSpace n) :
    paramAngle (angularShear a v) = TauCeti.spectralAngularFDeriv a (paramAngle v) := by
  simp [angularShear, paramAngle_symm]

section L2

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- The derivative of `y ↦ R(y) diag(λ_y) R(y)ᴴ` at `x` (where `R(x) = 1`) is `L_λ ∘ S_a`
(`HasFDerivAt.unitary_conj_of_eq_one` and `CS.relFrameDeriv_commutator`). -/
theorem hasFDerivAt_relative (x : ParamSpace n) :
    HasFDerivAt (fun y : ParamSpace n => ofMatrix (Unitary.conjStarAlgAut ℝ
        (Matrix (Fin n) (Fin n) ℂ) (TauCeti.relativeFrame (paramAngle x) (paramAngle y))
          (Matrix.diagonal (paramEig y))))
      (LinearMap.toContinuousLinearMap (gapLinear (paramEig x)) ∘L angularShear (paramAngle x))
      x := by
  have hFa : HasFDerivAt (fun c => (TauCeti.relativeFrame (paramAngle x) c :
      Matrix (Fin n) (Fin n) ℂ))
      (fderiv ℝ (fun c => (TauCeti.relativeFrame (paramAngle x) c : Matrix (Fin n) (Fin n) ℂ))
        (paramAngle x)) (paramAngle x) :=
    ((TauCeti.contDiff_relativeFrame (paramAngle x) (k := 1)).differentiable one_ne_zero
      (paramAngle x)).hasFDerivAt
  let Pa : ParamSpace n →L[ℝ] (TauCeti.FinStrictUpper n → ℂ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (paramEquiv n).toContinuousLinearMap
  let Pe : ParamSpace n →L[ℝ] (Fin n → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (paramEquiv n).toContinuousLinearMap
  have hF := hFa.comp x (Pa.hasFDerivAt)
  have hD := ((Matrix.diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.comp Pe).hasFDerivAt
    (x := x)
  have hU := hF.unitary_conj_of_eq_one hD
    (.of_forall fun y => (TauCeti.relativeFrame _ _).property)
    (by
      change (TauCeti.relativeFrame (paramAngle x) (paramAngle x) : Matrix (Fin n) (Fin n) ℂ) = 1
      rw [TauCeti.relativeFrame_self]
      rfl)
  have h := (ofMatrixCLM (n := n)).hasFDerivAt.comp x hU
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp only [Unitary.conjStarAlgAut_apply, Function.comp_apply, coe_ofMatrixCLM]
    rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    have hc := relFrameDeriv_commutator (paramAngle x) (paramAngle v) (paramEig x)
    apply toMatrix_injective
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.diagonalLinearMap_apply, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_sub, add_apply, coe_ofMatrixCLM, sub_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', gapLinear, LinearMap.coe_mk,
      AddHom.coe_mk, paramEig_angularShear, paramAngle_angularShear, toMatrix_ofMatrix]
    rw [← hc]
    rfl

end L2

/-- **The differential of the normal chart**: `DΦ_U(x) = κ_W ∘ L_λ ∘ S_a`, `W = U E(a)`. -/
theorem hasFDerivAt_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    HasFDerivAt (normalChart U)
      (LinearMap.toContinuousLinearMap
          ((conjLinear (U * TauCeti.expStrictUpper (paramAngle x))).comp
            (gapLinear (paramEig x))) ∘L angularShear (paramAngle x)) x := by
  have h := (LinearMap.toContinuousLinearMap
    (conjLinear (U * TauCeti.expStrictUpper (paramAngle x)))).hasFDerivAt.comp x
      (hasFDerivAt_relative x)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · exact normalChart_eq_conjMap_relative U x y
  · exact ContinuousLinearMap.ext fun v => rfl

/-! ## The normal Jacobian -/

/-- The real inner product of the parameter space in coordinates. -/
theorem real_inner_paramSpace (v w : ParamSpace n) :
    inner ℝ v w = ∑ i, (star (paramEig v i) * paramEig w i).re +
      ∑ ij, (star (paramAngle v ij) * paramAngle w ij).re := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [Complex.inner, mul_comm] <;> rfl

/-- A product over the strictly increasing pairs is a product over `i` and `j ∈ Ioi i`. -/
theorem prod_finStrictUpper_eq_prod_Ioi {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    ∏ ij : TauCeti.FinStrictUpper n, f ij.val.1 ij.val.2 =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2)
      (by simp) (fun x : Fin n × Fin n => f x.1 x.2), Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]

/-- A sum over the strictly increasing pairs is a sum over `i` and `j ∈ Ioi i`. -/
theorem sum_finStrictUpper_eq_sum_Ioi {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M) :
    ∑ ij : TauCeti.FinStrictUpper n, f ij.val.1 ij.val.2 =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2)
      (by simp) (fun x : Fin n × Fin n => f x.1 x.2), Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- Entry identity behind `sum_re_star_angularMatrix_mul`. -/
theorem re_star_mul_add_re_star_mul (w x y : ℂ) :
    (star (w * x) * (w * y)).re + (star (w * star x) * (w * star y)).re =
      2 * ‖w‖ ^ 2 * (star x * y).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [star_mul', Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The Frobenius pairing of two angular matrices:
`Re ∑_{k,l} conj(A_kl) B_kl = ∑_{i<j} 2|λ_j - λ_i|² Re(conj ξ_ij η_ij)`. -/
theorem sum_re_star_angularMatrix_mul (d : Fin n → ℂ) (ξ η : TauCeti.FinStrictUpper n → ℂ) :
    ∑ k, ∑ l, (star (angularMatrix d ξ k l) * angularMatrix d η k l).re =
      ∑ ij : TauCeti.FinStrictUpper n,
        2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2 * (star (ξ ij) * η ij).re := by
  classical
  set g : Fin n → Fin n → ℝ := fun k l =>
    (star (angularMatrix d ξ k l) * angularMatrix d η k l).re with hg
  have hsplit : ∀ k, ∑ l, g k l =
      g k k + (∑ l ∈ Finset.Ioi k, g k l + ∑ l ∈ Finset.Iio k, g k l) := fun k => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_erase_univ_eq_sum_Ioi_add_sum_Iio]
  have hdiag : ∀ k, g k k = 0 := fun k => by simp [hg, angularMatrix]
  change ∑ k, ∑ l, g k l = _
  simp_rw [hsplit, Finset.sum_add_distrib, hdiag]
  rw [Finset.sum_sum_Iio_eq_sum_sum_Ioi (fun k l => g k l)]
  simp only [Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  let f : Fin n → Fin n → ℝ := fun i j =>
    if h : i < j then 2 * ‖d j - d i‖ ^ 2 * (star (ξ ⟨(i, j), h⟩) * η ⟨(i, j), h⟩).re else 0
  have hf := sum_finStrictUpper_eq_sum_Ioi f
  have hf' : ∑ ij : TauCeti.FinStrictUpper n, f ij.val.1 ij.val.2 =
      ∑ ij : TauCeti.FinStrictUpper n,
        2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2 * (star (ξ ij) * η ij).re :=
    Finset.sum_congr rfl fun ij _ => by simp [f, ij.property]
  rw [← hf', hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.1 hj
  simp only [hg, f, angularMatrix, Matrix.of_apply, hij, not_lt.2 hij.le, dite_true, dite_false]
  exact re_star_mul_add_re_star_mul _ _ _

/-- The Frobenius pairing of a diagonal and an angular matrix vanishes (disjoint supports). -/
theorem sum_re_star_diagonal_mul_angularMatrix (μ : Fin n → ℂ) (d : Fin n → ℂ)
    (η : TauCeti.FinStrictUpper n → ℂ) :
    ∑ k, ∑ l, (star (Matrix.diagonal μ k l) * angularMatrix d η k l).re = 0 := by
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases h : k = l
  · subst h
    simp [angularMatrix]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- The Frobenius pairing of an angular and a diagonal matrix vanishes (disjoint supports). -/
theorem sum_re_star_angularMatrix_mul_diagonal (d : Fin n → ℂ) (ξ : TauCeti.FinStrictUpper n → ℂ)
    (μ : Fin n → ℂ) :
    ∑ k, ∑ l, (star (angularMatrix d ξ k l) * Matrix.diagonal μ k l).re = 0 := by
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases h : k = l
  · subst h
    simp [angularMatrix]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- `⟪L_λ v, L_λ w⟫ = ⟪(gapGram λ) v, w⟫`. -/
theorem inner_gapLinear (d : Fin n → ℂ) (v w : ParamSpace n) :
    inner ℝ (gapLinear d v) (gapLinear d w) = inner ℝ (gapGram d v) w := by
  rw [real_inner_eq_sum_toMatrix, real_inner_paramSpace, toMatrix_gapLinear,
    toMatrix_gapLinear, paramEig_gapGram]
  simp only [Matrix.add_apply, star_add, add_mul, mul_add, Complex.add_re, Finset.sum_add_distrib,
    sum_re_star_diagonal_mul_angularMatrix, sum_re_star_angularMatrix_mul_diagonal,
    sum_re_star_angularMatrix_mul, paramAngle_gapGram]
  have hdd : ∑ k, ∑ l, (star (Matrix.diagonal (paramEig v) k l) *
      Matrix.diagonal (paramEig w) k l).re = ∑ i, (star (paramEig v i) * paramEig w i).re := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Matrix.diagonal_apply_ne _ hl.symm]
    · simp
  rw [hdd, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]

/-- `L_λ† L_λ = gapGram λ`. -/
theorem adjoint_comp_gapLinear (d : Fin n → ℂ) :
    (LinearMap.adjoint (gapLinear d)) ∘ₗ gapLinear d =
      (gapGram d : ParamSpace n →ₗ[ℝ] ParamSpace n) := by
  refine LinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_gapLinear]
  rfl

/-- `det (gapGram λ) = ∏_{i<j} (2|λ_j - λ_i|²)²`. -/
theorem det_gapGram (d : Fin n → ℂ) :
    (gapGram d).det = ∏ ij : TauCeti.FinStrictUpper n, (2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2) ^ 2 := by
  have e1 : gapGram d = (((paramEquiv n).symm : _ ≃L[ℝ] _) : _ →L[ℝ] _) ∘L
      ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap (gapScale d)) ∘L
        ((((paramEquiv n).symm : _ ≃L[ℝ] _).symm : _ ≃L[ℝ] _) : _ →L[ℝ] _) := rfl
  rw [e1, ContinuousLinearMap.det_conj, ContinuousLinearMap.det_prodMap,
    ContinuousLinearMap.det_id, one_mul]
  have hf : (fun ij : TauCeti.FinStrictUpper n =>
      (2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ)
        ij) = fun ij => ((2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2) • ContinuousLinearMap.id ℝ ℂ).comp
          (ContinuousLinearMap.proj ij) := by
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  rw [gapScale, hf, ContinuousLinearMap.det_pi]
  simp only [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
    Complex.finrank_real_complex]

/-- `normDet L_λ = 2^{n(n-1)/2} ∏_{i<j} |λ_j - λ_i|²`. -/
theorem normDet_gapLinear (d : Fin n → ℂ) :
    (gapLinear d).normDet =
      2 ^ n.choose 2 * ∏ ij : TauCeti.FinStrictUpper n, ‖d ij.val.2 - d ij.val.1‖ ^ 2 := by
  have h1 := LinearMap.normDet_sq (gapLinear d)
  rw [adjoint_comp_gapLinear] at h1
  have h2 : (gapLinear d).normDet ^ 2 =
      (∏ ij : TauCeti.FinStrictUpper n, (2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2)) ^ 2 := by
    rw [← Finset.prod_pow, ← det_gapGram]
    simpa only [RCLike.ofReal_real_eq_id, id] using h1
  have h3 := (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
    (Finset.prod_nonneg fun ij _ => by positivity)).1 h2
  rw [h3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    TauCeti.card_finStrictUpper]

/-- `det S_a = det A_a`. -/
theorem det_angularShear (a : TauCeti.FinStrictUpper n → ℂ) :
    (angularShear a).det = (TauCeti.spectralAngularFDeriv a).det := by
  have e1 : angularShear a = (((paramEquiv n).symm : _ ≃L[ℝ] _) : _ →L[ℝ] _) ∘L
      ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap (TauCeti.spectralAngularFDeriv a)) ∘L
        ((((paramEquiv n).symm : _ ≃L[ℝ] _).symm : _ ≃L[ℝ] _) : _ →L[ℝ] _) := rfl
  rw [e1, ContinuousLinearMap.det_conj, ContinuousLinearMap.det_prodMap,
    ContinuousLinearMap.det_id, one_mul]

/-- Unitary conjugation preserves the norm. -/
theorem norm_conjLinear (W : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    ‖conjLinear W M‖ = ‖M‖ := by
  exact norm_conjMap W M

/-- Composing with the isometry `κ_W` does not change `normDet`. -/
theorem normDet_conjLinear_comp (W : Matrix.unitaryGroup (Fin n) ℂ)
    (L : ParamSpace n →ₗ[ℝ] MatrixSpace n) :
    ((conjLinear W).comp L).normDet = L.normDet := by
  let κ : MatrixSpace n →ₗᵢ[ℝ] MatrixSpace n :=
    { conjLinear W with norm_map' := norm_conjLinear W }
  change (conjLinear W ∘ₗ L).normDet = L.normDet
  rw [LinearMap.normDet_comp L (conjLinear W)]
  have h : (conjLinear W).domRestrict L.range = (κ.comp L.range.subtypeₗᵢ).toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [h, LinearIsometry.normDet_eq_one, one_mul]

/-- **(i) The Jacobian of the normal chart**:
`normDet DΦ_U(x) = 2^{n(n-1)/2} ∏_{i<j} |λ_j - λ_i|² |det A_a|`. -/
theorem normDet_fderiv_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    (fderiv ℝ (normalChart U) x : ParamSpace n →ₗ[ℝ] MatrixSpace n).normDet =
      2 ^ n.choose 2 * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
        |(TauCeti.spectralAngularFDeriv (paramAngle x)).det| := by
  rw [(hasFDerivAt_normalChart U x).fderiv]
  set W := U * TauCeti.expStrictUpper (paramAngle x)
  have e : (↑(LinearMap.toContinuousLinearMap ((conjLinear W).comp (gapLinear (paramEig x))) ∘L
      angularShear (paramAngle x)) : ParamSpace n →ₗ[ℝ] MatrixSpace n) =
      ((conjLinear W).comp (gapLinear (paramEig x))) ∘ₗ
        (angularShear (paramAngle x) : ParamSpace n →ₗ[ℝ] ParamSpace n) := rfl
  rw [e, LinearMap.normDet_comp_of_finrank_eq _ _ rfl, normDet_conjLinear_comp,
    normDet_gapLinear, LinearMap.normDet_eq_abs_det]
  have h2 : ((angularShear (paramAngle x) : ParamSpace n →ₗ[ℝ] ParamSpace n)).det =
      (TauCeti.spectralAngularFDeriv (paramAngle x)).det := det_angularShear _
  rw [h2, prod_finStrictUpper_eq_prod_Ioi (fun i j => ‖paramEig x j - paramEig x i‖ ^ 2),
    mul_assoc]

/-- The differential of the chart is injective at a point with distinct eigenvalues and
invertible angular differential. -/
theorem injective_fderiv_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) {x : ParamSpace n}
    (hx : Function.Injective (paramEig x))
    (ha : (TauCeti.spectralAngularFDeriv (paramAngle x)).det ≠ 0) :
    Function.Injective (fderiv ℝ (normalChart U) x) := by
  have h := normDet_fderiv_normalChart U x
  have hne : (fderiv ℝ (normalChart U) x : ParamSpace n →ₗ[ℝ] MatrixSpace n).normDet ≠ 0 := by
    rw [h]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_) ?_
    · refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hx.ne (Finset.mem_Ioi.1 hj).ne')))
    · exact abs_ne_zero.2 ha
  exact ((fderiv ℝ (normalChart U) x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hne

end

end CS
