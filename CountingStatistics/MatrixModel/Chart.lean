/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralCoordinates
import TauCeti.Analysis.Matrix.Normal

/-!
# The normal chart (module M17, steps A, B, C of the blueprint)

The parametrisation `(λ, a) ↦ U E(a) diag(λ) E(a)ᴴ Uᴴ` of the normal matrices, where `λ ∈ ℂⁿ`
and `E(a) = TauCeti.expStrictUpper a` is the unitary exponential of the zero-diagonal
skew-Hermitian matrix with strict upper entries `a`.  The parameters live in the Euclidean space
`CS.ParamSpace n = EuclideanSpace ℂ (Fin n ⊕ FinStrictUpper n)` (real dimension `n² + n`).

* spectral facts (blueprint §4.1, A1–A4): characteristic polynomial of the chart, the spectral
  theorem for normal matrices, row-monomial unitaries;
* the good radius (§4.2, Lemma B): a ball `B` of angles on which the chart is injective for all
  distinct `λ`, and a neighbourhood `O` of `1` in `U(n)` contained in `E(B) · T`;
* injectivity of the chart (§4.3, C1) and the finite frame cover of `U(n)` (§4.7, G1, G2).

Blueprint: `blueprint/M17_MatrixModel.md` §4.1–4.3, §4.7.
-/

open MeasureTheory Set Polynomial Metric
open scoped ENNReal NNReal Matrix

namespace CS

noncomputable section

/-! ## The parameter space -/

/-- The parameter space `ℂⁿ × ℂ^{n(n-1)/2}` of the normal chart (eigenvalues and angles), as a
Euclidean space (the area formula needs an inner product on the source). -/
abbrev ParamSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n ⊕ TauCeti.FinStrictUpper n)

/-- The eigenvalue coordinates `λ` of a parameter. -/
def paramEig {n : ℕ} (x : ParamSpace n) : Fin n → ℂ := fun i => x (Sum.inl i)

/-- The angular coordinates `a` of a parameter. -/
def paramAngle {n : ℕ} (x : ParamSpace n) : TauCeti.FinStrictUpper n → ℂ :=
  fun ij => x (Sum.inr ij)

/-- The parameter with eigenvalues `d` and angles `a`. -/
def mkParam {n : ℕ} (d : Fin n → ℂ) (a : TauCeti.FinStrictUpper n → ℂ) : ParamSpace n :=
  WithLp.toLp 2 (Sum.elim d a)

@[simp] theorem paramEig_mkParam {n : ℕ} (d : Fin n → ℂ) (a : TauCeti.FinStrictUpper n → ℂ) :
    paramEig (mkParam d a) = d := rfl

@[simp] theorem paramAngle_mkParam {n : ℕ} (d : Fin n → ℂ) (a : TauCeti.FinStrictUpper n → ℂ) :
    paramAngle (mkParam d a) = a := rfl

@[simp] theorem mkParam_paramEig_paramAngle {n : ℕ} (x : ParamSpace n) :
    mkParam (paramEig x) (paramAngle x) = x := by
  ext s
  cases s <;> rfl

/-- The coordinate equivalence `ι : ParamSpace n ≃L[ℝ] ℂⁿ × ℂ^{n(n-1)/2}`. -/
def paramEquiv (n : ℕ) :
    ParamSpace n ≃L[ℝ] (Fin n → ℂ) × (TauCeti.FinStrictUpper n → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ⊕ TauCeti.FinStrictUpper n => ℂ)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (TauCeti.FinStrictUpper n) ℝ
      ℂ).toContinuousLinearEquiv

@[simp] theorem paramEquiv_apply {n : ℕ} (x : ParamSpace n) :
    paramEquiv n x = (paramEig x, paramAngle x) := rfl

theorem continuous_paramEig {n : ℕ} : Continuous (paramEig (n := n)) := by
  convert continuous_fst.comp (paramEquiv n).continuous using 1
  funext x
  simp

theorem continuous_paramAngle {n : ℕ} : Continuous (paramAngle (n := n)) := by
  convert continuous_snd.comp (paramEquiv n).continuous using 1
  funext x
  simp

/-- The parameter space has real dimension `n² + n`. -/
theorem finrank_paramSpace (n : ℕ) : Module.finrank ℝ (ParamSpace n) = n ^ 2 + n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
    Fintype.card_sum, Fintype.card_fin, TauCeti.card_finStrictUpper, Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  rw [hk]
  rcases n with _ | n
  · simp at hk ⊢
    omega
  · simp only [Nat.add_sub_cancel] at hk
    have : (n + 1) ^ 2 = (n + 1) * n + (n + 1) := by ring
    omega

/-! ## The chart -/

/-- The matrix `W diag(λ) Wᴴ`, `W = U E(a)`, of the normal chart in the frame `U`. -/
def normalChartMatrix {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ)
    (U * TauCeti.expStrictUpper (paramAngle x)) (Matrix.diagonal (paramEig x))

/-- **The normal chart** `Φ_U(λ, a) = U E(a) diag(λ) E(a)ᴴ Uᴴ` (blueprint §3). -/
def normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    MatrixSpace n :=
  ofMatrix (normalChartMatrix U x)

theorem toMatrix_normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    toMatrix (normalChart U x) =
      ((U * TauCeti.expStrictUpper (paramAngle x) : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (paramEig x) *
        star ((U * TauCeti.expStrictUpper (paramAngle x) : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) := by
  simp [normalChart, normalChartMatrix, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]

section Smooth

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- `ofMatrix` is smooth (for the `ℓ²` operator norm on matrices; any norm would do). -/
theorem contDiff_ofMatrix {n : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (ofMatrix (n := n)) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] MatrixSpace n :=
    { toFun := ofMatrix, map_add' := ofMatrix_add, map_smul' := ofMatrix_smul }
  exact L.toContinuousLinearMap.contDiff

/-- The chart is smooth. -/
theorem contDiff_normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (normalChart U) := by
  have ha : ContDiff ℝ k (paramAngle (n := n)) := by
    convert contDiff_snd.comp (paramEquiv n).contDiff using 1
    funext x
    simp
  have hd : ContDiff ℝ k fun x : ParamSpace n => Matrix.diagonal (paramEig x) := by
    have he : ContDiff ℝ k (paramEig (n := n)) := by
      convert contDiff_fst.comp (paramEquiv n).contDiff using 1
      funext x
      simp
    exact ((Matrix.diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.contDiff).comp he
  exact contDiff_ofMatrix.comp (Matrix.UnitaryGroup.contDiff_conjStarAlgAut_expStrictUpper U hd ha)

end Smooth

/-- `Φ_U(λ, a) = κ_{U E(a)}(diag λ)`. -/
theorem normalChart_eq_conjMap_diagonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : ParamSpace n) :
    normalChart U x = conjMap (U * TauCeti.expStrictUpper (paramAngle x))
      (ofMatrix (Matrix.diagonal (paramEig x))) := by
  apply toMatrix_injective
  rw [toMatrix_normalChart, toMatrix_conjMap, toMatrix_ofMatrix]

/-- Diagonal matrices are normal. -/
theorem ofMatrix_diagonal_mem_normalMatrices {n : ℕ} (d : Fin n → ℂ) :
    ofMatrix (Matrix.diagonal d) ∈ normalMatrices n := by
  simp only [normalMatrices, mem_ofPred_eq, toMatrix_ofMatrix, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

/-- `Φ_U = κ_U ∘ Φ_1`. -/
theorem normalChart_eq_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    normalChart U x = conjMap U (normalChart 1 x) := by
  apply toMatrix_injective
  simp [toMatrix_normalChart, Matrix.mul_assoc, star_mul]

/-- **A1.** The chart takes normal values. -/
theorem normalChart_mem_normalMatrices {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : ParamSpace n) : normalChart U x ∈ normalMatrices n := by
  rw [normalChart_eq_conjMap_diagonal]
  exact conjMap_mem_normalMatrices _ (ofMatrix_diagonal_mem_normalMatrices _)

/-- **A1.** The characteristic polynomial of `W diag(d) Wᴴ` is `∏ (X - d_i)`. -/
theorem charpoly_conj_diagonal {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (W : Matrix (Fin n) (Fin n) ℂ)).charpoly = ∏ i, (X - C (d i)) := by
  have h := Matrix.charpoly_unitary_conj (Matrix.diagonal d) (star W)
  simp only [Unitary.coe_star, star_star] at h
  rw [h, Matrix.charpoly_diagonal]

/-- **A1.** The roots of the characteristic polynomial of `W diag(d) Wᴴ` are the `d_i`. -/
theorem roots_charpoly_conj_diagonal {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℂ) :
    ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (W : Matrix (Fin n) (Fin n) ℂ)).charpoly.roots = Multiset.map d Finset.univ.val := by
  rw [charpoly_conj_diagonal]
  have h : ∏ i, (X - C (d i)) = ((Multiset.map d Finset.univ.val).map fun a => X - C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, roots_multiset_prod_X_sub_C]

/-- **A1.** The eigenvalues of `Φ_U(λ, a)` are the `λ_i`. -/
theorem roots_charpoly_normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : ParamSpace n) :
    (toMatrix (normalChart U x)).charpoly.roots = Multiset.map (paramEig x) Finset.univ.val := by
  rw [toMatrix_normalChart]
  exact roots_charpoly_conj_diagonal _ _

/-- **A2** (spectral theorem for normal matrices). -/
theorem exists_toMatrix_eq_conj_diagonal {n : ℕ} {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) :
    ∃ V : Matrix.unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℂ,
      toMatrix M = (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (V : Matrix (Fin n) (Fin n) ℂ) := by
  have : IsStarNormal (toMatrix M) := ⟨by
    simpa [Commute, SemiconjBy, Matrix.star_eq_conjTranspose] using hM.symm⟩
  obtain ⟨U, hU, d, h⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (toMatrix M)
  refine ⟨⟨U, hU⟩, d, ?_⟩
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  simp only [← h, Matrix.mul_assoc]
  rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- A family whose multiset of values has no repetition is injective. -/
theorem injective_of_nodup_map {n : ℕ} {d : Fin n → ℂ}
    (h : (Multiset.map d Finset.univ.val).Nodup) : Function.Injective d := by
  have := (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 h
  exact fun x y hxy => this x (Finset.mem_univ x) y (Finset.mem_univ y) hxy

/-- An injective family has a multiset of values without repetition. -/
theorem nodup_map_of_injective {n : ℕ} {d : Fin n → ℂ} (h : Function.Injective d) :
    (Multiset.map d Finset.univ.val).Nodup := by
  exact Multiset.Nodup.map h Finset.univ.nodup

/-! ## Row-monomial unitaries (A4) -/

/-- Each row of `W` has at most one nonzero entry. -/
def RowMonomial {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k i i', W k i ≠ 0 → W k i' ≠ 0 → i = i'

/-- **A4 (⇐).** A row-monomial unitary conjugates diagonal matrices to diagonal matrices. -/
theorem isDiag_conj_diagonal_of_rowMonomial {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    (hW : RowMonomial (W : Matrix (Fin n) (Fin n) ℂ)) (d : Fin n → ℂ) :
    ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin n) (Fin n) ℂ)).IsDiag := by
  sorry

/-- **A4 (⇒).** If `W diag(d) Wᴴ` is diagonal and `d` is injective, `W` is row-monomial. -/
theorem rowMonomial_of_isDiag_conj_diagonal {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    {d : Fin n → ℂ} (hd : Function.Injective d)
    (h : ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin n) (Fin n) ℂ)).IsDiag) :
    RowMonomial (W : Matrix (Fin n) (Fin n) ℂ) := by
  sorry

/-- A row-monomial matrix with nonzero diagonal entries is diagonal. -/
theorem isDiag_of_rowMonomial {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} (hW : RowMonomial W)
    (hdiag : ∀ k, W k k ≠ 0) : W.IsDiag := by
  intro k i hki
  by_contra h
  exact hki (hW k k i (hdiag k) h)

/-- A diagonal unitary fixes diagonal matrices under conjugation. -/
theorem conj_diagonal_of_isDiag {n : ℕ} (t : Matrix.unitaryGroup (Fin n) ℂ)
    (ht : (t : Matrix (Fin n) (Fin n) ℂ).IsDiag) (d : Fin n → ℂ) :
    (t : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * star (t : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal d := by
  simpa [Unitary.conjStarAlgAut_apply] using Matrix.conjStarAlgAut_diagonal_eq_of_isDiag d t ht

/-! ## The good radius (Lemma B) -/

/-- The reference real diagonal `d₀ = (0, -1, …, -(n-1))` (strictly decreasing). -/
def refDiag (n : ℕ) : Fin n → ℝ := fun i => -(i : ℝ)

theorem strictAnti_refDiag (n : ℕ) : StrictAnti (refDiag n) := by
  intro i j hij
  simp only [refDiag, neg_lt_neg_iff, Nat.cast_lt]
  exact hij

/-- A radius `r` of the angular ball `B = ball(0, r)` with the properties used throughout:
`E(b)ᴴ E(a)` has nonzero diagonal entries, the angular Jacobian does not vanish, the chart is
injective on `{d₀} × B`, and a neighbourhood of `1` in `U(n)` lies in `E(B) · T`
(blueprint §4.2). -/
structure IsGoodRadius (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  diag_ne_zero : ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r, ∀ b ∈ ball 0 r, ∀ k,
    ((star (TauCeti.expStrictUpper b) * TauCeti.expStrictUpper a :
      Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k k ≠ 0
  angular_det_ne_zero : ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    (TauCeti.spectralAngularFDeriv a).det ≠ 0
  injOn_refDiag : ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r, ∀ b ∈ ball 0 r,
    Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper a)
        (Matrix.diagonal fun i => (refDiag n i : ℂ)) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper b)
        (Matrix.diagonal fun i => (refDiag n i : ℂ)) → a = b
  nhds_one : ∃ O : Set (Matrix.unitaryGroup (Fin n) ℂ), IsOpen O ∧ 1 ∈ O ∧
    ∀ U ∈ O, ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
      ((star (TauCeti.expStrictUpper a) * U : Matrix.unitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ).IsDiag

/-- Tau Ceti's `exists_spectralMatrix_angularBall` (𝕜 = ℂ) with a bound `r ≤ ε` on the
radius. -/
theorem exists_spectralMatrix_angularBall_le {n : ℕ} {d₀ : Fin n → ℝ} (hd₀ : StrictAnti d₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧
      InjOn (TauCeti.spectralMatrix (𝕜 := ℂ) 1) ({d₀} ×ˢ ball 0 r) ∧
      TauCeti.selfAdjointDiagonal (𝕜 := ℂ) d₀ ∈
        interior (TauCeti.spectralMatrix 1 '' {d | StrictAnti d} ×ˢ ball 0 r) := by
  sorry

/-- For small angles, `E(b)ᴴ E(a)` has nonzero diagonal entries. -/
theorem exists_ball_diag_ne_zero (n : ℕ) :
    ∃ ε > 0, ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) ε, ∀ b ∈ ball 0 ε, ∀ k,
      ((star (TauCeti.expStrictUpper b) * TauCeti.expStrictUpper a :
        Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k k ≠ 0 := by
  sorry

/-- For small angles, the angular differential is invertible. -/
theorem exists_ball_angular_det_ne_zero (n : ℕ) :
    ∃ ε > 0, ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) ε,
      (TauCeti.spectralAngularFDeriv a).det ≠ 0 := by
  have hc := (TauCeti.continuous_abs_det_spectralAngularFDeriv (n := n) (𝕜 := ℂ)).continuousAt
    (x := 0)
  have h0 : (0 : ℝ) <
      |(TauCeti.spectralAngularFDeriv (0 : TauCeti.FinStrictUpper n → ℂ)).det| := by
    simp [TauCeti.spectralAngularFDeriv_zero]
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (lt_mem_nhds h0))
  exact ⟨ε, hε, fun a ha => abs_pos.1 (h a ha)⟩

/-- **Lemma B, (B2)**: injectivity of `a ↦ E(a) diag(d₀) E(a)ᴴ` on the angular ball, in matrix
form. -/
theorem injOn_refDiag_of_injOn {n : ℕ} {r : ℝ}
    (h : InjOn (TauCeti.spectralMatrix (𝕜 := ℂ) 1) ({refDiag n} ×ˢ ball 0 r)) :
    ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r, ∀ b ∈ ball 0 r,
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper a)
          (Matrix.diagonal fun i => (refDiag n i : ℂ)) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper b)
          (Matrix.diagonal fun i => (refDiag n i : ℂ)) → a = b := by
  sorry

/-- **Lemma B, (B1)**: if `diag(d₀)` is interior to the Hermitian patch over `ball(0, r)`, a
neighbourhood of `1` lies in `E(ball(0, r)) · T`. -/
theorem nhds_one_of_mem_interior {n : ℕ} {r : ℝ}
    (h : TauCeti.selfAdjointDiagonal (𝕜 := ℂ) (refDiag n) ∈
      interior (TauCeti.spectralMatrix 1 '' {d | StrictAnti d} ×ˢ ball 0 r)) :
    ∃ O : Set (Matrix.unitaryGroup (Fin n) ℂ), IsOpen O ∧ 1 ∈ O ∧
      ∀ U ∈ O, ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
        ((star (TauCeti.expStrictUpper a) * U : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ).IsDiag := by
  sorry

/-- **Lemma B**: a good radius exists. -/
theorem exists_isGoodRadius (n : ℕ) : ∃ r, IsGoodRadius n r := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_ball_diag_ne_zero n
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_ball_angular_det_ne_zero n
  obtain ⟨r, hr, hrε, hinj, hint⟩ :=
    exists_spectralMatrix_angularBall_le (strictAnti_refDiag n) (lt_min hε₁ hε₂)
  have hsub₁ : ball (0 : TauCeti.FinStrictUpper n → ℂ) r ⊆ ball 0 ε₁ :=
    ball_subset_ball (hrε.trans (min_le_left _ _))
  have hsub₂ : ball (0 : TauCeti.FinStrictUpper n → ℂ) r ⊆ ball 0 ε₂ :=
    ball_subset_ball (hrε.trans (min_le_right _ _))
  exact ⟨r, hr, fun a ha b hb => h₁ a (hsub₁ ha) b (hsub₁ hb), fun a ha => h₂ a (hsub₂ ha),
    injOn_refDiag_of_injOn hinj, nhds_one_of_mem_interior hint⟩

/-! ## Injectivity of the chart (C1) -/

/-- The parameters of the patch: distinct eigenvalues and angles in `ball(0, r)`. -/
def patchSet (n : ℕ) (r : ℝ) : Set (ParamSpace n) :=
  {x | Function.Injective (paramEig x) ∧ paramAngle x ∈ ball 0 r}

theorem isOpen_patchSet (n : ℕ) (r : ℝ) : IsOpen (patchSet n r) := by
  have h : {x : ParamSpace n | Function.Injective (paramEig x)} =
      ⋂ i, ⋂ j, {x | i ≠ j → paramEig x i ≠ paramEig x j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, Function.Injective]
    exact ⟨fun h i j hij e => hij (h e), fun h i j e => by_contra fun hij => h i j hij e⟩
  change IsOpen ({x : ParamSpace n | Function.Injective (paramEig x)} ∩
    paramAngle ⁻¹' ball 0 r)
  refine IsOpen.inter ?_ (isOpen_ball.preimage continuous_paramAngle)
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun ((continuous_apply i).comp continuous_paramEig)
      ((continuous_apply j).comp continuous_paramEig)

theorem measurableSet_patchSet (n : ℕ) (r : ℝ) : MeasurableSet (patchSet n r) :=
  (isOpen_patchSet n r).measurableSet

/-- **C1.** The chart `Φ_1` is injective on the patch. -/
theorem injOn_normalChart_one {n : ℕ} {r : ℝ} (hr : IsGoodRadius n r) :
    InjOn (normalChart 1) (patchSet n r) := by
  sorry

/-- **C1** in any frame. -/
theorem injOn_normalChart {n : ℕ} {r : ℝ} (hr : IsGoodRadius n r)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : InjOn (normalChart U) (patchSet n r) := by
  intro x hx y hy hxy
  rw [normalChart_eq_conjMap U x, normalChart_eq_conjMap U y] at hxy
  exact injOn_normalChart_one hr hx hy ((isometry_conjMap U).injective hxy)

/-! ## The finite frame cover (G1, G2) -/

/-- A finite set `F` of frames such that every unitary `V` is `W E(a) t` with `W ∈ F`,
`a ∈ ball(0, r)` and `t` diagonal. -/
def IsFramesCover (n : ℕ) (r : ℝ) (F : Finset (Matrix.unitaryGroup (Fin n) ℂ)) : Prop :=
  ∀ V : Matrix.unitaryGroup (Fin n) ℂ, ∃ W ∈ F, ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    ((star (TauCeti.expStrictUpper a) * (star W * V) : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ).IsDiag

/-- **G1.** Compactness of `U(n)` gives a finite frame cover. -/
theorem exists_isFramesCover {n : ℕ} {r : ℝ} (hr : IsGoodRadius n r) :
    ∃ F, IsFramesCover n r F := by
  sorry

/-- **G2.** Every normal matrix is `Φ_W(λ, a)` with `W` in the cover and `a ∈ ball(0, r)`. -/
theorem exists_normalChart_eq {n : ℕ} {r : ℝ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : IsFramesCover n r F) {M : MatrixSpace n} (hM : M ∈ normalMatrices n) :
    ∃ W ∈ F, ∃ x : ParamSpace n, paramAngle x ∈ ball 0 r ∧ normalChart W x = M := by
  sorry

/-- **G2** for matrices with distinct eigenvalues: the parameter lies in the patch. -/
theorem exists_normalChart_eq_of_separable {n : ℕ} {r : ℝ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : IsFramesCover n r F) {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) (hsep : (toMatrix M).charpoly.Separable) :
    ∃ W ∈ F, ∃ x ∈ patchSet n r, normalChart W x = M := by
  obtain ⟨W, hW, x, hx, rfl⟩ := exists_normalChart_eq hF hM
  refine ⟨W, hW, x, ⟨injective_of_nodup_map ?_, hx⟩, rfl⟩
  rw [← roots_charpoly_normalChart W x]
  exact nodup_roots hsep

end

end CS
