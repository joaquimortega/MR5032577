/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Cover
import CountingStatistics.Determinantal.Law
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# The patch integral computed twice (module M17, step (ii))

The patch `J = Φ_1(patchSet n r)` (distinct eigenvalues, angles in the good ball).

* By the area formula (Tau Ceti) and the Jacobian of `CS.normDet_fderiv_normalChart`,
  `∫_J G(spec M) dM = κ ∫_{ℂⁿ} G({z_i}) ∏_{i<j} |z_i - z_j|² dA^{⊗n}(z)` with a constant
  `κ ∈ (0, ∞)` (`CS.exists_setLIntegral_patch_eq`).
* By averaging over the unitary group with Haar probability (Tau Ceti), using the invariance of
  `dM` under unitary conjugation, `∫_J G(spec M) dM = q ∫ G(spec M) dM`, where
  `q = haarProb(patchFrames n r) ∈ (0, 1]` (`CS.setLIntegral_patch_eq_haar`).

Blueprint: `blueprint/M17_MatrixModel.md` §4.3 (C3–C5), §4.5.
-/

open MeasureTheory Set Polynomial Metric
open scoped ENNReal NNReal Matrix Real

namespace CS

noncomputable section

variable {n : ℕ}

/-! ## The patch and its frames -/

/-- The patch `J = Φ_1(patchSet n r)` of normal matrices with distinct eigenvalues. -/
def patch (n : ℕ) (r : ℝ) : Set (MatrixSpace n) := normalChart 1 '' patchSet n r

theorem patch_subset_normalMatrices (n : ℕ) (r : ℝ) : patch n r ⊆ normalMatrices n := by
  rintro _ ⟨x, -, rfl⟩
  exact normalChart_mem_normalMatrices 1 x

theorem measurableSet_patch {r : ℝ} (hr : IsGoodRadius n r) : MeasurableSet (patch n r) :=
  measurableSet_normalChart_image hr 1

/-- The frames `U` such that `U diag(λ) Uᴴ ∈ J` (for any distinct `λ`, C3). -/
def patchFrames (n : ℕ) (r : ℝ) : Set (Matrix.unitaryGroup (Fin n) ℂ) :=
  {U | ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    RowMonomial ((star (TauCeti.expStrictUpper a) * U : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)}

/-- **C3.** For distinct `λ`, `U diag(λ) Uᴴ ∈ J ⟺ U ∈ patchFrames n r`. -/
theorem conjMap_diagonal_mem_patch_iff {r : ℝ} {d : Fin n → ℂ}
    (hd : Function.Injective d) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    conjMap U (ofMatrix (Matrix.diagonal d)) ∈ patch n r ↔ U ∈ patchFrames n r := by
  sorry

/-- `patchFrames n r` is Borel (preimage of `J` under `U ↦ U diag(0, 1, …, n-1) Uᴴ`). -/
theorem measurableSet_patchFrames {r : ℝ} (hr : IsGoodRadius n r) :
    MeasurableSet (patchFrames n r) := by
  sorry

/-- **C4.** For `M ∈ N` with distinct eigenvalues the Haar mass of the frames conjugating `M` into
`J` is `q = haarProb(patchFrames n r)`. -/
theorem haarProb_setOf_conjMap_mem_patch {r : ℝ} {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) (hsep : (toMatrix M).charpoly.Separable) :
    TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) {U | conjMap U M ∈ patch n r} =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) := by
  sorry

/-- **C5.** `q > 0`: `patchFrames n r` contains the open neighbourhood `O` of `1`. -/
theorem haarProb_patchFrames_pos {r : ℝ} (hr : IsGoodRadius n r) :
    0 < TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) := by
  sorry

/-! ## The patch integral by Haar averaging -/

/-- **(ii), Haar side.** `∫_J G(spec M) dM = q ∫ G(spec M) dM`. -/
theorem setLIntegral_patch_eq_haar {r : ℝ} (hr : IsGoodRadius n r) {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    ∫⁻ M in patch n r, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) *
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n := by
  sorry

/-! ## The patch integral by the area formula -/

/-- **(ii), area side.** The area formula on the patch, with the Jacobian of
`CS.normDet_fderiv_normalChart`. -/
theorem setLIntegral_patch_eq_area {r : ℝ} (hr : IsGoodRadius n r)
    (g : MatrixSpace n → ℝ≥0∞) :
    ∫⁻ M in patch n r, g M ∂normalMatrixVolume n =
      ∫⁻ x in patchSet n r,
        ENNReal.ofReal (2 ^ n.choose 2 *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
              |(TauCeti.spectralAngularFDeriv (paramAngle x)).det|) * g (normalChart 1 x) := by
  sorry

/-- The coordinate equivalence maps the volume of the parameter space to a positive finite
multiple of the product of the volumes of `ℂⁿ` and of the angles. -/
theorem exists_map_paramEquiv_volume (n : ℕ) :
    ∃ c₀ : ℝ≥0∞, c₀ ∈ Ioo 0 ⊤ ∧ (volume : Measure (ParamSpace n)).map (paramEquiv n) =
      c₀ • (volume : Measure (Fin n → ℂ)).prod
        (volume : Measure (TauCeti.FinStrictUpper n → ℂ)) := by
  sorry

/-- `k = ∫_B |det A_a| da ∈ (0, ∞)`. -/
theorem lintegral_angularJacobian_mem_Ioo {r : ℝ} (hr : IsGoodRadius n r) :
    ∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
      ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det| ∈ Ioo 0 ⊤ := by
  sorry

/-- The integral over the patch of the parameter space factorises (Tonelli), and the
non-injective `λ` are null. -/
theorem lintegral_patchSet_eq {r : ℝ} {c₀ : ℝ≥0∞}
    (hc₀ : (volume : Measure (ParamSpace n)).map (paramEquiv n) =
      c₀ • (volume : Measure (Fin n → ℂ)).prod (volume : Measure (TauCeti.FinStrictUpper n → ℂ)))
    {h : (Fin n → ℂ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in patchSet n r,
        ENNReal.ofReal (2 ^ n.choose 2 *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
              |(TauCeti.spectralAngularFDeriv (paramAngle x)).det|) * h (paramEig x) =
      c₀ * 2 ^ n.choose 2 * (∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
          ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det|) *
        ∫⁻ z, ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2) * h z := by
  sorry

/-- `volume = π^n dA^{⊗n}` on `ℂⁿ`. -/
theorem volume_pi_eq_smul_pi_dA (n : ℕ) :
    (volume : Measure (Fin n → ℂ)) = ENNReal.ofReal π ^ n • Measure.pi fun _ : Fin n => dA := by
  sorry

/-- **(ii), area side, assembled.** There is `κ ∈ (0, ∞)` such that
`∫_J G(spec M) dM = κ ∫ G({z_i}) ∏_{i<j} |z_j - z_i|² dA^{⊗n}(z)` for all `G`. -/
theorem exists_setLIntegral_patch_eq {r : ℝ} (hr : IsGoodRadius n r) :
    ∃ κ : ℝ≥0∞, κ ∈ Ioo 0 ⊤ ∧ ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M in patch n r, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          κ * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA) := by
  obtain ⟨c₀, hc₀, hmap⟩ := exists_map_paramEquiv_volume n
  have hk := lintegral_angularJacobian_mem_Ioo hr
  set k := ∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det|
  have h2 : (2 : ℝ≥0∞) ^ n.choose 2 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hπ : ENNReal.ofReal π ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  refine ⟨c₀ * 2 ^ n.choose 2 * k * ENNReal.ofReal π ^ n,
    ⟨ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.mul_pos hc₀.1.ne' h2).ne' hk.1.ne').ne' hπ,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hc₀.2
        (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)) hk.2)
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩, fun G hG => ?_⟩
  rw [setLIntegral_patch_eq_area hr]
  simp_rw [roots_charpoly_normalChart]
  rw [lintegral_patchSet_eq hmap hG, volume_pi_eq_smul_pi_dA, lintegral_smul_measure, smul_eq_mul,
    mul_assoc (c₀ * 2 ^ n.choose 2 * k)]
  congr 2
  refine lintegral_congr fun z => ?_
  rw [mul_comm,
    ENNReal.ofReal_prod_of_nonneg fun i _ => Finset.prod_nonneg fun j _ => by positivity]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end

end CS
