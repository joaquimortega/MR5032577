/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Weighted variation: basic properties

Elementary properties of the weighted total variation `CS.weightedVariation` (Section 3, corrected
definition of NOTEBOOK N-02): the test fields, the divergence of a test field, congruence almost
everywhere, monotonicity and homogeneity in the weight, localisation of the weight to a
neighbourhood of the support (B6 of `blueprint/README.md` §5.2), and lower semicontinuity under
`L¹` convergence (B4).  See `blueprint/M02_BV.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-! ### Test fields -/

/-- A test field for the weight `ω`: a smooth compactly supported vector field `ψ : ℂ → ℂ` with
`‖ψ z‖ ≤ ω z` everywhere.  `weightedVariation ω f` is the supremum of `∫ f div ψ` over them. -/
def IsTestField (ω : ℂ → ℝ) (ψ : ℂ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ∀ z, ‖ψ z‖ ≤ ω z

theorem weightedVariation_eq_iSup (ω f : ℂ → ℝ) :
    weightedVariation ω f =
      ⨆ (ψ : ℂ → ℂ) (_ : IsTestField ω ψ), ENNReal.ofReal (∫ z, f z * divergence ψ z) := by
  simp only [weightedVariation, IsTestField, iSup_and]

/-- Every test field gives a lower bound for the weighted variation. -/
theorem ofReal_integral_le_weightedVariation {ω : ℂ → ℝ} {ψ : ℂ → ℂ} (hψ : IsTestField ω ψ)
    (f : ℂ → ℝ) :
    ENNReal.ofReal (∫ z, f z * divergence ψ z) ≤ weightedVariation ω f := by
  rw [weightedVariation_eq_iSup]
  exact le_iSup₂ (f := fun ψ (_ : IsTestField ω ψ) =>
    ENNReal.ofReal (∫ z, f z * divergence ψ z)) ψ hψ

/-- Upper bounds for the weighted variation are checked on test fields. -/
theorem weightedVariation_le_of_forall {ω f : ℂ → ℝ} {c : ℝ≥0∞}
    (h : ∀ ψ : ℂ → ℂ, IsTestField ω ψ → ENNReal.ofReal (∫ z, f z * divergence ψ z) ≤ c) :
    weightedVariation ω f ≤ c := by
  rw [weightedVariation_eq_iSup]
  exact iSup₂_le h

/-- A test field forces the weight to be nonnegative. -/
theorem IsTestField.nonneg {ω : ℂ → ℝ} {ψ : ℂ → ℂ} (hψ : IsTestField ω ψ) (z : ℂ) :
    0 ≤ ω z :=
  (norm_nonneg _).trans (hψ.2.2 z)

/-! ### The divergence of a test field -/

theorem continuous_divergence {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) : Continuous (divergence ψ) :=
  sorry

theorem hasCompactSupport_divergence {ψ : ℂ → ℂ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (divergence ψ) := sorry

/-- The divergence only depends on the germ of the field. -/
theorem divergence_congr_of_eventuallyEq {ψ₁ ψ₂ : ℂ → ℂ} {z : ℂ} (h : ψ₁ =ᶠ[𝓝 z] ψ₂) :
    divergence ψ₁ z = divergence ψ₂ z := sorry

theorem divergence_const_smul (c : ℝ) {ψ : ℂ → ℂ} (hψ : Differentiable ℝ ψ) (z : ℂ) :
    divergence (fun x => c • ψ x) z = c * divergence ψ z := sorry

/-- The pairing `∫ f div ψ` is an honest (integrable) integral for `f ∈ L¹` and `ψ ∈ C¹_c`. -/
theorem integrable_mul_divergence {f : ℂ → ℝ} (hf : Integrable f) {ψ : ℂ → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun z => f z * divergence ψ z) := sorry

/-! ### Congruence, monotonicity, homogeneity -/

theorem weightedVariation_congr_ae (ω : ℂ → ℝ) {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    weightedVariation ω f = weightedVariation ω g := by
  simp only [weightedVariation_eq_iSup]
  congr! 4 with _
  exact integral_congr_ae (h.mono fun z hz => by simp [hz])

theorem weightedVariation_mono {ω₁ ω₂ : ℂ → ℝ} (h : ∀ z, ω₁ z ≤ ω₂ z) (f : ℂ → ℝ) :
    weightedVariation ω₁ f ≤ weightedVariation ω₂ f :=
  weightedVariation_le_of_forall fun _ hψ =>
    ofReal_integral_le_weightedVariation ⟨hψ.1, hψ.2.1, fun z => (hψ.2.2 z).trans (h z)⟩ f

/-- Homogeneity in the weight (B6): `[f]^{cω} = c [f]^ω` for `c ≥ 0`. -/
theorem weightedVariation_const_mul {c : ℝ} (hc : 0 ≤ c) (ω f : ℂ → ℝ) :
    weightedVariation (fun z => c * ω z) f = ENNReal.ofReal c * weightedVariation ω f := sorry

/-! ### Localisation of the weight (B6) -/

/-- A smooth cutoff: `χ = 1` near the compact set `K`, `0 ≤ χ ≤ 1`, `tsupport χ ⊆ W`. -/
theorem exists_smooth_cutoff {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ => 1 := sorry

/-- Localisation (B6): only the values of the weight on a neighbourhood `W` of a compact set `K`
containing the support of `f` matter.  If `ω₁ ≤ ω₂` on `W` and `ω₂ ≥ 0` everywhere, then
`[f]^{ω₁} ≤ [f]^{ω₂}`. -/
theorem weightedVariation_le_of_le_on {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℂ → ℝ} (hf : Function.support f ⊆ K) {ω₁ ω₂ : ℂ → ℝ}
    (h₂ : ∀ z, 0 ≤ ω₂ z) (h : ∀ z ∈ W, ω₁ z ≤ ω₂ z) :
    weightedVariation ω₁ f ≤ weightedVariation ω₂ f := sorry

/-! ### Lower semicontinuity (B4) -/

/-- Lower semicontinuity of the weighted variation under `L¹` convergence (B4). -/
theorem weightedVariation_le_liminf {ω f : ℂ → ℝ} {F : ℕ → ℂ → ℝ} (hf : Integrable f)
    (hF : ∀ k, Integrable (F k))
    (hlim : Tendsto (fun k => ∫⁻ z, ‖F k z - f z‖ₑ) atTop (𝓝 0)) :
    weightedVariation ω f ≤ liminf (fun k => weightedVariation ω (F k)) atTop := sorry

end CS
