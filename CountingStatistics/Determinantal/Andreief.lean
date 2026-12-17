/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Determinantal.Algebra
import TauCeti.MeasureTheory.Integral.Determinant.Andreief

/-!
# Andreief's identity and integrals of separated sums (module M01b)

Generic measure theory used in `CountingStatistics/Determinantal.lean`:

* **Andreief's identity** is Tau Ceti's `MeasureTheory.integral_det_mul_det` (with
  `MeasureTheory.integrable_det_mul_det`): for a σ-finite measure `μ` and functions `F_j, G_k`
  with `F_j G_k ∈ L¹(μ)`, `∫ det [F_i(z_j)] det [G_i(z_j)] dμ^{⊗n}(z) = n! det [∫ F_j G_k dμ]`.
  The quality pass (`blueprint/QUALITY_PASS.md`) replaced the project's own proof by it;
* `CS.integral_integral_sum_mul`: `∫∫ ∑_i u_i(z) v_i(w) dν(w) dμ(z) = ∑_i ∫ u_i dμ ∫ v_i dν`;
* `CS.lintegral_lintegral_ofReal_eq`: an iterated lintegral of a nonnegative integrable function
  is the `ofReal` of its iterated Bochner integral.

See `blueprint/M01b_Determinantal.md`.
-/

open MeasureTheory Matrix Finset

namespace CS

variable {α β : Type*}

/-! ## Iterated integrals of separated sums -/

section Separated

variable [MeasurableSpace β] {ν : Measure β}

/-- For fixed `z`, `w ↦ ∑_i u_i(z) v_i(w)` is `ν`-integrable. -/
theorem integrable_sum_mul_right {ι : Type*} (s : Finset ι) (u : ι → α → ℂ) {v : ι → β → ℂ}
    (hv : ∀ i ∈ s, Integrable (v i) ν) (z : α) :
    Integrable (fun w => ∑ i ∈ s, u i z * v i w) ν :=
  integrable_finsetSum _ fun i hi => (hv i hi).const_mul _

/-- The inner integral `∫ ∑_i u_i(z) v_i(w) dν(w) = ∑_i u_i(z) ∫ v_i dν`. -/
theorem integral_sum_mul_right {ι : Type*} (s : Finset ι) (u : ι → α → ℂ) {v : ι → β → ℂ}
    (hv : ∀ i ∈ s, Integrable (v i) ν) (z : α) :
    ∫ w, ∑ i ∈ s, u i z * v i w ∂ν = ∑ i ∈ s, u i z * ∫ w, v i w ∂ν := by
  rw [integral_finsetSum _ fun i hi => (hv i hi).const_mul _]
  simp_rw [integral_const_mul]

variable [MeasurableSpace α] {μ : Measure α}

/-- `z ↦ ∫ ∑_i u_i(z) v_i(w) dν(w)` is `μ`-integrable. -/
theorem integrable_integral_sum_mul {ι : Type*} (s : Finset ι) {u : ι → α → ℂ}
    {v : ι → β → ℂ} (hu : ∀ i ∈ s, Integrable (u i) μ) (hv : ∀ i ∈ s, Integrable (v i) ν) :
    Integrable (fun z => ∫ w, ∑ i ∈ s, u i z * v i w ∂ν) μ := by
  simp_rw [integral_sum_mul_right s u hv]
  exact integrable_finsetSum _ fun i hi => (hu i hi).mul_const _

/-- `∫∫ ∑_i u_i(z) v_i(w) dν(w) dμ(z) = ∑_i (∫ u_i dμ) (∫ v_i dν)`. -/
theorem integral_integral_sum_mul {ι : Type*} (s : Finset ι) {u : ι → α → ℂ}
    {v : ι → β → ℂ} (hu : ∀ i ∈ s, Integrable (u i) μ) (hv : ∀ i ∈ s, Integrable (v i) ν) :
    ∫ z, ∫ w, ∑ i ∈ s, u i z * v i w ∂ν ∂μ =
      ∑ i ∈ s, (∫ z, u i z ∂μ) * ∫ w, v i w ∂ν := by
  simp_rw [integral_sum_mul_right s u hv]
  rw [integral_finsetSum _ fun i hi => (hu i hi).mul_const _]
  simp_rw [integral_mul_const]

/-- An iterated lintegral of a nonnegative function with integrable sections and integrable
inner integral is the `ofReal` of the iterated Bochner integral. -/
theorem lintegral_lintegral_ofReal_eq {F : α → β → ℝ} (hF : ∀ z w, 0 ≤ F z w)
    (hFi : ∀ z, Integrable (F z) ν) (hFo : Integrable (fun z => ∫ w, F z w ∂ν) μ) :
    ∫⁻ z, ∫⁻ w, ENNReal.ofReal (F z w) ∂ν ∂μ = ENNReal.ofReal (∫ z, ∫ w, F z w ∂ν ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hFo
    (ae_of_all _ fun z => integral_nonneg fun w => hF z w)]
  refine lintegral_congr fun z => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hFi z) (ae_of_all _ fun w => hF z w)]

end Separated

end CS
