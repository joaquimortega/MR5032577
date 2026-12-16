/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Determinantal.Algebra

/-!
# Andreief's identity and integrals of separated sums (module M01b)

Generic measure theory used in `CountingStatistics/Determinantal.lean`:

* `CS.integral_det_mul_det` (**Andreief's identity**): for a σ-finite measure `μ` and functions
  `F_j, G_k` with `F_j G_k ∈ L¹(μ)`,
  `∫ det [F_j(z_i)] det [G_j(z_i)] dμ^{⊗n}(z) = n! det [∫ F_j G_k dμ]`;
* `CS.integral_integral_sum_mul`: `∫∫ ∑_i u_i(z) v_i(w) dν(w) dμ(z) = ∑_i ∫ u_i dμ ∫ v_i dν`;
* `CS.lintegral_lintegral_ofReal_eq`: an iterated lintegral of a nonnegative integrable function
  is the `ofReal` of its iterated Bochner integral.

See `blueprint/M01b_Determinantal.md`.
-/

open MeasureTheory Matrix Finset

namespace CS

variable {α β : Type*}

/-! ## Andreief's identity -/

/-- Leibniz expansion of `det [F_j(z_i)]_{i,j}`: `∑_σ sgn σ ∏_i F_{σ i}(z_i)`. -/
theorem det_of_apply_eq_sum {R : Type*} [CommRing R] {n : ℕ} (F : Fin n → α → R)
    (z : Fin n → α) :
    det (of fun i j => F j (z i)) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, F (σ i) (z i) := by
  rw [← det_transpose, det_apply']
  rfl

/-- `det [F_j(z_i)] det [G_j(z_i)] = ∑_{σ,τ} sgn σ sgn τ ∏_i F_{σ i}(z_i) G_{τ i}(z_i)`. -/
theorem det_mul_det_eq_sum {n : ℕ} (F G : Fin n → α → ℂ) (z : Fin n → α) :
    det (of fun i j => F j (z i)) * det (of fun i j => G j (z i)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i, (F (σ i) (z i) * G (τ i) (z i)) := by
  rw [det_of_apply_eq_sum, det_of_apply_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

section Andreief

variable [MeasurableSpace α] {μ : Measure α}

/-- The integrand of Andreief's identity is integrable for the product measure. -/
theorem integrable_det_mul_det [SigmaFinite μ] {n : ℕ} (F G : Fin n → α → ℂ)
    (hFG : ∀ j k, Integrable (fun x => F j x * G k x) μ) :
    Integrable (fun z : Fin n → α =>
      det (of fun i j => F j (z i)) * det (of fun i j => G j (z i))) (Measure.pi fun _ => μ) := by
  simp_rw [det_mul_det_eq_sum]
  refine integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => ?_
  exact (Integrable.fintype_prod (f := fun i x => F (σ i) x * G (τ i) x)
    fun i => hFG _ _).const_mul _

/-- **Andreief's identity**:
`∫ det [F_j(z_i)] det [G_j(z_i)] dμ^{⊗n}(z) = n! det [∫ F_j G_k dμ]_{j,k}`. -/
theorem integral_det_mul_det [SigmaFinite μ] {n : ℕ} (F G : Fin n → α → ℂ)
    (hFG : ∀ j k, Integrable (fun x => F j x * G k x) μ) :
    ∫ z, det (of fun i j => F j (z i)) * det (of fun i j => G j (z i))
        ∂(Measure.pi fun _ => μ) =
      n.factorial * det (of fun j k => ∫ x, F j x * G k x ∂μ) := by
  have hint : ∀ σ τ : Equiv.Perm (Fin n), Integrable (fun z : Fin n → α =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i, (F (σ i) (z i) * G (τ i) (z i))) (Measure.pi fun _ => μ) := fun σ τ =>
    (Integrable.fintype_prod (f := fun i x => F (σ i) x * G (τ i) x) fun i => hFG _ _).const_mul _
  simp_rw [det_mul_det_eq_sum]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint σ τ,
    ← sum_sum_sign_mul_prod]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun τ _ => hint σ τ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i x => F (σ i) x * G (τ i) x)]
  rfl

end Andreief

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
