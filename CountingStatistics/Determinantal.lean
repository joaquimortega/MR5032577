/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Determinantal.Law

/-!
# The eigenvalues form a determinantal point process: identities (8) and (9)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 4.

The law (3) of the eigenvalues, written with an orthonormal polynomial system `p`, is
`|∏_j lc(p_j)|⁻² |det [p_j(z_i)]|² ∏_i e^{-nQ(z_i)}` (Vandermonde), and Andreief's identity
gives the trace form `Var 𝔛_n(f) = tr G_{f²} - tr (G_f²)` of the variance of a bounded linear
statistic (`Determinantal/Law.lean`).  Here we expand `|𝒦_n(z,w)|²` as
`∑_{j,k} p_j(z) conj(p_k(z)) e^{-nQ(z)} p_k(w) conj(p_j(w)) e^{-nQ(w)}`, so that
`∫∫ g₁(z) g₂(w) |𝒦_n(z,w)|² dA dA = tr (G_{g₁} G_{g₂})`, and deduce

* **(8)** `variance_linearStatistic`:
  `Var 𝔛_n(f) = ½ ∫∫ (f(z) - f(w))² |𝒦_n(z,w)|² dA(z) dA(w)` for bounded measurable `f`;
* **(9)** `numberVariance_eq_kernelVariance`:
  `Var N_A^{(n)} = ∫_A ∫_{Aᶜ} |𝒦_n(z,w)|² dA(w) dA(z)` for measurable `A`
  (directly: both sides equal `tr G_A - tr (G_A²)`, `G_A = G_{𝟙_A}`).

See `blueprint/M01b_Determinantal.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}

/-! ## The square of the correlation kernel -/

/-- Expansion of `|𝒦_n(z,w)|²` (5) as a sum of separated products:
`∑_{j,k<n} [p_j(z) conj(p_k(z)) e^{-nQ(z)}] [p_k(w) conj(p_j(w)) e^{-nQ(w)}]`. -/
theorem ofReal_sq_norm_corrKernel_eq_sum_fin (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n,
        ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ)) *
          ((p k).eval w * conj ((p j).eval w) * (weight Q n w : ℂ)) := by
  have hE : ((Real.exp (-(n * (Q z + Q w)) / 2) : ℂ)) ^ 2 =
      (weight Q n z : ℂ) * (weight Q n w : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, weight, weight, sq, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    ring
  calc ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ)
      = corrKernel Q n p z w * conj (corrKernel Q n p z w) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
    _ = ((Real.exp (-(n * (Q z + Q w)) / 2) : ℂ)) ^ 2 *
          ((∑ j : Fin n, (p j).eval z * conj ((p j).eval w)) *
            ∑ k : Fin n, conj ((p k).eval z) * (p k).eval w) := by
        simp only [corrKernel, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj,
          Fin.sum_univ_eq_sum_range (fun j => (p j).eval z * conj ((p j).eval w)),
          Fin.sum_univ_eq_sum_range (fun k => conj ((p k).eval z) * (p k).eval w)]
        ring
    _ = _ := by
        rw [hE, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- **The bilinear identity**: for bounded measurable `g₁ i, g₂ i`,
`∫∫ (∑_i g₁ i (z) g₂ i (w)) |𝒦_n(z,w)|² dA(w) dA(z) = ∑_i tr (G_{g₁ i} G_{g₂ i})`. -/
theorem integral_integral_sum_mul_sq_norm_corrKernel (hp : IsOrthonormalPolys Q n p)
    {ι : Type*} (s : Finset ι) {g₁ g₂ : ι → ℂ → ℂ} (hg₁ : ∀ i ∈ s, Measurable (g₁ i))
    (hg₂ : ∀ i ∈ s, Measurable (g₂ i)) (hB₁ : ∀ i ∈ s, ∃ B : ℝ, ∀ x, ‖g₁ i x‖ ≤ B)
    (hB₂ : ∀ i ∈ s, ∃ B : ℝ, ∀ x, ‖g₂ i x‖ ≤ B) :
    ∫ z, ∫ w, (∑ i ∈ s, g₁ i z * g₂ i w) * ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) ∂dA ∂dA =
      ∑ i ∈ s, Matrix.trace (gram Q n p (g₁ i) * gram Q n p (g₂ i)) := by
  classical
  let u : ι × Fin n × Fin n → ℂ → ℂ := fun x z =>
    (p x.2.1).eval z * conj ((p x.2.2).eval z) * (weight Q n z : ℂ) * g₁ x.1 z
  let v : ι × Fin n × Fin n → ℂ → ℂ := fun x w =>
    (p x.2.2).eval w * conj ((p x.2.1).eval w) * (weight Q n w : ℂ) * g₂ x.1 w
  have hu : ∀ x ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), Integrable (u x) dA := fun x hx => by
    obtain ⟨B, hB⟩ := hB₁ x.1 (Finset.mem_product.1 hx).1
    exact integrable_gram_integrand hp (hg₁ x.1 (Finset.mem_product.1 hx).1) hB x.2.1 x.2.2
  have hv : ∀ x ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), Integrable (v x) dA := fun x hx => by
    obtain ⟨B, hB⟩ := hB₂ x.1 (Finset.mem_product.1 hx).1
    exact integrable_gram_integrand hp (hg₂ x.1 (Finset.mem_product.1 hx).1) hB x.2.2 x.2.1
  have hpt : ∀ z w, (∑ i ∈ s, g₁ i z * g₂ i w) * ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), u x z * v x w := fun z w => by
    rw [ofReal_sq_norm_corrKernel_eq_sum_fin, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [u, v]
    ring
  simp_rw [hpt]
  rw [integral_integral_sum_mul _ hu hv, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  rfl

/-! ## The variance of a linear statistic: (8) -/

/-- The right side of (8), cast to `ℂ`:
`∫∫ (f(z) - f(w))² |𝒦_n(z,w)|² dA dA = 2 (tr G_{f²} - tr (G_f²))`. -/
theorem ofReal_integral_integral_sq_sub_mul (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    ((∫ z, ∫ w, (f z - f w) ^ 2 * ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA : ℝ) : ℂ) =
      2 * (Matrix.trace (gram Q n p fun x => (f x : ℂ) ^ 2) -
        Matrix.trace (gram Q n p (fun x => (f x : ℂ)) * gram Q n p (fun x => (f x : ℂ)))) := by
  have hgm : Measurable fun x => (f x : ℂ) := Complex.measurable_ofReal.comp hf
  have hfB : ∀ x, ‖(f x : ℂ)‖ ≤ B := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hB x
  let g₁ : Fin 3 → ℂ → ℂ := ![fun x => (f x : ℂ) ^ 2, fun _ => 1, fun x => -2 * (f x : ℂ)]
  let g₂ : Fin 3 → ℂ → ℂ := ![fun _ => 1, fun x => (f x : ℂ) ^ 2, fun x => (f x : ℂ)]
  have hg₁ : ∀ i ∈ Finset.univ, Measurable (g₁ i) := by
    intro i _
    fin_cases i
    · exact hgm.pow_const 2
    · exact measurable_const
    · exact measurable_const.mul hgm
  have hg₂ : ∀ i ∈ Finset.univ, Measurable (g₂ i) := by
    intro i _
    fin_cases i
    · exact measurable_const
    · exact hgm.pow_const 2
    · exact hgm
  have hsq : ∀ x, ‖(f x : ℂ) ^ 2‖ ≤ B ^ 2 := fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfB x) 2
  have hB₁ : ∀ i ∈ Finset.univ, ∃ C : ℝ, ∀ x, ‖g₁ i x‖ ≤ C := by
    intro i _
    fin_cases i
    · exact ⟨B ^ 2, hsq⟩
    · exact ⟨1, fun _ => by simp [g₁]⟩
    · refine ⟨2 * B, fun x => ?_⟩
      simp [g₁]
      linarith [hB x]
  have hB₂ : ∀ i ∈ Finset.univ, ∃ C : ℝ, ∀ x, ‖g₂ i x‖ ≤ C := by
    intro i _
    fin_cases i
    · exact ⟨1, fun _ => by simp [g₂]⟩
    · exact ⟨B ^ 2, hsq⟩
    · exact ⟨B, hfB⟩
  have hcast : ((∫ z, ∫ w, (f z - f w) ^ 2 * ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA : ℝ) : ℂ) =
      ∫ z, ∫ w, (∑ i, g₁ i z * g₂ i w) * ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) ∂dA ∂dA := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Fin.sum_univ_three, g₁, g₂, Matrix.cons_val]
    push_cast
    ring
  rw [hcast, integral_integral_sum_mul_sq_norm_corrKernel hp Finset.univ hg₁ hg₂ hB₁ hB₂,
    Fin.sum_univ_three]
  simp only [g₁, g₂, Matrix.cons_val, gram_one hp, gram_const_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **(8)** (p. 4; NOTEBOOK N-25): the variance of a bounded linear statistic is
`Var 𝔛_n(f) = ½ ∫∫ |f(z) - f(w)|² |𝒦_n(z,w)|² dA(z) dA(w)`. -/
theorem variance_linearStatistic {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) :
    ProbabilityTheory.variance (linearStatistic f) (eigenvalueLaw Q n) =
      1 / 2 * ∫ z, ∫ w, (f z - f w) ^ 2 * ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA := by
  apply Complex.ofReal_injective
  rw [ofReal_variance_linearStatistic hp hf hC, Complex.ofReal_mul,
    ofReal_integral_integral_sq_sub_mul hp hf hC]
  push_cast
  ring

/-! ## The number variance: (9) -/

/-- For fixed `z`, `w ↦ |𝒦_n(z,w)|²` is `dA`-integrable. -/
theorem integrable_sq_norm_corrKernel_right (hp : IsOrthonormalPolys Q n p) (z : ℂ) :
    Integrable (fun w => ‖corrKernel Q n p z w‖ ^ 2) dA := by
  have hg : Integrable (fun w => ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ)) dA := by
    simp_rw [ofReal_sq_norm_corrKernel_eq_sum_fin]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (hp.integrable k k.isLt j j.isLt).const_mul _
  exact hg.re.congr (ae_of_all _ fun w => Complex.ofReal_re _)

/-- `z ↦ ∫_E |𝒦_n(z,w)|² dA(w)` is `dA`-integrable, for every set `E`. -/
theorem integrable_setIntegral_sq_norm_corrKernel (hp : IsOrthonormalPolys Q n p) (E : Set ℂ) :
    Integrable (fun z => ∫ w in E, ‖corrKernel Q n p z w‖ ^ 2 ∂dA) dA := by
  have hc : ∀ z, ((∫ w in E, ‖corrKernel Q n p z w‖ ^ 2 ∂dA : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n, ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ)) *
        ∫ w in E, (p k).eval w * conj ((p j).eval w) * (weight Q n w : ℂ) ∂dA := fun z => by
    rw [← integral_complex_ofReal]
    simp_rw [ofReal_sq_norm_corrKernel_eq_sum_fin]
    rw [integral_finsetSum _ fun (j : Fin n) _ => integrable_finsetSum _ fun (k : Fin n) _ =>
      ((hp.integrable k k.isLt j j.isLt).const_mul _).restrict]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun (k : Fin n) _ =>
      ((hp.integrable k k.isLt j j.isLt).const_mul _).restrict]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  have hg : Integrable (fun z => ((∫ w in E, ‖corrKernel Q n p z w‖ ^ 2 ∂dA : ℝ) : ℂ)) dA := by
    simp_rw [hc]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (hp.integrable j j.isLt k k.isLt).mul_const _
  exact hg.re.congr (ae_of_all _ fun z => Complex.ofReal_re _)

/-- The kernel side of (9) as the `ofReal` of a Bochner integral. -/
theorem kernelVariance_corrKernel_eq_ofReal (hp : IsOrthonormalPolys Q n p) (A : Set ℂ) :
    kernelVariance (corrKernel Q n p) A =
      ENNReal.ofReal (∫ z in A, ∫ w in Aᶜ, ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA) := by
  rw [kernelVariance, ← lintegral_lintegral_ofReal_eq (fun _ _ => sq_nonneg _)
    (fun z => (integrable_sq_norm_corrKernel_right hp z).restrict)
    (integrable_setIntegral_sq_norm_corrKernel hp Aᶜ).restrict]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The kernel side of (9) in trace form: `∫_A ∫_{Aᶜ} |𝒦_n|² = tr G_A - tr (G_A²)`. -/
theorem ofReal_setIntegral_setIntegral_sq_norm_corrKernel (hp : IsOrthonormalPolys Q n p)
    {A : Set ℂ} (hA : MeasurableSet A) :
    ((∫ z in A, ∫ w in Aᶜ, ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA : ℝ) : ℂ) =
      Matrix.trace (gram Q n p fun x => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) -
        Matrix.trace ((gram Q n p fun x => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) *
          gram Q n p fun x => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) := by
  set g : ℂ → ℂ := fun x => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)
  have hgm : Measurable g := Complex.measurable_ofReal.comp (measurable_const.indicator hA)
  have hgB : ∀ x, ‖g x‖ ≤ 1 := fun x => by by_cases hx : x ∈ A <;> simp [g, hx]
  have hgc : (fun x => ((Aᶜ.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) =
      fun x => 1 + (-1) * g x := by
    funext x
    by_cases hx : x ∈ A <;> simp [g, hx]
  have hcm : Measurable fun x => ((Aᶜ.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_const.indicator hA.compl)
  have hcast : ((∫ z in A, ∫ w in Aᶜ, ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA : ℝ) : ℂ) =
      ∫ z, ∫ w, (∑ _i : Unit, g z * ((Aᶜ.indicator (fun _ => (1 : ℝ)) w : ℝ) : ℂ)) *
        ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) ∂dA ∂dA := by
    rw [← integral_complex_ofReal, ← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, ← integral_complex_ofReal, ← integral_indicator hA.compl]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ A <;> simp [g, hz, hw]
    · rw [indicator_of_notMem hz]
      simp [g, hz]
  rw [hcast, integral_integral_sum_mul_sq_norm_corrKernel hp Finset.univ (fun _ _ => hgm)
    (fun _ _ => hcm) (fun _ _ => ⟨1, hgB⟩)
    (fun _ _ => ⟨1, fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩),
    Finset.univ_unique, Finset.sum_singleton, hgc, gram_one_add_mul hp hgm hgB, Matrix.mul_add,
    Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **(9)** (p. 4; NOTEBOOK N-25): `Var N_A^{(n)} = ∫_A ∫_{Aᶜ} |𝒦_n(z,w)|² dA(w) dA(z)`. -/
theorem numberVariance_eq_kernelVariance {Q : ℂ → ℝ} {n : ℕ}
    {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) {A : Set ℂ} (hA : MeasurableSet A) :
    numberVariance Q n A = kernelVariance (corrKernel Q n p) A := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hfB : ∀ z, |A.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := fun z => by
    by_cases hz : z ∈ A <;> simp [hz]
  have := isProbabilityMeasure_eigenvalueLaw hp
  rw [numberVariance, ← ProbabilityTheory.ofReal_variance (memLp_linearStatistic hp hf hfB),
    kernelVariance_corrKernel_eq_ofReal hp A]
  congr 1
  apply Complex.ofReal_injective
  rw [ofReal_variance_linearStatistic hp hf hfB,
    ofReal_setIntegral_setIntegral_sq_norm_corrKernel hp hA]
  congr 3
  funext x
  by_cases hx : x ∈ A <;> simp [hx]

end CS
