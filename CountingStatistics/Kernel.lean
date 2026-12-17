/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# The correlation kernel (module M01)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 4, 10.

The correlation kernel (5) `𝒦_n(z,w) = e^{-n(Q(z)+Q(w))/2} ∑_{j<n} p_j(z) conj(p_j(w))` of a
system of planar orthonormal polynomials is a *reproducing family* (`CS.IsReproducingFamily`):
it is jointly continuous, Hermitian (`𝒦_n(w,z) = conj 𝒦_n(z,w)`) and satisfies the reproducing
property `∫ |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)` (p. 10), which follows from the orthonormality of
`p_0, …, p_{n-1}` by expanding the square of the finite sum.

For an abstract reproducing family we prove the two facts used in Section 5:
the pair energy of an indicator is twice the kernel side of (9)
(`pairEnergy_indicator_eq`), and the kernel side of (9) is at most `∫_A |K(z,z)| dA(z)`
(`kernelVariance_le_lintegral_diag`).

## Main results

* `CS.isReproducingFamily_corrKernel`: (5) defines a reproducing family.
* `CS.pairEnergy_indicator_eq`: `∫∫ |𝟙_A(z) - 𝟙_A(w)| |K|² = 2 ∫_A ∫_{Aᶜ} |K|²`.
* `CS.kernelVariance_le_lintegral_diag`: `∫_A ∫_{Aᶜ} |K|² ≤ ∫_A |K(z,z)| dA(z)`.

The file also contains a small API for the area measure `dA = π⁻¹ • volume`, used by all the
later modules: it is an additive Haar measure (`CS.isAddHaarMeasure_dA`, from which Lean infers
s-finiteness, σ-finiteness, translation invariance, positivity on open sets and the absence of
atoms), integrals for `dA` are `π⁻¹` times those for `volume` (`CS.lintegral_dA`,
`CS.setLIntegral_dA`, `CS.integral_dA`), and `dA`, `volume` have the same null sets
(`CS.ae_dA`, `CS.integrable_dA_iff`).
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## The area measure `dA = π⁻¹ • volume` -/

/-- `dA = π⁻¹ dx dy` is an additive Haar measure on `ℂ`.  Lean infers from it that `dA` is
s-finite and σ-finite (Tonelli, Fubini, `Measure.pi`), translation invariant, positive on nonempty
open sets and finite on compact sets, and that it has no atoms. -/
instance isAddHaarMeasure_dA : Measure.IsAddHaarMeasure dA := by
  unfold dA
  exact Measure.IsAddHaarMeasure.smul _ (by simp) (by simp [Real.pi_pos])

/-- `∫⁻ f dA = π⁻¹ ∫⁻ f dx dy`. -/
lemma lintegral_dA (f : ℂ → ℝ≥0∞) : ∫⁻ z, f z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z, f z := by
  rw [dA, lintegral_smul_measure, smul_eq_mul]

/-- `∫_s f dA = π⁻¹ ∫_s f dx dy`. -/
theorem setLIntegral_dA (f : ℂ → ℝ≥0∞) (s : Set ℂ) :
    ∫⁻ z in s, f z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z in s, f z := by
  rw [dA, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- `dA` and `volume` have the same null sets. -/
theorem ae_dA : ae dA = ae (volume : Measure ℂ) := by
  unfold dA
  exact Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) volume

/-- `∫ f dA = π⁻¹ ∫ f dx dy`. -/
lemma integral_dA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂dA = π⁻¹ • ∫ z, f z := by
  rw [dA, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Integrability with respect to `dA` is integrability with respect to `volume`. -/
lemma integrable_dA_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} :
    Integrable f dA ↔ Integrable f := by
  rw [dA, integrable_smul_measure (by simp) (by simpa using Real.pi_pos)]

/-! ## Elementary properties of the correlation kernel -/

/-- The correlation kernel of a continuous potential is jointly continuous. -/
lemma continuous_corrKernel {Q : ℂ → ℝ} (hQ : Continuous Q) (n : ℕ) (p : ℕ → ℂ[X]) :
    Continuous (fun x : ℂ × ℂ => corrKernel Q n p x.1 x.2) := by
  unfold corrKernel
  fun_prop

/-- Hermitian symmetry of (5): `𝒦_n(w,z) = conj 𝒦_n(z,w)`. -/
lemma corrKernel_swap (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    corrKernel Q n p w z = conj (corrKernel Q n p z w) := by
  simp only [corrKernel, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj, add_comm (Q w)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- `|𝒦_n(w,z)| = |𝒦_n(z,w)|`. -/
lemma norm_corrKernel_swap (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ‖corrKernel Q n p w z‖ = ‖corrKernel Q n p z w‖ := by
  rw [corrKernel_swap, Complex.norm_conj]

/-- The diagonal of (5) is real and nonnegative:
`𝒦_n(w,w) = e^{-nQ(w)} ∑_{j<n} |p_j(w)|²`. -/
lemma corrKernel_self (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (w : ℂ) :
    corrKernel Q n p w w =
      ((weight Q n w * ∑ j ∈ Finset.range n, ‖(p j).eval w‖ ^ 2 : ℝ) : ℂ) := by
  have h : Real.exp (-(n * (Q w + Q w)) / 2) = weight Q n w := by
    rw [weight]; congr 1; ring
  simp only [corrKernel, h, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow]

/-- `|𝒦_n(w,w)| = e^{-nQ(w)} ∑_{j<n} |p_j(w)|²`. -/
lemma norm_corrKernel_self (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (w : ℂ) :
    ‖corrKernel Q n p w w‖ = weight Q n w * ∑ j ∈ Finset.range n, ‖(p j).eval w‖ ^ 2 := by
  rw [corrKernel_self, Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- Expansion of the square of (5): `|𝒦_n(z,w)|² = ∑_{j,k<n} c_{jk}(w) f_{jk}(z)` with
`c_{jk}(w) = conj(p_j(w)) p_k(w) e^{-nQ(w)}` and `f_{jk}(z) = p_j(z) conj(p_k(z)) e^{-nQ(z)}`. -/
lemma ofReal_sq_norm_corrKernel (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (conj ((p j).eval w) * (p k).eval w * (weight Q n w : ℂ)) *
          ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ)) := by
  have hE : ((Real.exp (-(n * (Q z + Q w)) / 2) : ℂ)) ^ 2 =
      (weight Q n w : ℂ) * (weight Q n z : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, weight, weight, sq, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    ring
  calc ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ)
      = corrKernel Q n p z w * conj (corrKernel Q n p z w) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
    _ = ((Real.exp (-(n * (Q z + Q w)) / 2) : ℂ)) ^ 2 *
          ((∑ j ∈ Finset.range n, (p j).eval z * conj ((p j).eval w)) *
            ∑ k ∈ Finset.range n, conj ((p k).eval z) * (p k).eval w) := by
        simp only [corrKernel, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj]
        ring
    _ = _ := by
        rw [hE, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- `z ↦ |𝒦_n(z,w)|²` is `dA`-integrable. -/
lemma integrable_sq_norm_corrKernel {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) (w : ℂ) :
    Integrable (fun z => ‖corrKernel Q n p z w‖ ^ 2) dA := by
  have hg : Integrable (fun z => ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ)) dA := by
    simp_rw [ofReal_sq_norm_corrKernel]
    refine integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => ?_
    exact (hp.integrable j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk)).const_mul _
  exact hg.re.congr (ae_of_all _ fun z => RCLike.ofReal_re (K := ℂ) _)

/-- The reproducing property (p. 10), Bochner form: `∫ |𝒦_n(z,w)|² dA(z) = |𝒦_n(w,w)|`. -/
lemma integral_sq_norm_corrKernel {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) (w : ℂ) :
    ∫ z, ‖corrKernel Q n p z w‖ ^ 2 ∂dA = ‖corrKernel Q n p w w‖ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [ofReal_sq_norm_corrKernel]
  rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk =>
    (hp.integrable j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk)).const_mul _]
  have h : ∀ j ∈ Finset.range n, ∫ z, ∑ k ∈ Finset.range n,
      (conj ((p j).eval w) * (p k).eval w * (weight Q n w : ℂ)) *
        ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ)) ∂dA =
      conj ((p j).eval w) * (p j).eval w * (weight Q n w : ℂ) := by
    intro j hj
    rw [integral_finsetSum _ fun k hk =>
      (hp.integrable j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk)).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single j]
    · simp [hp.orthonormal j (Finset.mem_range.1 hj) j (Finset.mem_range.1 hj)]
    · intro k hk hkj
      simp [hp.orthonormal j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk), Ne.symm hkj]
    · intro hj'; exact absurd hj hj'
  rw [Finset.sum_congr rfl h, norm_corrKernel_self, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]
  ring

/-- The reproducing property (p. 10), `ℝ≥0∞` form. -/
lemma lintegral_sq_enorm_corrKernel {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) (w : ℂ) :
    ∫⁻ z, ‖corrKernel Q n p z w‖ₑ ^ 2 ∂dA = ‖corrKernel Q n p w w‖ₑ := by
  rw [← ofReal_norm, ← integral_sq_norm_corrKernel hp w,
    ofReal_integral_eq_lintegral_ofReal (integrable_sq_norm_corrKernel hp w)
      (ae_of_all _ fun z => sq_nonneg _)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The correlation kernel (5) of a continuous potential and a family of orthonormal polynomial
systems is a reproducing family (p. 10): it is jointly measurable, `|𝒦_n(z,w)| = |𝒦_n(w,z)|`,
and `∫ |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)`. -/
theorem isReproducingFamily_corrKernel {Q : ℂ → ℝ} (hQ : Continuous Q) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    IsReproducingFamily (fun n => corrKernel Q n (p n)) where
  measurable n := (continuous_corrKernel hQ n (p n)).measurable
  norm_symm n z w := norm_corrKernel_swap Q n (p n) w z
  reproducing n w := lintegral_sq_enorm_corrKernel (hp n) w

/-! ## Reproducing families: pair energy of an indicator and the variance bound -/

/-- `(z, w) ↦ |K_n(z,w)|²` is measurable on `ℂ × ℂ`. -/
lemma IsReproducingFamily.measurable_enorm_sq {K : ℕ → ℂ → ℂ → ℂ}
    (hK : IsReproducingFamily K) (n : ℕ) :
    Measurable (fun x : ℂ × ℂ => ‖K n x.1 x.2‖ₑ ^ 2) :=
  (hK.measurable n).eNorm.pow_const 2

/-- Tonelli and symmetry: `∫_s ∫_t |K(z,w)|² dA(w) dA(z) = ∫_t ∫_s |K(z,w)|² dA(w) dA(z)`
(no measurability of `s`, `t` is needed). -/
lemma IsReproducingFamily.lintegral_lintegral_swap {K : ℕ → ℂ → ℂ → ℂ}
    (hK : IsReproducingFamily K) (n : ℕ) (s t : Set ℂ) :
    ∫⁻ z in s, ∫⁻ w in t, ‖K n z w‖ₑ ^ 2 ∂dA ∂dA =
      ∫⁻ z in t, ∫⁻ w in s, ‖K n z w‖ₑ ^ 2 ∂dA ∂dA := by
  rw [MeasureTheory.lintegral_lintegral_swap
    (hK.measurable_enorm_sq n).aemeasurable]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  rw [← ofReal_norm, ← ofReal_norm, hK.norm_symm]

/-- `|𝟙_A(z) - 𝟙_A(w)| = 𝟙_A(z) 𝟙_{Aᶜ}(w) + 𝟙_{Aᶜ}(z) 𝟙_A(w)`. -/
lemma enorm_indicator_sub_indicator (A : Set ℂ) (z w : ℂ) :
    ‖A.indicator (fun _ => (1 : ℝ)) z - A.indicator (fun _ => (1 : ℝ)) w‖ₑ =
      A.indicator (fun _ => (1 : ℝ≥0∞)) z * Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) w +
        Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) z * A.indicator (fun _ => (1 : ℝ≥0∞)) w := by
  by_cases hz : z ∈ A <;> by_cases hw : w ∈ A <;> simp [hz, hw]

/-- `pairEnergy` of an indicator is twice the kernel side of (9) (p. 4):
`∫∫ |𝟙_A(z) - 𝟙_A(w)| |K(z,w)|² dA dA = 2 ∫_A ∫_{Aᶜ} |K(z,w)|² dA dA`, by Tonelli and the
symmetry `|K(z,w)| = |K(w,z)|`. -/
theorem pairEnergy_indicator_eq {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    pairEnergy (K n) (A.indicator fun _ => 1) = 2 * kernelVariance (K n) A := by
  have hF : ∀ s : Set ℂ, Measurable fun z => ∫⁻ w in s, ‖K n z w‖ₑ ^ 2 ∂dA :=
    fun s => (hK.measurable_enorm_sq n).lintegral_prod_right'
  have hinner : ∀ z, ∫⁻ w, ‖A.indicator (fun _ => (1 : ℝ)) z -
      A.indicator (fun _ => (1 : ℝ)) w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA =
      A.indicator (fun z => ∫⁻ w in Aᶜ, ‖K n z w‖ₑ ^ 2 ∂dA) z +
        Aᶜ.indicator (fun z => ∫⁻ w in A, ‖K n z w‖ₑ ^ 2 ∂dA) z := by
    intro z
    by_cases hz : z ∈ A
    · have h1 : A.indicator (fun z => ∫⁻ w in Aᶜ, ‖K n z w‖ₑ ^ 2 ∂dA) z =
          ∫⁻ w in Aᶜ, ‖K n z w‖ₑ ^ 2 ∂dA := indicator_of_mem hz _
      have h2 : Aᶜ.indicator (fun z => ∫⁻ w in A, ‖K n z w‖ₑ ^ 2 ∂dA) z = 0 :=
        indicator_of_notMem (by simpa using hz) _
      rw [h1, h2, add_zero, ← lintegral_indicator hA.compl]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ A <;> simp [hz, hw]
    · have h1 : A.indicator (fun z => ∫⁻ w in Aᶜ, ‖K n z w‖ₑ ^ 2 ∂dA) z = 0 :=
        indicator_of_notMem hz _
      have h2 : Aᶜ.indicator (fun z => ∫⁻ w in A, ‖K n z w‖ₑ ^ 2 ∂dA) z =
          ∫⁻ w in A, ‖K n z w‖ₑ ^ 2 ∂dA := indicator_of_mem (by simpa using hz) _
      rw [h1, h2, zero_add, ← lintegral_indicator hA]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ A <;> simp [hz, hw]
  rw [pairEnergy, lintegral_congr hinner, lintegral_add_left ((hF _).indicator hA),
    lintegral_indicator hA, lintegral_indicator hA.compl, hK.lintegral_lintegral_swap n Aᶜ A,
    kernelVariance, two_mul]

/-- The kernel side of (9) is at most `∫_A |K(z,z)| dA(z)`, by the reproducing property and the
symmetry (the inner integral over `Aᶜ` is at most the integral over `ℂ`). -/
theorem kernelVariance_le_lintegral_diag {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) (A : Set ℂ) :
    kernelVariance (K n) A ≤ ∫⁻ z in A, ‖K n z z‖ₑ ∂dA := by
  refine lintegral_mono fun z => ?_
  calc ∫⁻ w in Aᶜ, ‖K n z w‖ₑ ^ 2 ∂dA ≤ ∫⁻ w, ‖K n z w‖ₑ ^ 2 ∂dA := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, ‖K n w z‖ₑ ^ 2 ∂dA := by
        congr 1; funext w; rw [← ofReal_norm, ← ofReal_norm, hK.norm_symm]
    _ = ‖K n z z‖ₑ := hK.reproducing n z

end CS
