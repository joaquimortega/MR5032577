/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.GinibreBulk
import CountingStatistics.OrthoPolys

/-!
# The main theorems for the canonical orthonormal polynomials (module M14)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 3, 5, 21, 27.

Theorem 1.1, Proposition 5.1 and Corollary 5.8 (`Bulk.lean`) with the orthonormal system of p. 3
built from `Q` (`CS.orthoPolys`, existence and uniqueness in `OrthoPolys.lean`) instead of an
orthonormal system given as a parameter: the only remaining hypothesis on the kernels is
`KernelEstimates` for the canonical correlation kernels.  Since the correlation kernel does not
depend on the orthonormal system (`CS.corrKernel_eq_of_isOrthonormalPolys`), the canonical
hypothesis is the same as the one of `Bulk.lean` for any system `p`.

For the Ginibre ensemble the canonical system is the explicit one, `orthoPolys ginibreQ n j =
ginibrePoly n j` for `j < n` (`CS.orthoPolys_ginibreQ`), so the canonical kernel estimates hold
(`CS.ginibre_kernelEstimates_orthoPolys`): the hypothesis `hE` below is not vacuous. For the
interior of the droplet it is proved in `BulkKernel/Main.lean`, see `Final.lean`.

See `blueprint/M14_OrthoPolys.md`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- ★ Proposition 5.1 (p. 21), corrected (NOTEBOOK N-01, N-03, N-04), for the correlation kernels
of the orthonormal polynomials of `Q`. -/
theorem prop51_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) :=
  prop51 hQ hQ.isReproducingFamily_corrKernel_orthoPolys hE hL hLU hf hfL

/-- ★ The printed constant `1/(2π√π)` of Proposition 5.1 is false whenever `0 < [f] < ∞`
(NOTEBOOK N-01), for the correlation kernels of the orthonormal polynomials of `Q`. -/
theorem prop51_printed_false_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) :=
  prop51_printed_false hQ hQ.isReproducingFamily_corrKernel_orthoPolys hE hL hLU hf hfL h0 htop

/-- ★ Theorem 1.1 (p. 5), weighted-perimeter form, with the orthonormal polynomials of `Q`:
`Var N_A / √n → [𝟙_A]^{√ΔQ}_BV / (2π√π)` for every Borel `A` in a compact subset of the bulk. -/
theorem theorem11_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1))) :=
  theorem11 hQ hQ.isOrthonormalPolys_orthoPolys hE hL hLU hA hAL

/-- ★ Theorem 1.1 (p. 5), `ℋ¹` form (NOTEBOOK N-20), with the orthonormal polynomials of `Q`. -/
theorem theorem11_hausdorff_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1])) :=
  theorem11_hausdorff hQ hQ.isOrthonormalPolys_orthoPolys hE hL hLU hA hAL

/-- ★ Corollary 5.8 (p. 27; NOTEBOOK N-15), with the orthonormal polynomials of `Q`. -/
theorem cor58_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1) :=
  cor58 hQ hQ.isOrthonormalPolys_orthoPolys hE hL hLU

/-! ## The Ginibre ensemble -/

/-- The orthonormal polynomials of the Ginibre ensemble are `√(n^{j+1}/j!) z^j` (`j < n`), by
uniqueness. -/
theorem orthoPolys_ginibreQ {n j : ℕ} (hj : j < n) : orthoPolys ginibreQ n j = ginibrePoly n j :=
  (ginibre_isOrthonormalPolys n).orthoPolys_eq hj

/-- The canonical Ginibre correlation kernel is the explicit one. -/
theorem corrKernel_orthoPolys_ginibreQ (n : ℕ) :
    corrKernel ginibreQ n (orthoPolys ginibreQ n) = corrKernel ginibreQ n (ginibrePoly n) :=
  (ginibre_isOrthonormalPolys n).corrKernel_orthoPolys

/-- The Ginibre ensemble satisfies the kernel estimates for its canonical correlation kernels
(non-vacuity of the hypothesis `hE` above). -/
theorem ginibre_kernelEstimates_orthoPolys :
    KernelEstimates ginibreQ ginibreQc (ball 0 1)
      (fun n => corrKernel ginibreQ n (orthoPolys ginibreQ n)) := by
  simpa only [corrKernel_orthoPolys_ginibreQ] using ginibre_kernelEstimates

end CS
