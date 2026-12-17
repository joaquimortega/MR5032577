/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Weyl
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Algebra.BigOperators.Fin

/-!
# Normalisation of the matrix model and the eigenvalue side (module M17)

* `ofReal (jointDensity Q n z) = e^{-n ∑ Q(z_i)} ∏_{i<j} |z_j - z_i|²`, so by the Weyl formula
  `𝒵_n = c_n Z_n` with `Z_n = ∫ jointDensity dA^{⊗n}` (H1);
* `Z_n > 0` for every measurable real `Q` (H3);
* `Z_n < ∞` under continuity and the growth condition (2) (H4);
* the eigenvalue count of a tuple is its linear statistic of `𝟙_A`; enumerations of the
  eigenvalue multiset (for the permutation-invariant form of the main theorem).

Blueprint: `blueprint/M17_MatrixModel.md` §4.9.
-/

open MeasureTheory Set Polynomial Metric
open scoped ENNReal NNReal Matrix Real

namespace CS

noncomputable section

variable {n : ℕ}

/-! ## The joint density in multiset form (H1) -/

/-- `∑_{λ ∈ {z_i}} Q(λ) = ∑_i Q(z_i)`. -/
theorem sum_map_multiset (Q : ℂ → ℝ) (z : Fin n → ℂ) :
    ((Multiset.map z Finset.univ.val).map Q).sum = ∑ i, Q (z i) := by
  rw [Multiset.map_map]
  rfl

/-- `ofReal (jointDensity Q n z) = ofReal (e^{-n ∑_i Q(z_i)}) ∏_{i<j} ‖z_j - z_i‖ₑ²`, with the sum
written over the multiset `{z_i}`. -/
theorem ofReal_jointDensity_eq (Q : ℂ → ℝ) (n : ℕ) (z : Fin n → ℂ) :
    ENNReal.ofReal (jointDensity Q n z) =
      ENNReal.ofReal (Real.exp (-(n * ((Multiset.map z Finset.univ.val).map Q).sum))) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 := by
  rw [jointDensity, sum_map_multiset, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
    Finset.prod_nonneg fun j _ => by positivity), mul_comm]
  congr 1
  · simp only [weight]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  · rw [ENNReal.ofReal_prod_of_nonneg fun i _ => Finset.prod_nonneg fun j _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The joint density (3) is measurable for measurable `Q`. -/
theorem measurable_jointDensity {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) :
    Measurable (jointDensity Q n) := by
  unfold jointDensity weight
  fun_prop

/-- The weight `z ↦ e^{-n ∑ Q(z_i)}`, as a function of the multiset, has a measurable pullback. -/
theorem measurable_exp_traceQ_multiset {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) :
    Measurable fun z : Fin n → ℂ =>
      ENNReal.ofReal (Real.exp (-(n * ((Multiset.map z Finset.univ.val).map Q).sum))) := by
  simp only [sum_map_multiset]
  exact (Real.measurable_exp.comp ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    hQ.comp (measurable_pi_apply i))).neg)).ennreal_ofReal

/-- **H1.** `𝒵_n = c Z_n` for the constant `c` of the Weyl formula. -/
theorem matrixModelZ_eq_mul {Q : ℂ → ℝ} (hQ : Measurable Q) {c : ℝ≥0∞}
    (hW : ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          c * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA)) :
    matrixModelZ Q n = c * ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) := by
  have h := hW (fun s => ENNReal.ofReal (Real.exp (-(n * (s.map Q).sum))))
    (measurable_exp_traceQ_multiset hQ n)
  simp only [matrixModelZ, traceQ]
  rw [h]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [ofReal_jointDensity_eq]

/-! ## Positivity (H3) -/

/-- The joint density is positive at tuples with distinct entries. -/
theorem jointDensity_pos {Q : ℂ → ℝ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    0 < jointDensity Q n z := by
  unfold jointDensity weight
  refine mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_)
    (Finset.prod_pos fun j _ => Real.exp_pos _)
  have hji : j ≠ i := (Finset.mem_Ioi.1 hj).ne'
  exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz.ne hji))) 2

/-- **H3.** `Z_n > 0` for every measurable real `Q`. -/
theorem lintegral_jointDensity_pos {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) :
    0 < ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ : Fin n => dA) := by
  sorry

/-! ## Finiteness under the growth condition (H4) -/

/-- `|w - z|² ≤ 2 (1 + |z|²)(1 + |w|²)`. -/
theorem norm_sub_sq_le (z w : ℂ) : ‖w - z‖ ^ 2 ≤ 2 * ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have h4 : ‖w - z‖ ^ 2 ≤ (‖w‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le w z) 2
  nlinarith [sq_nonneg (‖w‖ - ‖z‖), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖w‖)]

/-- The Vandermonde bound `∏_{i<j} |z_j - z_i|² ≤ 2^{n(n-1)/2} ∏_i (1 + |z_i|²)^{n-1}`. -/
theorem prod_norm_sub_sq_le (z : Fin n → ℂ) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2 ≤
      2 ^ n.choose 2 * ∏ i, (1 + ‖z i‖ ^ 2) ^ (n - 1) := by
  sorry

/-- Outside a large disc the weight decays like `(1 + |z|)^{-(2 + 2nη)}`. -/
theorem mul_weight_le_of_growth {Q : ℂ → ℝ} {η R : ℝ} (hη : 0 < η)
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (hn : 1 ≤ n) {z : ℂ}
    (hz : max R 1 ≤ ‖z‖) :
    (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z ≤
      2 ^ (n - 1) * 2 ^ (2 + 2 * n * η) * (1 + ‖z‖) ^ (-(2 + 2 * n * η)) := by
  sorry

/-- The one-variable integral `∫ (1 + |z|²)^{n-1} e^{-nQ(z)} dA(z)` is finite. -/
theorem lintegral_mul_weight_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (hn : 1 ≤ n) :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z) ∂dA < ⊤ := by
  sorry

/-- **H4.** `Z_n < ∞` under continuity and the growth condition (2). -/
theorem lintegral_jointDensity_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ : Fin n => dA) < ⊤ := by
  sorry

/-! ## Counting statistics and enumerations -/

open Classical in
/-- The number of entries of `z` in `A` is the linear statistic of `𝟙_A`. -/
theorem card_filter_map_eq_linearStatistic (A : Set ℂ) (z : Fin n → ℂ) :
    ((((Multiset.map z Finset.univ.val).filter (· ∈ A)).card : ℕ) : ℝ) =
      linearStatistic (A.indicator fun _ => 1) z := by
  sorry

/-- The linear statistic of an indicator is measurable. -/
theorem measurable_linearStatistic_indicator {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable (linearStatistic (n := n) (A.indicator fun _ => (1 : ℝ))) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.indicator hA).comp (measurable_pi_apply i)

/-- The linear statistic of an indicator is nonnegative. -/
theorem linearStatistic_indicator_nonneg (A : Set ℂ) (z : Fin n → ℂ) :
    0 ≤ linearStatistic (A.indicator fun _ => (1 : ℝ)) z :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Two tuples with the same multiset of entries differ by a permutation. -/
theorem exists_perm_of_map_eq {z z' : Fin n → ℂ}
    (h : Multiset.map z Finset.univ.val = Multiset.map z' Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := by
  sorry

/-- The eigenvalues of a matrix can be enumerated: there is `e` with
`{e(M)_1, …, e(M)_n} = spec M` (with multiplicity) for every `M`. -/
theorem exists_eigenvalue_enumeration (n : ℕ) :
    ∃ e : MatrixSpace n → Fin n → ℂ,
      ∀ M, Multiset.map (e M) Finset.univ.val = (toMatrix M).charpoly.roots := by
  sorry

end

end CS
