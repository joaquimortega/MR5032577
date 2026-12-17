/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.MatrixModel.Weyl

/-!
# Normalisation of the matrix model and the eigenvalue side (module M17)

* `ofReal (jointDensity Q n z) = e^{-n ∑ Q(z_i)} ∏_{i<j} |z_j - z_i|²`, so by the Weyl formula
  `𝒵_n = c_n Z_n` with `Z_n = ∫ jointDensity dA^{⊗n}` (H1);
* `Z_n > 0` for every measurable real `Q` (H3); `Z_n < ∞` under continuity and the growth
  condition (2) (H4) is `CS.lintegral_jointDensity_pos_lt_top` (`OrthoPolys.lean`, M14), used in
  `MatrixModel.lean`;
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
  set μ : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n => dA
  have hmeas := (measurable_jointDensity hQ n).ennreal_ofReal
  rw [lintegral_pos_iff_support hmeas]
  have hS : {z : Fin n → ℂ | Function.Injective z} ⊆
      Function.support fun z => ENNReal.ofReal (jointDensity Q n z) :=
    fun z hz => (ENNReal.ofReal_pos.2 (jointDensity_pos hz)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hS)
  have hnull : μ {z : Fin n → ℂ | ¬ Function.Injective z} = 0 := by
    have h := volume_setOf_not_injective (n := n)
    rw [volume_pi_eq_smul_pi_dA, smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (ENNReal.ofReal_pos.2 Real.pi_pos).ne')
  have huniv : μ univ ≠ 0 := (isOpen_univ.measure_pos μ ⟨0, trivial⟩).ne'
  have hle : μ univ ≤ μ {z | Function.Injective z} + μ {z | ¬ Function.Injective z} := by
    refine le_trans (measure_mono fun z _ => ?_) (measure_union_le _ _)
    by_cases h : Function.Injective z
    · exact Or.inl h
    · exact Or.inr h
  refine pos_iff_ne_zero.2 fun h0 => huniv (nonpos_iff_eq_zero.1 ?_)
  simpa [h0, hnull] using hle

/-! ## Counting statistics and enumerations -/

open Classical in
/-- The number of entries of `z` in `A` is the linear statistic of `𝟙_A`. -/
theorem card_filter_map_eq_linearStatistic (A : Set ℂ) (z : Fin n → ℂ) :
    ((((Multiset.map z Finset.univ.val).filter (· ∈ A)).card : ℕ) : ℝ) =
      linearStatistic (A.indicator fun _ => 1) z := by
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Finset.card_filter, Nat.cast_sum]
  simp [linearStatistic, Set.indicator_apply]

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
  have hcard : ∀ c, Fintype.card {i // z' i = c} = Fintype.card {i // z i = c} := fun c => by
    have h1 := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_val, ← Finset.card_val,
      Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using h1.symm
  refine ⟨Equiv.ofFiberEquiv (f := z') (g := z) fun c => Fintype.equivOfCardEq (hcard c), ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map (f := z') (g := z) (fun c => Fintype.equivOfCardEq (hcard c))
    i).symm

/-- The eigenvalues of a matrix can be enumerated: there is `e` with
`{e(M)_1, …, e(M)_n} = spec M` (with multiplicity) for every `M`. -/
theorem exists_eigenvalue_enumeration (n : ℕ) :
    ∃ e : MatrixSpace n → Fin n → ℂ,
      ∀ M, Multiset.map (e M) Finset.univ.val = (toMatrix M).charpoly.roots := by
  refine ⟨fun M i => ((toMatrix M).charpoly.roots.toList).getD i 0, fun M => ?_⟩
  set l := (toMatrix M).charpoly.roots.toList with hl
  have hlen : l.length = n := by
    rw [hl, Multiset.length_toList]
    have := Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits (toMatrix M).charpoly)
    rw [this, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h : List.ofFn (fun i : Fin n => l.getD i 0) = l := by
    refine List.ext_get (by simp [hlen]) fun i h1 h2 => ?_
    simp [List.getElem?_eq_getElem h2]
  rw [Fin.univ_val_map, h, hl, Multiset.coe_toList]

end

end CS
