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
  set μ : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n => dA with hμ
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
  have huniv : μ univ ≠ 0 := by
    rw [hμ, Measure.pi_univ]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [dA, smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
  have hle : μ univ ≤ μ {z | Function.Injective z} + μ {z | ¬ Function.Injective z} := by
    refine le_trans (measure_mono fun z _ => ?_) (measure_union_le _ _)
    by_cases h : Function.Injective z
    · exact Or.inl h
    · exact Or.inr h
  refine pos_iff_ne_zero.2 fun h0 => huniv (nonpos_iff_eq_zero.1 ?_)
  simpa [h0, hnull] using hle

/-! ## Finiteness under the growth condition (H4) -/

/-- `|w - z|² ≤ 2 (1 + |z|²)(1 + |w|²)`. -/
theorem norm_sub_sq_le (z w : ℂ) : ‖w - z‖ ^ 2 ≤ 2 * ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have h4 : ‖w - z‖ ^ 2 ≤ (‖w‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le w z) 2
  nlinarith [sq_nonneg (‖w‖ - ‖z‖), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖w‖)]

/-- The Vandermonde bound `∏_{i<j} |z_j - z_i|² ≤ 2^{n(n-1)/2} ∏_i (1 + |z_i|²)^{n-1}`. -/
theorem prod_norm_sub_sq_le (z : Fin n → ℂ) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2 ≤
      2 ^ n.choose 2 * ∏ i, (1 + ‖z i‖ ^ 2) ^ (n - 1) := by
  calc ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2
      ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, 2 * ((1 + ‖z i‖ ^ 2) * (1 + ‖z j‖ ^ 2)) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => by positivity)
          fun i _ => Finset.prod_le_prod₀ (fun j _ => by positivity)
            fun j _ => norm_sub_sq_le (z i) (z j)
    _ = 2 ^ n.choose 2 * ∏ i, (1 + ‖z i‖ ^ 2) ^ (n - 1) := by
        have h2 : ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) = 2 ^ n.choose 2 := by
          rw [← prod_finStrictUpper_eq_prod_Ioi (fun _ _ => (2 : ℝ)), Finset.prod_const,
            Finset.card_univ, TauCeti.card_finStrictUpper]
        have h3 := Fin.prod_prod_Ioi_mul (fun i => 1 + ‖z i‖ ^ 2)
        have e1 : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, 2 * ((1 + ‖z i‖ ^ 2) * (1 + ‖z j‖ ^ 2)) =
            (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((1 + ‖z i‖ ^ 2) * (1 + ‖z j‖ ^ 2)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_mul_distrib]
        rw [e1, h2, h3, ← Finset.prod_pow]

/-- Outside a large disc the weight decays like `(1 + |z|)^{-(2 + 2nη)}`. -/
theorem mul_weight_le_of_growth {Q : ℂ → ℝ} {η R : ℝ} (hη : 0 < η)
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (hn : 1 ≤ n) {z : ℂ}
    (hz : max R 1 ≤ ‖z‖) :
    (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z ≤
      2 ^ (n - 1) * 2 ^ (2 + 2 * n * η) * (1 + ‖z‖) ^ (-(2 + 2 * n * η)) := by
  have ht1 : 1 ≤ ‖z‖ := le_of_max_le_right hz
  have htR : R ≤ ‖z‖ := le_of_max_le_left hz
  set t := ‖z‖
  have htpos : 0 < t := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set s : ℝ := 2 + 2 * n * η with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have ha : weight Q n z ≤ t ^ (-(2 * n * (1 + η))) := by
    rw [weight, Real.rpow_def_of_pos htpos]
    apply Real.exp_le_exp.2
    have h1 := hR z htR
    have h2 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hn0
    nlinarith
  have hb : (1 + t ^ 2) ^ (n - 1) ≤ 2 ^ (n - 1) * (t ^ 2) ^ (n - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hcomb : (t ^ 2) ^ (n - 1) * t ^ (-(2 * n * (1 + η))) = t ^ (-s) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add htpos]
    congr 1
    push_cast [Nat.cast_sub hn]
    rw [hs]
    ring
  have hc : t ^ (-s) ≤ 2 ^ s * (1 + t) ^ (-s) := by
    rw [Real.rpow_neg htpos.le, Real.rpow_neg (by positivity)]
    have h1 : (1 + t) ^ s ≤ (2 * t) ^ s :=
      Real.rpow_le_rpow (by positivity) (by linarith) hs0.le
    rw [Real.mul_rpow (by norm_num) htpos.le] at h1
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc (1 + t ^ 2) ^ (n - 1) * weight Q n z
      ≤ 2 ^ (n - 1) * (t ^ 2) ^ (n - 1) * t ^ (-(2 * n * (1 + η))) :=
        mul_le_mul hb ha (by unfold weight; positivity) (by positivity)
    _ = 2 ^ (n - 1) * t ^ (-s) := by rw [mul_assoc, hcomb]
    _ ≤ 2 ^ (n - 1) * (2 ^ s * (1 + t) ^ (-s)) := by gcongr
    _ = _ := by rw [mul_assoc]

/-- A global polynomial bound for the one-variable weight under the growth condition. -/
theorem exists_bound_mul_weight {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (hn : 1 ≤ n) :
    ∃ s : ℝ, 2 < s ∧ ∃ C : ℝ, ∀ z : ℂ,
      (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z ≤ C * (1 + ‖z‖) ^ (-s) := by
  obtain ⟨η, hη, R, hR⟩ := hgrowth
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨2 + 2 * n * η, by nlinarith, ?_⟩
  set s : ℝ := 2 + 2 * n * η with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hf : Continuous fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z := by
    unfold weight
    fun_prop
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) (max R 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 (mem_closedBall_self (by positivity)))
  have hC₂ : 0 ≤ (2 : ℝ) ^ (n - 1) * 2 ^ s := by positivity
  refine ⟨C₁ * (1 + max R 1) ^ s + 2 ^ (n - 1) * 2 ^ s, fun z => ?_⟩
  have hpow : 0 ≤ (1 + ‖z‖) ^ (-s) := by positivity
  have hB : 0 ≤ C₁ * (1 + max R 1) ^ s := by positivity
  by_cases hz : ‖z‖ ≤ max R 1
  · have h1 := hC₁ z (mem_closedBall_zero_iff.2 hz)
    rw [Real.norm_of_nonneg (by unfold weight; positivity)] at h1
    have h2 : 1 ≤ (1 + max R 1) ^ s * (1 + ‖z‖) ^ (-s) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hs0.le
    calc (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z ≤ C₁ := h1
      _ ≤ C₁ * ((1 + max R 1) ^ s * (1 + ‖z‖) ^ (-s)) := le_mul_of_one_le_right hC₁0 h2
      _ ≤ _ := by nlinarith [mul_nonneg hC₂ hpow]
  · have h1 := mul_weight_le_of_growth hη hR hn (le_of_lt (not_le.1 hz))
    calc (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z
        ≤ 2 ^ (n - 1) * 2 ^ s * (1 + ‖z‖) ^ (-s) := h1
      _ ≤ _ := by nlinarith [mul_nonneg hB hpow]

/-- The one-variable integral `∫ (1 + |z|²)^{n-1} e^{-nQ(z)} dA(z)` is finite. -/
theorem lintegral_mul_weight_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (hn : 1 ≤ n) :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z) ∂dA < ⊤ := by
  obtain ⟨s, hs, C, hC⟩ := exists_bound_mul_weight hQ hgrowth hn
  have hf : Continuous fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z := by
    unfold weight
    fun_prop
  have hint : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z) volume := by
    refine Integrable.mono' ((integrable_one_add_norm (μ := volume) (E := ℂ)
      (by rw [Complex.finrank_real_complex]; exact_mod_cast hs)).const_mul C)
      hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by unfold weight; positivity)]
    exact hC z
  have hdA : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z) dA := by
    rw [dA]
    exact hint.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne')
  exact hdA.lintegral_lt_top

/-- **H4.** `Z_n < ∞` under continuity and the growth condition (2). -/
theorem lintegral_jointDensity_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ : Fin n => dA) < ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ∀ z : Fin 0 → ℂ, ENNReal.ofReal (jointDensity Q 0 z) = 1 := fun z => by
      simp [jointDensity]
    simp_rw [h1]
    rw [lintegral_one, Measure.pi_univ]
    simp
  have hmeas1 : Measurable fun z : ℂ =>
      ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z) := by
    unfold weight
    exact (by fun_prop : Continuous fun z : ℂ =>
      (1 + ‖z‖ ^ 2) ^ (n - 1) * Real.exp (-(n * Q z))).measurable.ennreal_ofReal
  have hbound : ∀ z : Fin n → ℂ, ENNReal.ofReal (jointDensity Q n z) ≤
      2 ^ n.choose 2 * ∏ i, ENNReal.ofReal ((1 + ‖z i‖ ^ 2) ^ (n - 1) * weight Q n (z i)) := by
    intro z
    have hw : ∀ j, 0 ≤ weight Q n (z j) := fun j => by unfold weight; positivity
    have h1 : jointDensity Q n z ≤
        2 ^ n.choose 2 * ∏ i, ((1 + ‖z i‖ ^ 2) ^ (n - 1) * weight Q n (z i)) := by
      unfold jointDensity
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (prod_norm_sub_sq_le z)
        (Finset.prod_nonneg fun j _ => hw j)
    calc ENNReal.ofReal (jointDensity Q n z)
        ≤ ENNReal.ofReal (2 ^ n.choose 2 *
          ∏ i, ((1 + ‖z i‖ ^ 2) ^ (n - 1) * weight Q n (z i))) := ENNReal.ofReal_le_ofReal h1
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg
          (fun i _ => mul_nonneg (by positivity) (hw i)), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat]
  calc ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ : Fin n => dA)
      ≤ ∫⁻ z, 2 ^ n.choose 2 * ∏ i, ENNReal.ofReal
          ((1 + ‖z i‖ ^ 2) ^ (n - 1) * weight Q n (z i)) ∂(Measure.pi fun _ : Fin n => dA) :=
        lintegral_mono hbound
    _ = 2 ^ n.choose 2 * ∏ _i : Fin n, ∫⁻ y, ENNReal.ofReal
          ((1 + ‖y‖ ^ 2) ^ (n - 1) * weight Q n y) ∂dA := by
        have hmP : Measurable fun z : Fin n → ℂ => ∏ i, ENNReal.ofReal
            ((1 + ‖z i‖ ^ 2) ^ (n - 1) * weight Q n (z i)) :=
          Finset.measurable_prod _ fun i _ => hmeas1.comp (measurable_pi_apply i)
        rw [lintegral_const_mul _ hmP,
          TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n => dA)
            (f := fun _ y => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (n - 1) * weight Q n y))
            (fun _ => hmeas1)]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
        (ENNReal.prod_lt_top fun i _ => lintegral_mul_weight_lt_top hQ hgrowth hn)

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
