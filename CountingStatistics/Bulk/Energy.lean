/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Gaussian
import CountingStatistics.Reduction
import CountingStatistics.BV

/-!
# Elementary properties of the pair energy and of the Gaussian energy

The area measure `dA` versus `volume` (see also `lintegral_dA`, `integrable_dA_iff` in
`Kernel.lean`; the reduction to measurable `f` is M04's `Reduction.exists_measurable_ae_eq`,
`Reduction.pairEnergy_congr_ae`); the triangle inequality and
the diagonal bound `F(h) ≤ 2 ∫ |h(z)| K(z,z) dA(z)` for the pair energy (reproducing property);
finiteness of the Gaussian energy; comparison with the Gaussian energy of a constant coefficient
(frozen exponent, for the case `[f] = ∞`), its translation structure, and the fact that
mollification does not increase it.  See `blueprint/M06_Bulk.md`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Real

namespace CS

/-! ### `dA` and `volume` -/

theorem ae_dA : ae dA = ae (volume : Measure ℂ) := by
  unfold dA
  exact Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) volume

/-! ### Reduction to measurable functions -/

/-! ### The pair energy -/

/-- Triangle inequality: `F(f) ≤ F(g) + F(f - g)`. -/
theorem pairEnergy_le_add {K : ℂ → ℂ → ℂ} (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2)
    (f : ℂ → ℝ) {g : ℂ → ℝ} (hg : Measurable g) :
    pairEnergy K f ≤ pairEnergy K g + pairEnergy K (f - g) := by
  unfold pairEnergy
  have hpt : ∀ z w, ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ≤ ‖g z - g w‖ₑ * ‖K z w‖ₑ ^ 2 +
      ‖(f - g) z - (f - g) w‖ₑ * ‖K z w‖ₑ ^ 2 := fun z w => by
    rw [← add_mul]
    gcongr
    calc ‖f z - f w‖ₑ = ‖(g z - g w) + ((f - g) z - (f - g) w)‖ₑ := by
          congr 1; simp only [Pi.sub_apply]; ring
      _ ≤ _ := eNorm_add_le _ _
  have hA : Measurable fun p : ℂ × ℂ => ‖g p.1 - g p.2‖ₑ * ‖K p.1 p.2‖ₑ ^ 2 :=
    ((hg.comp measurable_fst).sub (hg.comp measurable_snd)).eNorm.mul (hK.eNorm.pow_const 2)
  calc ∫⁻ z, ∫⁻ w, ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ∂dA ∂dA
      ≤ ∫⁻ z, ∫⁻ w, (‖g z - g w‖ₑ * ‖K z w‖ₑ ^ 2 +
        ‖(f - g) z - (f - g) w‖ₑ * ‖K z w‖ₑ ^ 2) ∂dA ∂dA :=
        lintegral_mono fun z => lintegral_mono fun w => hpt z w
    _ = _ := by
        rw [← lintegral_add_left hA.lintegral_prod_right']
        refine lintegral_congr fun z => ?_
        exact lintegral_add_left (hA.comp (measurable_prodMk_left)) _

/-- `F_n(h) ≤ 2 ∫ |h(z)| |K_n(z,z)| dA(z)` (symmetry and reproducing property). -/
theorem pairEnergy_le_diag {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {h : ℂ → ℝ} (hh : Measurable h) :
    pairEnergy (K n) h ≤ 2 * ∫⁻ z, ‖h z‖ₑ * ‖K n z z‖ₑ ∂dA := by
  unfold pairEnergy
  have hsq := hK.measurable_enorm_sq n
  have hA : Measurable fun p : ℂ × ℂ => ‖h p.1‖ₑ * ‖K n p.1 p.2‖ₑ ^ 2 :=
    (hh.comp measurable_fst).eNorm.mul hsq
  have hB : Measurable fun p : ℂ × ℂ => ‖h p.2‖ₑ * ‖K n p.1 p.2‖ₑ ^ 2 :=
    (hh.comp measurable_snd).eNorm.mul hsq
  have hpt : ∀ z w, ‖h z - h w‖ₑ * ‖K n z w‖ₑ ^ 2 ≤
      ‖h z‖ₑ * ‖K n z w‖ₑ ^ 2 + ‖h w‖ₑ * ‖K n z w‖ₑ ^ 2 := fun z w => by
    rw [← add_mul]; gcongr; exact eNorm_sub_le
  have h1 : ∫⁻ z, ∫⁻ w, ‖h z‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA = ∫⁻ z, ‖h z‖ₑ * ‖K n z z‖ₑ ∂dA := by
    refine lintegral_congr fun z => ?_
    rw [lintegral_const_mul' _ _ eNorm_ne_top, ← hK.reproducing n z]
    congr 2; funext w; rw [← ofReal_norm, ← ofReal_norm, hK.norm_symm]
  have h2 : ∫⁻ z, ∫⁻ w, ‖h w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA = ∫⁻ z, ‖h z‖ₑ * ‖K n z z‖ₑ ∂dA := by
    rw [lintegral_lintegral_swap hB.aemeasurable]
    refine lintegral_congr fun w => ?_
    rw [lintegral_const_mul' _ _ eNorm_ne_top, hK.reproducing n w]
  calc ∫⁻ z, ∫⁻ w, ‖h z - h w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA
      ≤ ∫⁻ z, ∫⁻ w, (‖h z‖ₑ * ‖K n z w‖ₑ ^ 2 + ‖h w‖ₑ * ‖K n z w‖ₑ ^ 2) ∂dA ∂dA :=
        lintegral_mono fun z => lintegral_mono fun w => hpt z w
    _ = ∫⁻ z, ((∫⁻ w, ‖h z‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA) +
          ∫⁻ w, ‖h w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA) ∂dA :=
        lintegral_congr fun z => lintegral_add_left (hA.comp measurable_prodMk_left) _
    _ = _ := by
        rw [lintegral_add_left hA.lintegral_prod_right', h1, h2, two_mul]

/-- `F_n(h) ≤ 2 B ∫ |h| dA` if `h` is supported in a set where `|K_n(z,z)| ≤ B`. -/
theorem pairEnergy_le_of_support_subset {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) {h : ℂ → ℝ} (hh : Measurable h) {S : Set ℂ} (hhS : Function.support h ⊆ S) {B : ℝ}
    (hB : ∀ z ∈ S, ‖K n z z‖ ≤ B) :
    pairEnergy (K n) h ≤ 2 * ENNReal.ofReal B * ∫⁻ z, ‖h z‖ₑ ∂dA := by
  refine (pairEnergy_le_diag hK n hh).trans ?_
  rw [mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  by_cases hz : h z = 0
  · simp [hz]
  · rw [mul_comm]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB z (hhS hz))

/-! ### The Gaussian energy -/

/-- If `f` is supported in `S`, it is constant on `ball w r` for `w ∉ thickening r S`. -/
theorem apply_eq_of_support_subset_of_notMem_thickening {f : ℂ → ℝ} {S : Set ℂ} {r : ℝ} {w : ℂ}
    (hfS : Function.support f ⊆ S) (hw : w ∉ thickening r S) {z : ℂ} (hz : z ∈ ball w r) :
    f z = f w := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hz' : z ∉ S := fun h => hw (mem_thickening_iff.2 ⟨z, h, by rw [dist_comm]; exact hz⟩)
  have hw' : w ∉ S := fun h => hw (self_subset_thickening hr S h)
  rw [Function.notMem_support.1 (fun h => hz' (hfS h)),
    Function.notMem_support.1 (fun h => hw' (hfS h))]

/-- The Gaussian energy of an integrable function supported in `S` is finite if
`0 < a₀ ≤ a ≤ a₁` on `thickening r S` (from M03's `gaussEnergy_le_lintegral` and
`gaussEnergy_congr`; needed to absorb the `G³_n` term, review rv1). -/
theorem gaussEnergy_lt_top {a : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ} (hfi : Integrable f)
    (hfS : Function.support f ⊆ S) {r a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ w ∈ thickening r S, a₀ ≤ a w ∧ a w ≤ a₁) (n : ℕ) : gaussEnergy a n r f < ⊤ := by
  set T := thickening r S
  set b : ℝ := max a₀ a₁
  set a' : ℂ → ℝ := fun w => max a₀ (min (a w) b) with ha'
  have hbd' : ∀ w, a₀ ≤ a' w ∧ a' w ≤ b := fun w =>
    ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_right _ _)⟩
  have heq : EqOn a a' T := fun w hw => by
    obtain ⟨h0, h1⟩ := ha w hw
    simp only [ha']
    rw [min_eq_left (h1.trans (le_max_right _ _)), max_eq_right h0]
  rw [gaussEnergy_congr heq (fun w hw z hz =>
    apply_eq_of_support_subset_of_notMem_thickening hfS hw hz) n]
  refine (gaussEnergy_le_lintegral ha₀ hbd' (hfi.aemeasurable.smul_measure _) n r).trans_lt ?_
  rw [lintegral_dA]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.2 (by simp [Real.pi_pos])) hfi.hasFiniteIntegral)

/-- Frozen exponent: if `a₀ ≤ a ≤ a₁` on `thickening r S`, then
`(a₀/a₁)² G^{a₁}(f) ≤ G^a(f)` for `f` supported in `S`. -/
theorem ofReal_mul_gaussEnergy_const_le {a : ℂ → ℝ} {S : Set ℂ} {f : ℂ → ℝ}
    (hfS : Function.support f ⊆ S) {r a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ w ∈ thickening r S, a₀ ≤ a w ∧ a w ≤ a₁) (n : ℕ) :
    ENNReal.ofReal ((a₀ / a₁) ^ 2) * gaussEnergy (fun _ => a₁) n r f ≤ gaussEnergy a n r f := by
  unfold gaussEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
  by_cases hw : w ∈ thickening r S
  · obtain ⟨h0, h1⟩ := ha w hw
    have ha₁ : 0 < a₁ := ha₀.trans_le (h0.trans h1)
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    unfold modelKernel
    have e1 : (a₀ / a₁) ^ 2 * ((n : ℝ) ^ 2 * a₁ ^ 2 * Real.exp (-(n * a₁ * ‖z - w‖ ^ 2))) =
        (n : ℝ) ^ 2 * a₀ ^ 2 * Real.exp (-(n * a₁ * ‖z - w‖ ^ 2)) := by
      field_simp
    rw [e1]
    have : Real.exp (-(n * a₁ * ‖z - w‖ ^ 2)) ≤ Real.exp (-(n * a w * ‖z - w‖ ^ 2)) := by
      apply Real.exp_le_exp.2
      have : (n : ℝ) * a w * ‖z - w‖ ^ 2 ≤ n * a₁ * ‖z - w‖ ^ 2 := by gcongr
      linarith
    gcongr
  · rw [apply_eq_of_support_subset_of_notMem_thickening hfS hw hz]
    simp

/-- For a constant coefficient the Gaussian energy is an average of translation moduli. -/
theorem gaussEnergy_const_eq (b : ℝ) (n : ℕ) (r : ℝ) {f : ℂ → ℝ} (hf : Measurable f) :
    gaussEnergy (fun _ => b) n r f =
      ∫⁻ h in ball 0 r, ENNReal.ofReal (modelKernel (fun _ => b) n 0 h) *
        ∫⁻ w, ‖f (w + h) - f w‖ₑ ∂dA ∂dA := by
  have hk : ∀ w h : ℂ, modelKernel (fun _ => b) n w (w + h) = modelKernel (fun _ => b) n 0 h :=
    fun w h => by simp [modelKernel]
  rw [gaussEnergy_eq]
  simp_rw [hk]
  have hm : Measurable (fun p : ℂ × ℂ => ‖f (p.1 + p.2) - f p.1‖ₑ *
      ENNReal.ofReal (modelKernel (fun _ => b) n 0 p.2)) := by
    refine Measurable.mul (α := ℂ × ℂ) (M := ℝ≥0∞) ?_ ?_
    · exact ((hf.comp (measurable_fst.add measurable_snd)).sub (hf.comp measurable_fst)).eNorm
    · exact ENNReal.measurable_ofReal.comp
        ((continuous_modelKernel (fun _ => b) n 0).measurable.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun h => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [mul_comm]

/-- Mollification does not increase the Gaussian energy with constant coefficient. -/
theorem gaussEnergy_const_mollify_le (b : ℝ) (n : ℕ) (r : ℝ) {f : ℂ → ℝ} (hf : Measurable f)
    (hfi : Integrable f) (φ : ContDiffBump (0 : ℂ)) :
    gaussEnergy (fun _ => b) n r (mollify φ f) ≤ gaussEnergy (fun _ => b) n r f := by
  have hfφ : Measurable (mollify φ f) :=
    (contDiff_mollify φ hfi.locallyIntegrable (n := 0)).continuous.measurable
  rw [gaussEnergy_const_eq b n r hfφ, gaussEnergy_const_eq b n r hf]
  refine lintegral_mono fun h => ?_
  gcongr ENNReal.ofReal _ * ?_
  have h1 : (fun w => mollify φ f (w + h) - mollify φ f w) =
      mollify φ ((fun z => f (z + h)) - f) := by
    rw [mollify_sub φ (hfi.comp_add_right h) hfi, mollify_comp_add_right]
    rfl
  have h2 : ∀ g : ℂ → ℝ, ∫⁻ w, ‖g (w + h) - g w‖ₑ ∂dA =
      (ENNReal.ofReal π)⁻¹ * ∫⁻ w, ‖g (w + h) - g w‖ₑ := fun g => lintegral_dA _
  rw [h2, h2]
  refine mul_le_mul_right ?_ _
  have hm : Measurable ((fun z => f (z + h)) - f) :=
    (hf.comp (measurable_id.add_const h)).sub hf
  have h3 := lintegral_mollify_le φ (f := (fun z => f (z + h)) - f) hm.aestronglyMeasurable
  rw [← h1] at h3
  exact h3

end CS
