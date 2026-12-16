/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Kernel
import CountingStatistics.Gaussian
import CountingStatistics.Polarization

/-!
# Reduction to the Gaussian model (Lemmas 5.2 and 5.3)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, Section 5, pp. 21–23.

For `f ∈ L¹` supported in a compact `L ⊆ U` (the bulk), the pair energy
`∫∫ |f(z) - f(w)| |K_n(z,w)|² dA dA` equals the Gaussian energy
`∫∫_{|z-w|<r_n} |f(z) - f(w)| n² ΔQ(w)² e^{-n ΔQ(w)|z-w|²} dA dA`, `r_n = M log n / √n`, up to
the relative error `|z-w| + n|z-w|³ + 1/n` (the energy `gaussEnergy3`) and an additive
`O(‖f‖₁ / n)` (`exists_pairEnergy_gaussEnergy`, pinned in `blueprint/README.md` §4).

* **Off-diagonal part** (Lemma 5.2): from (17) and the growth of `Q - Q̌`,
  `∫_{|z-w| ≥ r_n} |K_n(z,w)|² dA(z) ≤ C / n` for `w ∈ L` when `M = 3/(2ε)`
  (`exists_offDiag_lintegral_le`); with `|f(z) - f(w)| ≤ |f(z)| + |f(w)|`, the symmetry of
  `|K_n|` and Tonelli this part of the pair energy is `≤ 2 (C/n) ∫ |f| dA` (`far_le`).
* **Near-diagonal part** (Lemma 5.3): the corrected Berezin asymptotics
  `norm_sq_sub_modelKernel_le` (`Polarization.lean`, from (14)–(15)) on a compact neighbourhood
  `L₁` of `L` is integrated in `near_le`; its additive error `C e^{-cn|z-w|²} + C/n²` contributes
  `O(‖f‖₁ / n)` (`lintegral_ball_enorm_sub_mul_le`, `setLIntegral_ball_tail_le`).

The detailed proofs are in `blueprint/M04_Reduction.md`.  All auxiliary declarations live in the
namespace `CS.Reduction`.
-/

open MeasureTheory Metric Set Filter Polynomial Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

namespace Reduction

/-! ### Generalities -/

/-- `dA = π⁻¹ • volume` is s-finite (used for Tonelli; a local instance in this file). -/
theorem sFinite_dA : SFinite dA := by
  unfold dA
  infer_instance

attribute [local instance] sFinite_dA

/-- `dA(B(w, r)) = r²` (for `r < 0` both sides are `0`). -/
theorem dA_ball (w : ℂ) (r : ℝ) : dA (ball w r) = ENNReal.ofReal r ^ 2 := by
  simp only [dA, smul_apply, Complex.volume_ball, smul_eq_mul]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, mul_one]

/-- Lebesgue integrals with respect to `dA` are `π⁻¹` times those with respect to `volume`. -/
theorem lintegral_dA (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂dA = (ENNReal.ofReal π)⁻¹ * ∫⁻ z, g z := by
  simp only [dA, lintegral_smul_measure, smul_eq_mul]

/-- `π⁻¹ ≤ 1` in `ℝ≥0∞`. -/
theorem inv_ofReal_pi_le_one : (ENNReal.ofReal π)⁻¹ ≤ 1 :=
  ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 (by linarith [Real.pi_gt_three]))

/-- The quarter Laplacian of a `C²` function is continuous. -/
theorem continuous_qLap {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q) : Continuous (qLap Q) := by
  have := hQ.continuous_iteratedFDeriv' (m := 2)
  unfold qLap
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  fun_prop

/-- `r_n = M log n / √n → 0`. -/
theorem tendsto_radius (M : ℝ) :
    Tendsto (fun n : ℕ => M * Real.log n / √n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 := (h.comp tendsto_natCast_atTop_atTop).const_mul M
  simp only [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp [Function.comp, Real.sqrt_eq_rpow, mul_div_assoc]

/-- The Gaussian integral `∫ e^{-b|z-w|²} dA(z) = 1/b` (`dA = dx dy / π`). -/
theorem lintegral_exp_neg_mul_norm_sub_sq {b : ℝ} (hb : 0 < b) (w : ℂ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-(b * ‖z - w‖ ^ 2))) ∂dA = ENNReal.ofReal (1 / b) := by
  sorry

/-! ### The tail integral `∫ e^{-n(Q - Q̌)} dA` (proof of Lemma 5.2) -/

/-- `Q̌ ≤ Q`. -/
theorem sub_obstacle_nonneg {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U) (z : ℂ) :
    0 ≤ Q z - Qc z :=
  sub_nonneg.2 (hQ.obstacle_le z)

/-- Growth of `Q - Q̌` (from (2) and `Q̌ = log |z|² + O(1)`):
`Q - Q̌ ≥ η log |z|` for `|z| ≥ R`. -/
theorem exists_log_le_sub_obstacle {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U) :
    ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → η * Real.log ‖z‖ ≤ Q z - Qc z := by
  sorry

/-- An integrable majorant of `e^{-n(Q - Q̌)}`, uniform in `n ≥ n₀`. -/
theorem exists_exp_neg_sub_obstacle_le {Q Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z : ℂ,
      Real.exp (-(n * (Q z - Qc z))) ≤ B * ((1 + ‖z‖) ^ 3)⁻¹ := by
  sorry

/-- `∫ e^{-n(Q - Q̌)} dA ≤ C` for `n ≥ n₀` (proof of Lemma 5.2, p. 22). -/
theorem exists_lintegral_exp_neg_sub_obstacle_le {Q Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(n * (Q z - Qc z)))) ∂dA ≤ ENNReal.ofReal C := by
  sorry

/-! ### The off-diagonal part (Lemma 5.2) -/

/-- The pointwise consequence of (17) off the diagonal, for `M = 3/(2ε)`:
if `r_n ≤ d` and `r_n ≤ t = |z - w|`, then `|K_n(z,w)|² ≤ C² n⁻¹ e^{-n(Q - Q̌)(z)}`. -/
theorem sq_le_of_offDiag_bound {k C ε d t Δ : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 1 ≤ n)
    (hk : 0 ≤ k) (hd : 3 / (2 * ε) * Real.log n / √n ≤ d)
    (ht : 3 / (2 * ε) * Real.log n / √n ≤ t)
    (hkC : k ≤ C * n * Real.exp (-(ε * √n * min d t)) * Real.exp (-(n * Δ) / 2)) :
    k ^ 2 ≤ C ^ 2 / n * Real.exp (-(n * Δ)) := by
  sorry

/-- Lemma 5.2, kernel part: `∫_{|z-w| ≥ r_n} |K_n(z,w)|² dA(z) ≤ C / n` for `w ∈ L`,
`n ≥ n₀`, with `r_n = M log n / √n`, `M = 3/(2ε)`. -/
theorem exists_offDiag_lintegral_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L,
      ∫⁻ z in (ball w (M * Real.log n / √n))ᶜ, ‖K n z w‖ₑ ^ 2 ∂dA ≤ ENNReal.ofReal (C / n) := by
  sorry

/-- If `f(z) ≠ f(w)`, `|z - w| < r ≤ δ` and `support f ⊆ L`, then `w ∈ cthickening δ L`: one of
`z, w` lies in `L`. -/
theorem mem_cthickening_of_ne {f : ℂ → ℝ} {L : Set ℂ} (hfL : Function.support f ⊆ L)
    {δ r : ℝ} (hr : r ≤ δ) {w z : ℂ} (hz : z ∈ ball w r) (hne : f z ≠ f w) :
    w ∈ cthickening δ L := by
  by_cases hw : f w = 0
  · rw [hw] at hne
    exact mem_cthickening_of_dist_le w z δ L (hfL hne)
      (by rw [dist_comm]; exact (mem_ball.1 hz).le.trans hr)
  · exact self_subset_cthickening L (hfL hw)

/-! ### Measurability and Tonelli -/

/-- `w ↦ ∫_{B(w,r)} F(w, z) dA(z)` is measurable for jointly measurable `F`. -/
theorem measurable_setLIntegral_ball {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable fun w => ∫⁻ z in ball w r, F w z ∂dA := by
  sorry

/-- `w ↦ ∫_{B(w,r)ᶜ} F(w, z) dA(z)` is measurable for jointly measurable `F`. -/
theorem measurable_setLIntegral_compl_ball {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable fun w => ∫⁻ z in (ball w r)ᶜ, F w z ∂dA := by
  sorry

/-- Tonelli on the strip `{|z - w| < r}`. -/
theorem lintegral_setLIntegral_ball_swap {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    ∫⁻ w, ∫⁻ z in ball w r, F w z ∂dA ∂dA = ∫⁻ z, ∫⁻ w in ball z r, F w z ∂dA ∂dA := by
  sorry

/-- Tonelli on the complement `{|z - w| ≥ r}` of the strip. -/
theorem lintegral_setLIntegral_compl_ball_swap {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, F w z ∂dA ∂dA = ∫⁻ z, ∫⁻ w in (ball z r)ᶜ, F w z ∂dA ∂dA := by
  sorry

/-- Integrating a pointwise inequality `F ≤ G + c H + e E` over the strip `|z - w| < r`
(`H`, `E` jointly measurable; `F`, `G` arbitrary). -/
theorem lintegral_ball_le_add {F G H E : ℂ → ℂ → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    (hE : Measurable (Function.uncurry E)) (c e : ℝ≥0∞) {r : ℝ}
    (h : ∀ w z, z ∈ ball w r → F w z ≤ G w z + c * H w z + e * E w z) :
    ∫⁻ w, ∫⁻ z in ball w r, F w z ∂dA ∂dA ≤
      ∫⁻ w, ∫⁻ z in ball w r, G w z ∂dA ∂dA + c * ∫⁻ w, ∫⁻ z in ball w r, H w z ∂dA ∂dA +
        e * ∫⁻ w, ∫⁻ z in ball w r, E w z ∂dA ∂dA := by
  sorry

/-! ### The pair energy: splitting and the far part (Lemma 5.2) -/

/-- The pair energy with `w` as the outer variable (renaming the variables and using the
symmetry `|K(z,w)| = |K(w,z)|`; no Tonelli, no measurability needed). -/
theorem pairEnergy_eq_lintegral_comm {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) (f : ℂ → ℝ) :
    pairEnergy (K n) f = ∫⁻ w, ∫⁻ z, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA := by
  unfold pairEnergy
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  have h : ‖K n x y‖ₑ = ‖K n y x‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, hK.norm_symm]
  rw [eNorm_sub_rev, h]

/-- The pair energy splits into the near-diagonal part `|z - w| < r` and the rest. -/
theorem pairEnergy_eq_near_add_far {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {f : ℂ → ℝ} (hf : Measurable f) (r : ℝ) :
    pairEnergy (K n) f =
      ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA +
        ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA := by
  sorry

/-- Lemma 5.2: the part `|z - w| ≥ r` of the pair energy is `≤ 2 C ∫ |f| dA` when
`∫_{|z-w| ≥ r} |K(z,w)|² dA(z) ≤ C` for `w ∈ L ⊇ support f`. -/
theorem far_le {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) {n : ℕ} {f : ℂ → ℝ}
    (hf : Measurable f) {L : Set ℂ} (hfL : Function.support f ⊆ L) {r C : ℝ}
    (hoff : ∀ w ∈ L, ∫⁻ z in (ball w r)ᶜ, ‖K n z w‖ₑ ^ 2 ∂dA ≤ ENNReal.ofReal C) :
    ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA ≤
      2 * ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂dA := by
  sorry

/-! ### The near-diagonal part (Lemma 5.3) -/

/-- A two-sided real estimate `|x - m| ≤ c₁ e₁ + c₂ e₂` in `ℝ≥0∞` form. -/
theorem ofReal_le_of_abs_sub_le {x m c₁ e₁ c₂ e₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : |x - m| ≤ c₁ * e₁ + c₂ * e₂) :
    ENNReal.ofReal x ≤ ENNReal.ofReal m + ENNReal.ofReal c₁ * ENNReal.ofReal e₁ +
        ENNReal.ofReal c₂ * ENNReal.ofReal e₂ ∧
      ENNReal.ofReal m ≤ ENNReal.ofReal x + ENNReal.ofReal c₁ * ENNReal.ofReal e₁ +
        ENNReal.ofReal c₂ * ENNReal.ofReal e₂ := by
  rw [abs_le] at h
  constructor
  · calc ENNReal.ofReal x ≤ ENNReal.ofReal (m + c₁ * e₁ + c₂ * e₂) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (m + c₁ * e₁) + ENNReal.ofReal (c₂ * e₂) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal m + ENNReal.ofReal (c₁ * e₁) + ENNReal.ofReal (c₂ * e₂) := by
          gcongr; exact ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂]
  · calc ENNReal.ofReal m ≤ ENNReal.ofReal (x + c₁ * e₁ + c₂ * e₂) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (x + c₁ * e₁) + ENNReal.ofReal (c₂ * e₂) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal x + ENNReal.ofReal (c₁ * e₁) + ENNReal.ofReal (c₂ * e₂) := by
          gcongr; exact ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂]

/-- Lemma 5.3, integrated: a pointwise two-sided comparison of `|K(z,w)|²` with the model
kernel on the strip `|z - w| < r` (wherever `f(z) ≠ f(w)`), with relative error
`|z-w| + n|z-w|³ + 1/n` and additive error `C₂ (e^{-cn|z-w|²} + n⁻²)`, gives the two-sided
comparison of the near-diagonal pair energy with the Gaussian energy. -/
theorem near_le {K : ℂ → ℂ → ℂ} {a : ℂ → ℝ} (ha : Measurable a) {n : ℕ} {r C₁ C₂ c : ℝ}
    {f : ℂ → ℝ} (hf : Measurable f)
    (hpt : ∀ w z, z ∈ ball w r → f z ≠ f w →
      |‖K z w‖ ^ 2 - modelKernel a n w z| ≤
        C₁ * ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z) +
          C₂ * (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2)) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ∂dA ∂dA ≤
        gaussEnergy a n r f + ENNReal.ofReal C₁ * gaussEnergy3 a n r f +
          ENNReal.ofReal C₂ * ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ *
            ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) ∂dA ∂dA ∧
      gaussEnergy a n r f ≤
        ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ∂dA ∂dA +
          ENNReal.ofReal C₁ * gaussEnergy3 a n r f +
            ENNReal.ofReal C₂ * ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ *
              ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) ∂dA ∂dA := by
  sorry

/-- The additive error of `norm_sq_sub_modelKernel_le` integrated over a ball of radius
`r ≤ 1`: `∫_{B(w,r)} (e^{-cn|z-w|²} + n⁻²) dA(z) ≤ (1/c + 1)/n` for `n ≥ 1`. -/
theorem setLIntegral_ball_tail_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ≤ 1) (w : ℂ) :
    ∫⁻ z in ball w r, ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) ∂dA ≤
      ENNReal.ofReal ((1 / c + 1) / n) := by
  sorry

/-- For a symmetric kernel `k(z - w)` whose integral over the balls `B(w, r)` is at most `B`,
`∫∫_{|z-w|<r} |f(z) - f(w)| k(z - w) dA dA ≤ 2 B ∫ |f| dA`. -/
theorem lintegral_ball_enorm_sub_mul_le {f : ℂ → ℝ} (hf : Measurable f) {k : ℂ → ℝ≥0∞}
    (hk : Measurable k) (hk_neg : ∀ h, k (-h) = k h) (r : ℝ) {B : ℝ≥0∞}
    (hB : ∀ w, ∫⁻ z in ball w r, k (z - w) ∂dA ≤ B) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * k (z - w) ∂dA ∂dA ≤
      2 * B * ∫⁻ z, ‖f z‖ₑ ∂dA := by
  sorry

/-! ### Reduction to a measurable `f` -/

/-- An a.e.-strongly measurable `f` supported in a measurable `L` agrees a.e. with a measurable
function supported in `L`. -/
theorem exists_measurable_ae_eq {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume) {L : Set ℂ}
    (hL : MeasurableSet L) (hfL : Function.support f ⊆ L) :
    ∃ g : ℂ → ℝ, Measurable g ∧ Function.support g ⊆ L ∧ f =ᵐ[volume] g := by
  sorry

/-- The pair energy only depends on the a.e.-class of `f`. -/
theorem pairEnergy_congr_ae (K : ℂ → ℂ → ℂ) {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    pairEnergy K f = pairEnergy K g := by
  sorry

/-- Energies over the strip `|z - w| < r` only depend on the a.e.-class of `f`. -/
theorem lintegral_ball_congr_ae (k : ℂ → ℂ → ℝ≥0∞) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * k w z ∂dA ∂dA =
      ∫⁻ w, ∫⁻ z in ball w r, ‖g z - g w‖ₑ * k w z ∂dA ∂dA := by
  sorry

/-- The Gaussian energy only depends on the a.e.-class of `f`. -/
theorem gaussEnergy_congr_ae (a : ℂ → ℝ) (n : ℕ) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) : gaussEnergy a n r f = gaussEnergy a n r g :=
  lintegral_ball_congr_ae (fun w z => ENNReal.ofReal (modelKernel a n w z)) r h

/-- The weighted Gaussian energy only depends on the a.e.-class of `f`. -/
theorem gaussEnergy3_congr_ae (a : ℂ → ℝ) (n : ℕ) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) : gaussEnergy3 a n r f = gaussEnergy3 a n r g :=
  lintegral_ball_congr_ae
    (fun w z => ENNReal.ofReal ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)) r h

/-! ### Assembly -/

/-- `ℝ≥0∞` bookkeeping for the upper bound. -/
theorem assemble_upper {P N F G G3 D I : ℝ≥0∞} {n : ℕ} {C₁ C₂ C₃ C₄ C : ℝ} (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₁C : C₁ ≤ C) (hC : 2 * C₂ * C₄ + 2 * C₃ ≤ C)
    (hP : P ≤ N + F) (hN : N ≤ G + ENNReal.ofReal C₁ * G3 + ENNReal.ofReal C₂ * D)
    (hD : D ≤ 2 * ENNReal.ofReal (C₄ / n) * ((ENNReal.ofReal π)⁻¹ * I))
    (hF : F ≤ 2 * ENNReal.ofReal (C₃ / n) * ((ENNReal.ofReal π)⁻¹ * I)) :
    P ≤ G + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * I := by
  sorry

/-- `ℝ≥0∞` bookkeeping for the lower bound. -/
theorem assemble_lower {P N G G3 D I : ℝ≥0∞} {n : ℕ} {C₁ C₂ C₄ C : ℝ} (hC₁C : C₁ ≤ C)
    (hC : 2 * C₂ * C₄ ≤ C) (hNP : N ≤ P)
    (hG : G ≤ N + ENNReal.ofReal C₁ * G3 + ENNReal.ofReal C₂ * D)
    (hD : D ≤ 2 * ENNReal.ofReal (C₄ / n) * ((ENNReal.ofReal π)⁻¹ * I)) :
    G ≤ P + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * I := by
  sorry

/-- `exists_pairEnergy_gaussEnergy` for measurable `f` (Lemmas 5.2 and 5.3). -/
theorem exists_pairEnergy_gaussEnergy_of_measurable {Q Qc : ℂ → ℝ} {U : Set ℂ}
    {K : ℕ → ℂ → ℂ → ℂ} (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K)
    (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Measurable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤ gaussEnergy (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ ∧
        gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤ pairEnergy (K n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ := by
  sorry

end Reduction

/-- **Lemmas 5.2 and 5.3** (pp. 21–23), in the form used in Section 5: for `f ∈ L¹` supported
in a compact subset `L` of the bulk, with `r_n = M log n / √n`, the pair energy
`∫∫ |f(z) - f(w)| |K_n(z,w)|² dA dA` and the Gaussian energy
`∫∫_{|z-w|<r_n} |f(z) - f(w)| n² ΔQ(w)² e^{-nΔQ(w)|z-w|²} dA dA` differ by at most
`C · gaussEnergy3 + (C/n) ‖f‖₁`, where `gaussEnergy3` carries the relative error
`|z-w| + n|z-w|³ + 1/n` (the term `|z-w|` is missing in (21), NOTEBOOK N-12).  The additive
error needs no smoothness of `f` (compare the proof of Lemma 5.3), and `n ≥ n₀` (N-11). -/
theorem exists_pairEnergy_gaussEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤ gaussEnergy (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ ∧
        gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤ pairEnergy (K n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ := by
  obtain ⟨M, hM, C, n₀, h⟩ :=
    Reduction.exists_pairEnergy_gaussEnergy_of_measurable hQ hK hE hL hLU
  refine ⟨M, hM, C, n₀, fun n hn f hf hfL => ?_⟩
  obtain ⟨g, hg, hgL, hfg⟩ :=
    Reduction.exists_measurable_ae_eq hf.aestronglyMeasurable hL.measurableSet hfL
  have hI : ∫⁻ z, ‖f z‖ₑ = ∫⁻ z, ‖g z‖ₑ :=
    lintegral_congr_ae (hfg.mono fun z hz => by simp only [hz])
  rw [Reduction.pairEnergy_congr_ae _ hfg, Reduction.gaussEnergy_congr_ae _ _ _ hfg,
    Reduction.gaussEnergy3_congr_ae _ _ _ hfg, hI]
  exact h n hn g hg hgL

end CS
