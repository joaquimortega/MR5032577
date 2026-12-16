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
  have : Measure.IsAddRightInvariant dA := by unfold dA; infer_instance
  rw [lintegral_sub_right_eq_self
    (fun h : ℂ => ENNReal.ofReal (Real.exp (-(b * ‖h‖ ^ 2)))) w]
  exact lintegral_exp_dA hb

/-! ### The tail integral `∫ e^{-n(Q - Q̌)} dA` (proof of Lemma 5.2) -/

/-- `Q̌ ≤ Q`. -/
theorem sub_obstacle_nonneg {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U) (z : ℂ) :
    0 ≤ Q z - Qc z :=
  sub_nonneg.2 (hQ.obstacle_le z)

/-- Growth of `Q - Q̌` (from (2) and `Q̌ = log |z|² + O(1)`):
`Q - Q̌ ≥ η log |z|` for `|z| ≥ R`. -/
theorem exists_log_le_sub_obstacle {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U) :
    ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → η * Real.log ‖z‖ ≤ Q z - Qc z := by
  obtain ⟨η₀, hη₀, R₀, hR₀⟩ := hQ.growth
  obtain ⟨C₀, hC₀⟩ := hQ.obstacle_growth
  refine ⟨η₀, hη₀, max R₀ (max 1 (Real.exp (C₀ / η₀))), ?_, fun z hz => ?_⟩
  · exact le_max_of_le_right (le_max_left _ _)
  · have h1 : 1 ≤ ‖z‖ := le_trans (le_max_of_le_right (le_max_left _ _)) hz
    have hpos : 0 < ‖z‖ := by linarith
    have hg := hR₀ z (le_trans (le_max_left _ _) hz)
    have hq := hC₀ z h1
    have hlog : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by
      rw [Real.log_pow]; norm_num
    rw [hlog] at hg hq
    have hl : C₀ / η₀ ≤ Real.log ‖z‖ := by
      rw [Real.le_log_iff_exp_le hpos]
      exact le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hz
    have h2 : C₀ ≤ η₀ * Real.log ‖z‖ := by
      calc C₀ = η₀ * (C₀ / η₀) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hη₀.le
    nlinarith [hg, hq, h2]

/-- An integrable majorant of `e^{-n(Q - Q̌)}`, uniform in `n ≥ n₀`. -/
theorem exists_exp_neg_sub_obstacle_le {Q Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z : ℂ,
      Real.exp (-(n * (Q z - Qc z))) ≤ B * ((1 + ‖z‖) ^ 3)⁻¹ := by
  obtain ⟨η, hη, R, hR1, hR⟩ := exists_log_le_sub_obstacle hQ
  refine ⟨8 + (1 + R) ^ 3, by positivity, ⌈3 / η⌉₊, fun n hn z => ?_⟩
  have hn3 : 3 ≤ (n : ℝ) * η := by
    have : 3 / η ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    rwa [div_le_iff₀ hη] at this
  have hD := sub_obstacle_nonneg hQ z
  have hs3 : 0 < (1 + ‖z‖) ^ 3 := by positivity
  by_cases hzR : ‖z‖ < R
  · have h1 : Real.exp (-(n * (Q z - Qc z))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (n : ℝ) * (Q z - Qc z) := by positivity
      linarith
    have h2 : (1 + ‖z‖) ^ 3 ≤ (1 + R) ^ 3 := by
      gcongr
    have h3 : 1 ≤ (1 + R) ^ 3 * ((1 + ‖z‖) ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hs3]; exact h2
    calc Real.exp (-(n * (Q z - Qc z))) ≤ 1 := h1
      _ ≤ (1 + R) ^ 3 * ((1 + ‖z‖) ^ 3)⁻¹ := h3
      _ ≤ (8 + (1 + R) ^ 3) * ((1 + ‖z‖) ^ 3)⁻¹ := by
        gcongr; linarith
  · rw [not_lt] at hzR
    have h1 : 1 ≤ ‖z‖ := hR1.trans hzR
    have hpos : 0 < ‖z‖ := by linarith
    have hl : 0 ≤ Real.log ‖z‖ := Real.log_nonneg h1
    have h2 : 3 * Real.log ‖z‖ ≤ n * (Q z - Qc z) := by
      calc 3 * Real.log ‖z‖ ≤ (n * η) * Real.log ‖z‖ :=
            mul_le_mul_of_nonneg_right hn3 hl
        _ = n * (η * Real.log ‖z‖) := by ring
        _ ≤ n * (Q z - Qc z) :=
            mul_le_mul_of_nonneg_left (hR z hzR) (Nat.cast_nonneg n)
    have h3 : Real.exp (-(n * (Q z - Qc z))) ≤ (‖z‖ ^ 3)⁻¹ := by
      calc Real.exp (-(n * (Q z - Qc z))) ≤ Real.exp (-(3 * Real.log ‖z‖)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = (‖z‖ ^ 3)⁻¹ := by
          rw [Real.exp_neg]
          congr 1
          have := Real.exp_natCast_mul 3 (Real.log ‖z‖)
          rw [show (3 : ℝ) * Real.log ‖z‖ = ((3 : ℕ) : ℝ) * Real.log ‖z‖ by norm_num, this,
            Real.exp_log hpos]
    have h4 : (‖z‖ ^ 3)⁻¹ ≤ 8 * ((1 + ‖z‖) ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hs3]
      have : (1 + ‖z‖) ^ 3 ≤ (2 * ‖z‖) ^ 3 := by gcongr; linarith
      nlinarith [this]
    calc Real.exp (-(n * (Q z - Qc z))) ≤ 8 * ((1 + ‖z‖) ^ 3)⁻¹ := h3.trans h4
      _ ≤ (8 + (1 + R) ^ 3) * ((1 + ‖z‖) ^ 3)⁻¹ := by
        gcongr; have : 0 ≤ (1 + R) ^ 3 := by positivity
        linarith

/-- `∫ e^{-n(Q - Q̌)} dA ≤ C` for `n ≥ n₀` (proof of Lemma 5.2, p. 22). -/
theorem exists_lintegral_exp_neg_sub_obstacle_le {Q Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(n * (Q z - Qc z)))) ∂dA ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, n₀, hn₀⟩ := exists_exp_neg_sub_obstacle_le hQ
  set φ : ℂ → ℝ := fun z => B * (1 + ‖z‖) ^ (-(3 : ℝ)) with hφ
  have hφ' : ∀ z, φ z = B * ((1 + ‖z‖) ^ 3)⁻¹ := fun z => by
    rw [hφ]; simp only
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => by rw [hφ']; positivity
  have hint : Integrable φ dA := by
    have h3 : (Module.finrank ℝ ℂ : ℝ) < 3 := by
      rw [Complex.finrank_real_complex]; norm_num
    have := ((integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3) h3).const_mul B)
    unfold dA
    exact this.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne')
  refine ⟨∫ z, φ z ∂dA, integral_nonneg hφ0, n₀, fun n hn => ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hφ0)]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by rw [hφ']; exact hn₀ n hn z)

/-! ### The off-diagonal part (Lemma 5.2) -/

/-- The pointwise consequence of (17) off the diagonal, for `M = 3/(2ε)`:
if `r_n ≤ d` and `r_n ≤ t = |z - w|`, then `|K_n(z,w)|² ≤ C² n⁻¹ e^{-n(Q - Q̌)(z)}`. -/
theorem sq_le_of_offDiag_bound {k C ε d t Δ : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 1 ≤ n)
    (hk : 0 ≤ k) (hd : 3 / (2 * ε) * Real.log n / √n ≤ d)
    (ht : 3 / (2 * ε) * Real.log n / √n ≤ t)
    (hkC : k ≤ C * n * Real.exp (-(ε * √n * min d t)) * Real.exp (-(n * Δ) / 2)) :
    k ^ 2 ≤ C ^ 2 / n * Real.exp (-(n * Δ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmin : 3 / (2 * ε) * Real.log n / √n ≤ min d t := le_min hd ht
  have h1 : k ^ 2 ≤ (C * n * Real.exp (-(ε * √n * min d t)) * Real.exp (-(n * Δ) / 2)) ^ 2 :=
    pow_le_pow_left₀ hk hkC 2
  have h2 : (C * n * Real.exp (-(ε * √n * min d t)) * Real.exp (-(n * Δ) / 2)) ^ 2 =
      C ^ 2 * n ^ 2 * Real.exp (-(2 * (ε * √n * min d t))) * Real.exp (-(n * Δ)) := by
    rw [mul_pow, mul_pow, mul_pow, sq (Real.exp (-(ε * √n * min d t))),
      sq (Real.exp (-(n * Δ) / 2)), ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring
  have h3 : Real.exp (-(2 * (ε * √n * min d t))) ≤ (((n : ℝ)) ^ 3)⁻¹ := by
    have h4 : 3 * Real.log n ≤ 2 * (ε * √n * min d t) := by
      have h5 : 3 / (2 * ε) * Real.log n / √n * (2 * ε * √n) = 3 * Real.log n := by
        field_simp
      have h6 : 3 / (2 * ε) * Real.log n / √n * (2 * ε * √n) ≤ min d t * (2 * ε * √n) :=
        mul_le_mul_of_nonneg_right hmin (by positivity)
      nlinarith
    calc Real.exp (-(2 * (ε * √n * min d t))) ≤ Real.exp (-(3 * Real.log n)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = (((n : ℝ)) ^ 3)⁻¹ := by
          rw [Real.exp_neg]
          congr 1
          rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
            Real.exp_natCast_mul, Real.exp_log hn0]
  calc k ^ 2 ≤ _ := h1
    _ = _ := h2
    _ ≤ C ^ 2 * n ^ 2 * ((((n : ℝ)) ^ 3)⁻¹) * Real.exp (-(n * Δ)) := by gcongr
    _ = _ := by field_simp

/-- Lemma 5.2, kernel part: `∫_{|z-w| ≥ r_n} |K_n(z,w)|² dA(z) ≤ C / n` for `w ∈ L`,
`n ≥ n₀`, with `r_n = M log n / √n`, `M = 3/(2ε)`. -/
theorem exists_offDiag_lintegral_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L,
      ∫⁻ z in (ball w (M * Real.log n / √n))ᶜ, ‖K n z w‖ₑ ^ 2 ∂dA ≤ ENNReal.ofReal (C / n) := by
  obtain ⟨C₀, ε, d, hε, hd, n₁, hb⟩ := hE.offdiag_le L hL hLU
  obtain ⟨C_I, hCI, n₂, hI⟩ := exists_lintegral_exp_neg_sub_obstacle_le hQ
  obtain ⟨n₃, hn₃⟩ := Filter.eventually_atTop.1
    ((tendsto_radius (3 / (2 * ε))).eventually (gt_mem_nhds hd))
  refine ⟨3 / (2 * ε), by positivity, C₀ ^ 2 * C_I, by positivity,
    max (max n₁ n₂) (max n₃ 1), fun n hn w hw => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)
  have hn1' : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2' : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3' : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hrd := (hn₃ n hn3').le
  have hpt : ∀ z ∈ (ball w (3 / (2 * ε) * Real.log n / √n))ᶜ,
      ‖K n z w‖ₑ ^ 2 ≤ ENNReal.ofReal (C₀ ^ 2 / n) *
        ENNReal.ofReal (Real.exp (-(n * (Q z - Qc z)))) := by
    intro z hz
    have ht : 3 / (2 * ε) * Real.log n / √n ≤ ‖z - w‖ := by
      rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hz; exact hz
    have hk := sq_le_of_offDiag_bound hε hn1 (norm_nonneg (K n z w)) hrd ht
      (hb n hn1' w hw z)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hk
  calc ∫⁻ z in (ball w (3 / (2 * ε) * Real.log n / √n))ᶜ, ‖K n z w‖ₑ ^ 2 ∂dA
      ≤ ∫⁻ z in (ball w (3 / (2 * ε) * Real.log n / √n))ᶜ, ENNReal.ofReal (C₀ ^ 2 / n) *
        ENNReal.ofReal (Real.exp (-(n * (Q z - Qc z)))) ∂dA :=
        setLIntegral_mono' measurableSet_ball.compl hpt
    _ ≤ ∫⁻ z, ENNReal.ofReal (C₀ ^ 2 / n) *
        ENNReal.ofReal (Real.exp (-(n * (Q z - Qc z)))) ∂dA := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (C₀ ^ 2 / n) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(n * (Q z - Qc z)))) ∂dA :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₀ ^ 2 / n) * ENNReal.ofReal C_I := by
        gcongr; exact hI n hn2'
    _ = ENNReal.ofReal (C₀ ^ 2 * C_I / n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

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
  have hS : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have : (fun w => ∫⁻ z in ball w r, F w z ∂dA) = fun w => ∫⁻ z,
      {p : ℂ × ℂ | dist p.2 p.1 < r}.indicator (Function.uncurry F) (w, z) ∂dA := by
    funext w
    rw [← lintegral_indicator measurableSet_ball]
    congr 1
  rw [this]
  exact (hF.indicator hS).lintegral_prod_right'

/-- `w ↦ ∫_{B(w,r)ᶜ} F(w, z) dA(z)` is measurable for jointly measurable `F`. -/
theorem measurable_setLIntegral_compl_ball {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    Measurable fun w => ∫⁻ z in (ball w r)ᶜ, F w z ∂dA := by
  have hS : MeasurableSet {p : ℂ × ℂ | r ≤ dist p.2 p.1} :=
    measurableSet_le measurable_const (measurable_snd.dist measurable_fst)
  have : (fun w => ∫⁻ z in (ball w r)ᶜ, F w z ∂dA) = fun w => ∫⁻ z,
      {p : ℂ × ℂ | r ≤ dist p.2 p.1}.indicator (Function.uncurry F) (w, z) ∂dA := by
    funext w
    rw [← lintegral_indicator measurableSet_ball.compl]
    congr 1; funext z
    simp [Set.indicator, mem_ball, Function.uncurry]
  rw [this]
  exact (hF.indicator hS).lintegral_prod_right'

/-- Tonelli on the strip `{|z - w| < r}`. -/
theorem lintegral_setLIntegral_ball_swap {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    ∫⁻ w, ∫⁻ z in ball w r, F w z ∂dA ∂dA = ∫⁻ z, ∫⁻ w in ball z r, F w z ∂dA ∂dA := by
  have hS : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have h1 : ∀ w, ∫⁻ z in ball w r, F w z ∂dA = ∫⁻ z,
      {p : ℂ × ℂ | dist p.2 p.1 < r}.indicator (Function.uncurry F) (w, z) ∂dA := fun w => by
    rw [← lintegral_indicator measurableSet_ball]
    congr 1
  have h2 : ∀ z, ∫⁻ w in ball z r, F w z ∂dA = ∫⁻ w,
      {p : ℂ × ℂ | dist p.2 p.1 < r}.indicator (Function.uncurry F) (w, z) ∂dA := fun z => by
    rw [← lintegral_indicator measurableSet_ball]
    congr 1; funext w
    simp [Set.indicator, mem_ball, Function.uncurry, dist_comm]
  simp_rw [h1, h2]
  exact lintegral_lintegral_swap (f := fun w z =>
    {p : ℂ × ℂ | dist p.2 p.1 < r}.indicator (Function.uncurry F) (w, z))
    (hF.indicator hS).aemeasurable

/-- Tonelli on the complement `{|z - w| ≥ r}` of the strip. -/
theorem lintegral_setLIntegral_compl_ball_swap {F : ℂ → ℂ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ) :
    ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, F w z ∂dA ∂dA = ∫⁻ z, ∫⁻ w in (ball z r)ᶜ, F w z ∂dA ∂dA := by
  have hS : MeasurableSet {p : ℂ × ℂ | r ≤ dist p.2 p.1} :=
    measurableSet_le measurable_const (measurable_snd.dist measurable_fst)
  have h1 : ∀ w, ∫⁻ z in (ball w r)ᶜ, F w z ∂dA = ∫⁻ z,
      {p : ℂ × ℂ | r ≤ dist p.2 p.1}.indicator (Function.uncurry F) (w, z) ∂dA := fun w => by
    rw [← lintegral_indicator measurableSet_ball.compl]
    congr 1; funext z
    simp [Set.indicator, mem_ball, Function.uncurry]
  have h2 : ∀ z, ∫⁻ w in (ball z r)ᶜ, F w z ∂dA = ∫⁻ w,
      {p : ℂ × ℂ | r ≤ dist p.2 p.1}.indicator (Function.uncurry F) (w, z) ∂dA := fun z => by
    rw [← lintegral_indicator measurableSet_ball.compl]
    congr 1; funext w
    simp [Set.indicator, mem_ball, Function.uncurry, dist_comm]
  simp_rw [h1, h2]
  exact lintegral_lintegral_swap (f := fun w z =>
    {p : ℂ × ℂ | r ≤ dist p.2 p.1}.indicator (Function.uncurry F) (w, z))
    (hF.indicator hS).aemeasurable

/-- Integrating a pointwise inequality `F ≤ G + c H + e E` over the strip `|z - w| < r`
(`H`, `E` jointly measurable; `F`, `G` arbitrary). -/
theorem lintegral_ball_le_add {F G H E : ℂ → ℂ → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    (hE : Measurable (Function.uncurry E)) (c e : ℝ≥0∞) {r : ℝ}
    (h : ∀ w z, z ∈ ball w r → F w z ≤ G w z + c * H w z + e * E w z) :
    ∫⁻ w, ∫⁻ z in ball w r, F w z ∂dA ∂dA ≤
      ∫⁻ w, ∫⁻ z in ball w r, G w z ∂dA ∂dA + c * ∫⁻ w, ∫⁻ z in ball w r, H w z ∂dA ∂dA +
        e * ∫⁻ w, ∫⁻ z in ball w r, E w z ∂dA ∂dA := by
  have hHw : ∀ w, Measurable (H w) := fun w =>
    hH.comp (measurable_const.prodMk measurable_id)
  have hEw : ∀ w, Measurable (E w) := fun w =>
    hE.comp (measurable_const.prodMk measurable_id)
  have hin : ∀ w, ∫⁻ z in ball w r, F w z ∂dA ≤
      ∫⁻ z in ball w r, G w z ∂dA + c * ∫⁻ z in ball w r, H w z ∂dA +
        e * ∫⁻ z in ball w r, E w z ∂dA := fun w => by
    calc ∫⁻ z in ball w r, F w z ∂dA
        ≤ ∫⁻ z in ball w r, (G w z + c * H w z + e * E w z) ∂dA :=
          setLIntegral_mono' measurableSet_ball (h w)
      _ = _ := by
        rw [lintegral_add_right _ ((hEw w).const_mul e),
          lintegral_add_right _ ((hHw w).const_mul c),
          lintegral_const_mul c (hHw w), lintegral_const_mul e (hEw w)]
  have hm1 := (measurable_setLIntegral_ball hH r).const_mul c
  have hm2 := (measurable_setLIntegral_ball hE r).const_mul e
  calc ∫⁻ w, ∫⁻ z in ball w r, F w z ∂dA ∂dA
      ≤ ∫⁻ w, (∫⁻ z in ball w r, G w z ∂dA + c * ∫⁻ z in ball w r, H w z ∂dA +
        e * ∫⁻ z in ball w r, E w z ∂dA) ∂dA := lintegral_mono hin
    _ = _ := by
      rw [lintegral_add_right _ hm2, lintegral_add_right _ hm1,
        lintegral_const_mul c (measurable_setLIntegral_ball hH r),
        lintegral_const_mul e (measurable_setLIntegral_ball hE r)]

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
  rw [pairEnergy_eq_lintegral_comm hK]
  have hF : Measurable (Function.uncurry fun w z : ℂ => ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2) :=
    ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).eNorm.mul
      (((hK.measurable n).comp measurable_swap).eNorm.pow_const 2)
  calc ∫⁻ w, ∫⁻ z, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA
      = ∫⁻ w, (∫⁻ z in ball w r, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA +
          ∫⁻ z in (ball w r)ᶜ, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA) ∂dA :=
        lintegral_congr fun w => (lintegral_add_compl _ measurableSet_ball).symm
    _ = _ := lintegral_add_left (measurable_setLIntegral_ball hF r) _

/-- Lemma 5.2: the part `|z - w| ≥ r` of the pair energy is `≤ 2 C ∫ |f| dA` when
`∫_{|z-w| ≥ r} |K(z,w)|² dA(z) ≤ C` for `w ∈ L ⊇ support f`. -/
theorem far_le {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) {n : ℕ} {f : ℂ → ℝ}
    (hf : Measurable f) {L : Set ℂ} (hfL : Function.support f ⊆ L) {r C : ℝ}
    (hoff : ∀ w ∈ L, ∫⁻ z in (ball w r)ᶜ, ‖K n z w‖ₑ ^ 2 ∂dA ≤ ENNReal.ofReal C) :
    ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA ≤
      2 * ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂dA := by
  have hK' : Measurable (fun p : ℂ × ℂ => K n p.2 p.1) :=
    (hK.measurable n).comp measurable_swap
  have hg : Measurable (Function.uncurry fun w z : ℂ => ‖K n z w‖ₑ ^ 2) :=
    hK'.eNorm.pow_const 2
  have hf2 : Measurable (fun p : ℂ × ℂ => f p.2) := hf.comp measurable_snd
  have hA : Measurable (Function.uncurry fun w z : ℂ => ‖f z‖ₑ * ‖K n z w‖ₑ ^ 2) :=
    hf2.eNorm.mul hg
  have hAz : ∀ w, Measurable fun z : ℂ => ‖f z‖ₑ * ‖K n z w‖ₑ ^ 2 := fun w =>
    hf.eNorm.mul
      (((hK.measurable n).comp (measurable_id.prodMk measurable_const)).eNorm.pow_const 2)
  have key : ∀ z, ‖f z‖ₑ * ∫⁻ w in (ball z r)ᶜ, ‖K n w z‖ₑ ^ 2 ∂dA ≤
      ENNReal.ofReal C * ‖f z‖ₑ := fun z => by
    by_cases hz : z ∈ L
    · rw [mul_comm]; exact mul_le_mul' (hoff z hz) le_rfl
    · have : f z = 0 := Function.notMem_support.1 fun h => hz (hfL h)
      simp [this]
  have hT2 : ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA ≤
      ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂dA := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact key w
  have hT1 : ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA ≤
      ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂dA := by
    rw [lintegral_setLIntegral_compl_ball_swap hA r,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    have h1 : ∀ w, ‖K n z w‖ₑ = ‖K n w z‖ₑ := fun w => by
      rw [← ofReal_norm, ← ofReal_norm, (hK.norm_symm n z w)]
    calc ∫⁻ w in (ball z r)ᶜ, ‖f z‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA
        = ‖f z‖ₑ * ∫⁻ w in (ball z r)ᶜ, ‖K n w z‖ₑ ^ 2 ∂dA := by
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
          congr 1
          exact lintegral_congr fun w => by rw [h1 w]
      _ ≤ _ := key z
  calc ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z - f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA
      ≤ ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, (‖f z‖ₑ * ‖K n z w‖ₑ ^ 2 + ‖f w‖ₑ * ‖K n z w‖ₑ ^ 2)
          ∂dA ∂dA := by
        refine lintegral_mono fun w => setLIntegral_mono' measurableSet_ball.compl fun z _ => ?_
        rw [← add_mul]
        gcongr
        exact eNorm_sub_le
    _ = ∫⁻ w, (∫⁻ z in (ball w r)ᶜ, ‖f z‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA +
          ∫⁻ z in (ball w r)ᶜ, ‖f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA) ∂dA :=
        lintegral_congr fun w => lintegral_add_left (hAz w) _
    _ = ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f z‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA +
          ∫⁻ w, ∫⁻ z in (ball w r)ᶜ, ‖f w‖ₑ * ‖K n z w‖ₑ ^ 2 ∂dA ∂dA :=
        lintegral_add_left (measurable_setLIntegral_compl_ball hA r) _
    _ ≤ ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂dA + ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂dA :=
        add_le_add hT1 hT2
    _ = _ := by rw [two_mul, add_mul]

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
  have hm : ∀ w z, 0 ≤ modelKernel a n w z := fun w z => by unfold modelKernel; positivity
  obtain ⟨C₁', hC₁', hle₁, heq₁⟩ : ∃ C', 0 ≤ C' ∧ C₁ ≤ C' ∧
      ENNReal.ofReal C' = ENNReal.ofReal C₁ := by
    rcases le_total C₁ 0 with h | h
    · exact ⟨0, le_rfl, h, by simp [ENNReal.ofReal_of_nonpos h]⟩
    · exact ⟨C₁, h, le_rfl, rfl⟩
  obtain ⟨C₂', hC₂', hle₂, heq₂⟩ : ∃ C', 0 ≤ C' ∧ C₂ ≤ C' ∧
      ENNReal.ofReal C' = ENNReal.ofReal C₂ := by
    rcases le_total C₂ 0 with h | h
    · exact ⟨0, le_rfl, h, by simp [ENNReal.ofReal_of_nonpos h]⟩
    · exact ⟨C₂, h, le_rfl, rfl⟩
  have hpt' : ∀ w z, z ∈ ball w r → f z ≠ f w →
      |‖K z w‖ ^ 2 - modelKernel a n w z| ≤
        C₁' * ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z) +
          C₂' * (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) := fun w z hz hne => by
    refine (hpt w z hz hne).trans (add_le_add ?_ ?_)
    · have : 0 ≤ (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z :=
        mul_nonneg (by positivity) (hm w z)
      exact mul_le_mul_of_nonneg_right hle₁ this
    · exact mul_le_mul_of_nonneg_right hle₂ (by positivity)
  rw [← heq₁, ← heq₂]
  have hH : Measurable (Function.uncurry fun w z : ℂ => ‖f z - f w‖ₑ *
      ENNReal.ofReal ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)) := by
    unfold modelKernel Function.uncurry
    fun_prop
  have hE : Measurable (Function.uncurry fun w z : ℂ => ‖f z - f w‖ₑ *
      ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2)) := by
    unfold Function.uncurry
    fun_prop
  have hpw : ∀ w z, z ∈ ball w r →
      (‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ≤ ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) +
        ENNReal.ofReal C₁' * (‖f z - f w‖ₑ *
          ENNReal.ofReal ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)) +
        ENNReal.ofReal C₂' * (‖f z - f w‖ₑ *
          ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2))) ∧
      (‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z) ≤ ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 +
        ENNReal.ofReal C₁' * (‖f z - f w‖ₑ *
          ENNReal.ofReal ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)) +
        ENNReal.ofReal C₂' * (‖f z - f w‖ₑ *
          ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2))) := by
    intro w z hz
    by_cases hfz : f z = f w
    · simp [hfz]
    · obtain ⟨h1, h2⟩ := ofReal_le_of_abs_sub_le hC₁' hC₂' (hpt' w z hz hfz)
      have hK2 : ‖K z w‖ₑ ^ 2 = ENNReal.ofReal (‖K z w‖ ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← hK2] at h1 h2
      constructor
      · calc ‖f z - f w‖ₑ * ‖K z w‖ₑ ^ 2 ≤ ‖f z - f w‖ₑ * (ENNReal.ofReal (modelKernel a n w z)
              + ENNReal.ofReal C₁' * ENNReal.ofReal
                ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)
              + ENNReal.ofReal C₂' * ENNReal.ofReal
                (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2)) := by gcongr
          _ = _ := by ring
      · calc ‖f z - f w‖ₑ * ENNReal.ofReal (modelKernel a n w z)
            ≤ ‖f z - f w‖ₑ * (‖K z w‖ₑ ^ 2
              + ENNReal.ofReal C₁' * ENNReal.ofReal
                ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel a n w z)
              + ENNReal.ofReal C₂' * ENNReal.ofReal
                (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2)) := by gcongr
          _ = _ := by ring
  unfold gaussEnergy gaussEnergy3
  exact ⟨lintegral_ball_le_add hH hE _ _ fun w z hz => (hpw w z hz).1,
    lintegral_ball_le_add hH hE _ _ fun w z hz => (hpw w z hz).2⟩

/-- The additive error of `norm_sq_sub_modelKernel_le` integrated over a ball of radius
`r ≤ 1`: `∫_{B(w,r)} (e^{-cn|z-w|²} + n⁻²) dA(z) ≤ (1/c + 1)/n` for `n ≥ 1`. -/
theorem setLIntegral_ball_tail_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ≤ 1) (w : ℂ) :
    ∫⁻ z in ball w r, ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) ∂dA ≤
      ENNReal.ofReal ((1 / c + 1) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcn : 0 < c * n := by positivity
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2))) := by
    fun_prop
  have hadd : ∀ z : ℂ, ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) =
      ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2))) + ENNReal.ofReal (1 / n ^ 2) :=
    fun z => ENNReal.ofReal_add (by positivity) (by positivity)
  simp_rw [hadd]
  rw [lintegral_add_left hmeas]
  have h1 : ∫⁻ z in ball w r, ENNReal.ofReal (Real.exp (-(c * n * ‖z - w‖ ^ 2))) ∂dA ≤
      ENNReal.ofReal (1 / (c * n)) :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_exp_neg_mul_norm_sub_sq hcn w).le
  have h2 : ∫⁻ z in ball w r, ENNReal.ofReal (1 / (n : ℝ) ^ 2) ∂dA ≤
      ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    rw [setLIntegral_const, dA_ball]
    calc ENNReal.ofReal (1 / (n : ℝ) ^ 2) * ENNReal.ofReal r ^ 2
        ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) * 1 := by
          gcongr; exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 hr)
      _ = _ := mul_one _
  calc _ ≤ ENNReal.ofReal (1 / (c * n)) + ENNReal.ofReal (1 / (n : ℝ) ^ 2) := add_le_add h1 h2
    _ = ENNReal.ofReal (1 / (c * n) + 1 / (n : ℝ) ^ 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h3 : (1 / c + 1) / n = 1 / (c * n) + 1 / n := by field_simp
        have h4 : 1 / (n : ℝ) ^ 2 ≤ 1 / n :=
          one_div_le_one_div_of_le hn0 (by nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)])
        linarith

/-- For a symmetric kernel `k(z - w)` whose integral over the balls `B(w, r)` is at most `B`,
`∫∫_{|z-w|<r} |f(z) - f(w)| k(z - w) dA dA ≤ 2 B ∫ |f| dA`. -/
theorem lintegral_ball_enorm_sub_mul_le {f : ℂ → ℝ} (hf : Measurable f) {k : ℂ → ℝ≥0∞}
    (hk : Measurable k) (hk_neg : ∀ h, k (-h) = k h) (r : ℝ) {B : ℝ≥0∞}
    (hB : ∀ w, ∫⁻ z in ball w r, k (z - w) ∂dA ≤ B) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * k (z - w) ∂dA ∂dA ≤
      2 * B * ∫⁻ z, ‖f z‖ₑ ∂dA := by
  have hf2 : Measurable (fun p : ℂ × ℂ => f p.2) := hf.comp measurable_snd
  have hd : Measurable (fun p : ℂ × ℂ => p.2 - p.1) := measurable_snd.sub measurable_fst
  have hA : Measurable (Function.uncurry fun w z : ℂ => ‖f z‖ₑ * k (z - w)) :=
    hf2.eNorm.mul (hk.comp hd)
  have hAz : ∀ w, Measurable fun z : ℂ => ‖f z‖ₑ * k (z - w) := fun w =>
    hf.eNorm.mul (hk.comp (measurable_id.sub measurable_const))
  have key : ∀ z, ‖f z‖ₑ * ∫⁻ w in ball z r, k (w - z) ∂dA ≤ B * ‖f z‖ₑ := fun z => by
    rw [mul_comm]; exact mul_le_mul' (hB z) le_rfl
  have hT2 : ∫⁻ w, ∫⁻ z in ball w r, ‖f w‖ₑ * k (z - w) ∂dA ∂dA ≤ B * ∫⁻ z, ‖f z‖ₑ ∂dA := by
    rw [← lintegral_const_mul B hf.eNorm]
    refine lintegral_mono fun w => ?_
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact key w
  have hT1 : ∫⁻ w, ∫⁻ z in ball w r, ‖f z‖ₑ * k (z - w) ∂dA ∂dA ≤ B * ∫⁻ z, ‖f z‖ₑ ∂dA := by
    rw [lintegral_setLIntegral_ball_swap hA r, ← lintegral_const_mul B hf.eNorm]
    refine lintegral_mono fun z => ?_
    have h1 : ∀ w, k (z - w) = k (w - z) := fun w => by rw [← hk_neg (w - z), neg_sub]
    calc ∫⁻ w in ball z r, ‖f z‖ₑ * k (z - w) ∂dA
        = ‖f z‖ₑ * ∫⁻ w in ball z r, k (w - z) ∂dA := by
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
          congr 1
          exact lintegral_congr fun w => by rw [h1 w]
      _ ≤ _ := key z
  calc ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * k (z - w) ∂dA ∂dA
      ≤ ∫⁻ w, ∫⁻ z in ball w r, (‖f z‖ₑ * k (z - w) + ‖f w‖ₑ * k (z - w)) ∂dA ∂dA := by
        refine lintegral_mono fun w => setLIntegral_mono' measurableSet_ball fun z _ => ?_
        rw [← add_mul]
        gcongr
        exact eNorm_sub_le
    _ = ∫⁻ w, (∫⁻ z in ball w r, ‖f z‖ₑ * k (z - w) ∂dA +
          ∫⁻ z in ball w r, ‖f w‖ₑ * k (z - w) ∂dA) ∂dA :=
        lintegral_congr fun w => lintegral_add_left (hAz w) _
    _ = ∫⁻ w, ∫⁻ z in ball w r, ‖f z‖ₑ * k (z - w) ∂dA ∂dA +
          ∫⁻ w, ∫⁻ z in ball w r, ‖f w‖ₑ * k (z - w) ∂dA ∂dA :=
        lintegral_add_left (measurable_setLIntegral_ball hA r) _
    _ ≤ B * ∫⁻ z, ‖f z‖ₑ ∂dA + B * ∫⁻ z, ‖f z‖ₑ ∂dA := add_le_add hT1 hT2
    _ = _ := by rw [two_mul, add_mul]

/-! ### Reduction to a measurable `f` -/

/-- An a.e.-strongly measurable `f` supported in a measurable `L` agrees a.e. with a measurable
function supported in `L`. -/
theorem exists_measurable_ae_eq {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume) {L : Set ℂ}
    (hL : MeasurableSet L) (hfL : Function.support f ⊆ L) :
    ∃ g : ℂ → ℝ, Measurable g ∧ Function.support g ⊆ L ∧ f =ᵐ[volume] g := by
  refine ⟨L.indicator (hf.mk f), hf.stronglyMeasurable_mk.measurable.indicator hL,
    Set.support_indicator_subset, ?_⟩
  have h1 : L.indicator f = f := Set.indicator_eq_self.2 hfL
  calc f = L.indicator f := h1.symm
    _ =ᵐ[volume] L.indicator (hf.mk f) := hf.ae_eq_mk.indicator

/-- The pair energy only depends on the a.e.-class of `f`. -/
theorem pairEnergy_congr_ae (K : ℂ → ℂ → ℂ) {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    pairEnergy K f = pairEnergy K g := by
  have h' : ∀ᵐ x ∂dA, f x = g x := by
    unfold dA
    exact (Measure.smul_absolutelyContinuous).ae_le h
  unfold pairEnergy
  refine lintegral_congr_ae (h'.mono fun z hz => lintegral_congr_ae (h'.mono fun w hw => ?_))
  simp only [hz, hw]

/-- Energies over the strip `|z - w| < r` only depend on the a.e.-class of `f`. -/
theorem lintegral_ball_congr_ae (k : ℂ → ℂ → ℝ≥0∞) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) :
    ∫⁻ w, ∫⁻ z in ball w r, ‖f z - f w‖ₑ * k w z ∂dA ∂dA =
      ∫⁻ w, ∫⁻ z in ball w r, ‖g z - g w‖ₑ * k w z ∂dA ∂dA := by
  have h' : ∀ᵐ x ∂dA, f x = g x := by
    unfold dA
    exact (Measure.smul_absolutelyContinuous).ae_le h
  refine lintegral_congr_ae (h'.mono fun w hw => lintegral_congr_ae
    (ae_restrict_of_ae (h'.mono fun z hz => ?_)))
  simp only [hz, hw]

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
  have hI : (ENNReal.ofReal π)⁻¹ * I ≤ I :=
    calc _ ≤ 1 * I := mul_le_mul' inv_ofReal_pi_le_one le_rfl
      _ = I := one_mul _
  have e1 : ENNReal.ofReal (2 * C₂ * C₄ / n) =
      2 * ENNReal.ofReal C₂ * ENNReal.ofReal (C₄ / n) := by
    rw [show 2 * C₂ * C₄ / n = 2 * C₂ * (C₄ / n) by ring, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have e2 : ENNReal.ofReal (2 * C₃ / n) = 2 * ENNReal.ofReal (C₃ / n) := by
    rw [show 2 * C₃ / n = 2 * (C₃ / n) by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  have hD2 : ENNReal.ofReal C₂ * D ≤ ENNReal.ofReal (2 * C₂ * C₄ / n) * I := by
    rw [e1]
    calc ENNReal.ofReal C₂ * D ≤ ENNReal.ofReal C₂ * (2 * ENNReal.ofReal (C₄ / n) * I) :=
          mul_le_mul' le_rfl (hD.trans (mul_le_mul' le_rfl hI))
      _ = _ := by ring
  have hF2 : F ≤ ENNReal.ofReal (2 * C₃ / n) * I := by
    rw [e2]
    calc F ≤ 2 * ENNReal.ofReal (C₃ / n) * ((ENNReal.ofReal π)⁻¹ * I) := hF
      _ ≤ 2 * ENNReal.ofReal (C₃ / n) * I := mul_le_mul' le_rfl hI
  have hsum : ENNReal.ofReal (2 * C₂ * C₄ / n) * I + ENNReal.ofReal (2 * C₃ / n) * I ≤
      ENNReal.ofReal (C / n) * I := by
    rw [← add_mul]
    gcongr
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_div]
    exact div_le_div_of_nonneg_right hC (Nat.cast_nonneg n)
  have hC1 : ENNReal.ofReal C₁ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hC₁C
  calc P ≤ N + F := hP
    _ ≤ (G + ENNReal.ofReal C₁ * G3 + ENNReal.ofReal C₂ * D) + F := by gcongr
    _ ≤ (G + ENNReal.ofReal C * G3 + ENNReal.ofReal (2 * C₂ * C₄ / n) * I) +
          ENNReal.ofReal (2 * C₃ / n) * I := by gcongr
    _ = G + ENNReal.ofReal C * G3 + (ENNReal.ofReal (2 * C₂ * C₄ / n) * I +
          ENNReal.ofReal (2 * C₃ / n) * I) := by ring
    _ ≤ _ := by gcongr

/-- `ℝ≥0∞` bookkeeping for the lower bound. -/
theorem assemble_lower {P N G G3 D I : ℝ≥0∞} {n : ℕ} {C₁ C₂ C₄ C : ℝ} (hC₁C : C₁ ≤ C)
    (hC : 2 * C₂ * C₄ ≤ C) (hNP : N ≤ P)
    (hG : G ≤ N + ENNReal.ofReal C₁ * G3 + ENNReal.ofReal C₂ * D)
    (hD : D ≤ 2 * ENNReal.ofReal (C₄ / n) * ((ENNReal.ofReal π)⁻¹ * I)) :
    G ≤ P + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * I := by
  have hI : (ENNReal.ofReal π)⁻¹ * I ≤ I :=
    calc _ ≤ 1 * I := mul_le_mul' inv_ofReal_pi_le_one le_rfl
      _ = I := one_mul _
  have hC1 : ENNReal.ofReal C₁ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hC₁C
  have hD2 : ENNReal.ofReal C₂ * D ≤ ENNReal.ofReal (C / n) * I := by
    rcases le_or_gt C₂ 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h, zero_mul]; exact zero_le
    · have e1 : ENNReal.ofReal (2 * C₂ * (C₄ / n)) =
          2 * ENNReal.ofReal C₂ * ENNReal.ofReal (C₄ / n) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
      have h2 : ENNReal.ofReal (2 * C₂ * (C₄ / n)) ≤ ENNReal.ofReal (C / n) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hC (Nat.cast_nonneg n)
      calc ENNReal.ofReal C₂ * D ≤ ENNReal.ofReal C₂ * (2 * ENNReal.ofReal (C₄ / n) * I) :=
            mul_le_mul' le_rfl (hD.trans (mul_le_mul' le_rfl hI))
        _ = ENNReal.ofReal (2 * C₂ * (C₄ / n)) * I := by rw [e1]; ring
        _ ≤ _ := by gcongr
  calc G ≤ N + ENNReal.ofReal C₁ * G3 + ENNReal.ofReal C₂ * D := hG
    _ ≤ P + ENNReal.ofReal C * G3 + ENNReal.ofReal (C / n) * I := by gcongr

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
  obtain ⟨δ, hδpos, hδ⟩ := hL.exists_cthickening_subset_open hQ.isOpen hLU
  have hL₁ : IsCompact (cthickening δ L) := hL.cthickening
  obtain ⟨M, hM, C₃, hC₃, n₁, hoff⟩ := exists_offDiag_lintegral_le hQ hE hL hLU
  obtain ⟨C₀, c, hc, n₂, hnear⟩ := norm_sq_sub_modelKernel_le hQ hE hL₁ hδ M
  obtain ⟨n₃, hn₃⟩ := Filter.eventually_atTop.1
    ((tendsto_radius M).eventually (gt_mem_nhds (lt_min hδpos one_pos)))
  have ha : Measurable (qLap Q) := (continuous_qLap hQ.contDiff).measurable
  obtain ⟨C₁, hC₁, hC₀₁⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ C₀ ≤ C₁ := ⟨max C₀ 0, le_max_right _ _,
    le_max_left _ _⟩
  refine ⟨M, hM, max C₁ (2 * C₁ * (1 / c + 1) + 2 * C₃), max (max n₁ n₂) (max n₃ 1),
    fun n hn f hf hfL => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)
  have hn1' : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2' : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3' : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hr := hn₃ n hn3'
  have hrδ : M * Real.log n / √n < δ := lt_of_lt_of_le hr (min_le_left _ _)
  have hr1 : M * Real.log n / √n < 1 := lt_of_lt_of_le hr (min_le_right _ _)
  have hpt : ∀ w z, z ∈ ball w (M * Real.log n / √n) → f z ≠ f w →
      |‖K n z w‖ ^ 2 - modelKernel (qLap Q) n w z| ≤
        C₁ * ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z) +
          C₁ * (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) := fun w z hz hne => by
    have hw := mem_cthickening_of_ne hfL hrδ.le hz hne
    have hzr : ‖z - w‖ ≤ M * Real.log n / √n := by
      rw [mem_ball, dist_eq_norm] at hz; exact hz.le
    refine (hnear n hn2' w hw z hzr).trans ?_
    have hm : 0 ≤ modelKernel (qLap Q) n w z := by unfold modelKernel; positivity
    have h1 : 0 ≤ (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z :=
      mul_nonneg (by positivity) hm
    have h2 : 0 ≤ Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right hC₀₁ h1
    have h4 := mul_le_mul_of_nonneg_right hC₀₁ h2
    have e1 : C₀ * (Real.exp (-(c * n * ‖z - w‖ ^ 2)) + 1 / n ^ 2) =
        C₀ * Real.exp (-(c * n * ‖z - w‖ ^ 2)) + C₀ / n ^ 2 := by ring
    have e2 : C₀ * (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z =
        C₀ * ((‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z) := by ring
    rw [e2]
    linarith [h3, h4, e1]
  obtain ⟨hnu, hnl⟩ := near_le ha hf hpt
  have hk : Measurable fun h : ℂ => ENNReal.ofReal (Real.exp (-(c * n * ‖h‖ ^ 2)) + 1 / n ^ 2) := by
    fun_prop
  have hD := lintegral_ball_enorm_sub_mul_le hf hk
    (fun h => by simp only [norm_neg]) (M * Real.log n / √n)
    (B := ENNReal.ofReal ((1 / c + 1) / n)) (fun w => setLIntegral_ball_tail_le hc hn1 hr1.le w)
  rw [lintegral_dA (fun z => ‖f z‖ₑ)] at hD
  have hF := far_le hK hf hfL (r := M * Real.log n / √n) (C := C₃ / n)
    (fun w hw => hoff n hn1' w hw)
  rw [lintegral_dA (fun z => ‖f z‖ₑ)] at hF
  have hsplit := pairEnergy_eq_near_add_far hK n hf (M * Real.log n / √n)
  have hC₁C : C₁ ≤ max C₁ (2 * C₁ * (1 / c + 1) + 2 * C₃) := le_max_left _ _
  have hCC : 2 * C₁ * (1 / c + 1) + 2 * C₃ ≤ max C₁ (2 * C₁ * (1 / c + 1) + 2 * C₃) :=
    le_max_right _ _
  have hc1 : 0 ≤ 1 / c + 1 := by positivity
  constructor
  · exact assemble_upper hC₁ hC₃ hc1 hC₁C hCC hsplit.le hnu hD hF
  · refine assemble_lower hC₁C ?_ (by rw [hsplit]; exact le_self_add) hnl hD
    have : 0 ≤ 2 * C₃ := by positivity
    linarith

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
