/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.OrthoPolys.Basic

/-!
# Finite moments and positive definiteness of the moment matrix (module M14)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, pp. 2–3.

* Under the growth condition (2) in the form `(1 + η) log |z|² ≤ Q(z)` for `|z| ≥ R`, and `Q`
  continuous, `(1 + |z|)^m e^{-nQ(z)}` is `dA`-integrable whenever `m + 2 < 2n(1 + η)`
  (`CS.integrable_one_add_norm_pow_mul_weight`); this is sharp for `Q = (1+η) log(1+|z|²)`
  near `∞`.  With `η > 0` it covers every `m ≤ 2n - 2`, so all the moments
  `∫ z^i conj(z)^k e^{-nQ} dA`, `i, k < n`, exist (`CS.integrable_moment_of_growth`).
  For `n = 0` no moment exists (`∫ dA = ∞`), and none is needed.
* Positivity: `∫ |P|² e^{-nQ} dA > 0` for a nonzero polynomial `P` with integrable integrand
  (the zero set of `P` is finite, hence null; `e^{-nQ} > 0`).
* Hence the moment matrix is positive definite as soon as its entries exist
  (`CS.posDef_momentMatrix_of_integrable`), in particular under (2) (`CS.posDef_momentMatrix`);
  conversely, positive definiteness forces the moments to exist
  (`CS.integrable_moment_of_posDef`: a nonexistent moment is a junk `0` on the diagonal).

See `blueprint/M14_OrthoPolys.md`.
-/

open MeasureTheory Polynomial Matrix Metric
open scoped ComplexConjugate ComplexOrder

namespace CS

/-! ## Finite moments under the growth condition (2) -/

/-- The growth condition gives `e^{-nQ(z)} ≤ |z|^{-2n(1+η)}` for `|z| ≥ R`, `z ≠ 0`. -/
theorem weight_le_rpow {Q : ℂ → ℝ} {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (n : ℕ) {z : ℂ}
    (hzR : R ≤ ‖z‖) (hz : 0 < ‖z‖) :
    weight Q n z ≤ ‖z‖ ^ (-(2 * n * (1 + η))) := by
  rw [weight, Real.rpow_def_of_pos hz]
  apply Real.exp_le_exp.2
  have h1 := mul_le_mul_of_nonneg_left (hR z hzR) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

/-- The tail bound: for `|z| ≥ max R 1`,
`(1 + |z|)^m e^{-nQ(z)} ≤ 2^{2n(1+η)} (1 + |z|)^{-(2n(1+η) - m)}`. -/
theorem one_add_norm_pow_mul_weight_le {Q : ℂ → ℝ} {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (hη : 0 ≤ 1 + η) (n m : ℕ)
    {z : ℂ} (hzR : R ≤ ‖z‖) (hz1 : 1 ≤ ‖z‖) :
    (1 + ‖z‖) ^ m * weight Q n z ≤
      2 ^ (2 * n * (1 + η)) * (1 + ‖z‖) ^ (-(2 * n * (1 + η) - m)) := by
  set s : ℝ := 2 * n * (1 + η)
  have hs0 : 0 ≤ s := by positivity
  have hz : 0 < ‖z‖ := by linarith
  have h1 : weight Q n z ≤ ‖z‖ ^ (-s) := weight_le_rpow hR n hzR hz
  have h2 : ‖z‖ ^ (-s) ≤ ((1 + ‖z‖) / 2) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [hs0])
  have h3 : ((1 + ‖z‖) / 2) ^ (-s) = 2 ^ s * (1 + ‖z‖) ^ (-s) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have h4 : (1 + ‖z‖) ^ m * (1 + ‖z‖) ^ (-s) = (1 + ‖z‖) ^ (-(s - m)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    congr 1
    ring
  calc (1 + ‖z‖) ^ m * weight Q n z ≤ (1 + ‖z‖) ^ m * (2 ^ s * (1 + ‖z‖) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3.le)) (by positivity)
    _ = 2 ^ s * (1 + ‖z‖) ^ (-(s - m)) := by rw [← h4]; ring

/-- A global bound `(1 + |z|)^m e^{-nQ(z)} ≤ C (1 + |z|)^{-(2n(1+η) - m)}`: the tail bound outside
the disc of radius `max R 1`, continuity on the disc. -/
theorem exists_one_add_norm_pow_mul_weight_le {Q : ℂ → ℝ} (hQ : Continuous Q) {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) {n m : ℕ}
    (hm : (m : ℝ) + 2 < 2 * n * (1 + η)) :
    ∃ C : ℝ, ∀ z : ℂ,
      (1 + ‖z‖) ^ m * weight Q n z ≤ C * (1 + ‖z‖) ^ (-(2 * n * (1 + η) - m)) := by
  set s : ℝ := 2 * n * (1 + η)
  have hR₁ : 1 ≤ max R 1 := le_max_right R 1
  have hcont : Continuous fun z : ℂ => (1 + ‖z‖) ^ m * weight Q n z := by
    unfold weight
    fun_prop
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) (max R 1)).exists_bound_of_continuousOn hcont.continuousOn
  have hr : 0 ≤ s - m := by linarith
  refine ⟨max (2 ^ s) (max M 0 * (1 + max R 1) ^ (s - m)), fun z => ?_⟩
  rcases le_or_gt ‖z‖ (max R 1) with hz | hz
  · have hg : (1 + ‖z‖) ^ m * weight Q n z ≤ max M 0 :=
      (Real.le_norm_self _).trans ((hM z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _))
    have hpow : 1 ≤ (1 + max R 1) ^ (s - m) * (1 + ‖z‖) ^ (-(s - m)) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hr
    calc (1 + ‖z‖) ^ m * weight Q n z ≤ max M 0 := hg
      _ ≤ max M 0 * ((1 + max R 1) ^ (s - m) * (1 + ‖z‖) ^ (-(s - m))) :=
          le_mul_of_one_le_right (le_max_right _ _) hpow
      _ = (max M 0 * (1 + max R 1) ^ (s - m)) * (1 + ‖z‖) ^ (-(s - m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hη : 0 ≤ 1 + η := by
      by_contra h
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact (one_add_norm_pow_mul_weight_le hR hη n m ((le_max_left R 1).trans hz.le)
      (hR₁.trans hz.le)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **Finite moments** (p. 2, after (2)): if `Q` is continuous and `(1 + η) log |z|² ≤ Q(z)` for
`|z| ≥ R`, then `(1 + |z|)^m e^{-nQ(z)}` is `dA`-integrable for `m + 2 < 2n(1 + η)`. -/
theorem integrable_one_add_norm_pow_mul_weight {Q : ℂ → ℝ} (hQ : Continuous Q) {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) {n m : ℕ}
    (hm : (m : ℝ) + 2 < 2 * n * (1 + η)) :
    Integrable (fun z => (1 + ‖z‖) ^ m * weight Q n z) dA := by
  obtain ⟨C, hC⟩ := exists_one_add_norm_pow_mul_weight_le hQ hR hm
  have hfr : ((Module.finrank ℝ ℂ : ℕ) : ℝ) < 2 * n * (1 + η) - m := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  rw [integrable_dA_iff]
  refine ((integrable_one_add_norm hfr).const_mul C).mono' ?_ (ae_of_all _ fun z => ?_)
  · have hcont : Continuous fun z : ℂ => (1 + ‖z‖) ^ m * weight Q n z := by
      unfold weight
      fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg
      (mul_nonneg (by positivity) (show 0 ≤ weight Q n z from (Real.exp_pos _).le))]
    exact hC z

/-- Under (2) (`BulkPotential.growth`) and continuity, the moments
`∫ z^i conj(z)^k e^{-nQ} dA`, `i, k < n`, exist. -/
theorem integrable_moment_of_growth {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {n : ℕ} (i k : Fin n) :
    Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA := by
  obtain ⟨η, hη, R, hR⟩ := hgrowth
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  have hm : ((i + k : ℕ) : ℝ) + 2 < 2 * n * (1 + η) := by
    have := i.isLt
    have := k.isLt
    have h' : ((i + k : ℕ) : ℝ) + 2 ≤ 2 * n := by
      exact_mod_cast (by omega : (i : ℕ) + k + 2 ≤ 2 * n)
    nlinarith
  have hcont : Continuous fun z : ℂ => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ) := by
    unfold weight
    exact ((continuous_pow _).mul (Complex.continuous_conj.pow _)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hQ).neg))
  refine (integrable_one_add_norm_pow_mul_weight hQ hR hm).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hw0 : 0 ≤ weight Q n z := (Real.exp_pos _).le
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg hw0, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) hw0

/-! ## Positivity -/

/-- **Positivity**: `∫ |P|² e^{-nQ} dA > 0` for a nonzero polynomial `P` (when the integrand is
integrable): the zero set of `P` is finite, hence `dA`-null, and `e^{-nQ} > 0`. -/
theorem integral_norm_sq_eval_mul_weight_pos (Q : ℂ → ℝ) (n : ℕ) {P : ℂ[X]} (hP : P ≠ 0)
    (hint : Integrable (fun z => ‖P.eval z‖ ^ 2 * weight Q n z) dA) :
    0 < ∫ z, ‖P.eval z‖ ^ 2 * weight Q n z ∂dA := by
  refine (integral_pos_iff_support_of_nonneg (f := fun z => ‖P.eval z‖ ^ 2 * weight Q n z)
    (fun z => mul_nonneg (by positivity) (show 0 ≤ weight Q n z from (Real.exp_pos _).le))
    hint).2 ?_
  have hsupp : Function.support (fun z => ‖P.eval z‖ ^ 2 * weight Q n z) =
      {z | IsRoot P z}ᶜ := by
    ext z
    simp [Function.mem_support, weight, Real.exp_ne_zero, IsRoot.def]
  have hnull : dA {z | IsRoot P z} = 0 := by
    rw [dA, smul_apply, (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume, smul_zero]
  rw [hsupp, measure_congr (ae_eq_univ.2 (by rwa [compl_compl])), dA, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    ((measure_ball_pos volume (0 : ℂ) one_pos).trans_le (measure_mono (Set.subset_univ _))).ne'

/-! ## The moment matrix is positive definite -/

/-- `|∑ a_i z^i|² e^{-nQ}` is integrable when the moments `i, k < n` exist. -/
theorem integrable_norm_sq_rowPoly_mul_weight {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (a : Fin n → ℂ) :
    Integrable (fun z => ‖(rowPoly a).eval z‖ ^ 2 * weight Q n z) dA := by
  refine (integrable_rowPoly_mul_conj_mul_weight hS a a).re.congr (ae_of_all _ fun z => ?_)
  simp only [Complex.mul_conj']
  norm_cast

/-- The quadratic form of the moment matrix:
`x̄ᵀ S x = ∫ |∑_i conj(x_i) z^i|² e^{-nQ(z)} dA(z)`. -/
theorem star_dotProduct_momentMatrix_mulVec {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (x : Fin n → ℂ) :
    star x ⬝ᵥ (momentMatrix Q n *ᵥ x) =
      ((∫ z, ‖(rowPoly (star x)).eval z‖ ^ 2 * weight Q n z ∂dA : ℝ) : ℂ) := by
  have h := integral_rowPoly_mul_conj_mul_weight hS (star x) (star x)
  rw [star_star] at h
  rw [← h, ← integral_complex_ofReal]
  congr 1
  funext z
  rw [Complex.mul_conj']
  push_cast
  ring

/-- If the moments `i, k < n` exist, the moment matrix is positive definite. -/
theorem posDef_momentMatrix_of_integrable {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA) :
    (momentMatrix Q n).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_momentMatrix Q n) fun x hx => ?_
  rw [star_dotProduct_momentMatrix_mulVec hS x]
  exact Complex.zero_lt_real.2 (integral_norm_sq_eval_mul_weight_pos Q n
    (rowPoly_ne_zero (star_ne_zero.2 hx)) (integrable_norm_sq_rowPoly_mul_weight hS _))

/-- Under (2) and continuity, the moment matrix is positive definite (for every `n`; for
`n = 0` it is the empty matrix). -/
theorem posDef_momentMatrix {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : (momentMatrix Q n).PosDef :=
  posDef_momentMatrix_of_integrable (integrable_moment_of_growth hQ hgrowth)

/-- Conversely, if the moment matrix is positive definite then the moments exist: a
nonexistent diagonal moment would be the junk value `0` of the Bochner integral, and the
off-diagonal integrands are dominated by the diagonal ones. -/
theorem integrable_moment_of_posDef {Q : ℂ → ℝ} {n : ℕ} (h : (momentMatrix Q n).PosDef)
    (i k : Fin n) :
    Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA := by
  have hd : ∀ i : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (i : ℕ) * (weight Q n z : ℂ)) dA := fun i => by
    have h0 := (h.diag_pos (i := i)).ne'
    simp only [momentMatrix, Matrix.of_apply] at h0
    exact Integrable.of_integral_ne_zero h0
  have hw : AEStronglyMeasurable (fun z => (weight Q n z : ℂ)) dA := by
    simpa using (hd ⟨0, i.pos⟩).aestronglyMeasurable
  refine Integrable.mono' ((hd i).norm.add (hd k).norm)
    ((((continuous_pow _).mul (Complex.continuous_conj.pow _)).aestronglyMeasurable).mul hw)
    (ae_of_all _ fun z => ?_)
  have hw0 : 0 ≤ weight Q n z := (Real.exp_pos _).le
  simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw0,
    Pi.add_apply]
  have h2 := two_mul_le_add_sq (‖z‖ ^ (i : ℕ)) (‖z‖ ^ (k : ℕ))
  have h0 : 0 ≤ ‖z‖ ^ (i : ℕ) * ‖z‖ ^ (k : ℕ) := by positivity
  have key : ‖z‖ ^ (i : ℕ) * ‖z‖ ^ (k : ℕ) ≤
      ‖z‖ ^ (i : ℕ) * ‖z‖ ^ (i : ℕ) + ‖z‖ ^ (k : ℕ) * ‖z‖ ^ (k : ℕ) := by nlinarith [h0, h2]
  have := mul_le_mul_of_nonneg_right key hw0
  linarith

end CS
