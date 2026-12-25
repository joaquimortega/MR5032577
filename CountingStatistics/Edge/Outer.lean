/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripDefs
import TauCeti.Analysis.Complex.Determinant

/-!
# The functions `F_k` and the strip coordinates

Blueprint: `blueprint/M19_EdgeKernel.md`, 3.1, 3.2. `CS.Edge.edgeF` is `f_k(ζ) = F_k(ψ(ζ))`;
`CS.Edge.setIntegral_outer` is the change of variables `z = ψ(e^{v+iθ})`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped Topology Real

namespace CS
namespace Edge

/-- Every `ζ ≠ 0` is `e^{v+iθ}` with `0 < θ ≤ 2π`. -/
theorem exists_eexp {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∃ θ ∈ Ioc 0 (2 * π), ζ = eexp (Real.log ‖ζ‖) θ := by
  obtain ⟨θ, hθ, h⟩ : ∃ θ ∈ Ioc 0 (2 * π), ∃ k : ℤ, θ = ζ.arg + k * (2 * π) := by
    rcases lt_or_ge 0 ζ.arg with h | h
    · exact ⟨ζ.arg, ⟨h, by linarith [Complex.arg_le_pi ζ, Real.pi_pos]⟩, 0, by simp⟩
    · exact ⟨ζ.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg ζ], by linarith⟩, 1, by simp⟩
  obtain ⟨k, rfl⟩ := h
  refine ⟨_, hθ, ?_⟩
  rw [eexp, Complex.ofReal_log (norm_nonneg _)]
  have e : (Complex.log ‖ζ‖ + ((ζ.arg + k * (2 * π) : ℝ) : ℂ) * I) =
      Complex.log ζ + k * (2 * π * I) := by
    rw [Complex.log, Complex.log, Complex.norm_real, norm_norm,
      Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hζ]

/-- `E_k(s)`, the factor of `F_k` without zeros, holomorphic at `s = 1/ζ = 0`. -/
noncomputable def edgeE (Qh Eh Gh : ℂ → ℂ) (n k : ℕ) (s : ℂ) : ℂ :=
  (√((√(2 * π))⁻¹ * √n) : ℝ) *
    Complex.exp ((n : ℂ) / 2 * Qh s + Eh s + (k : ℂ) ^ 2 / n * Gh s)

/-- `f_k(ζ) = F_k(ψ(ζ)) = (2π)^{-1/4} n^{1/4} ζ^{n-k} exp(n𝒬/2 + E + (k²/n) G₁)`. -/
noncomputable def edgeF (Qh Eh Gh : ℂ → ℂ) (n k : ℕ) (ζ : ℂ) : ℂ :=
  ζ ^ n * ζ⁻¹ ^ k * edgeE Qh Eh Gh n k ζ⁻¹

variable {Q : ℂ → ℝ} {ψ Qh Eh Gh : ℂ → ℂ}

theorem edgeE_ne_zero {n : ℕ} (hn : 0 < n) (k : ℕ) (s : ℂ) : edgeE Qh Eh Gh n k s ≠ 0 := by
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'

/-- `|F_k(ψ(e^{v+iθ}))|²` in the strip coordinates. -/
theorem norm_sq_edgeF (n k : ℕ) (v θ : ℝ) :
    ‖edgeF Qh Eh Gh n k (eexp v θ)‖ ^ 2 = (√(2 * π))⁻¹ * √n *
      Real.exp (2 * n * v - 2 * k * v + n * (Qh (eexp (-v) (-θ))).re +
        2 * (Eh (eexp (-v) (-θ))).re + (k : ℝ) ^ 2 / n * edgeG Gh v θ) := by
  rw [edgeF, edgeE, inv_eexp, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_eexp,
    norm_eexp, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, edgeG]
  have e : ((n : ℂ) / 2 * Qh (eexp (-v) (-θ)) + Eh (eexp (-v) (-θ)) +
      (k : ℂ) ^ 2 / n * Gh (eexp (-v) (-θ))).re = n / 2 * (Qh (eexp (-v) (-θ))).re +
      (Eh (eexp (-v) (-θ))).re + (k : ℝ) ^ 2 / n * (Gh (eexp (-v) (-θ))).re := by
    have h1 : (n : ℂ) / 2 = ((n / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (k : ℂ) ^ 2 / n = (((k : ℝ) ^ 2 / n : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
    simp only [add_re, re_ofReal_mul]
  rw [e]
  have : ∀ x y z c : ℝ, Real.exp x * Real.exp y * (c * Real.exp z) =
      c * Real.exp (x + y + z) := fun x y z c => by rw [Real.exp_add, Real.exp_add]; ring
  rw [this]
  congr 2
  push_cast
  ring

/-- The strip density is that of `|F_k|² e^{-nQ} dA` (M19, 3.2). -/
theorem stripW_eq (n k : ℕ) {v θ : ℝ} (hψ : deriv ψ (eexp v θ) ≠ 0) :
    stripW (edgeD Q ψ Qh) (edgeL ψ Eh) (edgeG Gh) n k v θ =
      ‖deriv ψ (eexp v θ)‖ ^ 2 * Real.exp (2 * v) *
        (π⁻¹ * (‖edgeF Qh Eh Gh n k (eexp v θ)‖ ^ 2 * weight Q n (ψ (eexp v θ)))) := by
  have h0 : 0 < ‖deriv ψ (eexp v θ)‖ ^ 2 := by positivity
  rw [norm_sq_edgeF, stripW, weight]
  have : ∀ x y z c N : ℝ, 0 < N → N * Real.exp x * (π⁻¹ * (c * Real.exp y * Real.exp z)) =
      c * π⁻¹ * Real.exp (Real.log N + x + y + z) := fun x y z c N hN => by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hN]; ring
  rw [this _ _ _ _ _ h0, edgeD, edgeL]
  rw [show (√(2 * π))⁻¹ * √(n : ℝ) * π⁻¹ = (√(2 * π))⁻¹ * π⁻¹ * √n by ring]
  congr 2
  ring

/-- The outer region `ψ({|ζ| > e^{-v₁}})`. -/
def outer (ψ : ℂ → ℂ) (v₁ : ℝ) : Set ℂ := ψ '' {ζ | Real.exp (-v₁) < ‖ζ‖}

section CoV

variable {v₁ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mem_strip_iff (x : ℂ) :
    x ∈ measurableEquivRealProd ⁻¹' strip v₁ ↔ -v₁ < x.re ∧ x.im ∈ Ioc 0 (2 * π) := by
  simp [strip, measurableEquivRealProd]

private theorem cov_facts (hd : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → DifferentiableAt ℂ ψ ζ)
    (hi : InjOn ψ {ζ | Real.exp (-v₁) < ‖ζ‖}) :
    MeasurableSet (measurableEquivRealProd ⁻¹' strip v₁) ∧
    (∀ x ∈ measurableEquivRealProd ⁻¹' strip v₁, HasFDerivWithinAt (fun x => ψ (cexp x))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv ψ (cexp x) * cexp x)).restrictScalars ℝ) (measurableEquivRealProd ⁻¹' strip v₁) x) ∧
    InjOn (fun x => ψ (cexp x)) (measurableEquivRealProd ⁻¹' strip v₁) ∧
    (fun x => ψ (cexp x)) '' (measurableEquivRealProd ⁻¹' strip v₁) = outer ψ v₁ := by
  have hn : ∀ x ∈ measurableEquivRealProd ⁻¹' strip v₁, Real.exp (-v₁) < ‖cexp x‖ :=
    fun x hx => by
      rw [Complex.norm_exp, Real.exp_lt_exp]
      exact ((mem_strip_iff x).1 hx).1
  refine ⟨measurableEquivRealProd.measurable (measurableSet_Ioi.prod measurableSet_Ioc),
    fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => ψ (cexp x)) (deriv ψ (cexp x) * cexp x) x :=
      (hd _ (hn x hx)).hasDerivAt.comp x (Complex.hasDerivAt_exp x)
    exact (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  · have h1 := hi (hn x hx) (hn y hy) hxy
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 := ((mem_strip_iff x).1 hx).2
    have h3 := ((mem_strip_iff y).1 hy).2
    have h4 : x.im = y.im + m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hpi := Real.pi_pos
    have h5 : m = 0 := by
      have a1 : (m : ℝ) < 1 := by
        by_contra hc
        nlinarith [not_lt.1 hc, h2.2, h3.1]
      have a2 : (-1 : ℝ) < m := by
        by_contra hc
        nlinarith [not_lt.1 hc, h2.1, h3.2]
      have a3 : m < 1 := by exact_mod_cast a1
      have a4 : -1 < m := by exact_mod_cast a2
      omega
    rw [hm, h5]; simp
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨cexp x, hn x hx, rfl⟩
    · rintro ⟨ζ, hζ, rfl⟩
      have h0 : ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hζ)
      obtain ⟨θ, hθ, h⟩ := exists_eexp h0
      refine ⟨⟨Real.log ‖ζ‖, θ⟩, (mem_strip_iff _).2 ⟨?_, hθ⟩, ?_⟩
      · exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0)).2 hζ
      · simp only
        congr 1
        conv_rhs => rw [h]
        rw [eexp]
        congr 1
        exact (Complex.mk_eq_add_mul_I _ _)

private theorem cov_det (x : ℂ) : |((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
    (deriv ψ (cexp x) * cexp x)).restrictScalars ℝ).det| =
      ‖deriv ψ (cexp x)‖ ^ 2 * Real.exp (2 * x.re) := by
  rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, abs_of_nonneg (by positivity),
    norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_natCast_mul]
  norm_num

private theorem eexp_equiv (x : ℂ) :
    eexp (measurableEquivRealProd x).1 (measurableEquivRealProd x).2 = cexp x := by
  rw [eexp]
  congr 1
  exact Complex.re_add_im x

/-- **The change of variables** `z = ψ(e^{v+iθ})` (M19, 3.1). -/
theorem setIntegral_outer (hd : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → DifferentiableAt ℂ ψ ζ)
    (hi : InjOn ψ {ζ | Real.exp (-v₁) < ‖ζ‖}) (H : ℂ → E) :
    ∫ z in outer ψ v₁, H z = ∫ p in strip v₁,
      (‖deriv ψ (eexp p.1 p.2)‖ ^ 2 * Real.exp (2 * p.1)) • H (ψ (eexp p.1 p.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cov_facts hd hi
  rw [← h4, integral_image_eq_integral_abs_det_fderiv_smul volume h1 h2 h3,
    ← volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      measurableEquivRealProd.measurableEmbedding]
  refine setIntegral_congr_fun h1 fun x _ => ?_
  simp only [cov_det, eexp_equiv]
  rfl

/-- Integrability in the change of variables `z = ψ(e^{v+iθ})`. -/
theorem integrableOn_outer_iff (hd : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → DifferentiableAt ℂ ψ ζ)
    (hi : InjOn ψ {ζ | Real.exp (-v₁) < ‖ζ‖}) (H : ℂ → E) :
    IntegrableOn H (outer ψ v₁) ↔ IntegrableOn (fun p : ℝ × ℝ =>
      (‖deriv ψ (eexp p.1 p.2)‖ ^ 2 * Real.exp (2 * p.1)) • H (ψ (eexp p.1 p.2)))
      (strip v₁) := by
  obtain ⟨h1, h2, h3, h4⟩ := cov_facts hd hi
  rw [← h4, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume h1 h2 h3,
    ← volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      measurableEquivRealProd.measurableEmbedding]
  refine integrableOn_congr_fun (fun x _ => ?_) h1
  simp only [cov_det, eexp_equiv, Function.comp_apply]
  rfl

end CoV

end Edge
end CS
