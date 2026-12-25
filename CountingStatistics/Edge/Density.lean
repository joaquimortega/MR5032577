/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.ExpansionAlg

/-!
# The density of `e^{-nQ} dA` in the strip

Blueprint: `blueprint/M19_EdgeKernel.md`, 3.1, 3.2. `CS.Edge.edgeDens` is the density of
`e^{-nQ} dA` in the coordinates `z = ψ(e^{v+iθ})`, `CS.Edge.edgeRem` the form of the remainders.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped Topology Real ComplexConjugate

namespace CS
namespace Edge

/-- The density of `e^{-nQ} dA` in the coordinates `(v, θ)`. -/
noncomputable def edgeDens (Q : ℂ → ℝ) (ψ : ℂ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ‖deriv ψ (eexp p.1 p.2)‖ ^ 2 * Real.exp (2 * p.1) * (π⁻¹ * weight Q n (ψ (eexp p.1 p.2)))

/-- The density in the strip coordinates is nonnegative. -/
theorem edgeDens_nonneg (Q : ℂ → ℝ) (ψ : ℂ → ℂ) (n : ℕ) (p : ℝ × ℝ) : 0 ≤ edgeDens Q ψ n p := by
  unfold edgeDens weight; positivity

/-- The remainder `ζ^n ζ^{-(N+1)} Y(1/ζ)`. -/
noncomputable def edgeRem (Y : ℂ → ℂ) (n N : ℕ) (ζ : ℂ) : ℂ := ζ ^ n * ζ⁻¹ ^ (N + 1) * Y ζ⁻¹

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν ψ Qh Eh Gh : ℂ → ℂ} {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ}

/-- In the strip, `e^{-v₁} < |e^{v+iθ}|`. -/
theorem exp_lt_norm_eexp {p : ℝ × ℝ} (hp : p ∈ strip v₁) :
    Real.exp (-v₁) < ‖eexp p.1 p.2‖ := by
  rw [norm_eexp, Real.exp_lt_exp]; exact hp.1

namespace IsEdgeModel

/-- The radius `R` of the model is positive. -/
theorem radius_pos (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) : 0 < R :=
  (Real.exp_pos _).trans h.exp_lt

/-- If `|ζ| > e^{-v₁}`, then `1/ζ` lies in the disc of radius `R`. -/
theorem inv_mem_ball (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) {ζ : ℂ}
    (hζ : Real.exp (-v₁) < ‖ζ‖) : ζ⁻¹ ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_inv]
  refine lt_trans ?_ h.exp_lt
  rw [← inv_inv (Real.exp v₁), ← Real.exp_neg]
  exact inv_strictAnti₀ (Real.exp_pos _) hζ

/-- `E_k` is holomorphic in the disc of radius `R`. -/
theorem differentiableOn_edgeE (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) (n k : ℕ) :
    DifferentiableOn ℂ (edgeE Qh Eh Gh n k) (ball 0 R) :=
  (((h.differentiableOn_Qh.const_mul _).add h.differentiableOn_Eh).add
    (h.differentiableOn_Gh.const_mul _)).cexp.const_mul _

/-- A function `ζ^n ζ^{-k} g(1/ζ)` is continuous in the strip. -/
theorem aestronglyMeasurable_mul (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 R)) (n k : ℕ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => eexp p.1 p.2 ^ n * (eexp p.1 p.2)⁻¹ ^ k *
      g (eexp p.1 p.2)⁻¹) (volume.restrict (strip v₁)) := by
  have hi : Continuous fun p : ℝ × ℝ => (eexp p.1 p.2)⁻¹ :=
    continuous_eexp.inv₀ fun p => eexp_ne_zero _ _
  exact ((((continuous_eexp.pow n).mul (hi.pow k)).continuousOn).mul
    (hg.continuousOn.comp hi.continuousOn fun p hp =>
      h.inv_mem_ball (exp_lt_norm_eexp hp))).aestronglyMeasurable measurableSet_strip

theorem continuousOn_edgeDens (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hQ : Continuous Q) (hψ : IsExteriorChart S ν ψ ρ₀) (n : ℕ) :
    ContinuousOn (edgeDens Q ψ n) (strip v₁) := by
  have hop : IsOpen {ζ : ℂ | ρ₀ < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  have hm : MapsTo (fun p : ℝ × ℝ => eexp p.1 p.2) (strip v₁) {ζ | ρ₀ < ‖ζ‖} := fun p hp =>
    h.radius_lt.trans (exp_lt_norm_eexp hp)
  have h1 := (hψ.differentiableOn.deriv hop).continuousOn.comp continuous_eexp.continuousOn hm
  have h2 := hψ.differentiableOn.continuousOn.comp continuous_eexp.continuousOn hm
  have h3 : Continuous (weight Q n) := by unfold weight; fun_prop
  exact ((h1.norm.pow 2).mul (by fun_prop)).mul
    (continuousOn_const.mul (h3.comp_continuousOn h2))

/-- `|f_k|² e^{-nQ} dA` has the density `W_k`. -/
theorem norm_sq_mul_edgeDens (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hψ' : ∀ ζ, ρ₀ < ‖ζ‖ → deriv ψ ζ ≠ 0) (n k : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip v₁) :
    ‖edgeF Qh Eh Gh n k (eexp p.1 p.2)‖ ^ 2 * edgeDens Q ψ n p =
      stripW (edgeD Q ψ Qh) (edgeL ψ Eh) (edgeG Gh) n k p.1 p.2 := by
  rw [stripW_eq n k (hψ' _ (h.radius_lt.trans (exp_lt_norm_eexp hp))), edgeDens]
  ring

/-- The change of variables for `|f|² e^{-nQ}`: integrability with the cutoff. -/
theorem integrableOn_comp (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hψ : IsExteriorChart S ν ψ ρ₀) {χ : ℝ → ℝ} {v₂ v₃ : ℝ} (hχ : IsStripCutoff χ v₁ v₂ v₃)
    {n : ℕ} {f : ℂ → ℂ} (hf : Integrable (fun z => ‖f z‖ ^ 2 * weight Q n z)) :
    IntegrableOn (fun p : ℝ × ℝ => ‖f (ψ (eexp p.1 p.2))‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p))
        (strip v₁) ∧
      ∫ p in strip v₁, ‖f (ψ (eexp p.1 p.2))‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p) ≤
        π⁻¹ * ∫ z, ‖f z‖ ^ 2 * weight Q n z := by
  have hop : IsOpen {ζ : ℂ | ρ₀ < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  have hd : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → DifferentiableAt ℂ ψ ζ := fun ζ hζ =>
    (hψ.differentiableOn ζ (h.radius_lt.trans hζ)).differentiableAt
      (hop.mem_nhds (h.radius_lt.trans hζ))
  have hi : InjOn ψ {ζ | Real.exp (-v₁) < ‖ζ‖} := hψ.injOn.mono fun ζ hζ => h.radius_lt.trans hζ
  have h1 := (integrableOn_outer_iff hd hi _).1 (hf.integrableOn (s := outer ψ v₁))
  have h2 : IntegrableOn (fun p : ℝ × ℝ => ‖f (ψ (eexp p.1 p.2))‖ ^ 2 * edgeDens Q ψ n p)
      (strip v₁) := by
    refine (h1.const_mul π⁻¹).congr (.of_forall fun p => ?_)
    simp only [smul_eq_mul, edgeDens]
    ring
  have h0 : ∀ z, 0 ≤ ‖f z‖ ^ 2 * weight Q n z := fun z => by unfold weight; positivity
  have h3 : ∀ p : ℝ × ℝ, 0 ≤ ‖f (ψ (eexp p.1 p.2))‖ ^ 2 * edgeDens Q ψ n p := fun p =>
    mul_nonneg (sq_nonneg _) (edgeDens_nonneg _ _ _ _)
  have h4 : ∀ p : ℝ × ℝ, ‖f (ψ (eexp p.1 p.2))‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p) =
      χ p.1 * (‖f (ψ (eexp p.1 p.2))‖ ^ 2 * edgeDens Q ψ n p) := fun p => by ring
  have h5 : IntegrableOn (fun p : ℝ × ℝ =>
      ‖f (ψ (eexp p.1 p.2))‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p)) (strip v₁) := by
    simp only [h4]
    refine Integrable.mono h2 (((hχ.cont.comp continuous_fst).aestronglyMeasurable).mul
      h2.aestronglyMeasurable) (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hχ.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one _)
  refine ⟨h5, ?_⟩
  calc _ ≤ ∫ p in strip v₁, ‖f (ψ (eexp p.1 p.2))‖ ^ 2 * edgeDens Q ψ n p := by
        refine integral_mono h5 h2 fun p => ?_
        simp only [h4]
        exact mul_le_of_le_one_left (h3 p) (hχ.le_one _)
    _ = π⁻¹ * ∫ z in outer ψ v₁, ‖f z‖ ^ 2 * weight Q n z := by
        rw [setIntegral_outer hd hi, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [smul_eq_mul, edgeDens]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hf (.of_forall h0))
        (inv_nonneg.2 Real.pi_pos.le)

end IsEdgeModel

end Edge
end CS
