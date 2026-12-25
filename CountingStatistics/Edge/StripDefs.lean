/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Strip coordinates at the edge

Blueprint: `blueprint/M19_EdgeKernel.md`, 2.3, 3.2, 3.5. In the coordinates `z = ψ(e^{v+iθ})`,
with `ψ` the exterior chart, the density of `|F_k|² e^{-nQ} dA` is `CS.Edge.stripW`, a function of
the real functions `D, L, G` of `CS.Edge.IsStripData`.
-/

open Metric Set Filter Complex
open scoped Topology Real

namespace CS
namespace Edge

/-- `e^{v + iθ}` -/
noncomputable def eexp (v θ : ℝ) : ℂ := Complex.exp (v + θ * Complex.I)

/-- `e^{v + iθ} ≠ 0`. -/
theorem eexp_ne_zero (v θ : ℝ) : eexp v θ ≠ 0 := Complex.exp_ne_zero _

/-- `|e^{v + iθ}| = e^v`. -/
theorem norm_eexp (v θ : ℝ) : ‖eexp v θ‖ = Real.exp v := by
  rw [eexp, Complex.norm_exp]; simp

/-- The inverse of `e^{v + iθ}` is `e^{-v - iθ}`. -/
theorem inv_eexp (v θ : ℝ) : (eexp v θ)⁻¹ = eexp (-v) (-θ) := by
  rw [eexp, eexp, ← Complex.exp_neg]; congr 1; push_cast; ring

/-- `(v, θ) ↦ e^{v + iθ}` is continuous. -/
theorem continuous_eexp : Continuous fun p : ℝ × ℝ => eexp p.1 p.2 := by
  unfold eexp; fun_prop

/-- Strip data (M19, 2.3), in real variables only. -/
structure IsStripData (D L G : ℝ → ℝ → ℝ) (a : ℝ → ℝ)
    (v₁ c₀ C a₀ a₂ : ℝ) : Prop where
  v₁_pos : 0 < v₁
  c₀_pos : 0 < c₀
  a₀_pos : 0 < a₀
  a_contDiff : ContDiff ℝ 1 a
  a_periodic : Function.Periodic a (2 * π)
  a_ge : ∀ θ, a₀ ≤ a θ
  a_le : ∀ θ, a θ ≤ C
  a_deriv : ∀ θ, |deriv a θ| ≤ a₂
  D_cont : ContinuousOn (Function.uncurry D) (Ici (-v₁) ×ˢ univ)
  L_cont : ContinuousOn (Function.uncurry L) (Ici (-v₁) ×ˢ univ)
  G_cont : ContinuousOn (Function.uncurry G) (Ici (-v₁) ×ˢ univ)
  D_near : ∀ v θ, |v| ≤ v₁ → |D v θ - 2 * a θ ^ 2 * v ^ 2| ≤ C * |v| ^ 3
  D_ge : ∀ v θ, -v₁ ≤ v → c₀ * v ^ 2 / (1 + |v|) ≤ D v θ
  L_near : ∀ v θ, |v| ≤ v₁ → |L v θ - Real.log (a θ)| ≤ C * |v|
  L_le : ∀ v θ, -v₁ ≤ v → L v θ ≤ C + 2 * |v|
  G_near : ∀ v θ, |v| ≤ v₁ → |G v θ + 1 / (2 * a θ ^ 2)| ≤ C * |v|
  G_le : ∀ v θ, -v₁ ≤ v → |G v θ| ≤ C

/-- The density `W_k` of `|F_k|² e^{-nQ} dA` in the strip. -/
noncomputable def stripW (D L G : ℝ → ℝ → ℝ) (n k : ℕ) (v θ : ℝ) : ℝ :=
  (√(2 * π))⁻¹ * π⁻¹ * √n * Real.exp
    (-(n * D v θ) - 2 * k * v + L v θ + (k : ℝ) ^ 2 / n * G v θ)

/-- cutoff in `v` -/
structure IsStripCutoff (χ : ℝ → ℝ) (v₁ v₂ v₃ : ℝ) : Prop where
  v₂_pos : 0 < v₂
  v₂_lt : v₂ < v₃
  v₃_lt : v₃ < v₁
  cont : Continuous χ
  nonneg : ∀ v, 0 ≤ χ v
  le_one : ∀ v, χ v ≤ 1
  eq_one : ∀ v, -v₂ ≤ v → χ v = 1
  eq_zero : ∀ v, v ≤ -v₃ → χ v = 0

/-- The strip `v > -v₁`, `0 < θ ≤ 2π`. -/
noncomputable def strip (v₁ : ℝ) : Set (ℝ × ℝ) := Ioi (-v₁) ×ˢ Ioc 0 (2 * Real.pi)

theorem measurableSet_strip {v₁ : ℝ} : MeasurableSet (strip v₁) :=
  measurableSet_Ioi.prod measurableSet_Ioc

/-- `n 𝔇` is the exponent of `|φ|^{2n} e^{n Re 𝒬} e^{-nQ}`: the function `Q ∘ ψ - u` in the
coordinates `(v, θ)`, where `u = 2 log |ζ| + Re 𝒬` and `𝒬(ζ) = Qh(1/ζ)`. -/
noncomputable def edgeD (Q : ℂ → ℝ) (ψ Qh : ℂ → ℂ) (v θ : ℝ) : ℝ :=
  Q (ψ (eexp v θ)) - 2 * v - (Qh (eexp (-v) (-θ))).re

/-- `2 Re E + log |ψ'|² + 2v`. -/
noncomputable def edgeL (ψ Eh : ℂ → ℂ) (v θ : ℝ) : ℝ :=
  2 * (Eh (eexp (-v) (-θ))).re + Real.log (‖deriv ψ (eexp v θ)‖ ^ 2) + 2 * v

/-- `2 Re G₁`. -/
noncomputable def edgeG (Gh : ℂ → ℂ) (v θ : ℝ) : ℝ := 2 * (Gh (eexp (-v) (-θ))).re

/-- The auxiliary holomorphic functions `𝒬, E, G₁` (as functions of `s = 1/ζ`) and their strip data
(M19, 2.2, 2.3). -/
structure IsEdgeModel (Q : ℂ → ℝ) (ψ : ℂ → ℂ) (ρ₀ : ℝ) (Qh Eh Gh : ℂ → ℂ) (a : ℝ → ℝ)
    (R v₁ c₀ C a₀ a₂ : ℝ) : Prop where
  stripData : IsStripData (edgeD Q ψ Qh) (edgeL ψ Eh) (edgeG Gh) a v₁ c₀ C a₀ a₂
  radius_lt : ρ₀ < Real.exp (-v₁)
  exp_lt : Real.exp v₁ < R
  le_radius : R ≤ ρ₀⁻¹
  differentiableOn_Qh : DifferentiableOn ℂ Qh (ball 0 R)
  differentiableOn_Eh : DifferentiableOn ℂ Eh (ball 0 R)
  differentiableOn_Gh : DifferentiableOn ℂ Gh (ball 0 R)
  a_eq : ∀ θ, a θ = √(CS.qLap Q (ψ (eexp 0 θ))) * ‖deriv ψ (eexp 0 θ)‖

end Edge
end CS
