/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Statement-level definitions for the corrected Theorem 1.2 (to be moved into `Defs.lean`)

**This file uses only Mathlib and `CountingStatistics.Defs` (`qLap`, `erfc`, `edgeDilation`,
`dA`), so that its content can be moved verbatim into `Defs.lean` once the statements of
`blueprint/M12_EdgeTheorem.md` §0 are approved.** It lives in its own file (and not at the top
of `EdgeTheorem.lean`) only because the helper files `EdgeTheorem/*.lean` need these definitions.

The hypotheses of the corrected Theorem 1.2 (Section 6 of the paper, NOTEBOOK N-08):

* `EdgeGeometry Q S ν γ L` — (iv): `S` is closed, its boundary is the `C²` simple closed curve
  `γ` of length `L` parametrised by arc length, `ν (γ s) = -i γ'(s)` is the outward unit normal,
  `S` lies on the side `ρ ≤ 0` of the normal lines near `∂S`, and `ΔQ` is continuous and positive
  on `∂S`.
* `IsBoundaryAngle φ γ L τ` — the boundary values of the exterior conformal map `φ` (p. 6):
  `φ(γ s) = e^{iτ(s)}` with `τ' = |φ'∘γ| > 0` and `τ(s + L) = τ(s) + 2π`.
* `EdgeKernelAsymptotics Q S ν φ K` — (i): the corrected Lemma 1.3 (p. 8; N-05, N-17), for real
  `ξ, η`, literally (with `φ` and `log(φ(z₀) conj φ(w₀))`).
* `EdgeOffDiagonalBound Q S ν φ K` — (ii): the corrected Lemma 1.4 (p. 9; N-07) combined with the
  "second fact" of the proof of Lemma 6.3: on the range `|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)`
  the Szegő kernel `|𝒮(z, w)|` is replaced by `1/|φ(z₀) conj φ(w₀) - 1|` (equivalent up to
  constants there, `blueprint/M12_EdgeTheorem.md` §0.4).
* `EdgeLocalization Q S ν K` — (iii): the near-edge localization that the paper takes from
  [AHM, Prop. 3.6] and [Ameur] (p. 32): the part of the variance integral of `A_n(δ)` where `z`
  or `w` is at distance `≥ M √(log n / n)` from `∂S` is `o(√n)`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The point `z₀ + n⃗(z₀) ξ / √(n ΔQ(z₀))` of Lemmas 1.3 and 1.4 (p. 8–9); for `z₀ ∈ ∂S` it is
`h_n(z₀, √2 ξ)` in the notation (11) of `edgeTube`. -/
noncomputable def edgePoint (Q : ℂ → ℝ) (ν : ℂ → ℂ) (n : ℕ) (z₀ : ℂ) (ξ : ℝ) : ℂ :=
  z₀ + ν z₀ * ((ξ / √(n * qLap Q z₀) : ℝ) : ℂ)

/-- The decay factor of the corrected Lemma 1.4 (p. 9; NOTEBOOK N-07):
`e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt` with `q(t) = (ξ + g₁ t)² + (η + g₂ t)²`, where
`g₁ = γ(z₀) = |φ'(z₀)| / (2 √ΔQ(z₀))` and `g₂ = γ(w₀)`. -/
noncomputable def edgeDecay (g₁ g₂ ξ η : ℝ) : ℝ :=
  Real.exp (-(ξ ^ 2 + η ^ 2)) +
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2))

/-- (iv) The boundary of `S` is a `C²` simple closed curve of length `L`, parametrised by arc
length by the `L`-periodic map `γ`, injective on `[0, L)`; `ν (γ s) = -i γ'(s)` is the outward
unit normal (so `γ` runs counterclockwise around `S`); near `∂S`, the point `γ s + ρ ν(γ s)` lies
in `S` exactly when `ρ ≤ 0` (the description of `S` in tubular coordinates). -/
structure IsEdgeParam (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop where
  length_pos : 0 < L
  periodic : Function.Periodic γ L
  injOn : InjOn γ (Ico 0 L)
  contDiff : ContDiff ℝ 2 γ
  norm_deriv : ∀ s, ‖deriv γ s‖ = 1
  range_eq : range γ = frontier S
  normal_eq : ∀ s, ν (γ s) = -I * deriv γ s
  side : ∃ r : ℝ, 0 < r ∧ ∀ s ρ : ℝ, |ρ| < r → (γ s + (ρ : ℂ) * ν (γ s) ∈ S ↔ ρ ≤ 0)

/-- (iv) The geometric hypotheses of the corrected Theorem 1.2 (p. 7): `S` is closed, `∂S` is
the curve `γ` (`IsEdgeParam`), and `ΔQ` is continuous and positive on `∂S`. -/
structure EdgeGeometry (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) : Prop
    extends IsEdgeParam S ν γ L where
  isClosed : IsClosed S
  continuousOn_qLap : ContinuousOn (qLap Q) (frontier S)
  qLap_pos : ∀ z ∈ frontier S, 0 < qLap Q z

/-- The boundary values of the exterior conformal map `φ : S_Qᶜ → D̄ᶜ` of p. 6, as used in
Section 6: `φ` is complex differentiable at the points of `∂S`, and `φ(γ s) = e^{iτ(s)}` for a
`C¹` angle function `τ` with `τ' > 0` (then `τ' = |φ' ∘ γ|`, `angle_deriv_eq`) and
`τ(s + L) = τ(s) + 2π` (`φ` maps `∂S` bijectively onto the unit circle). -/
structure IsBoundaryAngle (φ : ℂ → ℂ) (γ : ℝ → ℂ) (L : ℝ) (τ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 τ
  deriv_pos : ∀ s, 0 < deriv τ s
  add_period : ∀ s, τ (s + L) = τ s + 2 * π
  map_eq : ∀ s, φ (γ s) = cexp (τ s * I)
  differentiableAt : ∀ s, DifferentiableAt ℂ φ (γ s)

/-- (i) **The corrected Lemma 1.3** (p. 8, (13); NOTEBOOK N-05, N-17), for real `ξ, η`: with
`z = z₀ + n⃗(z₀) ξ/√(nΔQ(z₀))`, `w = w₀ + n⃗(w₀) η/√(nΔQ(w₀))` and `𝓛 = log(φ(z₀) conj φ(w₀))`,
`(n √(ΔQ(z₀)ΔQ(w₀)))⁻¹ |𝒦_n(z, w)| =
  ½ exp(-½ |ξ - η + √(nΔQ(z₀)) 𝓛/|φ'(z₀)||²) |erfc((ξ + η)/√2 + √(nΔQ(z₀)) 𝓛/(√2 |φ'(z₀)|))|
  + O(log³ n / √n)`,
uniformly for `z₀, w₀ ∈ ∂S` with `|z₀ - w₀| = O(√(log n / n))` and `ξ, η = O(√(log n))`. -/
def EdgeKernelAsymptotics (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    ‖z₀ - w₀‖ ≤ B * √(Real.log n / n) → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        |‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ / (n * √(qLap Q z₀ * qLap Q w₀))
            - 1 / 2 * Real.exp (-‖((ξ - η : ℝ) : ℂ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / (‖deriv φ z₀‖ : ℂ)‖ ^ 2 / 2) *
              ‖erfc (((ξ + η) / √2 : ℝ) + (√(n * qLap Q z₀) : ℂ) *
                Complex.log (φ z₀ * conj (φ w₀)) / ((√2 * ‖deriv φ z₀‖ : ℝ) : ℂ))‖| ≤
          C * Real.log n ^ 3 / √n

/-- (ii) **The corrected Lemma 1.4** (p. 9; NOTEBOOK N-07) on the range used in Lemma 6.3:
`n^{-1/2} |𝒦_n(z, w)| ≤ C |φ(z₀) conj φ(w₀) - 1|⁻¹ (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)`, with `q`
as in `edgeDecay` and `γ(z₀) = |φ'(z₀)|/(2√ΔQ(z₀))`, uniformly for `z₀, w₀ ∈ ∂S` with
`|φ(z₀) conj φ(w₀) - 1| ≥ A √(log n / n)` and `ξ, η = O(√(log n))`. On this range the Szegő
kernel `|𝒮(z, w)|` of the printed lemma is comparable to `|φ(z₀) conj φ(w₀) - 1|⁻¹` (the
"second fact" of the proof of Lemma 6.3, p. 33). -/
def EdgeOffDiagonalBound (Q : ℂ → ℝ) (S : Set ℂ) (ν φ : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ A B : ℝ, 0 < A → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ ∈ frontier S, ∀ w₀ ∈ frontier S,
    A * √(Real.log n / n) ≤ ‖φ z₀ * conj (φ w₀) - 1‖ → ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) →
      |η| ≤ B * √(Real.log n) →
        ‖K n (edgePoint Q ν n z₀ ξ) (edgePoint Q ν n w₀ η)‖ ≤
          C * √n / ‖φ z₀ * conj (φ w₀) - 1‖ *
            edgeDecay (‖deriv φ z₀‖ / (2 * √(qLap Q z₀))) (‖deriv φ w₀‖ / (2 * √(qLap Q w₀))) ξ η

/-- The part of the variance integral `∫_{A_n(δ)} ∫_{A_n(δ)ᶜ} |K_n(z, w)|² dA dA` (9) where `z`
or `w` is at distance `≥ M √(log n / n)` from `∂S` (p. 32). -/
noncomputable def edgeFarPart (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) (M : ℝ)
    (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in edgeDilation Q S ν n δ, ∫⁻ w in (edgeDilation Q S ν n δ)ᶜ,
    (if M * √(Real.log n / n) ≤ infDist z (frontier S) ∨
        M * √(Real.log n / n) ≤ infDist w (frontier S) then ‖K n z w‖ₑ ^ 2 else 0) ∂dA ∂dA

/-- (iii) **Near-edge localization** (p. 32, from [AHM, Prop. 3.6] and [Ameur]; NOTEBOOK N-23): for
some `M > 0` and every `δ`, the part of the variance integral of `A_n(δ)` where `z` or `w` is at
distance `≥ M √(log n / n)` from `∂S` is `o(√n)`. -/
def EdgeLocalization (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (K : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ,
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * edgeFarPart Q S ν K M n δ) atTop (𝓝 0)

end CS
