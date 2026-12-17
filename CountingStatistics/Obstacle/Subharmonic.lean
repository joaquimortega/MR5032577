/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Subharmonic functions with values in `[-∞, ∞)` (module M15)

J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462, p. 11.
Blueprint: `blueprint/M15_Obstacle.md`.

The obstacle function `Q̌` of the paper is the largest subharmonic function below `Q` with
logarithmic growth.  This file provides the notion of subharmonic function and the tools used to
build `Q̌` (`CountingStatistics/Obstacle/Basic.lean`).

A function `u : ℂ → EReal` is subharmonic on `Ω` (`CS.IsSubharmonicOn`) if `-u` is
superharmonic in the sense of Tau Ceti (`TauCeti.IsSuperharmonicOn`): `u` is upper
semicontinuous on `Ω`, never `+∞` there, satisfies the area sub-mean-value inequality
`u x ≤ ⨍_{B(x,r)} u` on every closed disc `closedBall x r ⊆ Ω` (the mean being defined by
continuous majorants, so no integrability is assumed), and is not identically `-∞` on any
connected component of `Ω`.  This is the classical notion (see the blueprint, §1).

## Main results

* `CS.isSubharmonicOn_of_contDiffOn`: a `C²` function with `Δ f ≥ 0` is subharmonic.
* `CS.isSubharmonicOn_of_forall_lt`: an upper semicontinuous function that is, at each point, a
  supremum of subharmonic minorants is subharmonic.
* `CS.IsSubharmonicOn.le_of_le_frontier`: the comparison (maximum) principle on a bounded open
  set, against a harmonic majorant on the boundary.
* `CS.isSubharmonicOn_log_normSq_add`, `CS.isSubharmonicOn_posLog`: the functions
  `a log(|z|² + δ) + b` and `a log⁺(|z|²/ρ)` (`a ≥ 0`) are subharmonic on `ℂ`.
-/

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace CS

/-! ## The notion of subharmonic function -/

/-- A function `u : ℂ → [-∞, ∞]` is **subharmonic** on `Ω` if `-u` is superharmonic in the sense
of Tau Ceti: `u` is upper semicontinuous on `Ω`, `u < +∞` on `Ω`, `u x` is at most the mean of `u`
over every closed disc `closedBall x r ⊆ Ω` (`r > 0`), and `u` is not identically `-∞` on any
connected component of `Ω`.  The mean is `TauCeti.ballMean`, the supremum of the averages of
continuous minorants of `-u` (for `u` upper semicontinuous, `-ballMean (-u)` is the Lebesgue mean
`⨍_{B(x,r)} u ∈ [-∞, ∞)`). -/
def IsSubharmonicOn (u : ℂ → EReal) (Ω : Set ℂ) : Prop :=
  TauCeti.IsSuperharmonicOn (fun z => -u z) Ω

/-- A subharmonic function is upper semicontinuous. -/
theorem IsSubharmonicOn.upperSemicontinuousOn {u : ℂ → EReal} {Ω : Set ℂ}
    (hu : IsSubharmonicOn u Ω) : UpperSemicontinuousOn u Ω := by
  intro x hx y hy
  have h := hu.lowerSemicontinuousOn x hx (-y) (EReal.neg_lt_neg_iff.2 hy)
  filter_upwards [h] with z hz
  exact EReal.neg_lt_neg_iff.1 hz

/-- A subharmonic function does not take the value `+∞`. -/
theorem IsSubharmonicOn.ne_top {u : ℂ → EReal} {Ω : Set ℂ} (hu : IsSubharmonicOn u Ω) {x : ℂ}
    (hx : x ∈ Ω) : u x ≠ ⊤ := by
  have h := hu.ne_bot x hx
  rwa [ne_eq, EReal.neg_eq_bot_iff] at h

/-- **`C²` functions with nonnegative Laplacian are subharmonic** (on every disc, by
`TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg`). -/
theorem isSubharmonicOn_of_contDiffOn {f : ℂ → ℝ} {Ω : Set ℂ} (hf : ContDiffOn ℝ 2 f Ω)
    (hΔ : ∀ z ∈ Ω, 0 ≤ Δ f z) : IsSubharmonicOn (fun z => (f z : EReal)) Ω := by
  sorry

/-- **Pointwise approximation criterion.** Let `U` be upper semicontinuous on `Ω`, `< +∞`, and
not identically `-∞` on any component.  If for every `x ∈ Ω` and every real `b < U x` there is a
subharmonic `v ≤ U` on `Ω` with `b < v x`, then `U` is subharmonic on `Ω`. -/
theorem isSubharmonicOn_of_forall_lt {U : ℂ → EReal} {Ω : Set ℂ}
    (hU : UpperSemicontinuousOn U Ω) (htop : ∀ x ∈ Ω, U x ≠ ⊤)
    (hbot : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, U y ≠ ⊥)
    (happrox : ∀ x ∈ Ω, ∀ b : ℝ, (b : EReal) < U x →
      ∃ v : ℂ → EReal, IsSubharmonicOn v Ω ∧ (∀ y ∈ Ω, v y ≤ U y) ∧ (b : EReal) < v x) :
    IsSubharmonicOn U Ω := by
  sorry

/-- **Upper envelope theorem.** The upper semicontinuous regularization
`-(lsc-regularization of -sup F)` of the supremum of a nonempty family of subharmonic functions
on `ℂ`, locally uniformly bounded above, is subharmonic (Tau Ceti's
`TauCeti.IsSuperharmonicOn.lscRegularization_iInf` applied to `-F i`). -/
theorem isSubharmonicOn_neg_lscRegularization_iInf {ι : Type*} [Nonempty ι] {F : ι → ℂ → EReal}
    (hF : ∀ i, IsSubharmonicOn (F i) univ)
    (hbdd : ∀ x : ℂ, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, F i y ≤ c) :
    IsSubharmonicOn (fun z => -TauCeti.lscRegularization (fun y => ⨅ i, -F i y) z) univ := by
  sorry

/-! ## The comparison principle -/

/-- `x + b ≤ c` in `EReal` for real `b`, `c` iff `x ≤ c - b`. -/
theorem add_coe_le_coe_iff {x : EReal} {b c : ℝ} :
    x + (b : EReal) ≤ (c : EReal) ↔ x ≤ ((c - b : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe]
    simp only [top_le_iff, EReal.coe_ne_top]
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- The sum of an upper semicontinuous `EReal` function and a continuous real function is upper
semicontinuous. -/
theorem upperSemicontinuousOn_add_coe {u : ℂ → EReal} {g : ℂ → ℝ} {K : Set ℂ}
    (hu : UpperSemicontinuousOn u K) (hg : ContinuousOn g K) :
    UpperSemicontinuousOn (fun z => u z + (g z : EReal)) K := by
  sorry

/-- The tent function `max 0 (1 - dist q y / ρ)` has positive mean over a disc containing `y`. -/
theorem setAverage_ball_tent_pos {z y : ℂ} {r ρ : ℝ} (hy : y ∈ ball z r) (hρ : 0 < ρ) :
    0 < ⨍ q in ball z r, max 0 (1 - dist q y / ρ) := by
  sorry

/-- Strict inequality near a point: if `u y < h y + M`, with `h` continuous at `y` and `V` a
neighbourhood of `y`, then `u < h + M - δ` on a disc `ball y ρ`. -/
theorem IsSubharmonicOn.exists_ball_lt {u : ℂ → EReal} {V : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) {y : ℂ} (hyV : V ∈ 𝓝 y) (hh : ContinuousAt h y) {M : ℝ}
    (hy : u y < ((h y + M : ℝ) : EReal)) :
    ∃ δ > 0, ∃ ρ > 0, ∀ q ∈ ball y ρ, u q < ((h q + M - δ : ℝ) : EReal) := by
  sorry

/-- The mean of the test function `-M - g + δ χ` of the local step, for `g` continuous, equal on
the closed disc to a function `h` harmonic there (mean value property). -/
theorem setAverage_ball_test_eq {h : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : HarmonicOnNhd h (closedBall z r)) (g χ : C(ℂ, ℝ)) (hg : ∀ q ∈ closedBall z r, g q = h q)
    (M δ : ℝ) :
    ⨍ q in ball z r, (-M - g q + δ * χ q) = -M - h z + δ * ⨍ q in ball z r, χ q := by
  sorry

/-- **Local step of the maximum principle.** If `u` is subharmonic, `h` harmonic near the closed
disc `closedBall z r ⊆ V`, `u ≤ h + M` on the disc and `u z = h z + M`, then `u = h + M` on the
open disc. -/
theorem IsSubharmonicOn.eqOn_ball_of_le {u : ℂ → EReal} {V : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) {z : ℂ} {r M : ℝ} (hr : 0 < r) (hzr : closedBall z r ⊆ V)
    (hh : HarmonicOnNhd h (closedBall z r))
    (hle : ∀ y ∈ closedBall z r, u y ≤ ((h y + M : ℝ) : EReal))
    (hz : u z = ((h z + M : ℝ) : EReal)) :
    ∀ y ∈ ball z r, u y = ((h y + M : ℝ) : EReal) := by
  sorry

/-- If `u > h` somewhere on the compact set `K`, then `u - h` attains a positive finite maximum
`M` on `K`. -/
theorem IsSubharmonicOn.exists_le_add_eq {u : ℂ → EReal} {V K : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hK : IsCompact K) (hKV : K ⊆ V) (hh : ContinuousOn h K)
    {x : ℂ} (hx : x ∈ K) (hux : (h x : EReal) < u x) :
    ∃ M : ℝ, 0 < M ∧ (∀ q ∈ K, u q ≤ ((h q + M : ℝ) : EReal)) ∧
      ∃ z₀ ∈ K, u z₀ = ((h z₀ + M : ℝ) : EReal) := by
  sorry

/-- The set where `u - h` attains its maximum `M` over the closed set `K` is closed. -/
theorem IsSubharmonicOn.isClosed_setOf_eq {u : ℂ → EReal} {V K : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hK : IsClosed K) (hKV : K ⊆ V) (hh : ContinuousOn h K) (M : ℝ)
    (hle : ∀ q ∈ K, u q ≤ ((h q + M : ℝ) : EReal)) :
    IsClosed {q | q ∈ K ∧ u q = ((h q + M : ℝ) : EReal)} := by
  sorry

/-- **Comparison principle** (maximum principle for `u - h`).  Let `Ω` be a bounded open set,
`u` subharmonic on a set `V ⊇ closure Ω` and `h` harmonic on a neighbourhood of `closure Ω`.  If
`u ≤ h` on `frontier Ω`, then `u ≤ h` on `Ω`. -/
theorem IsSubharmonicOn.le_of_le_frontier {u : ℂ → EReal} {V Ω : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩV : closure Ω ⊆ V) (hh : HarmonicOnNhd h (closure Ω))
    (hle : ∀ z ∈ frontier Ω, u z ≤ (h z : EReal)) :
    ∀ z ∈ Ω, u z ≤ (h z : EReal) := by
  sorry

/-! ## Radial examples -/

/-- `log |z|²` is harmonic on `ℂ \ {0}`. -/
theorem harmonicOnNhd_log_normSq : HarmonicOnNhd (fun z : ℂ => Real.log (‖z‖ ^ 2)) {0}ᶜ := by
  intro z hz
  have h : (fun w : ℂ => Real.log (‖w‖ ^ 2)) = (2 : ℝ) • fun w : ℂ => Real.log ‖id w‖ := by
    funext w
    simp [Real.log_pow]
  rw [h]
  exact (analyticAt_id.harmonicAt_log_norm hz).const_smul

/-- `Δ (a log(|z|² + δ) + b) = 4 a δ / (|z|² + δ)²` (Mathlib's Laplacian; `δ > 0`). -/
theorem laplacian_log_normSq_add (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Δ (fun w : ℂ => a * Real.log (‖w‖ ^ 2 + δ) + b) z = 4 * a * δ / (‖z‖ ^ 2 + δ) ^ 2 := by
  sorry

/-- `a log(|z|² + δ) + b` is subharmonic on `ℂ` for `a ≥ 0`, `δ > 0`. -/
theorem isSubharmonicOn_log_normSq_add {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsSubharmonicOn (fun z => ((a * Real.log (‖z‖ ^ 2 + δ) + b : ℝ) : EReal)) univ := by
  sorry

/-- `a log(t + δ) - a log(ρ + δ) ≤ a log⁺(t/ρ)` for `t ≥ 0`, `a ≥ 0`, `ρ, δ > 0`. -/
theorem log_add_sub_log_add_le_posLog {a t ρ δ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (hδ : 0 < δ) :
    a * Real.log (t + δ) - a * Real.log (ρ + δ) ≤ a * Real.posLog (t / ρ) := by
  sorry

/-- `a log(t + δ) - a log(ρ + δ) → a log(t/ρ)` as `δ → 0⁺`: some `δ > 0` beats any `b` below
the limit. -/
theorem exists_lt_log_add_sub_log_add {a t ρ b : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hb : b < a * Real.log (t / ρ)) :
    ∃ δ > 0, b < a * Real.log (t + δ) - a * Real.log (ρ + δ) := by
  sorry

/-- `a log⁺(|z|²/ρ)` is subharmonic on `ℂ` for `a ≥ 0`, `ρ > 0`: it is the supremum of the
smooth subharmonic functions `a log(|z|² + δ) - a log(ρ + δ)` and `0`. -/
theorem isSubharmonicOn_posLog {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) :
    IsSubharmonicOn (fun z => ((a * Real.posLog (‖z‖ ^ 2 / ρ) : ℝ) : EReal)) univ := by
  sorry

end CS
