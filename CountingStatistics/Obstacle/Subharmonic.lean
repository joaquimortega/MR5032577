/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Obstacle.Defs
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

A function `u : ℂ → EReal` is subharmonic on `Ω` (`CS.IsSubharmonicOn`, defined in
`CountingStatistics/Obstacle/Defs.lean` with Mathlib only) if `u` is upper semicontinuous on `Ω`,
never `+∞` there, satisfies the area sub-mean-value inequality `u x ≤ ⨍_{B(x,r)} u` on every
closed disc `closedBall x r ⊆ Ω` (the mean being defined by continuous majorants, so no
integrability is assumed), and is not identically `-∞` on any connected component of `Ω`.  This is
the classical notion (see the blueprint, §1).  `CS.isSubharmonicOn_iff_isSuperharmonicOn` shows
that `u` is subharmonic iff `-u` is superharmonic in the sense of Tau Ceti, which transfers the
envelope theorem.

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

/-- **Bridge to Tau Ceti**: `u` is subharmonic on `Ω` iff `-u` is superharmonic there (for the
volume measure). -/
theorem isSubharmonicOn_iff_isSuperharmonicOn {u : ℂ → EReal} {Ω : Set ℂ} :
    IsSubharmonicOn u Ω ↔ TauCeti.IsSuperharmonicOn (fun z => -u z) Ω := by
  rw [IsSubharmonicOn, TauCeti.isSuperharmonicOn_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x hx y hy => ?_, fun x hx => by simpa [EReal.neg_eq_bot_iff] using h2 x hx,
      fun x r hr hsub φ hφ => ?_, fun x hx => ?_⟩
    · have h := h1 x hx (-y) (EReal.lt_neg_comm.1 hy)
      filter_upwards [h] with z hz
      exact EReal.lt_neg_comm.1 hz
    · have := h3 hr hsub (-φ) fun y hy => by
        rw [neg_apply, EReal.coe_neg]; exact EReal.le_neg.1 (hφ y hy)
      have hav : (⨍ y in ball x r, (-φ) y) = -⨍ y in ball x r, φ y :=
        average_neg (volume.restrict (ball x r)) (⇑φ)
      rw [hav, EReal.coe_neg] at this
      exact EReal.le_neg.1 this
    · obtain ⟨y, hy, hne⟩ := h4 x hx
      exact ⟨y, hy, by simpa [EReal.neg_eq_top_iff] using hne⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x hx y hy => ?_, fun x hx => by simpa [EReal.neg_eq_bot_iff] using h2 x hx,
      fun x r hr hsub φ hφ => ?_, fun x hx => ?_⟩
    · have h := h1 x hx (-y) (EReal.neg_lt_neg_iff.2 hy)
      filter_upwards [h] with z hz
      exact EReal.neg_lt_neg_iff.1 hz
    · have := h3 hr hsub (-φ) fun y hy => by
        rw [neg_apply, EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 (hφ y hy)
      have hav : (⨍ y in ball x r, (-φ) y) = -⨍ y in ball x r, φ y :=
        average_neg (volume.restrict (ball x r)) (⇑φ)
      rw [hav, EReal.coe_neg] at this
      exact EReal.neg_le_neg_iff.1 this
    · obtain ⟨y, hy, hne⟩ := h4 x hx
      exact ⟨y, hy, by simpa [EReal.neg_eq_top_iff] using hne⟩

/-- A subharmonic function is upper semicontinuous. -/
theorem IsSubharmonicOn.upperSemicontinuousOn {u : ℂ → EReal} {Ω : Set ℂ}
    (hu : IsSubharmonicOn u Ω) : UpperSemicontinuousOn u Ω :=
  hu.1

/-- A subharmonic function does not take the value `+∞`. -/
theorem IsSubharmonicOn.ne_top {u : ℂ → EReal} {Ω : Set ℂ} (hu : IsSubharmonicOn u Ω) {x : ℂ}
    (hx : x ∈ Ω) : u x ≠ ⊤ :=
  hu.2.1 x hx

/-- **`C²` functions with nonnegative Laplacian are subharmonic** (on every disc, by
`TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg`). -/
theorem isSubharmonicOn_of_contDiffOn {f : ℂ → ℝ} {Ω : Set ℂ} (hf : ContDiffOn ℝ 2 f Ω)
    (hΔ : ∀ z ∈ Ω, 0 ≤ Δ f z) : IsSubharmonicOn (fun z => (f z : EReal)) Ω := by
  have heq : (fun z => -((f z : ℝ) : EReal)) = fun z => ((-f z : ℝ) : EReal) := by
    funext z; rw [EReal.coe_neg]
  rw [isSubharmonicOn_iff_isSuperharmonicOn, heq]
  exact
  { lowerSemicontinuousOn :=
      (continuous_coe_real_ereal.comp_continuousOn hf.continuousOn.neg).lowerSemicontinuousOn
    ne_bot := fun _ _ => EReal.coe_ne_bot _
    ballMean_le := fun x r hr hsub => by
      have h1 := ((hf.continuousOn.mono hsub).neg).ballMean_coe_eq_setAverage (μ := volume)
      simp only [Pi.neg_apply] at h1
      rw [h1, EReal.coe_le_coe_iff]
      have h := TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
        (hf.mono (ball_subset_closedBall.trans hsub)) (hf.continuousOn.mono hsub)
        (fun y hy => hΔ y (hsub (ball_subset_closedBall hy)))
      have hpos : 0 < volume.real (ball x r) :=
        ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
      have hav : f x ≤ ⨍ y in ball x r, f y := by
        rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]; exact h
      have : (⨍ y in ball x r, -f y) = -⨍ y in ball x r, f y := average_neg _ f
      rw [this]; linarith
    exists_ne_top := fun x hx => ⟨x, mem_connectedComponentIn hx, EReal.coe_ne_top _⟩ }

/-- **Pointwise approximation criterion.** Let `U` be upper semicontinuous on `Ω`, `< +∞`, and
not identically `-∞` on any component.  If for every `x ∈ Ω` and every real `b < U x` there is a
subharmonic `v ≤ U` on `Ω` with `b < v x`, then `U` is subharmonic on `Ω`. -/
theorem isSubharmonicOn_of_forall_lt {U : ℂ → EReal} {Ω : Set ℂ}
    (hU : UpperSemicontinuousOn U Ω) (htop : ∀ x ∈ Ω, U x ≠ ⊤)
    (hbot : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, U y ≠ ⊥)
    (happrox : ∀ x ∈ Ω, ∀ b : ℝ, (b : EReal) < U x →
      ∃ v : ℂ → EReal, IsSubharmonicOn v Ω ∧ (∀ y ∈ Ω, v y ≤ U y) ∧ (b : EReal) < v x) :
    IsSubharmonicOn U Ω := by
  rw [isSubharmonicOn_iff_isSuperharmonicOn]
  exact
  { lowerSemicontinuousOn := fun x hx y hy => by
      have h := hU x hx (-y) (EReal.lt_neg_comm.1 hy)
      filter_upwards [h] with z hz
      exact EReal.lt_neg_comm.1 hz
    ne_bot := fun x hx => by simpa [EReal.neg_eq_bot_iff] using htop x hx
    ballMean_le := fun x r hr hsub => by
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hcon
      have hxΩ : x ∈ Ω := hsub (mem_closedBall_self hr.le)
      have hlt : ((-c : ℝ) : EReal) < U x := by
        rw [EReal.coe_neg]; exact EReal.neg_lt_comm.1 hc1
      obtain ⟨v, hv, hvU, hvx⟩ := happrox x hxΩ (-c) hlt
      have h1 : TauCeti.ballMean (fun z => -U z) x r ≤ TauCeti.ballMean (fun z => -v z) x r :=
        TauCeti.ballMean_mono fun y hy => EReal.neg_le_neg_iff.2 (hvU y (hsub hy))
      have h2 := (isSubharmonicOn_iff_isSuperharmonicOn.1 hv).ballMean_le hr hsub
      have h3 : -v x < (c : EReal) := by
        rw [EReal.neg_lt_comm, ← EReal.coe_neg]; exact hvx
      exact (lt_irrefl _) ((hc2.trans_le (h1.trans h2)).trans h3)
    exists_ne_top := fun x hx => by
      obtain ⟨y, hy, hne⟩ := hbot x hx
      exact ⟨y, hy, by simpa [EReal.neg_eq_top_iff] using hne⟩ }

/-- **Upper envelope theorem.** The upper semicontinuous regularization
`-(lsc-regularization of -sup F)` of the supremum of a nonempty family of subharmonic functions
on `ℂ`, locally uniformly bounded above, is subharmonic (Tau Ceti's
`TauCeti.IsSuperharmonicOn.lscRegularization_iInf` applied to `-F i`). -/
theorem isSubharmonicOn_neg_lscRegularization_iInf {ι : Type*} [Nonempty ι] {F : ι → ℂ → EReal}
    (hF : ∀ i, IsSubharmonicOn (F i) univ)
    (hbdd : ∀ x : ℂ, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, F i y ≤ c) :
    IsSubharmonicOn (fun z => -TauCeti.lscRegularization (fun y => ⨅ i, -F i y) z) univ := by
  rw [isSubharmonicOn_iff_isSuperharmonicOn]
  have := TauCeti.IsSuperharmonicOn.lscRegularization_iInf (F := fun i y => -F i y)
    (fun i => isSubharmonicOn_iff_isSuperharmonicOn.1 (hF i)) isOpen_univ (fun x _ => by
      obtain ⟨c, hc⟩ := hbdd x
      exact ⟨-c, hc.mono fun y hy i => by
        rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 (hy i)⟩)
  exact this.congr fun z _ => (neg_neg _).symm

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

/-- `x + b = c` in `EReal` for `x ≠ ⊤` and real `b`, `c` iff `x = c - b`. -/
theorem add_coe_eq_coe_iff {x : EReal} (hx : x ≠ ⊤) {b c : ℝ} :
    x + (b : EReal) = (c : EReal) ↔ x = ((c - b : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add]
    exact ⟨fun h => absurd h.symm (EReal.coe_ne_bot _), fun h => absurd h.symm (EReal.coe_ne_bot _)⟩
  | top => exact absurd rfl hx
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    constructor <;> intro h <;> linarith

/-- The sum of an upper semicontinuous `EReal` function and a continuous real function is upper
semicontinuous. -/
theorem upperSemicontinuousOn_add_coe {u : ℂ → EReal} {g : ℂ → ℝ} {K : Set ℂ}
    (hu : UpperSemicontinuousOn u K) (hg : ContinuousOn g K) :
    UpperSemicontinuousOn (fun z => u z + (g z : EReal)) K := by
  intro x hx
  exact UpperSemicontinuousWithinAt.add' (hu x hx)
    ((continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
      (hg x hx)).upperSemicontinuousWithinAt)
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))

/-- The tent function `max 0 (1 - dist q y / ρ)` has positive mean over a disc containing `y`. -/
theorem setAverage_ball_tent_pos {z y : ℂ} {r ρ : ℝ} (hy : y ∈ ball z r) (hρ : 0 < ρ) :
    0 < ⨍ q in ball z r, max 0 (1 - dist q y / ρ) := by
  have hcont : Continuous fun q : ℂ => max 0 (1 - dist q y / ρ) :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.dist continuous_const).div_const ρ))
  have hint : IntegrableOn (fun q : ℂ => max 0 (1 - dist q y / ρ)) (ball z r) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hpos : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z (pos_of_mem_ball hy)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul]
  refine mul_pos (inv_pos.2 hpos) ?_
  have hnn : 0 ≤ᵐ[volume.restrict (ball z r)] fun q : ℂ => max 0 (1 - dist q y / ρ) :=
    ae_of_all _ fun q => le_max_left _ _
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : ball y ρ ∩ ball z r ⊆
      Function.support (fun q : ℂ => max 0 (1 - dist q y / ρ)) ∩ ball z r := by
    rintro q ⟨hq1, hq2⟩
    refine ⟨?_, hq2⟩
    rw [Function.mem_support]
    have : dist q y / ρ < 1 := by rw [div_lt_one hρ]; exact mem_ball.1 hq1
    exact (lt_max_of_lt_right (by linarith)).ne'
  exact lt_of_lt_of_le (IsOpen.measure_pos volume (isOpen_ball.inter isOpen_ball)
    ⟨y, mem_ball_self hρ, hy⟩) (measure_mono hsub)

/-- Strict inequality near a point: if `u y < h y + M`, with `h` continuous at `y` and `V` a
neighbourhood of `y`, then `u < h + M - δ` on a disc `ball y ρ`. -/
theorem IsSubharmonicOn.exists_ball_lt {u : ℂ → EReal} {V : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) {y : ℂ} (hyV : V ∈ 𝓝 y) (hh : ContinuousAt h y) {M : ℝ}
    (hy : u y < ((h y + M : ℝ) : EReal)) :
    ∃ δ > 0, ∃ ρ > 0, ∀ q ∈ ball y ρ, u q < ((h q + M - δ : ℝ) : EReal) := by
  obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hy
  rw [EReal.coe_lt_coe_iff] at hc2
  set a := h y + M - c
  have ha0 : 0 < a := by linarith
  refine ⟨a / 3, div_pos ha0 (by norm_num), ?_⟩
  have h1 : ∀ᶠ q in 𝓝 y, u q < ((c + a / 3 : ℝ) : EReal) := by
    have := hu.1 y (mem_of_mem_nhds hyV) ((c + a / 3 : ℝ) : EReal)
      (hc1.trans (EReal.coe_lt_coe_iff.2 (by linarith)))
    rwa [nhdsWithin_eq_nhds.2 hyV] at this
  have h2 : ∀ᶠ q in 𝓝 y, h y - a / 3 < h q := hh.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨ρ, hρ, fun q hq => ?_⟩
  obtain ⟨hq1, hq2⟩ := hball q hq
  exact hq1.trans_le (EReal.coe_le_coe_iff.2 (by linarith))

/-- The mean of the test function `-M - h + δ χ` of the local step, for `h` harmonic near the
closed disc (mean value property) and `χ` continuous. -/
theorem setAverage_ball_test_eq {h : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : HarmonicOnNhd h (closedBall z r)) {χ : ℂ → ℝ} (hχ : Continuous χ) (M δ : ℝ) :
    ⨍ q in ball z r, (-M - h q + δ * χ q) = -M - h z + δ * ⨍ q in ball z r, χ q := by
  have hint : ∀ {f : ℂ → ℝ}, ContinuousOn f (closedBall z r) → IntegrableOn f (ball z r) :=
    fun hf => (hf.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hI1 : IntegrableOn h (ball z r) := hint hh.continuousOn
  have hI2 : IntegrableOn χ (ball z r) := hint hχ.continuousOn
  have hI0 : IntegrableOn (fun _ : ℂ => -M) (ball z r) := integrableOn_const measure_ball_lt_top.ne
  have hpos : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  have hmean := InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq (μ := volume) hh hr
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hpos.ne'] at hmean
  have e1 : ∫ q in ball z r, (-M - h q + δ * χ q) =
      (∫ q in ball z r, (-M - h q)) + ∫ q in ball z r, δ * χ q :=
    integral_add (hI0.sub hI1) (hI2.const_mul δ)
  have e2 : ∫ q in ball z r, (-M - h q) = (∫ _q in ball z r, -M) - ∫ q in ball z r, h q :=
    integral_sub hI0 hI1
  rw [setAverage_eq, setAverage_eq, e1, e2, setIntegral_const, integral_const_mul, hmean]
  simp only [smul_eq_mul]
  field_simp

/-- **Local step of the maximum principle.** If `u` is subharmonic, `h` harmonic near the closed
disc `closedBall z r ⊆ V`, `u ≤ h + M` on the disc and `u z = h z + M`, then `u = h + M` on the
open disc. -/
theorem IsSubharmonicOn.eqOn_ball_of_le {u : ℂ → EReal} {V : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) {z : ℂ} {r M : ℝ} (hr : 0 < r) (hzr : closedBall z r ⊆ V)
    (hh : HarmonicOnNhd h (closedBall z r))
    (hle : ∀ y ∈ closedBall z r, u y ≤ ((h y + M : ℝ) : EReal))
    (hz : u z = ((h z + M : ℝ) : EReal)) :
    ∀ y ∈ ball z r, u y = ((h y + M : ℝ) : EReal) := by
  intro y hy
  by_contra hne
  have hlt : u y < ((h y + M : ℝ) : EReal) :=
    lt_of_le_of_ne (hle y (ball_subset_closedBall hy)) hne
  have hyV : V ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hy) (ball_subset_closedBall.trans hzr)
  have hhy : ContinuousAt h y := (hh y (ball_subset_closedBall hy)).1.continuousAt
  obtain ⟨δ, hδ, ρ, hρ, hq⟩ := hu.exists_ball_lt hyV hhy hlt
  set χ : ℂ → ℝ := fun q => max 0 (1 - dist q y / ρ)
  have hχc : Continuous χ :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.dist continuous_const).div_const ρ))
  have hχ1 : ∀ q, χ q ≤ 1 := fun q =>
    max_le zero_le_one (by have : 0 ≤ dist q y / ρ := div_nonneg dist_nonneg hρ.le; linarith)
  have hmin : ∀ q ∈ closedBall z r, u q ≤ ((h q + M - δ * χ q : ℝ) : EReal) := by
    intro q hqD
    by_cases hqb : q ∈ ball y ρ
    · refine (hq q hqb).le.trans (EReal.coe_le_coe_iff.2 ?_)
      nlinarith [hχ1 q]
    · have h0 : χ q = 0 := by
        have : 1 - dist q y / ρ ≤ 0 := by
          rw [sub_nonpos, one_le_div hρ]; exact not_lt.1 (mem_ball.not.1 hqb)
        exact max_eq_left this
      rw [h0, mul_zero, sub_zero]; exact hle q hqD
  have hcc : ContinuousOn (fun q => -M - h q + δ * χ q) (closedBall z r) :=
    (continuousOn_const.sub hh.continuousOn).add (continuousOn_const.mul hχc.continuousOn)
  have h1 := hcc.ballMean_coe_eq_setAverage (μ := volume)
  have h2 : TauCeti.ballMean (fun q => ((-M - h q + δ * χ q : ℝ) : EReal)) z r ≤
      TauCeti.ballMean (fun q => -u q) z r :=
    TauCeti.ballMean_mono fun q hqD => by
      rw [EReal.le_neg, ← EReal.coe_neg]
      convert hmin q hqD using 2; ring
  have h3 := (isSubharmonicOn_iff_isSuperharmonicOn.1 hu).ballMean_le hr hzr
  rw [h1] at h2
  have h4 := h2.trans h3
  rw [hz, ← EReal.coe_neg, EReal.coe_le_coe_iff,
    setAverage_ball_test_eq hr hh hχc M δ] at h4
  have h5 := setAverage_ball_tent_pos hy hρ
  nlinarith

/-- If `u > h` somewhere on the compact set `K`, then `u - h` attains a positive finite maximum
`M` on `K`. -/
theorem IsSubharmonicOn.exists_le_add_eq {u : ℂ → EReal} {V K : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hK : IsCompact K) (hKV : K ⊆ V) (hh : ContinuousOn h K)
    {x : ℂ} (hx : x ∈ K) (hux : (h x : EReal) < u x) :
    ∃ M : ℝ, 0 < M ∧ (∀ q ∈ K, u q ≤ ((h q + M : ℝ) : EReal)) ∧
      ∃ z₀ ∈ K, u z₀ = ((h z₀ + M : ℝ) : EReal) := by
  set w : ℂ → EReal := fun q => u q + ((-h q : ℝ) : EReal) with hw
  have hwu : UpperSemicontinuousOn w K :=
    upperSemicontinuousOn_add_coe (hu.upperSemicontinuousOn.mono hKV) hh.neg
  obtain ⟨z₀, hz₀, hmax⟩ := hwu.exists_isMaxOn ⟨x, hx⟩ hK
  have hfin : ∀ q ∈ K, u q ≠ ⊥ → u q = ((u q).toReal : EReal) := fun q hq hb =>
    (EReal.coe_toReal (hu.ne_top (hKV hq)) hb).symm
  have hxb : u x ≠ ⊥ := ne_bot_of_gt hux
  have hwx : (0 : EReal) < w x := by
    rw [hw]; dsimp only
    rw [hfin x hx hxb, ← EReal.coe_add, EReal.coe_pos]
    rw [hfin x hx hxb, EReal.coe_lt_coe_iff] at hux; linarith
  have hwz : w x ≤ w z₀ := hmax hx
  have hz₀b : u z₀ ≠ ⊥ := by
    intro hb; rw [hw] at hwz; simp only [hb, EReal.bot_add] at hwz
    exact absurd (hwx.trans_le hwz) (not_lt.2 bot_le)
  set t := (u z₀).toReal
  have hu₀ : u z₀ = (t : EReal) := hfin z₀ hz₀ hz₀b
  have hwz₀ : w z₀ = ((t - h z₀ : ℝ) : EReal) := by
    rw [hw]; dsimp only; rw [hu₀, ← EReal.coe_add]; congr 1
  refine ⟨t - h z₀, ?_, fun q hq => ?_, z₀, hz₀, by rw [hu₀]; congr 1; ring⟩
  · rw [hwz₀] at hwz
    exact EReal.coe_pos.1 (hwx.trans_le hwz)
  · have hq' : w q ≤ w z₀ := hmax hq
    rw [hwz₀, hw] at hq'
    have := (add_coe_le_coe_iff).1 hq'
    convert this using 2; ring

/-- The set where `u - h` attains its maximum `M` over the closed set `K` is closed. -/
theorem IsSubharmonicOn.isClosed_setOf_eq {u : ℂ → EReal} {V K : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hK : IsClosed K) (hKV : K ⊆ V) (hh : ContinuousOn h K) (M : ℝ)
    (hle : ∀ q ∈ K, u q ≤ ((h q + M : ℝ) : EReal)) :
    IsClosed {q | q ∈ K ∧ u q = ((h q + M : ℝ) : EReal)} := by
  set w : ℂ → EReal := fun q => u q + ((-h q : ℝ) : EReal) with hw
  have hwu : UpperSemicontinuousOn w K :=
    upperSemicontinuousOn_add_coe (hu.upperSemicontinuousOn.mono hKV) hh.neg
  have hiff : ∀ q ∈ K, w q = (M : EReal) ↔ u q = ((h q + M : ℝ) : EReal) := fun q hq => by
    rw [hw]; dsimp only
    rw [add_coe_eq_coe_iff (hu.ne_top (hKV hq))]
    constructor <;> intro e <;> rw [e] <;> congr 1 <;> ring
  set A := {q | q ∈ K ∧ u q = ((h q + M : ℝ) : EReal)}
  rw [← closure_subset_iff_isClosed]
  intro q hq
  have hqK : q ∈ K := closure_minimal (show A ⊆ K from fun _ hp => hp.1) hK hq
  refine ⟨hqK, ?_⟩
  by_contra hne
  have hwle : w q ≤ (M : EReal) := by
    rw [hw]; dsimp only; rw [add_coe_le_coe_iff]
    convert hle q hqK using 2; ring
  have hwq : w q < (M : EReal) := lt_of_le_of_ne hwle fun e => hne ((hiff q hqK).1 e)
  have hev : ∀ᶠ q' in 𝓝[K] q, w q' < (M : EReal) := hwu q hqK M hwq
  have hfreq : ∃ᶠ q' in 𝓝[K] q, q' ∈ A := by
    rw [frequently_nhdsWithin_iff]
    exact (mem_closure_iff_frequently.1 hq).mono fun p hp => ⟨hp, hp.1⟩
  obtain ⟨p, hpA, hpw⟩ := (hfreq.and_eventually hev).exists
  exact hpw.ne ((hiff p hpA.1).2 hpA.2)

/-- **Comparison principle** (maximum principle for `u - h`).  Let `Ω` be a bounded open set,
`u` subharmonic on a set `V ⊇ closure Ω` and `h` harmonic on a neighbourhood of `closure Ω`.  If
`u ≤ h` on `frontier Ω`, then `u ≤ h` on `Ω`.  (Since `u` is upper semicontinuous on
`closure Ω ⊆ V`, a pointwise boundary inequality suffices; the lemma does not cover a `u` that is
subharmonic only in `Ω`.) -/
theorem IsSubharmonicOn.le_of_le_frontier {u : ℂ → EReal} {V Ω : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩV : closure Ω ⊆ V) (hh : HarmonicOnNhd h (closure Ω))
    (hle : ∀ z ∈ frontier Ω, u z ≤ (h z : EReal)) :
    ∀ z ∈ Ω, u z ≤ (h z : EReal) := by
  intro x hx
  by_contra hcon
  rw [not_le] at hcon
  set K := closure Ω
  have hK : IsCompact K := hΩb.isCompact_closure
  have hhc : ContinuousOn h K := fun q hq => (hh q hq).1.continuousAt.continuousWithinAt
  obtain ⟨M, hM, hleM, z₀, hz₀K, hz₀⟩ :=
    hu.exists_le_add_eq hK hΩV hhc (subset_closure hx) hcon
  set A := {q | q ∈ K ∧ u q = ((h q + M : ℝ) : EReal)}
  have hAc : IsClosed A := hu.isClosed_setOf_eq isClosed_closure hΩV hhc M hleM
  have hAK : IsCompact A := hK.of_isClosed_subset hAc fun q hq => hq.1
  have hAΩ : A ⊆ Ω := by
    intro q ⟨hqK, hq⟩
    by_contra hqΩ
    have hfr : q ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hqK, hqΩ⟩
    have h1 := hle q hfr
    rw [hq, EReal.coe_le_coe_iff] at h1
    linarith
  obtain ⟨z, hzA, hzmax⟩ := hAK.exists_isMaxOn ⟨z₀, hz₀K, hz₀⟩
    (continuous_id.dist continuous_const).continuousOn (f := fun q => dist q z₀)
  have hzΩ : z ∈ Ω := hAΩ hzA
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hzΩ)
  have hball : ∀ y ∈ ball z r, y ∈ A := fun y hy =>
    ⟨subset_closure (hrΩ (ball_subset_closedBall hy)),
      hu.eqOn_ball_of_le hr (hrΩ.trans (subset_closure.trans hΩV))
        (hh.mono (hrΩ.trans subset_closure))
        (fun y hy => hleM y (subset_closure (hrΩ hy))) hzA.2 y hy⟩
  set d := dist z z₀
  have hfr : z ∈ frontier (closedBall z₀ d)ᶜ := by
    rw [frontier_compl, frontier_closedBall']; exact mem_sphere.2 rfl
  obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hfr) r hr
  have hyA := hball y (by rw [mem_ball, dist_comm]; exact hyz)
  have := hzmax hyA
  simp only [mem_compl_iff, mem_closedBall, not_le] at hy
  exact absurd this (not_le.2 hy)

/-! ## Radial examples -/

/-- `log |z|²` is harmonic on `ℂ \ {0}`. -/
theorem harmonicOnNhd_log_normSq : HarmonicOnNhd (fun z : ℂ => Real.log (‖z‖ ^ 2)) {0}ᶜ := by
  intro z hz
  have h : (fun w : ℂ => Real.log (‖w‖ ^ 2)) = (2 : ℝ) • fun w : ℂ => Real.log ‖id w‖ := by
    funext w
    simp [Real.log_pow]
  rw [h]
  exact (analyticAt_id.harmonicAt_log_norm hz).const_smul

/-- `c log |z|² + d` is harmonic on `ℂ \ {0}`. -/
theorem harmonicOnNhd_log_normSq_affine (c d : ℝ) :
    HarmonicOnNhd (fun w : ℂ => c * Real.log (‖w‖ ^ 2) + d) {0}ᶜ := by
  intro w hw
  have h1 := (harmonicOnNhd_log_normSq w hw).const_smul (c := c)
  have h2 := h1.add (harmonicAt_const (x := w) (c := d))
  convert h2 using 1

/-- `Δ (a log(|z|² + δ) + b) = 4 a δ / (|z|² + δ)²` (Mathlib's Laplacian; `δ > 0`). -/
theorem laplacian_log_normSq_add (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Δ (fun w : ℂ => a * Real.log (‖w‖ ^ 2 + δ) + b) z = 4 * a * δ / (‖z‖ ^ 2 + δ) ^ 2 := by
  set ρ : ℝ → ℝ := fun t => a * Real.log (t + δ) + b with hρ
  have ht0 : 0 < ‖z‖ ^ 2 + δ := by positivity
  have hderiv : ∀ t, 0 < t + δ → HasDerivAt ρ (a * (t + δ)⁻¹) t := by
    intro t ht
    have := (((hasDerivAt_id t).add_const δ).log ht.ne').const_mul a |>.add_const b
    simpa [hρ, div_eq_mul_inv] using this
  have hd : deriv ρ =ᶠ[𝓝 (‖z‖ ^ 2)] fun t => a * (t + δ)⁻¹ := by
    have : ∀ᶠ t in 𝓝 (‖z‖ ^ 2), 0 < t + δ :=
      (continuous_id.add continuous_const).continuousAt.eventually (lt_mem_nhds ht0)
    filter_upwards [this] with t ht
    exact (hderiv t ht).deriv
  have hdd : deriv (deriv ρ) (‖z‖ ^ 2) = -a / (‖z‖ ^ 2 + δ) ^ 2 := by
    rw [hd.deriv_eq]
    have h2 : HasDerivAt (fun t => a * (t + δ)⁻¹) (a * (-1 / (‖z‖ ^ 2 + δ) ^ 2)) (‖z‖ ^ 2) := by
      have := (((hasDerivAt_id (‖z‖ ^ 2)).add_const δ).inv ht0.ne').const_mul a
      simpa using this
    rw [h2.deriv]; ring
  have hcd : ContDiffAt ℝ 2 ρ (‖z‖ ^ 2) := by
    have : ContDiffAt ℝ 2 (fun t => t + δ) (‖z‖ ^ 2) := contDiffAt_id.add contDiffAt_const
    exact (contDiffAt_const.mul (this.log ht0.ne')).add contDiffAt_const
  have := hcd.laplacian_comp_norm_sq
  rw [show (fun w : ℂ => a * Real.log (‖w‖ ^ 2 + δ) + b) = fun y => ρ (‖y‖ ^ 2) from rfl, this,
    hdd, (hderiv _ ht0).deriv, Complex.finrank_real_complex]
  field_simp
  ring

/-- `a log(|z|² + δ) + b` is subharmonic on `ℂ` for `a ≥ 0`, `δ > 0`. -/
theorem isSubharmonicOn_log_normSq_add {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsSubharmonicOn (fun z => ((a * Real.log (‖z‖ ^ 2 + δ) + b : ℝ) : EReal)) univ := by
  have hcd : ContDiff ℝ 2 fun z : ℂ => a * Real.log (‖z‖ ^ 2 + δ) + b :=
    (contDiff_const.mul (((contDiff_norm_sq ℝ).add contDiff_const).log
      (fun w => by positivity))).add contDiff_const
  exact isSubharmonicOn_of_contDiffOn hcd.contDiffOn fun z _ => by
    rw [laplacian_log_normSq_add a b hδ z]; positivity

/-- `a log(t + δ) - a log(ρ + δ) ≤ a log⁺(t/ρ)` for `t ≥ 0`, `a ≥ 0`, `ρ, δ > 0`. -/
theorem log_add_sub_log_add_le_posLog {a t ρ δ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (hδ : 0 < δ) :
    a * Real.log (t + δ) - a * Real.log (ρ + δ) ≤ a * Real.posLog (t / ρ) := by
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rcases le_or_gt t ρ with h | h
  · have := Real.log_le_log (by positivity) (add_le_add_left h δ)
    have := Real.posLog_nonneg (x := t / ρ)
    linarith
  · have h1 : Real.log (t + δ) - Real.log (ρ + δ) = Real.log ((t + δ) / (ρ + δ)) :=
      (Real.log_div (by positivity) (by positivity)).symm
    rw [h1, Real.posLog_apply]
    refine le_max_of_le_right (Real.log_le_log (by positivity) ?_)
    rw [div_le_div_iff₀ (by positivity) hρ]
    nlinarith

/-- `a log(t + δ) - a log(ρ + δ) → a log(t/ρ)` as `δ → 0⁺`: some `δ > 0` beats any `b` below
the limit. -/
theorem exists_lt_log_add_sub_log_add {a t ρ b : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hb : b < a * Real.log (t / ρ)) :
    ∃ δ > 0, b < a * Real.log (t + δ) - a * Real.log (ρ + δ) := by
  have hcont : ContinuousAt (fun δ : ℝ => a * Real.log (t + δ) - a * Real.log (ρ + δ)) 0 :=
    (continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).log (by simpa using ht.ne'))).sub
      (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).log (by simpa using hρ.ne')))
  have hlim : b < a * Real.log (t + 0) - a * Real.log (ρ + 0) := by
    rw [add_zero, add_zero, ← mul_sub, ← Real.log_div ht.ne' hρ.ne']; exact hb
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), b < a * Real.log (t + δ) - a * Real.log (ρ + δ) :=
    hcont.eventually (lt_mem_nhds hlim)
  obtain ⟨δ, hδ1, hδ2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨δ, hδ2, hδ1⟩

/-- `a log⁺(|z|²/ρ)` is subharmonic on `ℂ` for `a ≥ 0`, `ρ > 0`: it is the supremum of the
smooth subharmonic functions `a log(|z|² + δ) - a log(ρ + δ)` and `0`. -/
theorem isSubharmonicOn_posLog {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) :
    IsSubharmonicOn (fun z => ((a * Real.posLog (‖z‖ ^ 2 / ρ) : ℝ) : EReal)) univ := by
  have hcont : Continuous fun z : ℂ => a * Real.posLog (‖z‖ ^ 2 / ρ) :=
    continuous_const.mul (Real.continuous_posLog.comp ((continuous_norm.pow 2).div_const ρ))
  refine isSubharmonicOn_of_forall_lt
    ((continuous_coe_real_ereal.comp hcont).upperSemicontinuous.upperSemicontinuousOn _)
    (fun _ _ => EReal.coe_ne_top _)
    (fun x _ => ⟨x, mem_connectedComponentIn (mem_univ x), EReal.coe_ne_bot _⟩) ?_
  intro x _ b hb
  rw [EReal.coe_lt_coe_iff] at hb
  by_cases h0 : a * Real.posLog (‖x‖ ^ 2 / ρ) = 0
  · refine ⟨fun z => ((0 * Real.log (‖z‖ ^ 2 + 1) + 0 : ℝ) : EReal),
      isSubharmonicOn_log_normSq_add le_rfl 0 one_pos, fun y _ => ?_, ?_⟩
    · exact EReal.coe_le_coe_iff.2 (by simpa using mul_nonneg ha Real.posLog_nonneg)
    · rw [h0] at hb; exact EReal.coe_lt_coe_iff.2 (by simpa using hb)
  · have ha0 : 0 < a := lt_of_le_of_ne ha (fun e => h0 (by rw [← e, zero_mul]))
    have hx1 : 1 < ‖x‖ ^ 2 / ρ := by
      by_contra hcon
      exact h0 (by rw [(Real.posLog_eq_zero_iff _).2 (by
        rw [abs_of_nonneg (by positivity)]; exact not_lt.1 hcon), mul_zero])
    have hxpos : 0 < ‖x‖ ^ 2 := by
      by_contra hcon
      have : ‖x‖ ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
      rw [this, zero_div] at hx1; linarith
    rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hx1.le)] at hb
    obtain ⟨δ, hδ, hbδ⟩ := exists_lt_log_add_sub_log_add (a := a) hxpos hρ hb
    refine ⟨fun z => ((a * Real.log (‖z‖ ^ 2 + δ) + -(a * Real.log (ρ + δ)) : ℝ) : EReal),
      isSubharmonicOn_log_normSq_add ha _ hδ, fun y _ => ?_, ?_⟩
    · have := log_add_sub_log_add_le_posLog ha (sq_nonneg ‖y‖) hρ hδ
      exact EReal.coe_le_coe_iff.2 (by linarith)
    · exact EReal.coe_lt_coe_iff.2 (by linarith)

end CS
