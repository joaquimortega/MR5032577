/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Curve
import CountingStatistics.Ginibre

/-!
# The geometric hypotheses for the dilated Ginibre ensembles (non-vacuity check)

`blueprint/M12_EdgeTheorem.md` §9. For `Q_R(z) = |z|²/R²` the droplet is `D̄(0, R)`, the outward
normal is `ν(z) = z/R`, the arc-length parametrisation is `γ(s) = R e^{is/R}` (length `2πR`), the
exterior conformal map is `φ(z) = z/R`, with boundary angle `τ(s) = s/R`. The geometric hypotheses
(iv) of the corrected Theorem 1.2 hold (`edgeGeometry_disc`, `isBoundaryAngle_disc`); this checks
the sign conventions (orientation, outward normal, side of `S`). The analytic hypotheses (i)–(iii)
are discussed in the blueprint (they are not formalized here; `GinibreEdge.lean` proves the
conclusion for this family directly).
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-- The Laplacian of the dilated Ginibre potential: `ΔQ_R = 1/R²` (also for `R = 0`, where both
sides are `0`). -/
theorem qLap_ginibre_dilate (R : ℝ) (z : ℂ) :
    qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z = 1 / R ^ 2 := by
  have h : (fun z : ℂ => ‖z‖ ^ 2 / R ^ 2) = ((R ^ 2)⁻¹ : ℝ) • ginibreQ := by
    funext z; simp [ginibreQ, div_eq_inv_mul]
  have h1 := qLap_ginibreQ z
  unfold qLap at h1 ⊢
  have hc : ContDiffAt ℝ 2 ginibreQ z := (contDiff_norm_sq ℝ).contDiffAt
  rw [h, InnerProductSpace.laplacian_smul _ hc]
  simp only [smul_eq_mul]
  rw [mul_div_assoc, h1]
  ring

/-- The derivative of `γ(s) = R e^{is/R}`. -/
theorem hasDerivAt_disc {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I))
      (I * cexp (((s / R : ℝ) : ℂ) * I)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((s / R : ℝ) : ℂ)) (((1 / R : ℝ)) : ℂ) s :=
    ((hasDerivAt_id s).div_const R).ofReal_comp
  have h2 := ((h1.mul_const I).cexp).const_mul (R : ℂ)
  convert h2 using 1
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  push_cast
  field_simp

theorem deriv_disc {R : ℝ} (hR : 0 < R) (s : ℝ) :
    deriv (fun s : ℝ => (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I)) s =
      I * cexp (((s / R : ℝ) : ℂ) * I) := (hasDerivAt_disc hR s).deriv

theorem norm_disc {R : ℝ} (hR : 0 < R) (s : ℝ) :
    ‖(R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I)‖ = R := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, mul_one]

theorem injOn_disc {R : ℝ} (hR : 0 < R) :
    InjOn (fun s : ℝ => (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I)) (Ico 0 (2 * π * R)) := by
  intro s hs s' hs' heq
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 : cexp (((s / R : ℝ) : ℂ) * I) = cexp (((s' / R : ℝ) : ℂ) * I) :=
    mul_left_cancel₀ hR' heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hk' : s / R = s' / R + k * (2 * π) := by
    simpa using congrArg Complex.im hk
  have h2 : s = s' + 2 * π * R * k := by
    field_simp at hk'
    nlinarith [hk']
  have hπ := Real.pi_pos
  have hk0 : k = 0 := by
    have a1 : (k : ℝ) < 1 := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [hs.2, hs'.1, mul_pos (mul_pos two_pos hπ) hR]
    have a2 : (-1 : ℝ) < k := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [hs.1, hs'.2, mul_pos (mul_pos two_pos hπ) hR]
    have a3 : k < 1 := by exact_mod_cast a1
    have a4 : -1 < k := by exact_mod_cast a2
    omega
  rw [h2, hk0]; simp

/-- (iv) for `Q_R = |z|²/R²`: `S = D̄(0, R)`, `ν(z) = z/R`, `γ(s) = R e^{is/R}`, `L = 2πR`. -/
theorem edgeGeometry_disc {R : ℝ} (hR : 0 < R) :
    EdgeGeometry (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R)
      (fun s => (R : ℂ) * cexp ((s / R : ℝ) * I)) (2 * π * R) := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnormal : ∀ s : ℝ, (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I) / R =
      cexp (((s / R : ℝ) : ℂ) * I) := fun s => by
    field_simp
  have hqL : ∀ z : ℂ, qLap (fun z : ℂ => ‖z‖ ^ 2 / R ^ 2) z = 1 / R ^ 2 :=
    qLap_ginibre_dilate R
  refine ⟨⟨by positivity, ?_, injOn_disc hR, ?_, ?_, ?_, ?_, ?_⟩, isClosed_closedBall, ?_, ?_⟩
  · intro s
    change (R : ℂ) * cexp (((s + 2 * π * R) / R : ℝ) * I) = (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I)
    rw [show ((s + 2 * π * R) / R : ℝ) = s / R + 2 * π by field_simp]
    push_cast
    rw [add_mul, Complex.exp_add, show (2 * (π : ℂ) * I) = 2 * π * I from rfl,
      Complex.exp_two_pi_mul_I, mul_one]
  · exact (contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const R)).mul contDiff_const)))
  · intro s
    rw [deriv_disc hR, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [frontier_closedBall 0 hR.ne']
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      exact norm_disc hR s
    · intro hz
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨R * Complex.arg z, ?_⟩
      change (R : ℂ) * cexp (((R * Complex.arg z / R : ℝ) : ℂ) * I) = z
      rw [mul_div_cancel_left₀ _ hR.ne']
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz] at this
      exact this
  · intro s
    show (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I) / R = -I * _
    rw [hnormal, deriv_disc hR]
    linear_combination (cexp (((s / R : ℝ) : ℂ) * I)) * Complex.I_mul_I
  · refine ⟨R, hR, fun s ρ hρ => ?_⟩
    have hρ' := abs_lt.1 hρ
    change (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I) +
      (ρ : ℂ) * ((R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I) / R) ∈ closedBall (0 : ℂ) R ↔ ρ ≤ 0
    rw [hnormal, mem_closedBall_zero_iff,
      show (R : ℂ) * cexp (((s / R : ℝ) : ℂ) * I) + (ρ : ℂ) * cexp (((s / R : ℝ) : ℂ) * I) =
        ((R + ρ : ℝ) : ℂ) * cexp (((s / R : ℝ) : ℂ) * I) by push_cast; ring,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    constructor <;> intro h <;> linarith
  · have : qLap (fun z : ℂ => ‖z‖ ^ 2 / R ^ 2) = fun _ => 1 / R ^ 2 := funext hqL
    rw [this]; exact continuousOn_const
  · intro z _
    rw [hqL]; positivity

/-- The boundary angle of `φ(z) = z/R` along `γ(s) = R e^{is/R}` is `τ(s) = s/R`. -/
theorem isBoundaryAngle_disc {R : ℝ} (hR : 0 < R) :
    IsBoundaryAngle (fun z => z / R) (fun s => (R : ℂ) * cexp ((s / R : ℝ) * I)) (2 * π * R)
      (fun s => s / R) := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_id.div_const R
  · intro s
    rw [deriv_div_const, deriv_id'']
    positivity
  · intro s
    field_simp
  · intro s
    rw [mul_div_cancel_left₀ _ hR']
  · intro s
    exact differentiableAt_id.div_const _

end CS
