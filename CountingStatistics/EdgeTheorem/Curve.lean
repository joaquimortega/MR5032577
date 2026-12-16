/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Defs
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed

/-!
# The boundary curve and the boundary angle (Theorem 1.2, corrected)

Consequences of `IsEdgeParam`, `EdgeGeometry` and `IsBoundaryAngle`
(`blueprint/M12_EdgeTheorem.md` §2):

* the arc-length parametrisation `γ` is `1`-Lipschitz, `γ'` is `K`-Lipschitz (`K` a bound for the
  curvature), `γ s = γ s' ↔ s' ∈ s + Lℤ`, and the chord-arc bound `c |s - s'| ≤ |γ s - γ s'|`
  for `|s - s'| ≤ L/2`;
* `∫_{∂S} f dℋ¹ = ∫_0^L f(γ s) ds` (Tau Ceti's area formula for unit-speed curves);
* periodic functions: shifting the window of integration, uniform continuity;
* `ΔQ ∘ γ` is continuous, periodic, and bounded between positive constants;
* the boundary angle `τ` of the conformal map: `|φ'(γ s)| = τ'(s)`,
  `log(φ(γ s) conj φ(γ s')) = i(τ s - τ s')`, and the lower bound
  `|e^{i(τ s - τ s')} - 1| ≥ (2/π) min(|τ s - τ s'|, m L/2)` on `|s - s'| ≤ L/2`.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## Periodic functions on `ℝ` -/

/-- Shifting the window of integration of a periodic function. -/
theorem lintegral_Ioc_eq_of_periodic {F : ℝ → ℝ≥0∞} {L : ℝ} (hL : 0 < L) (hF : Periodic F L)
    (a b : ℝ) : ∫⁻ x in Ioc a (a + L), F x = ∫⁻ x in Ioc b (b + L), F x := by
  sorry

/-- A continuous periodic function is uniformly continuous. -/
theorem Periodic.exists_abs_sub_lt {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Periodic f L)
    (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s s' : ℝ, |s - s'| < η → |f s - f s'| < ε := by
  sorry

/-- A continuous periodic function attains its bounds. -/
theorem Periodic.exists_bounds {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Periodic f L)
    (hc : Continuous f) : ∃ s₀ s₁ : ℝ, ∀ s, f s₀ ≤ f s ∧ f s ≤ f s₁ := by
  sorry

/-! ## The arc-length parametrisation -/

namespace IsEdgeParam

variable {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

theorem differentiable (hγ : IsEdgeParam S ν γ L) : Differentiable ℝ γ :=
  hγ.contDiff.differentiable (by norm_num)

/-- `γ` is `1`-Lipschitz (unit speed). -/
theorem lipschitzWith (hγ : IsEdgeParam S ν γ L) : LipschitzWith 1 γ :=
  lipschitzWith_of_nnNorm_deriv_le hγ.differentiable fun s => by
    rw [← NNReal.coe_le_coe]; simp [hγ.norm_deriv]

theorem norm_sub_le (hγ : IsEdgeParam S ν γ L) (s s' : ℝ) : ‖γ s - γ s'‖ ≤ |s - s'| := by
  simpa [Real.dist_eq, dist_eq_norm] using hγ.lipschitzWith.dist_le_mul s s'

theorem contDiff_deriv (hγ : IsEdgeParam S ν γ L) : ContDiff ℝ 1 (deriv γ) := by
  sorry

theorem periodic_deriv (hγ : IsEdgeParam S ν γ L) : Periodic (deriv γ) L := by
  sorry

theorem norm_normal (hγ : IsEdgeParam S ν γ L) (s : ℝ) : ‖ν (γ s)‖ = 1 := by
  rw [hγ.normal_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, hγ.norm_deriv]

/-- A bound `K` for `|γ''|` (the curvature), and the resulting Lipschitz bound for `γ'`. -/
theorem exists_deriv2_bound (hγ : IsEdgeParam S ν γ L) :
    ∃ K : ℝ, 0 < K ∧ (∀ s, ‖deriv (deriv γ) s‖ ≤ K) ∧
      ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'| := by
  sorry

/-- Second-order Taylor bound: `|γ(s') - γ(s) - (s' - s) γ'(s)| ≤ K (s' - s)²`. -/
theorem norm_sub_sub_le (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) (s s' : ℝ) :
    ‖γ s' - γ s - ((s' - s : ℝ) : ℂ) * deriv γ s‖ ≤ K * (s' - s) ^ 2 := by
  sorry

/-- Every real number is congruent modulo `L` to a point of `[0, L)`. -/
theorem exists_mem_Ico (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    ∃ s₀ ∈ Ico 0 L, ∃ k : ℤ, s = s₀ + k * L := by
  sorry

/-- The parametrisation is injective modulo `L`. -/
theorem eq_iff (hγ : IsEdgeParam S ν γ L) {s s' : ℝ} :
    γ s = γ s' ↔ ∃ k : ℤ, s' = s + k * L := by
  sorry

theorem image_Ico (hγ : IsEdgeParam S ν γ L) : γ '' Ico 0 L = frontier S := by
  sorry

theorem image_Icc (hγ : IsEdgeParam S ν γ L) : γ '' Icc 0 L = frontier S := by
  sorry

theorem isCompact_frontier (hγ : IsEdgeParam S ν γ L) : IsCompact (frontier S) := by
  rw [← hγ.image_Icc]
  exact isCompact_Icc.image hγ.differentiable.continuous

/-- Chord-arc bound: `c |s - s'| ≤ |γ s - γ s'|` for `|s - s'| ≤ L/2`. -/
theorem exists_chord_ge (hγ : IsEdgeParam S ν γ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ s s' : ℝ, |s - s'| ≤ L / 2 → c * |s - s'| ≤ ‖γ s - γ s'‖ := by
  sorry

/-- `γ` has unit speed on `[0, L]` (in the sense of the variation). -/
theorem hasUnitSpeedOn (hγ : IsEdgeParam S ν γ L) : HasUnitSpeedOn γ (Icc 0 L) := by
  have hlipOn : LipschitzOnWith 1 γ (uIcc 0 L) := hγ.lipschitzWith.lipschitzOnWith
  have hAC := hlipOn.absolutelyContinuousOnInterval
  have hmd := hAC.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv
  have h1 : TauCeti.metricDerivative γ =ᵐ[volume.restrict (uIcc 0 L)]
      fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞) := by
    refine (ae_restrict_iff' measurableSet_uIcc).2 ?_
    filter_upwards [hmd] with t ht hmem
    rw [ht hmem, ← ofReal_norm, hγ.norm_deriv]; simp
  have h :=
    (TauCeti.hasConstantSpeedOnWith_iff_absolutelyContinuousOnInterval_metricDerivative_eq).2
      ⟨hAC, h1⟩
  rwa [uIcc_of_le hγ.length_pos.le] at h

/-- `∫_{∂S} f dℋ¹ = ∫_0^L f(γ s) ds` (area formula for the unit-speed curve `γ`, Tau Ceti). -/
theorem lintegral_frontier (hγ : IsEdgeParam S ν γ L) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in frontier S, f z ∂μH[1] = ∫⁻ s in Ico 0 L, f (γ s) := by
  have hinj : InjOn γ (Ioo 0 L) := hγ.injOn.mono Ioo_subset_Ico_self
  rw [← hγ.image_Icc, ← Measure.euclideanHausdorffMeasure_one,
    hγ.hasUnitSpeedOn.setLIntegral_euclideanHausdorffMeasure_image_eq hinj f,
    Measure.restrict_congr_set Ico_ae_eq_Icc]

end IsEdgeParam

/-! ## The Laplacian along the boundary -/

namespace EdgeGeometry

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

theorem continuous_qLap (hS : EdgeGeometry Q S ν γ L) : Continuous fun s => qLap Q (γ s) := by
  sorry

theorem periodic_qLap (hS : EdgeGeometry Q S ν γ L) : Periodic (fun s => qLap Q (γ s)) L :=
  fun s => by simp only [hS.periodic s]

/-- `0 < a₀ ≤ ΔQ(γ s) ≤ a₁`. -/
theorem exists_qLap_bounds (hS : EdgeGeometry Q S ν γ L) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁ := by
  sorry

end EdgeGeometry

/-! ## The boundary angle of the conformal map -/

namespace IsBoundaryAngle

variable {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}

theorem continuous_deriv (hφ : IsBoundaryAngle φ γ L τ) : Continuous (deriv τ) :=
  hφ.contDiff.continuous_deriv le_rfl

theorem strictMono (hφ : IsBoundaryAngle φ γ L τ) : StrictMono τ := by
  sorry

/-- The period is positive (`τ` increases by `2π` over a period). -/
theorem length_pos (hφ : IsBoundaryAngle φ γ L τ) : 0 < L := by
  by_contra h
  have h1 := hφ.add_period 0
  have h2 : τ (0 + L) ≤ τ 0 := hφ.strictMono.monotone (by linarith)
  linarith [Real.pi_pos]

theorem periodic_deriv (hφ : IsBoundaryAngle φ γ L τ) : Periodic (deriv τ) L := by
  sorry

/-- `0 < m ≤ τ' ≤ M`. -/
theorem exists_deriv_bounds (hφ : IsBoundaryAngle φ γ L τ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ s, m ≤ deriv τ s ∧ deriv τ s ≤ M := by
  sorry

theorem surjective (hφ : IsBoundaryAngle φ γ L τ) : Surjective τ := by
  sorry

/-- `m (s - s') ≤ τ s - τ s' ≤ M (s - s')` for `s' ≤ s`. -/
theorem sub_mem_Icc (hφ : IsBoundaryAngle φ γ L τ) {m M : ℝ}
    (hmM : ∀ s, m ≤ deriv τ s ∧ deriv τ s ≤ M) {s s' : ℝ} (h : s' ≤ s) :
    m * (s - s') ≤ τ s - τ s' ∧ τ s - τ s' ≤ M * (s - s') := by
  sorry

theorem mul_conj_eq (hφ : IsBoundaryAngle φ γ L τ) (s s' : ℝ) :
    φ (γ s) * conj (φ (γ s')) = cexp (((τ s - τ s' : ℝ) : ℂ) * I) := by
  sorry

/-- `log(φ(γ s) conj φ(γ s')) = i(τ s - τ s')` when `|τ s - τ s'| < π`. -/
theorem log_mul_conj_eq (hφ : IsBoundaryAngle φ γ L τ) {s s' : ℝ} (h : |τ s - τ s'| < π) :
    Complex.log (φ (γ s) * conj (φ (γ s'))) = ((τ s - τ s' : ℝ) : ℂ) * I := by
  sorry

/-- The chain rule on the boundary: `φ'(γ s) γ'(s) = i τ'(s) φ(γ s)`. -/
theorem deriv_comp_eq (hφ : IsBoundaryAngle φ γ L τ) (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    deriv φ (γ s) * deriv γ s = ((deriv τ s : ℝ) : ℂ) * I * φ (γ s) := by
  sorry

/-- `|φ'(γ s)| = τ'(s)`. -/
theorem norm_deriv_eq (hφ : IsBoundaryAngle φ γ L τ) (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    ‖deriv φ (γ s)‖ = deriv τ s := by
  sorry

/-- `|e^{i(τ s - τ s')} - 1| ≥ (2/π) min(|τ s - τ s'|, m L/2)` for `|s - s'| ≤ L/2`. -/
theorem norm_exp_sub_one_ge (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : ∀ s, m ≤ deriv τ s)
    {s s' : ℝ} (h : |s - s'| ≤ L / 2) :
    2 / π * min |τ s - τ s'| (m * L / 2) ≤ ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖ := by
  sorry

end IsBoundaryAngle

end CS
