/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.Analysis.Calculus.PeriodicDeriv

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
  have : Fact (0 < L) := ⟨hL⟩
  have key : ∀ c : ℝ, ∫⁻ x in Ioc c (c + L), F x = ∫⁻ y : AddCircle L, hF.lift y := by
    intro c
    have h := AddCircle.lintegral_preimage L c (hF.lift)
    simp only [Function.Periodic.lift_coe] at h
    exact h
  rw [key a, key b]

/-- A continuous periodic function is uniformly continuous. -/
theorem Periodic.exists_abs_sub_lt {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Periodic f L)
    (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s s' : ℝ, |s - s'| < η → |f s - f s'| < ε := by
  have huc := (isCompact_Icc (a := -L) (b := 2 * L)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨η₁, hη₁, h₁⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min η₁ L, lt_min hη₁ hL, fun s s' hss' => ?_⟩
  have hlt1 : |s - s'| < η₁ := hss'.trans_le (min_le_left _ _)
  have hlt2 : |s - s'| < L := hss'.trans_le (min_le_right _ _)
  set k := toIcoDiv hL 0 s
  set s₀ := toIcoMod hL 0 s
  have hmem : s₀ ∈ Ico 0 (0 + L) := toIcoMod_mem_Ico hL 0 s
  have hs : s = s₀ + k * L := by
    have := toIcoMod_add_toIcoDiv_zsmul hL 0 s
    rw [zsmul_eq_mul] at this
    linarith
  rw [zero_add] at hmem
  have hfs : f s = f s₀ := by rw [hs]; exact hf.int_mul k s₀
  have hfs' : f s' = f (s' - k * L) := by
    have := hf.sub_int_mul_eq k (x := s')
    exact this.symm
  have hd : |s₀ - (s' - k * L)| = |s - s'| := by
    rw [show s₀ - (s' - k * L) = s - s' by rw [hs]; ring]
  have hx : s' - k * L ∈ Icc (-L) (2 * L) := by
    constructor <;> nlinarith [abs_lt.1 hlt2, hmem.1, hmem.2]
  have hy : s₀ ∈ Icc (-L) (2 * L) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [hfs, hfs']
  have := h₁ s₀ hy _ hx (by rw [Real.dist_eq, hd]; exact hlt1)
  simpa [Real.dist_eq] using this

/-- A continuous periodic function attains its bounds. -/
theorem Periodic.exists_bounds {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Periodic f L)
    (hc : Continuous f) : ∃ s₀ s₁ : ℝ, ∀ s, f s₀ ≤ f s ∧ f s ≤ f s₁ := by
  have hK := hf.compact_of_continuous hL.ne' hc
  have hne : (range f).Nonempty := ⟨f 0, mem_range_self 0⟩
  obtain ⟨y₀, ⟨s₀, rfl⟩, h₀⟩ := hK.exists_isLeast hne
  obtain ⟨y₁, ⟨s₁, rfl⟩, h₁⟩ := hK.exists_isGreatest hne
  exact ⟨s₀, s₁, fun s => ⟨h₀ (mem_range_self s), h₁ (mem_range_self s)⟩⟩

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

theorem contDiff_deriv (hγ : IsEdgeParam S ν γ L) : ContDiff ℝ 1 (deriv γ) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 (by norm_num [hγ.contDiff])).2.2

theorem periodic_deriv (hγ : IsEdgeParam S ν γ L) : Periodic (deriv γ) L :=
  hγ.periodic.deriv

theorem norm_normal (hγ : IsEdgeParam S ν γ L) (s : ℝ) : ‖ν (γ s)‖ = 1 := by
  rw [hγ.normal_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, hγ.norm_deriv]

/-- A bound `K` for `|γ''|` (the curvature), and the resulting Lipschitz bound for `γ'`. -/
theorem exists_deriv2_bound (hγ : IsEdgeParam S ν γ L) :
    ∃ K : ℝ, 0 < K ∧ (∀ s, ‖deriv (deriv γ) s‖ ≤ K) ∧
      ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'| := by
  have hc : Continuous (deriv (deriv γ)) := hγ.contDiff_deriv.continuous_deriv le_rfl
  have hp : Periodic (deriv (deriv γ)) L := hγ.periodic_deriv.deriv
  obtain ⟨s₀, s₁, h⟩ := Periodic.exists_bounds hγ.length_pos
    (f := fun s => ‖deriv (deriv γ) s‖) (fun s => by simp only [hp s]) hc.norm
  have hb : ∀ s, ‖deriv (deriv γ) s‖ ≤ ‖deriv (deriv γ) s₁‖ + 1 := fun s => by
    linarith [(h s).2]
  refine ⟨‖deriv (deriv γ) s₁‖ + 1, by positivity, hb, fun s s' => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv γ)
    (fun x _ => (hγ.contDiff_deriv.differentiable (by norm_num)) x) (fun x _ => hb x) (x := s')
    (y := s) trivial trivial
  simpa [Real.norm_eq_abs] using this

/-- Second-order Taylor bound: `|γ(s') - γ(s) - (s' - s) γ'(s)| ≤ K (s' - s)²`. -/
theorem norm_sub_sub_le (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) (s s' : ℝ) :
    ‖γ s' - γ s - ((s' - s : ℝ) : ℂ) * deriv γ s‖ ≤ K * (s' - s) ^ 2 := by
  have hd : ∀ u, HasDerivAt (fun u : ℝ => γ u - ((u - s : ℝ) : ℂ) * deriv γ s)
      (deriv γ u - deriv γ s) u := fun u => by
    have h1 := ((hasDerivAt_id u).sub_const s).ofReal_comp.mul_const (deriv γ s)
    have h2 := (hγ.differentiable u).hasDerivAt.sub h1
    convert h2 using 1
    · funext x; simp
    · simp
  have hb : ∀ u ∈ uIcc s s', ‖deriv (fun u : ℝ => γ u - ((u - s : ℝ) : ℂ) * deriv γ s) u‖ ≤
      K * |s' - s| := fun u hu => by
    rw [(hd u).deriv]
    refine (hK u s).trans ?_
    have : |u - s| ≤ |s' - s| := by
      rcases le_total s s' with h | h
      · rw [uIcc_of_le h] at hu
        rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]
        linarith [hu.2]
      · rw [uIcc_of_ge h] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]
        linarith [hu.1]
    have hK0 : 0 ≤ K := by
      by_contra hneg
      have := hK (s + 1) s
      have h0 := norm_nonneg (deriv γ (s + 1) - deriv γ s)
      simp at this
      nlinarith
    exact mul_le_mul_of_nonneg_left this hK0
  have := (convex_uIcc s s').norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hd u).differentiableAt) hb left_mem_uIcc right_mem_uIcc
  have e : γ s' - ((s' - s : ℝ) : ℂ) * deriv γ s - (γ s - ((s - s : ℝ) : ℂ) * deriv γ s) =
      γ s' - γ s - ((s' - s : ℝ) : ℂ) * deriv γ s := by simp; ring
  simp only [e, Real.norm_eq_abs] at this
  calc _ ≤ K * |s' - s| * |s' - s| := this
    _ = K * (s' - s) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Every real number is congruent modulo `L` to a point of `[0, L)`. -/
theorem exists_mem_Ico (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    ∃ s₀ ∈ Ico 0 L, ∃ k : ℤ, s = s₀ + k * L := by
  have hm := toIcoMod_mem_Ico hγ.length_pos 0 s
  refine ⟨toIcoMod hγ.length_pos 0 s, by simpa using hm, toIcoDiv hγ.length_pos 0 s, ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul hγ.length_pos 0 s
  rw [zsmul_eq_mul] at this
  linarith

/-- The parametrisation is injective modulo `L`. -/
theorem eq_iff (hγ : IsEdgeParam S ν γ L) {s s' : ℝ} :
    γ s = γ s' ↔ ∃ k : ℤ, s' = s + k * L := by
  constructor
  · intro h
    obtain ⟨a, ha, k, rfl⟩ := hγ.exists_mem_Ico s
    obtain ⟨a', ha', k', rfl⟩ := hγ.exists_mem_Ico s'
    rw [hγ.periodic.int_mul k a, hγ.periodic.int_mul k' a'] at h
    have := hγ.injOn ha ha' h
    subst this
    exact ⟨k' - k, by push_cast; ring⟩
  · rintro ⟨k, rfl⟩
    exact (hγ.periodic.int_mul k s).symm

theorem image_Ico (hγ : IsEdgeParam S ν γ L) : γ '' Ico 0 L = frontier S := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, -, rfl⟩
    exact hγ.range_eq ▸ mem_range_self s
  · intro z hz
    obtain ⟨s, rfl⟩ : z ∈ range γ := hγ.range_eq ▸ hz
    obtain ⟨a, ha, k, rfl⟩ := hγ.exists_mem_Ico s
    exact ⟨a, ha, (hγ.periodic.int_mul k a).symm⟩

theorem image_Icc (hγ : IsEdgeParam S ν γ L) : γ '' Icc 0 L = frontier S := by
  refine Subset.antisymm ?_ (hγ.image_Ico ▸ image_mono Ico_subset_Icc_self)
  rintro _ ⟨s, -, rfl⟩
  exact hγ.range_eq ▸ mem_range_self s

theorem isCompact_frontier (hγ : IsEdgeParam S ν γ L) : IsCompact (frontier S) := by
  rw [← hγ.image_Icc]
  exact isCompact_Icc.image hγ.differentiable.continuous

/-- Local chord-arc bound: `‖γ s - γ s'‖ ≥ |s - s'|/2` when `K |s - s'| ≤ 1/2`. -/
theorem chord_ge_local (hγ : IsEdgeParam S ν γ L) {K : ℝ}
    (hK : ∀ s s', ‖deriv γ s - deriv γ s'‖ ≤ K * |s - s'|) {s s' : ℝ}
    (h : K * |s - s'| ≤ 1 / 2) : |s - s'| / 2 ≤ ‖γ s - γ s'‖ := by
  have h1 := hγ.norm_sub_sub_le hK s s'
  have h2 : ‖((s' - s : ℝ) : ℂ) * deriv γ s‖ = |s - s'| := by
    rw [norm_mul, hγ.norm_deriv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h3 : ‖((s' - s : ℝ) : ℂ) * deriv γ s‖ - ‖γ s' - γ s‖ ≤
      ‖γ s' - γ s - ((s' - s : ℝ) : ℂ) * deriv γ s‖ := by
    have := norm_sub_norm_le (((s' - s : ℝ) : ℂ) * deriv γ s) (γ s' - γ s)
    rwa [norm_sub_rev (((s' - s : ℝ) : ℂ) * deriv γ s)] at this
  have h4 : K * (s' - s) ^ 2 = K * |s - s'| * |s - s'| := by
    rw [mul_assoc, ← sq, sq_abs, sq, ← sq, ← neg_sub s' s, neg_sq]
  rw [norm_sub_rev (γ s)] at *
  nlinarith [abs_nonneg (s - s'), norm_nonneg (γ s - γ s')]

/-- Global chord-arc bound away from the diagonal. -/
theorem exists_chord_ge_far (hγ : IsEdgeParam S ν γ L) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ s s' : ℝ, h₀ ≤ |s - s'| → |s - s'| ≤ L / 2 →
      m₀ ≤ ‖γ s - γ s'‖ := by
  have hL := hγ.length_pos
  set X : Set (ℝ × ℝ) := (Icc 0 L ×ˢ Icc (-L) (2 * L)) ∩
    ({p | h₀ ≤ |p.1 - p.2|} ∩ {p | |p.1 - p.2| ≤ L / 2})
  have hXc : IsCompact X :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop)
        continuous_const))
  have hF : ContinuousOn (fun p : ℝ × ℝ => ‖γ p.1 - γ p.2‖) X :=
    (((hγ.differentiable.continuous.comp continuous_fst).sub
      (hγ.differentiable.continuous.comp continuous_snd)).norm).continuousOn
  obtain ⟨m₀, hm₀, hmin⟩ := hXc.exists_forall_le' hF (a := 0) (fun p hp => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun heq => ?_)
    obtain ⟨k, hk⟩ := hγ.eq_iff.1 heq
    have hab : |p.1 - p.2| = |(k : ℝ)| * L := by
      rw [hk, show p.1 - (p.1 + k * L) = -(k * L) by ring, abs_neg, abs_mul,
        abs_of_pos hL]
    have h1 : h₀ ≤ |p.1 - p.2| := hp.2.1
    have h2 : |p.1 - p.2| ≤ L / 2 := hp.2.2
    rcases eq_or_ne k 0 with rfl | hk0
    · have : |p.1 - p.2| = 0 := by rw [hab]; simp
      linarith
    · have : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      nlinarith)
  refine ⟨m₀, hm₀, fun s s' h1 h2 => ?_⟩
  obtain ⟨a, ha, k, rfl⟩ := hγ.exists_mem_Ico s
  have hs' : s' - k * L ∈ Icc (-L) (2 * L) := by
    have := abs_le.1 (h2.trans (le_refl _) : |a + k * L - s'| ≤ L / 2)
    constructor <;> linarith [ha.1, ha.2, this.1, this.2]
  have hmem : (a, s' - k * L) ∈ X := by
    refine ⟨⟨⟨ha.1, ha.2.le⟩, hs'⟩, ?_, ?_⟩
    · change h₀ ≤ |a - (s' - k * L)|
      rwa [show a - (s' - k * L) = a + k * L - s' by ring]
    · change |a - (s' - k * L)| ≤ L / 2
      rwa [show a - (s' - k * L) = a + k * L - s' by ring]
  have := hmin _ hmem
  simpa [hγ.periodic.int_mul k a, (hγ.periodic.sub_int_mul_eq k : γ (s' - k * L) = γ s')]
    using this

/-- Chord-arc bound: `c |s - s'| ≤ |γ s - γ s'|` for `|s - s'| ≤ L/2`. -/
theorem exists_chord_ge (hγ : IsEdgeParam S ν γ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ s s' : ℝ, |s - s'| ≤ L / 2 → c * |s - s'| ≤ ‖γ s - γ s'‖ := by
  have hL := hγ.length_pos
  obtain ⟨K, hK0, -, hK⟩ := hγ.exists_deriv2_bound
  set h₀ := min (1 / (2 * K)) (L / 2)
  have hh₀pos : 0 < h₀ := lt_min (by positivity) (by positivity)
  obtain ⟨m₀, hm₀, hfar⟩ := hγ.exists_chord_ge_far hh₀pos
  refine ⟨min (1 / 2) (2 * m₀ / L), lt_min (by norm_num) (by positivity), fun s s' hss => ?_⟩
  by_cases hnear : |s - s'| ≤ h₀
  · have h1 : K * |s - s'| ≤ 1 / 2 := by
      have := hnear.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have := hγ.chord_ge_local hK h1
    nlinarith [min_le_left (1 / 2 : ℝ) (2 * m₀ / L), abs_nonneg (s - s')]
  · have h1 := hfar s s' (not_le.1 hnear).le hss
    have h2 : min (1 / 2) (2 * m₀ / L) * |s - s'| ≤ 2 * m₀ / L * |s - s'| :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
    have h3 : 2 * m₀ / L * |s - s'| ≤ m₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      nlinarith
    linarith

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

theorem continuous_qLap (hS : EdgeGeometry Q S ν γ L) : Continuous fun s => qLap Q (γ s) :=
  hS.continuousOn_qLap.comp_continuous hS.differentiable.continuous
    (fun s => hS.range_eq ▸ mem_range_self s)

theorem periodic_qLap (hS : EdgeGeometry Q S ν γ L) : Periodic (fun s => qLap Q (γ s)) L :=
  fun s => by simp only [hS.periodic s]

/-- `0 < a₀ ≤ ΔQ(γ s) ≤ a₁`. -/
theorem exists_qLap_bounds (hS : EdgeGeometry Q S ν γ L) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁ := by
  obtain ⟨s₀, s₁, h⟩ := Periodic.exists_bounds hS.length_pos hS.periodic_qLap hS.continuous_qLap
  exact ⟨_, _, hS.qLap_pos _ (hS.range_eq ▸ mem_range_self s₀), h⟩

end EdgeGeometry

/-! ## The boundary angle of the conformal map -/

namespace IsBoundaryAngle

variable {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}

theorem continuous_deriv (hφ : IsBoundaryAngle φ γ L τ) : Continuous (deriv τ) :=
  hφ.contDiff.continuous_deriv le_rfl

theorem strictMono (hφ : IsBoundaryAngle φ γ L τ) : StrictMono τ :=
  strictMono_of_deriv_pos hφ.deriv_pos

/-- The period is positive (`τ` increases by `2π` over a period). -/
theorem length_pos (hφ : IsBoundaryAngle φ γ L τ) : 0 < L := by
  by_contra h
  have h1 := hφ.add_period 0
  have h2 : τ (0 + L) ≤ τ 0 := hφ.strictMono.monotone (by linarith)
  linarith [Real.pi_pos]

theorem periodic_deriv (hφ : IsBoundaryAngle φ γ L τ) : Periodic (deriv τ) L := fun s => by
  have h : (fun x => τ (x + L)) = fun x => τ x + 2 * π := funext hφ.add_period
  rw [← deriv_comp_add_const, h, deriv_add_const]

/-- `0 < m ≤ τ' ≤ M`. -/
theorem exists_deriv_bounds (hφ : IsBoundaryAngle φ γ L τ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ s, m ≤ deriv τ s ∧ deriv τ s ≤ M := by
  obtain ⟨s₀, s₁, h⟩ := Periodic.exists_bounds hφ.length_pos hφ.periodic_deriv
    hφ.continuous_deriv
  exact ⟨_, _, hφ.deriv_pos s₀, h⟩

theorem add_int_mul (hφ : IsBoundaryAngle φ γ L τ) (s : ℝ) (k : ℤ) :
    τ (s + k * L) = τ s + 2 * π * k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := hφ.add_period (s + k * L)
    push_cast at ih ⊢
    rw [show s + (k + 1) * L = s + k * L + L by ring, this, ih]
    ring
  | pred k ih =>
    have := hφ.add_period (s + (-k - 1 : ℤ) * L)
    push_cast at this ih ⊢
    rw [show s + (-(k : ℝ) - 1) * L + L = s + -k * L by ring, ih] at this
    linarith

theorem surjective (hφ : IsBoundaryAngle φ γ L τ) : Surjective τ := fun y => by
  have hL := hφ.length_pos
  set k := ⌊(y - τ 0) / (2 * π)⌋
  have h1 := hφ.add_int_mul 0 k
  have h2 := hφ.add_int_mul 0 (k + 1)
  have h3 : (k : ℝ) ≤ (y - τ 0) / (2 * π) := Int.floor_le _
  have h4 : (y - τ 0) / (2 * π) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h3
  rw [div_lt_iff₀ (by positivity)] at h4
  have hle : (0 : ℝ) + k * L ≤ 0 + (k + 1 : ℤ) * L := by push_cast; nlinarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hφ.contDiff.continuous.continuousOn
    (show y ∈ Icc (τ (0 + k * L)) (τ (0 + (k + 1 : ℤ) * L)) from by
      rw [h1, h2]; push_cast; constructor <;> nlinarith)
  exact ⟨x, hx⟩

/-- `m (s - s') ≤ τ s - τ s' ≤ M (s - s')` for `s' ≤ s`. -/
theorem sub_mem_Icc (hφ : IsBoundaryAngle φ γ L τ) {m M : ℝ}
    (hmM : ∀ s, m ≤ deriv τ s ∧ deriv τ s ≤ M) {s s' : ℝ} (h : s' ≤ s) :
    m * (s - s') ≤ τ s - τ s' ∧ τ s - τ s' ≤ M * (s - s') :=
  ⟨mul_sub_le_image_sub_of_le_deriv (hφ.contDiff.differentiable (by norm_num))
      (fun x => (hmM x).1) h,
    image_sub_le_mul_sub_of_deriv_le (hφ.contDiff.differentiable (by norm_num))
      (fun x => (hmM x).2) h⟩

theorem mul_conj_eq (hφ : IsBoundaryAngle φ γ L τ) (s s' : ℝ) :
    φ (γ s) * conj (φ (γ s')) = cexp (((τ s - τ s' : ℝ) : ℂ) * I) := by
  rw [hφ.map_eq, hφ.map_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `log(φ(γ s) conj φ(γ s')) = i(τ s - τ s')` when `|τ s - τ s'| < π`. -/
theorem log_mul_conj_eq (hφ : IsBoundaryAngle φ γ L τ) {s s' : ℝ} (h : |τ s - τ s'| < π) :
    Complex.log (φ (γ s) * conj (φ (γ s'))) = ((τ s - τ s' : ℝ) : ℂ) * I := by
  rw [hφ.mul_conj_eq]
  have him : (((τ s - τ s' : ℝ) : ℂ) * I).im = τ s - τ s' := by simp
  exact Complex.log_exp (by rw [him]; linarith [(abs_lt.1 h).1])
    (by rw [him]; linarith [(abs_lt.1 h).2])

/-- The chain rule on the boundary: `φ'(γ s) γ'(s) = i τ'(s) φ(γ s)`. -/
theorem deriv_comp_eq (hφ : IsBoundaryAngle φ γ L τ) (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    deriv φ (γ s) * deriv γ s = ((deriv τ s : ℝ) : ℂ) * I * φ (γ s) := by
  have h1 : HasDerivAt (φ ∘ γ) (deriv γ s • deriv φ (γ s)) s :=
    (hφ.differentiableAt s).hasDerivAt.scomp s (hγ.differentiable s).hasDerivAt
  have h2 : HasDerivAt (φ ∘ γ) (cexp (τ s * I) * (deriv τ s * I)) s := by
    have : φ ∘ γ = fun u => cexp (((τ u : ℝ) : ℂ) * I) := funext hφ.map_eq
    rw [this]
    exact ((hφ.contDiff.differentiable (by norm_num) s).hasDerivAt.ofReal_comp.mul_const I).cexp
  have := h1.unique h2
  rw [smul_eq_mul] at this
  rw [mul_comm, this, hφ.map_eq]; ring

/-- `|φ'(γ s)| = τ'(s)`. -/
theorem norm_deriv_eq (hφ : IsBoundaryAngle φ γ L τ) (hγ : IsEdgeParam S ν γ L) (s : ℝ) :
    ‖deriv φ (γ s)‖ = deriv τ s := by
  have h := congrArg norm (hφ.deriv_comp_eq hγ s)
  rw [norm_mul, hγ.norm_deriv, mul_one, norm_mul, norm_mul, hφ.map_eq,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hφ.deriv_pos s)] at h
  simpa using h

/-- `|e^{ix} - 1| = 2 |sin(x/2)|`. -/
theorem norm_exp_ofReal_mul_I_sub_one (x : ℝ) :
    ‖cexp ((x : ℂ) * I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  simp

/-- `(2/π) min(α, β) ≤ 2 sin(α/2)` for `0 ≤ α`, `α + β = 2π`, `β ≥ 0`. -/
theorem two_div_pi_mul_min_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 2 * π) :
    2 / π * min α β ≤ 2 * |Real.sin (α / 2)| := by
  have hπ := Real.pi_pos
  rcases le_total α π with h1 | h1
  · have := Real.mul_le_sin (x := α / 2) (by positivity) (by linarith)
    have h2 : 0 ≤ Real.sin (α / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith)
    rw [abs_of_nonneg h2]
    have h3 : 2 / π * min α β ≤ 2 / π * α :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    nlinarith
  · have := Real.mul_le_sin (x := β / 2) (by positivity) (by linarith)
    have h4 : Real.sin (α / 2) = Real.sin (β / 2) := by
      rw [← Real.sin_pi_sub]; congr 1; linarith
    have h2 : 0 ≤ Real.sin (β / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith)
    rw [h4, abs_of_nonneg h2]
    have h3 : 2 / π * min α β ≤ 2 / π * β :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    nlinarith

/-- The case `s' ≤ s` of `norm_exp_sub_one_ge`. -/
theorem norm_exp_sub_one_ge_of_le (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : ∀ s, m ≤ deriv τ s)
    {s s' : ℝ} (h : |s - s'| ≤ L / 2) (hss : s' ≤ s) :
    2 / π * min |τ s - τ s'| (m * L / 2) ≤ ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖ := by
  have hπ := Real.pi_pos
  have hL := hφ.length_pos
  rcases le_or_gt m 0 with hm0 | hm0
  · have : 2 / π * min |τ s - τ s'| (m * L / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        ((min_le_right _ _).trans (by nlinarith))
    exact this.trans (norm_nonneg _)
  have hα : 0 ≤ τ s - τ s' := sub_nonneg.2 (hφ.strictMono.monotone hss)
  have hβ := mul_sub_le_image_sub_of_le_deriv (hφ.contDiff.differentiable (by norm_num)) hm
    (x := s) (y := s' + L) (by rw [abs_of_nonneg (by linarith)] at h; linarith)
  rw [hφ.add_period] at hβ
  have hβ' : m * L / 2 ≤ 2 * π - (τ s - τ s') := by
    rw [abs_of_nonneg (by linarith)] at h
    nlinarith
  rw [norm_exp_ofReal_mul_I_sub_one, abs_of_nonneg hα]
  have := two_div_pi_mul_min_le hα (by nlinarith) (show τ s - τ s' + (2 * π - (τ s - τ s')) = 2 * π
    by ring)
  exact le_trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl hβ') (by positivity)) this

/-- `|e^{i(τ s - τ s')} - 1| ≥ (2/π) min(|τ s - τ s'|, m L/2)` for `|s - s'| ≤ L/2`. -/
theorem norm_exp_sub_one_ge (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : ∀ s, m ≤ deriv τ s)
    {s s' : ℝ} (h : |s - s'| ≤ L / 2) :
    2 / π * min |τ s - τ s'| (m * L / 2) ≤ ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖ := by
  rcases le_total s' s with hss | hss
  · exact hφ.norm_exp_sub_one_ge_of_le hm h hss
  · have := hφ.norm_exp_sub_one_ge_of_le hm (by rwa [abs_sub_comm] at h) hss
    rwa [norm_exp_ofReal_mul_I_sub_one, abs_sub_comm, show (τ s' - τ s) / 2 =
      -((τ s - τ s') / 2) by ring, Real.sin_neg, abs_neg, ← norm_exp_ofReal_mul_I_sub_one]
      at this

end IsBoundaryAngle

end CS
