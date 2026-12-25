/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripAux
import CountingStatistics.Edge.StripChange

/-!
# The strip and the region `|u| ≤ c₁ √n`

Blueprint: `blueprint/M19_EdgeKernel.md`, 3.3, 3.4. The integral over the region in the variables
`(u, θ)`, the estimates in the region and in its complement in the strip.
-/

open MeasureTheory Metric Set Filter
open scoped Topology Real

namespace CS
namespace Edge

variable {D L G : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {v₁ c₀ C a₀ a₂ : ℝ}

/-- The region `|u| ≤ U` in the strip. -/
noncomputable def stripRegion (a : ℝ → ℝ) (n k : ℕ) (U : ℝ) : Set (ℝ × ℝ) :=
  region (fun θ => √n * a θ) (fun θ => k / √n / (2 * a θ)) U

/-- The shift `θ ↦ t / (2a(θ))` is continuous. -/
theorem IsStripData.continuous_shift (h : IsStripData D L G a v₁ c₀ C a₀ a₂) (t : ℝ) :
    Continuous fun θ => t / (2 * a θ) := by
  have h1 : Continuous fun θ => 2 * a θ := continuous_const.mul h.a_contDiff.continuous
  exact continuous_const.div h1 fun θ => (mul_pos two_pos (h.a_pos θ)).ne'

/-- `(u, θ) ↦ v(u, θ)`, the inverse change of variables, is continuous. -/
theorem IsStripData.continuous_stripV (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) : Continuous fun q : ℝ × ℝ => stripV a n k q.1 q.2 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have ha : Continuous a := h.a_contDiff.continuous
  have h1 : Continuous fun q : ℝ × ℝ => q.1 - k / √n / (2 * a q.2) :=
    continuous_fst.sub ((h.continuous_shift _).comp continuous_snd)
  have h2 : Continuous fun q : ℝ × ℝ => √n * a q.2 := by fun_prop
  exact h1.div h2 fun q => (mul_pos hs (h.a_pos q.2)).ne'

/-- The region `|u| ≤ U` is measurable. -/
theorem IsStripData.measurableSet_stripRegion (h : IsStripData D L G a v₁ c₀ C a₀ a₂) (n k : ℕ)
    (U : ℝ) : MeasurableSet (stripRegion a n k U) := by
  have ha : Continuous a := h.a_contDiff.continuous
  exact measurableSet_region (by fun_prop) (h.continuous_shift _) U

/-- All the pointwise estimates together: the region `|u| ≤ c₁√n`, and its complement in the strip
(M19, 3.3, 3.4). -/
theorem IsStripData.exists_split (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {v₂ : ℝ} (hv₂ : 0 < v₂)
    (hv₂₁ : v₂ < v₁) {M : ℝ} (hM : 0 ≤ M) : ∃ c₁ K c : ℝ, 0 < c₁ ∧ 0 < K ∧ 0 < c ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ, (k : ℝ) ≤ M * √n →
        (∀ u θ, |u| ≤ c₁ * √n → |stripV a n k u θ| ≤ v₂ ∧
          |stripw D L G a n k u θ - Real.exp (-2 * u ^ 2)| ≤
            K / √n * (1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2) ∧
          c * Real.exp (-(5 / 2) * u ^ 2) ≤ stripw D L G a n k u θ) ∧
        (∀ p ∈ stripRegion a n k (c₁ * √n), |p.1| ≤ v₂) ∧
        (∀ p ∈ strip v₁ \ stripRegion a n k (c₁ * √n),
          stripW D L G n k p.1 p.2 ≤ K / n * Real.exp (-|p.1|)) ∧
        ∃ B : ℝ, 0 < B ∧ ∀ v θ, -v₁ ≤ v → stripW D L G n k v θ ≤ B * Real.exp (-|v|) := by
  have hC := h.C_pos
  have ha0 := h.a₀_pos
  obtain ⟨c₁, hc₁, H⟩ := h.exists_near hv₂ hv₂₁.le
  obtain ⟨K, c, hK, hc, n₁, hn₁, H1⟩ := H M hM
  obtain ⟨K', hK', n₂, _, H2⟩ := h.exists_stripW_le_far (M := M)
    (by positivity : 0 < c₁ / (2 * C))
  obtain ⟨n₃, _, H3⟩ := h.exists_stripW_le_exp hM
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge ((M / (a₀ * c₁)) ^ 2)
  refine ⟨c₁, K + K', c, hc₁, by positivity, hc, max (max n₁ n₂) (max n₃ n₄),
    hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun n hn k hk => ?_⟩
  have hn' := max_le_iff.1 hn
  have hn1 := (max_le_iff.1 hn'.1).1
  have hn2 := (max_le_iff.1 hn'.1).2
  have hn3 := (max_le_iff.1 hn'.2).1
  have hn4 : (n₄ : ℝ) ≤ n := by exact_mod_cast (max_le_iff.1 hn'.2).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn₁.trans hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  refine ⟨fun u θ hu => ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := H1 n hn1 k hk u θ hu
    refine ⟨h1, h2.trans ?_, h3⟩
    gcongr
    linarith
  · have h1 := (H1 n hn1 k hk _ p.2 hp.2).1
    have h2 : stripV a n k (√n * a p.2 * p.1 + k / √n / (2 * a p.2)) p.2 = p.1 := by
      have := h.a_pos p.2
      unfold stripV
      field_simp
      ring
    rwa [h2] at h1
  · have hv : -v₁ ≤ p.1 := le_of_lt hp.1.1
    have h1 : c₁ * √n < |√n * a p.2 * p.1 + k / √n / (2 * a p.2)| := by
      by_contra h2
      exact hp.2 ⟨hp.1.2, not_lt.1 h2⟩
    have ha := h.a_pos p.2
    have hk' : (k : ℝ) / √n ≤ M := by rwa [div_le_iff₀ hs]
    have h3 : (k : ℝ) / √n / (2 * a p.2) ≤ c₁ * √n / 2 := by
      have h4 : (k : ℝ) / √n / (2 * a p.2) ≤ M / (2 * a₀) := by
        gcongr
        exact h.a_ge _
      have h5 := Real.le_sqrt_of_sq_le (hn₄.trans hn4)
      rw [div_le_iff₀ (by positivity)] at h5
      refine h4.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h6 : |√n * a p.2 * p.1 + k / √n / (2 * a p.2)| ≤
        √n * C * |p.1| + c₁ * √n / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : 0 < √n * a p.2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / √n / (2 * a p.2))]
      gcongr
      exact h.a_le _
    have h7 : c₁ / (2 * C) ≤ |p.1| := by
      rw [div_le_iff₀ (by positivity)]
      have : √n * c₁ ≤ √n * (|p.1| * (2 * C)) := by linarith
      exact le_of_mul_le_mul_left this hs
    refine (H2 n hn2 k hk _ p.2 hv h7).trans ?_
    gcongr
    linarith
  · obtain ⟨B, hB, H4⟩ := H3 n hn3
    exact ⟨B, hB, H4 k hk⟩

/-- The integral over the region `|u| ≤ U`, in the variables `(u, θ)`. -/
theorem IsStripData.setIntegral_stripRegion (h : IsStripData D L G a v₁ c₀ C a₀ a₂)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ} (hn : 1 ≤ n) {U : ℝ}
    (hU : 0 ≤ U) (hV : ∀ u θ, |u| ≤ U → |stripV a n k u θ| ≤ v₁) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (Ici (-v₁) ×ˢ univ)) :
    IntegrableOn (fun p => stripW D L G n k p.1 p.2 • F p) (stripRegion a n k U) ∧
    ∫ p in stripRegion a n k U, stripW D L G n k p.1 p.2 • F p =
      stripK • ∫ u in -U..U, ∫ θ in (0 : ℝ)..2 * π,
        stripw D L G a n k u θ • F (stripV a n k u θ, θ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have ha : Continuous a := h.a_contDiff.continuous
  have hd : Continuous fun θ => (k : ℝ) / √n / (2 * a θ) := h.continuous_shift _
  have hf : ContinuousOn (fun p : ℝ × ℝ => stripW D L G n k p.1 p.2 • F p)
      (Ici (-v₁) ×ˢ univ) := (h.continuousOn_stripW n k).smul hF
  obtain ⟨h1, h2⟩ := setIntegral_region (b := fun θ => √n * a θ)
    (d := fun θ => k / √n / (2 * a θ)) (by fun_prop) hd
    (fun θ => mul_pos hs (h.a_pos θ)) hU (hf.mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(abs_le.1 (hV q.1 q.2 (abs_le.2 hq.1))).1, mem_univ _⟩))
  refine ⟨h1, h2.trans ?_⟩
  rw [← intervalIntegral.integral_smul]
  congr 1 with u
  rw [← intervalIntegral.integral_smul]
  congr 1 with θ
  have hK := stripK_pos
  have := h.a_pos θ
  change (√n * a θ)⁻¹ • stripW D L G n k (stripV a n k u θ) θ • F (stripV a n k u θ, θ) = _
  rw [smul_smul, smul_smul, stripw]
  congr 1
  field_simp

/-- Continuity of `(u, θ) ↦ F(v, θ)` on the rectangle. -/
theorem IsStripData.continuousOn_comp_stripV (h : IsStripData D L G a v₁ c₀ C a₀ a₂)
    {E : Type*} [TopologicalSpace E] {n k : ℕ} (hn : 1 ≤ n) {U : ℝ}
    (hV : ∀ u θ, |u| ≤ U → |stripV a n k u θ| ≤ v₁) {F : ℝ × ℝ → E}
    (hF : ContinuousOn F (Ici (-v₁) ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ => F (stripV a n k q.1 q.2, q.2))
      (Icc (-U) U ×ˢ Icc 0 (2 * π)) := by
  exact hF.comp ((h.continuous_stripV hn k).prodMk continuous_snd).continuousOn fun q hq =>
    ⟨(abs_le.1 (hV q.1 q.2 (abs_le.2 hq.1))).1, mem_univ _⟩

/-- The normalized density is continuous on the rectangle `|u| ≤ U`, `0 ≤ θ ≤ 2π`. -/
theorem IsStripData.continuousOn_stripw (h : IsStripData D L G a v₁ c₀ C a₀ a₂)
    {n k : ℕ} (hn : 1 ≤ n) {U : ℝ} (hV : ∀ u θ, |u| ≤ U → |stripV a n k u θ| ≤ v₁) :
    ContinuousOn (Function.uncurry (stripw D L G a n k)) (Icc (-U) U ×ˢ Icc 0 (2 * π)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have ha : Continuous a := h.a_contDiff.continuous
  have hK := stripK_pos
  have h1 := h.continuousOn_comp_stripV hn hV (h.continuousOn_stripW n k)
  have h2 : Continuous fun q : ℝ × ℝ => stripK * (√n * a q.2) := by fun_prop
  have h3 := h2.inv₀ fun q => (mul_pos hK (mul_pos hs (h.a_pos q.2))).ne'
  exact h3.continuousOn.mul h1

/-- The function `g(1/ζ)` in the strip. -/
theorem continuousOn_comp_eexp {g : ℂ → ℂ} {R : ℝ} (hR : Real.exp v₁ < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) :
    ContinuousOn (fun p : ℝ × ℝ => g (eexp (-p.1) (-p.2))) (Ici (-v₁) ×ˢ univ) := by
  refine hg.continuousOn.comp (by unfold eexp; fun_prop) fun p hp => ?_
  rw [mem_ball_zero_iff, eexp, Complex.norm_exp]
  have : -p.1 ≤ v₁ := by linarith [mem_Ici.1 hp.1]
  simpa using (Real.exp_le_exp.2 this).trans_lt hR

/-- `g(1/ζ)` is bounded on the support of the cutoff. -/
theorem exists_norm_comp_eexp_le {g : ℂ → ℂ} {R v₃ : ℝ} (hR : Real.exp v₃ < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v θ, -v₃ ≤ v → ‖g (eexp (-v) (-θ))‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp v₃)).exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball hR))
  refine ⟨max B 0, le_max_right _ _, fun v θ hv => (hB _ ?_).trans (le_max_left _ _)⟩
  rw [mem_closedBall_zero_iff, eexp, Complex.norm_exp]
  have : -v ≤ v₃ := by linarith
  simpa using this

end Edge
end CS
