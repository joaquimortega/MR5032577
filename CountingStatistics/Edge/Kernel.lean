/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.KernelApprox
import CountingStatistics.Edge.Micro
import CountingStatistics.Edge.StripData

/-!
# The microscopic limit of the kernel at the boundary of the droplet

Blueprint: `blueprint/M19_EdgeKernel.md`, 7.2. This is the limit (L):
`|K_n(z, w)| / (n ΔQ(z₀)) → ½ e^{-|ξ-η|²/2} |erfc((ξ + η̄)/√2)|` for
`z = z₀ + ν(z₀) ξ/√(nΔQ(z₀))`, `w = z₀ + ν(z₀) η/√(nΔQ(z₀))`, `z₀ ∈ ∂S`.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology Real ComplexConjugate

namespace CS

/-- A limit from approximations with a second parameter `M → ∞`. -/
theorem tendsto_of_approx {x : ℕ → ℝ} {s : ℝ → ℕ → ℝ} {L e : ℝ → ℝ} {G : ℝ}
    (h1 : ∀ᶠ M in atTop, Tendsto (s M) atTop (𝓝 (L M))) (h2 : Tendsto L atTop (𝓝 G))
    (he : Tendsto e atTop (𝓝 0)) (h3 : ∀ᶠ M in atTop, ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, |x n - s M n| ≤ e M + d n) : Tendsto x atTop (𝓝 G) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, m1, m2, m3, d, hd, m4⟩ := (h1.and ((Metric.tendsto_nhds.1 h2 (ε / 4) (by linarith)).and
    ((Metric.tendsto_nhds.1 he (ε / 4) (by linarith)).and h3))).exists
  filter_upwards [m4, Metric.tendsto_nhds.1 hd (ε / 4) (by linarith),
    Metric.tendsto_nhds.1 m1 (ε / 4) (by linarith)] with n k1 k2 k3
  rw [Real.dist_eq] at *
  rw [sub_zero] at m3 k2
  have a1 := abs_lt.1 m2
  have a2 := abs_lt.1 m3
  have a3 := abs_lt.1 k2
  have a4 := abs_lt.1 k3
  have a5 := abs_le.1 k1
  rw [abs_lt]
  constructor <;> linarith

namespace Edge

/-- A smooth cutoff in the strip. -/
theorem exists_isStripCutoff {v₁ : ℝ} (hv : 0 < v₁) :
    ∃ χ : ℝ → ℝ, IsStripCutoff χ v₁ (v₁ / 3) (2 * v₁ / 3) ∧ ContDiff ℝ (⊤ : ℕ∞) χ := by
  refine ⟨fun v => Real.smoothTransition ((v + 2 * v₁ / 3) / (v₁ / 3)),
    ⟨by linarith, by linarith, by linarith, ?_, fun v => Real.smoothTransition.nonneg _,
      fun v => Real.smoothTransition.le_one _, fun v hv' => ?_, fun v hv' => ?_⟩, ?_⟩
  · exact Real.smoothTransition.continuous.comp (by fun_prop)
  · refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by linarith)]; linarith
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)

end Edge

/-- **The microscopic limit (L)** at the points of the boundary of the droplet (M19, 7.2). -/
theorem EdgePotential.tendsto_norm_corrKernel_edge {Q : ℂ → ℝ} {ν ψ : ℂ → ℂ} {ρ₀ : ℝ}
    (hP : EdgePotential Q ν ψ ρ₀) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    {z₀ : ℂ} (hz₀ : z₀ ∈ frontier (droplet Q)) (ξ η : ℂ) :
    Tendsto (fun n : ℕ => ‖corrKernel Q n (p n) (edgePointC Q ν n z₀ ξ)
      (edgePointC Q ν n z₀ η)‖ / (n * qLap Q z₀)) atTop
      (𝓝 (1 / 2 * Real.exp (-‖ξ - η‖ ^ 2 / 2) * ‖erfc ((ξ + conj η) / (√2 : ℂ))‖)) := by
  obtain ⟨Qh, Eh, Gh, a, R, v₁, c₀, C, a₀, a₂, h⟩ := Edge.exists_isEdgeModel hP
  obtain ⟨χ, hχ, hχs⟩ := Edge.exists_isStripCutoff h.stripData.v₁_pos
  obtain ⟨C₂, C₁, hC₂, hC₁, H⟩ := h.exists_corrKernel_sub_le hP hχ hχs
  obtain ⟨z, w, T, L, _, hz, hw, hL, hLG⟩ := h.exists_tendsto_edgeSum hP hz₀ ξ η
  have hq : 0 < qLap Q z₀ := hP.qLap_pos z₀ (hP.chart.isClosed.frontier_subset hz₀)
  have hexp : Tendsto (fun M : ℝ => (-(M ^ 2 / C₁) + 2 * T * (M + 1)) / 2) atTop atBot := by
    have h1 : Tendsto (fun M : ℝ => -(M / C₁) + 2 * T) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const hC₁))
    have h2 := tendsto_atBot_add_const_right atTop (2 * T) (tendsto_id.atTop_mul_atBot₀ h1)
    refine (h2.atBot_div_const two_pos).congr fun M => ?_
    simp only [id]; ring
  refine tendsto_of_approx (s := fun M n => ‖∑ j ∈ Finset.range ⌊M * √n⌋₊,
      Edge.edgeF Qh Eh Gh n (j + 1) (z n) * conj (Edge.edgeF Qh Eh Gh n (j + 1) (w n))‖ *
        (√(weight Q n (ψ (z n))) * √(weight Q n (ψ (w n)))) / (n * qLap Q z₀)) (L := L)
    (e := fun M => C₂ / qLap Q z₀ * Real.exp ((-(M ^ 2 / C₁) + 2 * T * (M + 1)) / 2))
    ((eventually_ge_atTop 0).mono hL) hLG ?_ ?_
  · simpa using (Real.tendsto_exp_atBot.comp hexp).const_mul (C₂ / qLap Q z₀)
  · filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (T * C₁)] with M hM hTM
    obtain ⟨K, hK, n₀, hn₀, HK⟩ := H T M hM ((le_div_iff₀ hC₁).2 hTM)
    refine ⟨fun n => K / qLap Q z₀ / √(√n), ?_, ?_⟩
    · exact (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).const_div_atTop _
    · filter_upwards [hz, hw, eventually_ge_atTop n₀] with n ⟨z1, z2, z3⟩ ⟨w1, w2, w3⟩ hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn₀.trans hn
      have hz0 : z n ≠ 0 := norm_pos_iff.1 (hP.chart.radius_pos.trans z1)
      have hw0 : w n ≠ 0 := norm_pos_iff.1 (hP.chart.radius_pos.trans w1)
      have key := HK n hn (p n) (hp n) (z n) (w n) hz0 hw0 z3 w3
      rw [z2, w2] at key
      have h0 : 0 ≤ √(weight Q n (edgePointC Q ν n z₀ ξ)) *
        √(weight Q n (edgePointC Q ν n z₀ η)) := by positivity
      have h1 := (abs_norm_sub_norm_le _ _).trans key
      rw [norm_mul, norm_real, Real.norm_of_nonneg h0, mul_comm (√_ * √_)] at h1
      rw [z2, w2, ← sub_div, abs_div, abs_of_pos (mul_pos hn0 hq), div_le_iff₀ (by positivity)]
      refine h1.trans (le_of_eq ?_)
      field_simp

end CS
