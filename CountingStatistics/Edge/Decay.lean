/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.DecayAux

/-!
# The decay of the correlation kernel up to the boundary

Blueprint: `blueprint/M19_EdgeKernel.md`, (D); review `reviews/rv20_edge_B.md`, §4.
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real

namespace CS

/-- **Decay of the kernel inside the droplet**, in `L²`: if `B(w, 2d) ⊆ S`, with `S` a compact part
of the predroplet where `ΔQ > 0`, and `d ≥ C₀/√n`, then
`∫_{|ζ-w| ≥ d} |𝒦_n(ζ,w)|² dA(ζ) ≤ C n e^{-c√n d}`. It is fact (D) of `blueprint/M19_EdgeKernel.md`,
used for the deep part of the droplet and for the domination near the boundary. -/
theorem exists_setIntegral_norm_sq_corrKernel_le {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {S : Set ℂ} (hS : IsCompact S) (hSQ : S ⊆ predroplet Q) (hpos : ∀ z ∈ S, 0 < qLap Q z)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ, C₀ / √n ≤ d →
      ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d)) := by
  obtain ⟨c, B, hc, n₀, hmin⟩ := exists_isSmoothMinorant_closedBall hQ hg hS hSQ hpos
  obtain ⟨A₀, C₇, hA₀, hC₇, n₁, hn₁, hdec⟩ := exists_integral_decay_le_uniform hQ hS hc
    (fun n hn => (hmin n hn).imp fun _ => And.left) hp
  obtain ⟨Cθ, hCθ, hθex⟩ := exists_isDecayExponent_uniform
  set ε := min 1 (A₀ / Cθ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεA : ε * Cθ ≤ A₀ := by
    calc ε * Cθ ≤ A₀ / Cθ * Cθ := by gcongr; exact min_le_right _ _
      _ = A₀ := by field_simp
  refine ⟨C₇ / π, 2 * ε, 4, by positivity, by positivity, by norm_num, n₁, hn₁,
    fun n hn d hd w hwS => ?_⟩
  have hn1 : 1 ≤ n := hn₁.trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hdn : 4 ≤ d * √n := by rwa [div_le_iff₀ hsn0] at hd
  have h2d : 2 / √(n : ℝ) ≤ d := le_trans (by gcongr; norm_num) hd
  have h2n : 2 / (n : ℝ) ≤ d := by
    refine le_trans ?_ h2d
    gcongr
    exact Real.sqrt_le_iff.2 ⟨hn0.le, by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith⟩
  have hw : w ∈ S := hwS (mem_closedBall_self (by positivity))
  have hsub : closedBall w d ⊆ {z | closedBall z (2 / n) ⊆ S} := fun z hz =>
    (closedBall_subset_closedBall' (by
      have := mem_closedBall.1 hz
      linarith)).trans hwS
  obtain ⟨θ, hθ⟩ := hθex d hd0 ε hε0 n hn1 hdn w
  obtain ⟨hJi, hJ⟩ := hdec n hn d h2d w hw hsub ε (ε * Cθ) hε0 hε1 hεA θ hθ
  set k := kernelPoly n (p n) w with hk
  set E := Real.exp (-(n * Q w) - 2 * (ε * √n * d)) with hE
  have hpt : ∀ ζ ∈ (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ≤
      E * (‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) := fun ζ hζ => by
    have h1 : d ≤ ‖ζ - w‖ := by
      simpa [mem_ball, dist_eq_norm] using hζ
    have h2 : ε * √n * d ≤ θ ζ :=
      le_trans (mul_le_mul_of_nonneg_left (le_min (by linarith) h1) (by positivity)) (hθ.low ζ)
    have h3 : Real.exp (-(n * (Q ζ + Q w)) / 2) ^ 2 ≤
        E * Real.exp (-(n * Q ζ) + 2 * θ ζ) := by
      rw [hE, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    rw [norm_corrKernel_eq, mul_pow, ← hk]
    calc _ ≤ E * Real.exp (-(n * Q ζ) + 2 * θ ζ) * ‖k.eval ζ‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hint : ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ≤ E * (C₇ * n *
      Real.exp (n * Q w)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le)
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ζ => sq_nonneg _)
      (hJi.const_mul E).integrableOn
      (ae_restrict_of_forall_mem measurableSet_ball.compl hpt)).trans
        (setIntegral_le_integral (hJi.const_mul E) (ae_of_all _ fun ζ => by positivity))
  have hEw : E * Real.exp (n * Q w) = Real.exp (-(2 * ε * √n * d)) := by
    rw [hE, ← Real.exp_add]; congr 1; ring
  rw [dA, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  calc _ ≤ π⁻¹ * (E * (C₇ * n * Real.exp (n * Q w))) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 Real.pi_pos.le)
    _ = C₇ / π * n * (E * Real.exp (n * Q w)) := by ring
    _ = _ := by rw [hEw]

end CS
