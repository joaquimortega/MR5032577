/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.KernelPoly
import CountingStatistics.Edge.Remainder
import CountingStatistics.Edge.ReproducingAux

/-!
# The reproducing property of the functions `χ F_k`

Blueprint: `blueprint/M19_EdgeKernel.md`, 6.2 and 6.3; review `reviews/rv21_M19_B.md`. The function
`χ F_k` is close in `L²(e^{-nQ})` to a polynomial `P` of degree `< n`
(`CS.Edge.IsEdgeModel.exists_polynomial_edgeF`), for which the pairing with the reproducing kernel
is exact, and `P(w)` is close to `F_k(w)` near the boundary by the sub-mean value inequality.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped Topology ComplexConjugate Real

namespace CS

/-- If `g` is close in `L²(e^{-nQ})` to a polynomial `P` of degree `< n`, then the pairing of `g`
with the kernel at `w` is close to `P(w)`. -/
theorem IsOrthonormalPolys.norm_integral_sub_eval_le {Q : ℂ → ℝ} (hQ : Continuous Q) {n : ℕ}
    {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ} (hg : Continuous g) {P : ℂ[X]}
    (hP : P.degree < n) (hi : Integrable (fun z => ‖g z - P.eval z‖ ^ 2 * weight Q n z)) (w : ℂ) :
    ‖∫ z, g z * conj ((kernelPoly n p w).eval z) * (weight Q n z : ℂ) ∂dA - P.eval w‖ *
        √(weight Q n w) ≤
      √(∫ z, ‖g z - P.eval z‖ ^ 2 * weight Q n z) * √‖corrKernel Q n p w w‖ := by
  obtain ⟨hki, hkI⟩ := integrable_norm_sq_kernelPoly hp w
  obtain ⟨hPi, hPI⟩ := hp.reproducing hP w
  set k := kernelPoly n p w
  obtain ⟨hJi, hJ⟩ := norm_integral_mul_conj_le (f := fun z => g z - P.eval z) hQ n
    (hg.sub P.continuous) k.continuous hi (integrable_dA_iff.1 hki)
  have hw0 : 0 < weight Q n w := Real.exp_pos _
  have e1 : ∫ z, g z * conj (k.eval z) * (weight Q n z : ℂ) ∂dA - P.eval w =
      ∫ z, (g z - P.eval z) * conj (k.eval z) * (weight Q n z : ℂ) ∂dA := by
    rw [← hPI, sub_eq_iff_eq_add, ← integral_add (integrable_dA_iff.2 hJi) hPi]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  set A := ∫ z, ‖k.eval z‖ ^ 2 * weight Q n z
  set N := ‖corrKernel Q n p w w‖ with hN
  have h1 : π⁻¹ * A * weight Q n w = N := by
    rw [integral_dA, smul_eq_mul] at hkI
    rw [hkI, mul_assoc, weight, ← Real.exp_add]; simp
  have h2 : π⁻¹ * √(A * weight Q n w) ≤ √N := by
    have hπ : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have hA0 : 0 ≤ A := integral_nonneg fun z => by unfold weight; positivity
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← h1]
    calc π⁻¹ ^ 2 * (A * weight Q n w) = π⁻¹ * (π⁻¹ * A * weight Q n w) := by ring
      _ ≤ 1 * (π⁻¹ * A * weight Q n w) := by gcongr
      _ = _ := one_mul _
  rw [e1, integral_dA, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ π⁻¹)]
  calc _ ≤ π⁻¹ * (√(∫ z, ‖g z - P.eval z‖ ^ 2 * weight Q n z) * √A) * √(weight Q n w) := by
        gcongr
    _ = √(∫ z, ‖g z - P.eval z‖ ^ 2 * weight Q n z) * (π⁻¹ * √(A * weight Q n w)) := by
        rw [Real.sqrt_mul' _ hw0.le]; ring
    _ ≤ _ := by gcongr

namespace Edge

/-- The pairing in the strip is an integral over the plane. -/
theorem setIntegral_strip_eq_conj {Q : ℂ → ℝ} {S : Set ℂ} {ν ψ : ℂ → ℂ} {ρ₀ v₁ : ℝ}
    (hψ : IsExteriorChart S ν ψ ρ₀) (hv₁ : ρ₀ < Real.exp (-v₁)) {χ : ℝ → ℝ} {f g : ℂ → ℂ}
    (hg0 : ∀ z ∉ outer ψ v₁, g z = 0)
    (hg : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → g (ψ ζ) = (χ (Real.log ‖ζ‖) : ℂ) * f ζ) (q : ℂ → ℂ)
    (n : ℕ) :
    ∫ t in strip v₁, conj (f (eexp t.1 t.2)) * q (ψ (eexp t.1 t.2)) *
        ((χ t.1 * edgeDens Q ψ n t : ℝ) : ℂ) =
      conj (∫ z, g z * conj (q z) * (weight Q n z : ℂ) ∂dA) := by
  have hd : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ → DifferentiableAt ℂ ψ ζ := fun ζ hζ =>
    (hψ.analyticAt (hv₁.trans hζ)).differentiableAt
  have hi : InjOn ψ {ζ | Real.exp (-v₁) < ‖ζ‖} := hψ.injOn.mono fun ζ hζ => hv₁.trans hζ
  rw [integral_dA, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := outer ψ v₁)
    fun z hz => by rw [hg0 z hz]; simp, setIntegral_outer hd hi, ← integral_smul, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_strip fun t ht => ?_
  simp only [hg _ (exp_lt_norm_eexp ht), norm_eexp, Real.log_exp, edgeDens, real_smul, map_mul,
    conj_ofReal, conj_conj]
  push_cast
  ring

/-- **The pairing of the kernel with `χ F_k`** is `conj F_k(w)` up to a small error (M19, 6.2 and
6.3). -/
theorem IsEdgeModel.exists_reproducing_le {Q : ℂ → ℝ} {ν ψ Qh Eh Gh : ℂ → ℂ}
    {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ} (hP : EdgePotential Q ν ψ ρ₀)
    (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) {χ : ℝ → ℝ} {v₂ v₃ : ℝ}
    (hχ : IsStripCutoff χ v₁ v₂ v₃) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K v' : ℝ, 0 < K ∧ 0 < v' ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ M * √n →
      ∀ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p → ∀ w : ℂ, |Real.log ‖w‖| ≤ v' → w ≠ 0 →
        ‖(∫ t in strip v₁, conj (edgeF Qh Eh Gh n k (eexp t.1 t.2)) *
            (kernelPoly n p (ψ w)).eval (ψ (eexp t.1 t.2)) *
              ((χ t.1 * edgeDens Q ψ n t : ℝ) : ℂ)) - conj (edgeF Qh Eh Gh n k w)‖ *
          √(weight Q n (ψ w)) ≤ K / n := by
  have hψ := hP.chart
  have hv₂ := hχ.v₂_pos
  have hv₂₁ : v₂ < v₁ := hχ.v₂_lt.trans hχ.v₃_lt
  have h13 : Real.exp (-v₁) < Real.exp (-v₃) := Real.exp_lt_exp.2 (by linarith [hχ.v₃_lt])
  have h12 : Real.exp (-v₁) < Real.exp (-v₂) := Real.exp_lt_exp.2 (by linarith)
  have hρ₂ : ρ₀ < Real.exp (-v₂) := h.radius_lt.trans h12
  -- the polynomials
  obtain ⟨φ, hφ⟩ := hψ.exists_inverse
  obtain ⟨τ, hτ, hτs, hτψ, hτL⟩ := hψ.exists_cutoff hφ h.radius_lt hχ hχs
  have hTV : ψ '' {ζ : ℂ | Real.exp (-v₃) ≤ ‖ζ‖} ⊆ outer ψ v₁ :=
    image_mono fun ζ (hζ : Real.exp (-v₃) ≤ ‖ζ‖) => h13.trans_le hζ
  have hτ0 : ∀ z ∉ outer ψ v₁, τ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hc => hz (hTV (hτs hc))
  have hτ1 : ∀ z, ‖τ z‖ ≤ 1 := fun z => by
    by_cases hz : z ∈ outer ψ v₁
    · obtain ⟨ζ, hζ, rfl⟩ := hz
      rw [hτψ ζ hζ, norm_real, Real.norm_of_nonneg (hχ.nonneg _)]
      exact hχ.le_one _
    · rw [hτ0 z hz, norm_zero]; exact zero_le_one
  obtain ⟨K₁, hK₁, n₁, hn₁, H₁⟩ := h.exists_polynomial_edgeF hP hφ hv₂ hχ.v₂_lt hχ.v₃_lt hτ hτs
    hτ1 hτL hM
  -- the neighbourhood of the boundary
  have hAv : ∀ ζ ∈ {ζ : ℂ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2)},
      Real.exp (-v₂) < ‖ζ‖ := fun ζ hζ => (Real.exp_lt_exp.2 (by linarith)).trans_le hζ.1
  have hK := (isCompact_norm_mem_Icc (Real.exp (-(v₂ / 2)))
    (Real.exp (v₂ / 2))).image_of_continuousOn (hψ.differentiableOn.continuousOn.mono
      fun ζ hζ => hρ₂.trans (hAv ζ hζ))
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open (hψ.isOpen_outer hρ₂) (image_mono hAv)
  obtain ⟨C₂, hC₂, Hsub⟩ := exists_norm_sq_mul_weight_le hP.contDiff hK
  obtain ⟨C₃, hC₃, Hd⟩ := exists_norm_corrKernel_self_le hP.contDiff hK
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((1 / δ) ^ 2)
  refine ⟨√(K₁ * C₃) + √(C₂ * K₁), v₂ / 2, by positivity, by positivity, max n₁ n₂,
    hn₁.trans (le_max_left _ _), fun n hn k hk hkM p hp w hw hw0 => ?_⟩
  have hn1 : 1 ≤ n := hn₁.trans ((le_max_left _ _).trans hn)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hw' := norm_pos_iff.2 hw0
  have hwA : w ∈ {ζ : ℂ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2)} :=
    ⟨(Real.le_log_iff_exp_le hw').1 (abs_le.1 hw).1, (Real.log_le_iff_le_exp hw').1 (abs_le.1 hw).2⟩
  have hwK : ψ w ∈ ψ '' {ζ : ℂ | Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2)} :=
    ⟨w, hwA, rfl⟩
  obtain ⟨hgc, P, hPd, hPi, hPI⟩ := H₁ n ((le_max_left _ _).trans hn) k hk hkM
  set g : ℂ → ℂ := fun z => τ z * edgeF Qh Eh Gh n k (φ z) with hg
  have hgψ : ∀ ζ, Real.exp (-v₁) < ‖ζ‖ →
      g (ψ ζ) = (χ (Real.log ‖ζ‖) : ℂ) * edgeF Qh Eh Gh n k ζ := fun ζ hζ => by
    simp only [hg, hτψ ζ hζ, (hφ ζ (h.radius_lt.trans hζ)).1]
  have hgψ1 : ∀ ζ, Real.exp (-v₂) < ‖ζ‖ → g (ψ ζ) = edgeF Qh Eh Gh n k ζ := fun ζ hζ => by
    rw [hgψ ζ (h12.trans hζ), hχ.eq_one, ofReal_one, one_mul]
    exact ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hζ)).2 hζ).le
  set E := ∫ z, ‖g z - P.eval z‖ ^ 2 * weight Q n z
  have hww : 0 < weight Q n (ψ w) := Real.exp_pos _
  -- the pairing
  have t1 : ‖∫ z, g z * conj ((kernelPoly n p (ψ w)).eval z) * (weight Q n z : ℂ) ∂dA -
      P.eval (ψ w)‖ * √(weight Q n (ψ w)) ≤ √(K₁ * C₃) / n := by
    refine (hp.norm_integral_sub_eval_le hP.contDiff.continuous hgc hPd hPi (ψ w)).trans ?_
    rw [← Real.sqrt_mul (integral_nonneg fun z => by unfold weight; positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ K₁ / n ^ 4 * (C₃ * n) := by
          gcongr
          exact Hd n hn1 p hp _ hwK
      _ = K₁ * C₃ / n ^ 2 / n := by field_simp
      _ ≤ _ := div_le_self (by positivity) hn1'
  -- the value at `w`
  have hr : 1 / √(n : ℝ) < δ := by
    rw [one_div_lt (by positivity) hδ]
    refine Real.lt_sqrt_of_sq_lt (hn₂.trans_le ?_)
    exact_mod_cast (le_max_right _ _).trans hn
  have hball : ball (ψ w) (1 / √n) ⊆ outer ψ v₂ :=
    ((ball_subset_ball hr.le).trans (ball_subset_thickening hwK δ)).trans hδU
  have hgd : DifferentiableOn ℂ (fun z => g z - P.eval z) (outer ψ v₂) := by
    have h1 : DifferentiableOn ℂ (fun z => edgeF Qh Eh Gh n k (φ z)) (outer ψ v₂) := by
      rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨e1, e2⟩ := hφ ζ (hρ₂.trans hζ)
      have e3 : DifferentiableAt ℂ (edgeF Qh Eh Gh n k) (φ (ψ ζ)) := by
        rw [e1]; exact h.differentiableAt_edgeF n k (h12.trans hζ)
      exact (e3.comp (ψ ζ) e2).differentiableWithinAt
    refine (h1.congr ?_).sub P.differentiable.differentiableOn
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [hgψ1 ζ hζ, (hφ ζ (hρ₂.trans hζ)).1]
  have t2 : ‖g (ψ w) - P.eval (ψ w)‖ * √(weight Q n (ψ w)) ≤ √(C₂ * K₁) / n := by
    have h1 := Hsub n hn1 (ψ w) hwK _ (hgd.mono hball) hPi.integrableOn
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hww.le, div_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ C₂ * n * E := h1.trans (by
          gcongr
          exact setIntegral_le_integral hPi (ae_of_all _ fun z => by
            simp only [Pi.zero_apply]; unfold weight; positivity))
      _ ≤ C₂ * n * (K₁ / n ^ 4) := by gcongr
      _ = C₂ * K₁ / n ^ 2 / n := by field_simp
      _ ≤ _ := div_le_self (by positivity) hn1'
  have hg0 : ∀ z ∉ outer ψ v₁, g z = 0 := fun z hz => by simp only [hg, hτ0 z hz, zero_mul]
  rw [setIntegral_strip_eq_conj hψ h.radius_lt hg0 hgψ (fun z => (kernelPoly n p (ψ w)).eval z) n,
    ← map_sub, norm_conj, ← hgψ1 w (hAv w hwA)]
  set I := ∫ z, g z * conj ((kernelPoly n p (ψ w)).eval z) * (weight Q n z : ℂ) ∂dA
  have h3 : ‖I - g (ψ w)‖ ≤ ‖I - P.eval (ψ w)‖ + ‖g (ψ w) - P.eval (ψ w)‖ := by
    rw [norm_sub_rev (g (ψ w))]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc _ ≤ (‖I - P.eval (ψ w)‖ + ‖g (ψ w) - P.eval (ψ w)‖) * √(weight Q n (ψ w)) := by gcongr
    _ ≤ √(K₁ * C₃) / n + √(C₂ * K₁) / n := by rw [add_mul]; exact add_le_add t1 t2
    _ = _ := by ring

end Edge
end CS
