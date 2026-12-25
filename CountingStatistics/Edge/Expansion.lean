/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Density
import CountingStatistics.Edge.Strip
import CountingStatistics.Edge.WeightedPeeling

/-!
# The expansion of a polynomial in the functions `F_k`: estimates

Blueprint: `blueprint/M19_EdgeKernel.md`, 5.2. The heart (`Edge/Strip.lean`)
gives the almost orthogonality needed in the peeling lemma.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped Topology Real ComplexConjugate

namespace CS
namespace Edge

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν ψ Qh Eh Gh : ℂ → ℂ} {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ}

/-- **The expansion of a polynomial in the functions `F_k`** (M19, 5.2), with the peeling lemma. -/
theorem IsEdgeModel.exists_expansion (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hQ : Continuous Q) (hψ : IsExteriorChart S ν ψ ρ₀) (hψ' : ∀ ζ, ρ₀ < ‖ζ‖ → deriv ψ ζ ≠ 0)
    {χ : ℝ → ℝ} {v₂ v₃ : ℝ} (hχ : IsStripCutoff χ v₁ v₂ v₃) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ N : ℕ, (N : ℝ) ≤ M * √n → ∀ q : ℂ[X],
      q.degree < n → Integrable (fun z => ‖q.eval z‖ ^ 2 * weight Q n z) →
      ∃ (c : ℕ → ℂ) (Y : ℂ → ℂ), DifferentiableOn ℂ Y (ball 0 R) ∧
        (∀ ζ ≠ 0, q.eval (ψ ζ) = ∑ j ∈ Finset.range N, c j * edgeF Qh Eh Gh n (j + 1) ζ +
          edgeRem Y n N ζ) ∧
        IntegrableOn (fun p : ℝ × ℝ => ‖edgeRem Y n N (eexp p.1 p.2)‖ ^ 2 *
          (χ p.1 * edgeDens Q ψ n p)) (strip v₁) ∧
        ∫ p in strip v₁, ‖edgeRem Y n N (eexp p.1 p.2)‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p) ≤
          4 * ∫ p in strip v₁, ‖q.eval (ψ (eexp p.1 p.2))‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p) ∧
        √(∑ j ∈ Finset.range N, ‖c j - ∫ p in strip v₁,
            conj (edgeF Qh Eh Gh n (j + 1) (eexp p.1 p.2)) * q.eval (ψ (eexp p.1 p.2)) *
              ((χ p.1 * edgeDens Q ψ n p : ℝ) : ℂ)‖ ^ 2) ≤
          K / √(√n) * √(∫ p in strip v₁,
            ‖q.eval (ψ (eexp p.1 p.2))‖ ^ 2 * (χ p.1 * edgeDens Q ψ n p)) := by
  obtain ⟨K₁, hK₁, n₁, hn₁, H₁⟩ :=
    exists_norm_setIntegral_strip_le h.stripData hχ h.exp_lt hM
  obtain ⟨K₂, -, n₂, -, H₂⟩ := exists_abs_setIntegral_strip_sub_one_le h.stripData hχ hM
  set K₀ := max K₁ K₂
  have hK₀p : 0 < K₀ := lt_max_of_lt_left hK₁
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge ((16 * (K₀ * (√M + 1))) ^ 4)
  refine ⟨20 * (K₀ * (√M + 1)), by positivity, max (max n₁ n₂) n₃,
    hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun n hn N hN q hq hqi => ?_⟩
  have hnn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn1 : 1 ≤ n := hn₁.trans hnn₁
  have hn0 : 0 < n := hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨Y, hY, hqY⟩ := exists_edgeY hψ.radius_pos h.radius_pos h.le_radius
    hψ.differentiableOn hψ.tendsto_div hq
  set E : ℕ → ℂ → ℂ := edgeE Qh Eh Gh n with hE
  have dE : ∀ k, DifferentiableOn ℂ (E k) (ball 0 R) := h.differentiableOn_edgeE n
  have E0 : ∀ k s, E k s ≠ 0 := edgeE_ne_zero hn0
  -- the functions of the peeling lemma
  set e : ℕ → ℝ × ℝ → ℂ := fun j p => edgeF Qh Eh Gh n (j + 1) (eexp p.1 p.2) with he
  set x : ℕ → ℝ × ℝ → ℂ := fun j p => peelX E Y n j (eexp p.1 p.2) with hx
  set ω : ℝ × ℝ → ℝ := fun p => χ p.1 * edgeDens Q ψ n p with hω
  have ω0 : ∀ p, 0 ≤ ω p := fun p => mul_nonneg (hχ.nonneg _) (edgeDens_nonneg _ _ _ _)
  have ωm : AEStronglyMeasurable ω (volume.restrict (strip v₁)) :=
    ((hχ.cont.comp continuous_fst).aestronglyMeasurable).mul
      ((h.continuousOn_edgeDens hQ hψ n).aestronglyMeasurable measurableSet_strip)
  have hx0 : ∀ p : ℝ × ℝ, x 0 p = q.eval (ψ (eexp p.1 p.2)) := fun p => by
    rw [hqY _ (eexp_ne_zero _ _)]
    simp [hx, peelX, peelY]
  have eW : ∀ (j : ℕ), ∀ p ∈ strip v₁, ‖e j p‖ ^ 2 * ω p =
      χ p.1 * stripW (edgeD Q ψ Qh) (edgeL ψ Eh) (edgeG Gh) n (j + 1) p.1 p.2 :=
    fun j p hp => by
      rw [← h.norm_sq_mul_edgeDens hψ' n (j + 1) hp]; simp only [he, hω]; ring
  have hkM : ∀ j < N, ((j + 1 : ℕ) : ℝ) ≤ M * √n := fun j hj =>
    (Nat.cast_le.2 (Nat.succ_le_of_lt hj)).trans hN
  -- the heart for a product `e_j g`
  have heart : ∀ j < N, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) → g 0 = 0 →
      ∀ y : ℝ × ℝ → ℂ, (∀ p, y p = e j p * g (eexp p.1 p.2)⁻¹) →
      IntegrableOn (fun p => ‖y p‖ ^ 2 * ω p) (strip v₁) ∧
      ‖∫ p in strip v₁, conj (e j p) * y p * (ω p : ℂ)‖ ≤
        K₀ / √n * √(∫ p in strip v₁, ‖y p‖ ^ 2 * ω p) := by
    intro j hj g hg hg0 y hy
    obtain ⟨i1, i2⟩ := H₁ n hnn₁ (j + 1) (hkM j hj) g hg hg0
    have c1 : EqOn (fun p : ℝ × ℝ => ‖g (eexp (-p.1) (-p.2))‖ ^ 2 *
        (χ p.1 * stripW (edgeD Q ψ Qh) (edgeL ψ Eh) (edgeG Gh) n (j + 1) p.1 p.2))
        (fun p => ‖y p‖ ^ 2 * ω p) (strip v₁) := fun p hp => by
      simp only [← eW j p hp, hy, norm_mul, mul_pow, inv_eexp]; ring
    have c2 : EqOn (fun p : ℝ × ℝ => g (eexp (-p.1) (-p.2)) *
        ((χ p.1 * stripW (edgeD Q ψ Qh) (edgeL ψ Eh) (edgeG Gh) n (j + 1) p.1 p.2 : ℝ) : ℂ))
        (fun p => conj (e j p) * y p * (ω p : ℂ)) (strip v₁) := fun p hp => by
      simp only [← eW j p hp, hy, inv_eexp]
      push_cast
      rw [← Complex.conj_mul']
      ring
    rw [setIntegral_congr_fun measurableSet_strip c1,
      setIntegral_congr_fun measurableSet_strip c2] at i2
    refine ⟨i1.congr_fun c1 measurableSet_strip, i2.trans ?_⟩
    gcongr
    exact le_max_left _ _
  have key := peeling_weighted (μ := volume.restrict (strip v₁)) (ω := ω) ω0 ωm (N := N)
    (e := e) (x := x) (c := peelC E Y) (ε := K₀ / √n) (δ := K₀ * (√M + 1) / √(√n))
    (by positivity) ?_ ?_ ?_ (fun j => h.aestronglyMeasurable_mul (dE (j + 1)) n (j + 1))
    (fun j => h.aestronglyMeasurable_mul
      (differentiableOn_peelY h.radius_pos dE hY j) n (j + 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨peelC E Y, peelY E Y N, differentiableOn_peelY h.radius_pos dE hY N, ?_, ?_, ?_, ?_⟩
    · intro ζ hζ
      have : ∀ m, q.eval (ψ ζ) = ∑ j ∈ Finset.range m, peelC E Y j * edgeF Qh Eh Gh n (j + 1) ζ +
          peelX E Y n m ζ := fun m => by
        induction m with
        | zero => rw [hqY ζ hζ]; simp [peelX, peelY]
        | succ m ih =>
          rw [ih, Finset.sum_range_succ, peelX_eq (fun k => E0 k 0) n m ζ, edgeF, hE]
          ring
      exact this N
    · rcases Nat.eq_zero_or_pos N with rfl | hN0
      · have := (h.integrableOn_comp hψ hχ hqi).1
        refine this.congr_fun (fun p _ => ?_) measurableSet_strip
        simp only [← hx0]
        rfl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
        obtain ⟨g, g1, g2, g3⟩ := exists_peelX_succ h.radius_pos dE E0 hY n m
        exact (heart m (Nat.lt_succ_self m) g g1 g2 (x (m + 1)) fun p => g3 _).1
    · have := key.1
      simp only [hx0] at this
      exact this
    · have := key.2
      simp only [hx0] at this
      rw [mul_div_assoc' 20 (K₀ * (√M + 1)) √(√n)] at this
      exact this
  · -- `√N ε ≤ δ`
    have h1 : √N ≤ √M * √(√n) := by
      rw [← Real.sqrt_mul hM]; exact Real.sqrt_le_sqrt hN
    have h2 : 0 < √(√n) := by positivity
    have h3 : √n = √(√n) * √(√n) := (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    calc √N * (K₀ / √n) ≤ √M * √(√n) * (K₀ / √n) := by gcongr
      _ = K₀ * √M / √(√n) := by
          have : ∀ t s : ℝ, 0 < t → s = t * t → √M * t * (K₀ / s) = K₀ * √M / t :=
            fun t s ht hs => by rw [hs]; field_simp
          exact this _ _ h2 h3
      _ ≤ _ := by gcongr; linarith
  · -- `ε ≤ δ`
    have h2 : 1 ≤ √(√n) := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hnR)
    have h3 : √n = √(√n) * √(√n) := (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    have h5 : √(√n) ≤ √n := by nlinarith
    calc K₀ / √n ≤ K₀ / √(√n) := div_le_div_of_nonneg_left hK₀p.le (by positivity) h5
      _ ≤ _ := by gcongr; nlinarith [Real.sqrt_nonneg M]
  · -- `δ ≤ 1/16`
    have h4 : (16 * (K₀ * (√M + 1))) ^ 4 ≤ n :=
      hn₃.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have h5 : 16 * (K₀ * (√M + 1)) ≤ √(√n) := by
      refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
      rw [← pow_mul]; exact h4
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro j hj
    have := (H₂ n hnn₂ (j + 1) (hkM j hj)).1
    exact this.congr_fun (fun p hp => (eW j p hp).symm) measurableSet_strip
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [hx0]
      exact (h.integrableOn_comp hψ hχ hqi).1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      obtain ⟨g, g1, g2, g3⟩ := exists_peelX_succ h.radius_pos dE E0 hY n m
      exact (heart m (Nat.lt_of_succ_le hj) g g1 g2 (x (m + 1)) fun p => g3 _).1
  · intro j _
    exact .of_forall fun p => peelX_eq (fun k => E0 k 0) n j _
  · intro j hj
    have h1 := (H₂ n hnn₂ (j + 1) (hkM j hj)).2
    rw [setIntegral_congr_fun measurableSet_strip fun p hp => eW j p hp]
    refine h1.trans ?_
    gcongr
    exact le_max_right _ _
  · intro j hj
    obtain ⟨g, g1, g2, g3⟩ := exists_peelX_succ h.radius_pos dE E0 hY n j
    exact (heart j hj g g1 g2 (x (j + 1)) fun p => g3 _).2
  · intro j hj b
    obtain ⟨g, g1, g2, g3⟩ := exists_sum_eq dE E0 n j N b
    exact (heart j hj g g1 g2 (fun p => ∑ i ∈ Finset.Ioo j N, b i * e i p) fun p => g3 _).2

end Edge
end CS
