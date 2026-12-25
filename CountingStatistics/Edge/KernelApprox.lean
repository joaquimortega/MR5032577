/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.KernelPoly
import CountingStatistics.Edge.Expansion
import CountingStatistics.Edge.Remainder
import CountingStatistics.Edge.Reproducing
import TauCeti.Topology.MetricSpace.Annulus

/-!
# The kernel near the boundary is a sum of the functions `F_k`

Blueprint: `blueprint/M19_EdgeKernel.md`, 7.1. The expansion of `k_w` in the functions `F_k`, the
estimate of the remainder and the reproducing property of `χ F_k` give
`K_n(z, w) ≈ e^{-n(Q(z)+Q(w))/2} ∑_{k ≤ M√n} F_k(z) conj F_k(w)` at distance `O(n^{-1/2})` of `∂S`.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped Topology Real ComplexConjugate

namespace CS

/-- `√(e^{-nQ(z)}) √(e^{-nQ(w)}) = e^{-n(Q(z)+Q(w))/2}`. -/
theorem sqrt_weight_mul (Q : ℂ → ℝ) (n : ℕ) (z w : ℂ) :
    √(weight Q n z) * √(weight Q n w) = Real.exp (-(n * (Q z + Q w)) / 2) := by
  rw [weight, weight, ← Real.exp_half, ← Real.exp_half, ← Real.exp_add]
  congr 1; ring

namespace Edge

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν ψ Qh Eh Gh : ℂ → ℂ} {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ}

/-- The closed annulus `e^{-b} ≤ |ζ| ≤ e^b` is compact. -/
theorem isCompact_annulus (b : ℝ) :
    IsCompact {ζ : ℂ | Real.exp (-b) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b} := by
  simpa only [dist_zero_right] using
    Metric.isCompact_annulus (0 : ℂ) (Real.exp (-b)) (Real.exp b)

/-- `|ψ'|` is bounded from below near the unit circle. -/
theorem _root_.CS.IsExteriorChart.exists_le_norm_deriv (hψ : IsExteriorChart S ν ψ ρ₀) {b : ℝ}
    (hb : 0 ≤ b) (hρ : ρ₀ < Real.exp (-b)) :
    ∃ m : ℝ, 0 < m ∧ ∀ ζ : ℂ, Real.exp (-b) ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → m ≤ ‖deriv ψ ζ‖ := by
  have hA := isCompact_annulus b
  have hne : {ζ : ℂ | Real.exp (-b) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b}.Nonempty :=
    ⟨1, by rw [norm_one]; exact Real.exp_le_one_iff.2 (by linarith),
      by rw [norm_one]; exact Real.one_le_exp hb⟩
  have hsub : {ζ : ℂ | Real.exp (-b) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b} ⊆ {ζ | ρ₀ < ‖ζ‖} :=
    fun ζ hζ => hρ.trans_le hζ.1
  obtain ⟨ζ₁, hζ₁, hmin⟩ := hA.exists_isMinOn hne
    ((hψ.differentiableOn.deriv hψ.isOpen_domain).continuousOn.mono hsub).norm
  exact ⟨‖deriv ψ ζ₁‖, norm_pos_iff.2 (hψ.deriv_ne_zero (hρ.trans_le hζ₁.1)),
    fun ζ h1 h2 => hmin ⟨h1, h2⟩⟩

/-- The strip density at distance `T / √n` of the boundary. -/
theorem stripW_le_of_abs_le {D L G : ℝ → ℝ → ℝ} (h : IsStripData D L G a v₁ c₀ C a₀ a₂)
    {M T : ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : (k : ℝ) ≤ M * √n)
    {v θ : ℝ} (hv : |v| ≤ T / √n) (hv₁ : |v| ≤ v₁ / 2) :
    stripW D L G n k v θ ≤ (√(2 * π))⁻¹ * π⁻¹ * √n *
      Real.exp (2 * M * T + (C + v₁) + M ^ 2 * C) := by
  have h0 := h.v₁_pos
  have hC : 0 ≤ C := (h.a₀_pos.le.trans (h.a_ge 0)).trans (h.a_le 0)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv' : -v₁ ≤ v := by linarith [(abs_le.1 hv₁).1]
  have hD : 0 ≤ D v θ := by
    refine le_trans ?_ (h.D_ge v θ hv')
    have := h.c₀_pos
    positivity
  have h1 : 0 ≤ n * D v θ := mul_nonneg hn0.le hD
  have h2 : -(2 * k * v) ≤ 2 * M * T := by
    have e1 : (k : ℝ) * |v| ≤ M * √n * (T / √n) :=
      mul_le_mul hk hv (abs_nonneg _) (by positivity)
    have e2 : M * √n * (T / √n) = M * T := by field_simp
    have e3 : -(k * v) ≤ (k : ℝ) * |v| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs v) (Nat.cast_nonneg k)
    linarith
  have h3 : L v θ ≤ C + v₁ := (h.L_le v θ hv').trans (by linarith)
  have h5 : (k : ℝ) ^ 2 / n ≤ M ^ 2 := by
    rw [div_le_iff₀ hn0]
    have := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
    rwa [mul_pow, Real.sq_sqrt hn0.le] at this
  have h4 : (k : ℝ) ^ 2 / n * G v θ ≤ M ^ 2 * C :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.G_le v θ hv')) (by positivity)).trans
      (mul_le_mul_of_nonneg_right h5 hC)
  unfold stripW
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  linarith

/-- `|F_k|² e^{-nQ} ≤ K √n` at distance `O(n^{-1/2})` of the boundary. -/
theorem IsEdgeModel.exists_norm_sq_edgeF_le (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    (hψ : IsExteriorChart S ν ψ ρ₀) {M T : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → T / √n ≤ v₁ / 2 → ∀ k : ℕ, (k : ℝ) ≤ M * √n →
      ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| ≤ T / √n →
        ‖edgeF Qh Eh Gh n k ζ‖ ^ 2 * weight Q n (ψ ζ) ≤ K * √n := by
  have hv₁ := h.stripData.v₁_pos
  obtain ⟨m, hm0, hm⟩ := hψ.exists_le_norm_deriv (b := v₁ / 2) (by linarith)
    (h.radius_lt.trans (Real.exp_lt_exp.2 (by linarith)))
  set B := Real.exp (2 * M * T + (C + v₁) + M ^ 2 * C) with hB
  refine ⟨(√(2 * π))⁻¹ * B * Real.exp v₁ / m ^ 2, by positivity,
    fun n hn hTn k hk ζ hζ0 hζ => ?_⟩
  obtain ⟨θ, hθ, he⟩ := exists_eexp hζ0
  have hv' := abs_le.1 (hζ.trans hTn)
  have hp : ((Real.log ‖ζ‖, θ) : ℝ × ℝ) ∈ strip v₁ := ⟨by simp only [mem_Ioi]; linarith, hθ⟩
  have key := h.norm_sq_mul_edgeDens (fun ζ hζ => hψ.deriv_ne_zero hζ) n k hp
  simp only [edgeDens] at key
  rw [← he] at key
  have hW := stripW_le_of_abs_le h.stripData hM hn hk (θ := θ) hζ (hζ.trans hTn)
  rw [← hB, ← key] at hW
  have h2 := norm_pos_iff.2 hζ0
  have hmζ : m ≤ ‖deriv ψ ζ‖ := hm ζ ((Real.le_log_iff_exp_le h2).1 hv'.1)
    ((Real.log_le_iff_le_exp h2).1 hv'.2)
  have hlow : m ^ 2 * Real.exp (-v₁) ≤ ‖deriv ψ ζ‖ ^ 2 * Real.exp (2 * Real.log ‖ζ‖) :=
    mul_le_mul (pow_le_pow_left₀ hm0.le hmζ 2) (Real.exp_le_exp.2 (by linarith))
      (Real.exp_pos _).le (sq_nonneg _)
  have h8 : Real.exp (-v₁) * Real.exp v₁ = 1 := by rw [← Real.exp_add]; simp
  have hw0 : 0 < weight Q n (ψ ζ) := Real.exp_pos _
  generalize weight Q n (ψ ζ) = w at *
  generalize ‖edgeF Qh Eh Gh n k ζ‖ ^ 2 = X at *
  generalize ‖deriv ψ ζ‖ ^ 2 * Real.exp (2 * Real.log ‖ζ‖) = J at *
  rcases lt_or_ge (X * w) 0 with hX | hX
  · exact hX.le.trans (by positivity)
  have h6 : X * w * (m ^ 2 * Real.exp (-v₁)) ≤ (√(2 * π))⁻¹ * √n * B := by
    have h7 := mul_le_mul_of_nonneg_left hW Real.pi_pos.le
    have hπ := Real.pi_pos.ne'
    calc _ ≤ X * w * J := mul_le_mul_of_nonneg_left hlow hX
      _ = π * (X * (J * (π⁻¹ * w))) := by field_simp
      _ ≤ _ := h7
      _ = _ := by field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc X * w * m ^ 2 = X * w * (m ^ 2 * Real.exp (-v₁)) * Real.exp v₁ := by
        rw [mul_assoc (X * w), mul_assoc (m ^ 2), h8, mul_one]
    _ ≤ (√(2 * π))⁻¹ * √n * B * Real.exp v₁ :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = _ := by ring

/-- **The kernel near the boundary** (M19, 7.1). The constants `C₂, C₁` do not depend on `M, T`. -/
theorem IsEdgeModel.exists_corrKernel_sub_le (hP : EdgePotential Q ν ψ ρ₀)
    (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) {χ : ℝ → ℝ} {v₂ v₃ : ℝ}
    (hχ : IsStripCutoff χ v₁ v₂ v₃) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) :
    ∃ C₂ C₁ : ℝ, 0 < C₂ ∧ 0 < C₁ ∧ ∀ T M : ℝ, 0 ≤ M → T ≤ M / C₁ →
      ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p →
        ∀ ζ ω : ℂ, ζ ≠ 0 → ω ≠ 0 → |Real.log ‖ζ‖| ≤ T / √n → |Real.log ‖ω‖| ≤ T / √n →
          ‖corrKernel Q n p (ψ ζ) (ψ ω) - (√(weight Q n (ψ ζ)) * √(weight Q n (ψ ω)) : ℝ) *
            ∑ j ∈ Finset.range ⌊M * √n⌋₊,
              edgeF Qh Eh Gh n (j + 1) ζ * conj (edgeF Qh Eh Gh n (j + 1) ω)‖ ≤
            C₂ * n * Real.exp ((-(M ^ 2 / C₁) + 2 * T * (M + 1)) / 2) + K * n / √(√n) := by
  have hψ := hP.chart
  have hv₂ := hχ.v₂_pos
  have hv₂₁ : v₂ < v₁ := hχ.v₂_lt.trans hχ.v₃_lt
  -- the diagonal bound on the image of an annulus
  have hA := isCompact_annulus (v₂ / 2)
  have hKc := hA.image_of_continuousOn (hψ.differentiableOn.continuousOn.mono
    fun ζ hζ => (h.radius_lt.trans (Real.exp_lt_exp.2 (by linarith))).trans_le hζ.1)
  obtain ⟨C₃, hC₃, Hd⟩ := exists_norm_corrKernel_self_le hP.contDiff hKc
  obtain ⟨K₁, C₁, hK₁, hC₁, n₁, hn₁, H₁⟩ := h.exists_norm_sq_edgeRem_le hP.contDiff hψ hχ
  refine ⟨√(4 * K₁ * C₃), C₁, by positivity, hC₁, fun T M hM hTM => ?_⟩
  obtain ⟨K₂, hK₂, n₂, -, H₂⟩ := h.exists_expansion hP.contDiff.continuous hψ
    (fun ζ hζ => hψ.deriv_ne_zero hζ) hχ hM
  obtain ⟨K₃, v', hK₃, hv', n₃, -, H₃⟩ := h.exists_reproducing_le hP hχ hχs hM
  obtain ⟨K₄, hK₄, H₄⟩ := h.exists_norm_sq_edgeF_le hψ (T := T) hM
  -- `n` large
  have hlim : ∀ A : ℝ, Tendsto (fun n : ℕ => A / √n) atTop (𝓝 0) := fun A =>
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop A
  obtain ⟨n₄, hn₄⟩ := eventually_atTop.1
    (((hlim T).eventually_le_const hv').and (((hlim T).eventually_le_const (half_pos hv₂)).and
      ((hlim (M / C₁)).eventually_le_const (half_pos hv₂))))
  refine ⟨K₂ * √C₃ * √(M * K₄) + K₃ * M * √K₄ + 1, by positivity,
    max (max n₁ n₂) (max n₃ n₄), hn₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n hn p hp ζ ω hζ0 hω0 hζ hω => ?_⟩
  have g₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have g₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have g₃ : n₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨b1, b2, b3⟩ := hn₄ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hn1 : 1 ≤ n := hn₁.trans g₁
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnR
  have hsn0 : 0 < √(n : ℝ) := by linarith
  have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have hqn : 1 ≤ √(√(n : ℝ)) := Real.one_le_sqrt.2 hsn
  have hqn0 : 0 < √(√(n : ℝ)) := by linarith
  set N := ⌊M * √n⌋₊
  have hNM : (N : ℝ) ≤ M * √n := Nat.floor_le (by positivity)
  have hNM' : M * √n ≤ N + 1 := (Nat.lt_floor_add_one _).le
  set q := kernelPoly n p (ψ ω) with hq
  obtain ⟨hqi, hqI⟩ := integrable_norm_sq_kernelPoly hp (ψ ω)
  have hqi' := integrable_dA_iff.1 hqi
  have hannulus : ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| ≤ T / √n →
      Real.exp (-(v₂ / 2)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (v₂ / 2) := fun ζ h0 hζ => by
    have h1 := abs_le.1 (hζ.trans b2)
    have h2 := norm_pos_iff.2 h0
    exact ⟨(Real.le_log_iff_exp_le h2).1 h1.1, (Real.log_le_iff_le_exp h2).1 h1.2⟩
  set wz := weight Q n (ψ ζ)
  set ww := weight Q n (ψ ω) with hww
  have hwz0 : 0 < wz := Real.exp_pos _
  have hww0 : 0 < ww := Real.exp_pos _
  -- the norm of `k_w`
  set A := ∫ t in strip v₁, ‖q.eval (ψ (eexp t.1 t.2))‖ ^ 2 * (χ t.1 * edgeDens Q ψ n t)
  have hAw : A * ww ≤ C₃ * n := by
    have h1 := (h.integrableOn_comp hψ hχ hqi').2
    have h2 : π⁻¹ * ∫ z, ‖q.eval z‖ ^ 2 * weight Q n z =
        ‖corrKernel Q n p (ψ ω) (ψ ω)‖ * Real.exp (n * Q (ψ ω)) := by
      rw [← hqI, integral_dA, smul_eq_mul]
    rw [h2] at h1
    have h3 : Real.exp (n * Q (ψ ω)) * ww = 1 := by
      rw [hww, weight, ← Real.exp_add]; simp
    calc A * ww ≤ ‖corrKernel Q n p (ψ ω) (ψ ω)‖ * Real.exp (n * Q (ψ ω)) * ww := by gcongr
      _ = ‖corrKernel Q n p (ψ ω) (ψ ω)‖ := by rw [mul_assoc, h3, mul_one]
      _ ≤ _ := Hd n hn1 p hp _ ⟨ω, hannulus ω hω0 hω, rfl⟩
  -- the expansion
  obtain ⟨c, Y, hY, hexp, hYi, hYA, hcoef⟩ := H₂ n g₂ N hNM q (degree_kernelPoly_lt hp _) hqi'
  set I : ℕ → ℂ := fun j => ∫ t in strip v₁,
    conj (edgeF Qh Eh Gh n (j + 1) (eexp t.1 t.2)) * q.eval (ψ (eexp t.1 t.2)) *
      ((χ t.1 * edgeDens Q ψ n t : ℝ) : ℂ)
  set F : ℕ → ℂ → ℂ := fun j ζ => edgeF Qh Eh Gh n (j + 1) ζ with hF
  have hjM : ∀ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ≤ M * √n := fun j hj =>
    (Nat.cast_le.2 (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).trans hNM
  have hFz : ∀ j ∈ Finset.range N, ‖F j ζ‖ ^ 2 * wz ≤ K₄ * √n := fun j hj =>
    H₄ n hn1 (b2.trans (by linarith)) (j + 1) (hjM j hj) ζ hζ0 hζ
  have hFz' : ∀ j ∈ Finset.range N, ‖F j ζ‖ * √wz ≤ √K₄ * √(√n) := fun j hj => by
    rw [← Real.sqrt_mul hK₄.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hwz0.le]
    exact hFz j hj
  -- the difference
  have hdiff : corrKernel Q n p (ψ ζ) (ψ ω) - (√wz * √ww : ℝ) *
      ∑ j ∈ Finset.range N, F j ζ * conj (F j ω) =
      (√wz * √ww : ℝ) * ∑ j ∈ Finset.range N, (c j - I j) * F j ζ +
      (√wz * √ww : ℝ) * ∑ j ∈ Finset.range N, (I j - conj (F j ω)) * F j ζ +
      (√wz * √ww : ℝ) * edgeRem Y n N ζ := by
    rw [corrKernel_eq_kernelPoly, ← sqrt_weight_mul, ← hq, hexp ζ hζ0, ← mul_add, ← mul_add,
      ← mul_sub]
    congr 1
    rw [← Finset.sum_add_distrib, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [hF]; ring
  have hs0 : 0 ≤ √wz * √ww := by positivity
  -- the coefficients
  have t1 : ‖((√wz * √ww : ℝ) : ℂ) * ∑ j ∈ Finset.range N, (c j - I j) * F j ζ‖ ≤
      K₂ * √C₃ * √(M * K₄) * n / √(√n) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs0]
    have h1 : ‖∑ j ∈ Finset.range N, (c j - I j) * F j ζ‖ ≤
        √(∑ j ∈ Finset.range N, ‖c j - I j‖ ^ 2) * √(∑ j ∈ Finset.range N, ‖F j ζ‖ ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h2 : √wz * √(∑ j ∈ Finset.range N, ‖F j ζ‖ ^ 2) ≤ √(M * K₄) * √n := by
      rw [← Real.sqrt_mul hwz0.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_comm, Finset.sum_mul]
      calc _ ≤ ∑ _j ∈ Finset.range N, K₄ * √n := Finset.sum_le_sum hFz
        _ = N * (K₄ * √n) := by simp
        _ ≤ M * √n * (K₄ * √n) := by gcongr
        _ = M * K₄ * (√n * √n) := by ring
        _ = _ := by rw [hsq]
    have h3 : √ww * √A ≤ √C₃ * √n := by
      rw [← Real.sqrt_mul hww0.le, ← Real.sqrt_mul hC₃.le, mul_comm ww]
      exact Real.sqrt_le_sqrt hAw
    calc _ ≤ √wz * √ww * (K₂ / √(√n) * √A * √(∑ j ∈ Finset.range N, ‖F j ζ‖ ^ 2)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = K₂ / √(√n) * (√ww * √A) * (√wz * √(∑ j ∈ Finset.range N, ‖F j ζ‖ ^ 2)) := by ring
      _ ≤ K₂ / √(√n) * (√C₃ * √n) * (√(M * K₄) * √n) := by gcongr
      _ = K₂ * √C₃ * √(M * K₄) * (√n * √n) / √(√n) := by ring
      _ = _ := by rw [hsq]
  -- the reproducing property
  have t2 : ‖((√wz * √ww : ℝ) : ℂ) * ∑ j ∈ Finset.range N, (I j - conj (F j ω)) * F j ζ‖ ≤
      K₃ * M * √K₄ * n / √(√n) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs0]
    calc _ ≤ √wz * √ww * ∑ j ∈ Finset.range N, ‖I j - conj (F j ω)‖ * ‖F j ζ‖ := by
          gcongr
          exact (norm_sum_le _ _).trans (by simp only [norm_mul]; rfl)
      _ = ∑ j ∈ Finset.range N, (‖I j - conj (F j ω)‖ * √ww) * (‖F j ζ‖ * √wz) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ _j ∈ Finset.range N, K₃ / n * (√K₄ * √(√n)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine mul_le_mul (H₃ n g₃ (j + 1) (Nat.le_add_left 1 j) (hjM j hj) p hp ω
            (hω.trans b1) hω0) (hFz' j hj)
            (by positivity) (by positivity)
      _ = N * (K₃ / n * (√K₄ * √(√n))) := by simp
      _ ≤ M * √n * (K₃ / n * (√K₄ * √(√n))) := by gcongr
      _ ≤ K₃ * M * √K₄ * n / √(√n) := by
          rw [le_div_iff₀ hqn0]
          have e1 : √(√(n : ℝ)) * √(√n) = √n := Real.mul_self_sqrt hsn0.le
          calc _ = K₃ * M * √K₄ * (√n * (√(√n) * √(√n)) / n) := by ring
            _ = K₃ * M * √K₄ * 1 := by rw [e1, hsq, div_self hn0.ne']
            _ ≤ _ := by gcongr
  -- the remainder
  have t3 : ‖((√wz * √ww : ℝ) : ℂ) * edgeRem Y n N ζ‖ ≤
      √(4 * K₁ * C₃) * n * Real.exp ((-(M ^ 2 / C₁) + 2 * T * (M + 1)) / 2) := by
    obtain ⟨θ, -, he⟩ := exists_eexp hζ0
    have h1 := H₁ n g₁ N Y hY hYi (M / C₁) (by positivity) b3 (Real.log ‖ζ‖) θ
      (hζ.trans (by gcongr))
    rw [← he] at h1
    have h2 : C₁ * (M / C₁) ^ 2 - 2 * (N + 1) * (M / C₁ / √n) + 2 * (N + 1) * |Real.log ‖ζ‖| ≤
        -(M ^ 2 / C₁) + 2 * T * (M + 1) := by
      have e1 : C₁ * (M / C₁) ^ 2 = M ^ 2 / C₁ := by field_simp
      have e2 : 2 * (M ^ 2 / C₁) ≤ 2 * (N + 1) * (M / C₁ / √n) := by
        calc 2 * (M ^ 2 / C₁) = 2 * (M * √n) * (M / C₁ / √n) := by field_simp
          _ ≤ _ := by gcongr
      have e3 : 2 * (N + 1) * |Real.log ‖ζ‖| ≤ 2 * T * (M + 1) := by
        calc 2 * (N + 1) * |Real.log ‖ζ‖| ≤ 2 * (M * √n + √n) * (T / √n) := by gcongr
          _ = 2 * T * (M + 1) := by field_simp
      linarith
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs0]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h3 : Real.exp ((-(M ^ 2 / C₁) + 2 * T * (M + 1)) / 2) ^ 2 =
        Real.exp (-(M ^ 2 / C₁) + 2 * T * (M + 1)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hwz0.le, Real.sq_sqrt hww0.le,
      Real.sq_sqrt (by positivity), h3]
    have h5 : ‖edgeRem Y n N ζ‖ ^ 2 * wz ≤
        K₁ * n * Real.exp (-(M ^ 2 / C₁) + 2 * T * (M + 1)) * (4 * A) :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)) hYA
        (integral_nonneg fun t => mul_nonneg (sq_nonneg _)
          (mul_nonneg (hχ.nonneg _) (edgeDens_nonneg _ _ _ _))) (by positivity))
    calc wz * ww * ‖edgeRem Y n N ζ‖ ^ 2 = ‖edgeRem Y n N ζ‖ ^ 2 * wz * ww := by ring
      _ ≤ K₁ * n * Real.exp (-(M ^ 2 / C₁) + 2 * T * (M + 1)) * (4 * A) * ww :=
          mul_le_mul_of_nonneg_right h5 hww0.le
      _ = 4 * K₁ * n * Real.exp (-(M ^ 2 / C₁) + 2 * T * (M + 1)) * (A * ww) := by ring
      _ ≤ 4 * K₁ * n * Real.exp (-(M ^ 2 / C₁) + 2 * T * (M + 1)) * (C₃ * n) := by gcongr
      _ = _ := by ring
  rw [hdiff]
  refine (norm_add₃_le).trans ?_
  have h4 : 0 ≤ (n : ℝ) / √(√n) := by positivity
  calc _ ≤ K₂ * √C₃ * √(M * K₄) * n / √(√n) + K₃ * M * √K₄ * n / √(√n) +
        √(4 * K₁ * C₃) * n * Real.exp ((-(M ^ 2 / C₁) + 2 * T * (M + 1)) / 2) :=
        add_le_add (add_le_add t1 t2) t3
    _ ≤ _ := by
        have : (K₂ * √C₃ * √(M * K₄) + K₃ * M * √K₄ + 1) * n / √(√n) =
          K₂ * √C₃ * √(M * K₄) * n / √(√n) + K₃ * M * √K₄ * n / √(√n) + n / √(√n) := by ring
        rw [this]; linarith

end Edge
end CS
