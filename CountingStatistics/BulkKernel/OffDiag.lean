/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.Decay
import CountingStatistics.Obstacle.Basic

/-!
# The off-diagonal decay (17)

Blueprint: `blueprint/M18_BulkKernel.md`, §8: the pointwise bound with `Q` everywhere (8.1 and the
maximum principle at `∞`), then with the obstacle function `Q̌` (8.3).
-/

open MeasureTheory Metric Set Filter Complex Polynomial AnalysisToolkit
open scoped Topology ComplexConjugate Real

namespace CS

/-- A polynomial of degree `≤ N`, bounded by `m` on the unit circle, is `≤ m |z|^N` for
`|z| ≥ 1`. -/
theorem norm_eval_le_mul_pow {q : ℂ[X]} {N : ℕ} (hq : q.natDegree ≤ N) {m : ℝ}
    (hm : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ m) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ m * ‖z‖ ^ N := by
  have hrev : ∀ x : ℂ, x ≠ 0 → (reflect N q).eval x⁻¹ * x ^ N = q.eval x := fun x hx => by
    let := invertibleOfNonzero hx
    have := eval₂_reflect_mul_pow (RingHom.id ℂ) x N q hq
    rwa [invOf_eq_inv] at this
  have hball : ∀ u ∈ closure (ball (0 : ℂ) 1), ‖(reflect N q).eval u‖ ≤ m := fun u hu => by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (reflect N q).differentiable.diffContOnCl (fun v hv => ?_) hu
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere, dist_zero_right] at hv
    have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact one_pos)
    have h1 := hrev v⁻¹ (inv_ne_zero hv0)
    rw [inv_inv] at h1
    have h2 : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv, inv_one]
    have h3 := hm v⁻¹ h2
    rw [← h1, norm_mul, norm_pow, h2, one_pow, mul_one] at h3
    exact h3
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [← hrev z hz0, norm_mul, norm_pow]
  gcongr
  refine hball _ ?_
  rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_inv]
  exact inv_le_one_of_one_le₀ hz

/-- `log(|f|² + δ)` is of class `C²` and subharmonic for `f` a polynomial, `δ > 0`. -/
theorem contDiff_log_norm_sq_add (k : ℂ[X]) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 fun z : ℂ => Real.log (‖k.eval z‖ ^ 2 + δ) :=
  ((((k.differentiable.contDiff (n := 2)).restrict_scalars ℝ).norm_sq ℝ).add contDiff_const).log
    fun z => by positivity

theorem ddbar_log_norm_sq_add_nonneg (k : ℂ[X]) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    0 ≤ ddbar (fun z : ℂ => Real.log (‖k.eval z‖ ^ 2 + δ)) z := by
  have h1 : ContDiff ℝ 2 fun w : ℂ => Real.log (‖w‖ ^ 2 + δ) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).log fun w => by positivity
  have h2 := ddbar_comp_of_analyticAt (φ := fun w : ℂ => Real.log (‖w‖ ^ 2 + δ))
    (h := fun z => k.eval z) (z := z) h1.contDiffAt (k.differentiable.analyticAt z)
  have h3 := laplacian_log_normSq_add 1 0 hδ (k.eval z)
  simp only [one_mul, add_zero, mul_one] at h3
  rw [h2, ddbar, h3]
  positivity

variable {Q : ℂ → ℝ}

/-- A continuous function with the growth (2) is bounded below. -/
theorem exists_forall_le_of_growth (hQ : Continuous Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ b : ℝ, ∀ z, b ≤ Q z := by
  obtain ⟨C, R, hR⟩ := log_sub_le_of_growth hg
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂ) (max R 1)).exists_bound_of_continuousOn
    hQ.continuousOn
  refine ⟨min (-S) (-C), fun z => ?_⟩
  rcases le_or_gt ‖z‖ (max R 1) with h | h
  · exact (min_le_left _ _).trans (abs_le.1 (hS z (by simpa using h))).1
  · have h1 := hR z ((le_max_left _ _).trans h.le)
    have h2 : 0 ≤ Real.log (‖z‖ ^ 2) :=
      Real.log_nonneg (one_le_pow₀ ((le_max_right R 1).trans h.le))
    exact (min_le_right _ _).trans (by linarith)

/-- **From `Q` to the obstacle function** (blueprint M18, 8.3). -/
theorem norm_sq_eval_le_exp_obstacle (hQ : Continuous Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {L : Set ℂ} {c B d ε A : ℝ} {n : ℕ} (hn : 1 ≤ n) {Φ θ : ℂ → ℝ} {w : ℂ}
    (hm : IsSmoothMinorant Q L c B n Φ) (hΦ : ∀ z, obstacle Q z ≤ Φ z)
    (hθ : IsDecayExponent d ε A n w θ) (hwL : closedBall w d ⊆ L) (hA : A ≤ c / 2)
    {k : ℂ[X]} (hk : k.natDegree ≤ n) {M : ℝ} (hM : 0 < M)
    (h : ∀ z, ‖k.eval z‖ ^ 2 ≤ M * Real.exp (-2 * θ z + n * Q z)) (z : ℂ) :
    ‖k.eval z‖ ^ 2 ≤ 2 * M * Real.exp (B - 2 * θ z + n * obstacle Q z) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨b, hb⟩ := exists_forall_le_of_growth hQ hg
  set T := ε * √n * (2 * d) with _hT
  set δ : ℝ := M * Real.exp (-2 * T + n * b) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδle : ∀ z, δ ≤ M * Real.exp (-2 * θ z + n * Q z) := fun z => by
    rw [hδ]
    have h1 := hθ.up z
    have h2 : n * b ≤ n * Q z := mul_le_mul_of_nonneg_left (hb z) hn0.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hM.le
  set f : ℂ → ℝ := fun z => Real.log (‖k.eval z‖ ^ 2 + δ) with _hf
  have hfC : ContDiff ℝ 2 f := contDiff_log_norm_sq_add k hδ0
  -- the competitor
  set a : ℝ := (2 * n)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set t : ℂ → ℝ := fun z => a * (f z + (n * Φ z + 2 * θ z)) + a * (-(Real.log (2 * M)) - B) with ht
  have hΦθ : ContDiff ℝ 2 fun z => n * Φ z + 2 * θ z :=
    (contDiff_const.mul hm.contDiff).add (contDiff_const.mul hθ.contDiff)
  have hsum : ContDiff ℝ 2 fun z => f z + (n * Φ z + 2 * θ z) := hfC.add hΦθ
  have htC : ContDiff ℝ 2 t := (contDiff_const.mul hsum).add contDiff_const
  have hdd1 : ∀ z, 0 ≤ ddbar (fun z => n * Φ z + 2 * θ z) z := fun z => by
    rw [ddbar_add (contDiff_const.mul hm.contDiff).contDiffAt
      (contDiff_const.mul hθ.contDiff).contDiffAt, ddbar_const_mul, ddbar_const_mul]
    rcases le_or_gt d ‖z - w‖ with hz | hz
    · rw [hθ.ddbar_far z hz, mul_zero, add_zero]
      exact mul_nonneg hn0.le (hm.ddbar_nonneg z)
    · have h1 := hm.le_ddbar z (hwL (by rw [mem_closedBall, dist_eq_norm]; exact hz.le))
      have h2 := (abs_le.1 (hθ.ddbar_le z)).1
      have h3 : A * n ≤ c / 2 * n := by gcongr
      have h4 : n * c ≤ n * ddbar Φ z := by gcongr
      linarith
  have hdd : ∀ z, 0 ≤ ddbar t z := fun z => by
    rw [ht, ddbar_add (contDiff_const.mul hsum).contDiffAt contDiffAt_const, ddbar_const,
      add_zero, ddbar_const_mul, ddbar_add hfC.contDiffAt hΦθ.contDiffAt]
    exact mul_nonneg ha0.le (add_nonneg (ddbar_log_norm_sq_add_nonneg k hδ0 z) (hdd1 z))
  have hlog1 : ∀ z : ℂ, 0 ≤ Real.log (1 + ‖z‖ ^ 2) := fun z =>
    Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
  have hadm : IsObstacleAdmissible Q (fun z => (t z : EReal)) := by
    refine ⟨isSubharmonicOn_of_contDiffOn htC.contDiffOn fun z _ => ?_, fun z => ?_, ?_⟩
    · rw [laplacian_eq_four_mul_ddbar]
      exact mul_nonneg (by norm_num) (hdd z)
    · rw [EReal.coe_le_coe_iff]
      have h1 : f z ≤ Real.log (2 * M) + (-2 * θ z + n * Q z) := by
        rw [← Real.log_exp (-2 * θ z + n * Q z), ← Real.log_mul (by positivity)
          (Real.exp_pos _).ne']
        refine Real.log_le_log (by positivity) ?_
        have := h z
        have := hδle z
        linarith
      have h2 := hm.up z
      have h3 := hlog1 z
      have h4 : f z + (n * Φ z + 2 * θ z) + (-(Real.log (2 * M)) - B) ≤ 2 * n * Q z := by linarith
      calc t z = a * (f z + (n * Φ z + 2 * θ z) + (-(Real.log (2 * M)) - B)) := by
            simp only [ht]; ring
        _ ≤ a * (2 * n * Q z) := by gcongr
        _ = Q z := by rw [ha]; field_simp
    · obtain ⟨D, hD⟩ := hm.growth
      obtain ⟨m, hmb⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
        k.continuous.continuousOn
      have _hm0 : 0 ≤ m := (norm_nonneg _).trans (hmb 1 (by simp))
      refine ⟨a * (Real.log (m ^ 2 + δ) + n * (Real.log 2 + D) + 2 * T +
        (-(Real.log (2 * M)) - B)), 1, fun z hz => ?_⟩
      rw [EReal.coe_le_coe_iff]
      have hz2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
      have hzn : 1 ≤ (‖z‖ ^ 2) ^ n := one_le_pow₀ hz2
      have h1 : f z ≤ Real.log (m ^ 2 + δ) + n * Real.log (‖z‖ ^ 2) := by
        rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
        refine Real.log_le_log (by positivity) ?_
        have h2 := norm_eval_le_mul_pow hk (m := m) (fun u hu => hmb u (by simpa using hu)) hz
        calc ‖k.eval z‖ ^ 2 + δ ≤ (m * ‖z‖ ^ n) ^ 2 + δ * (‖z‖ ^ 2) ^ n := by
              gcongr
              exact le_mul_of_one_le_right hδ0.le hzn
          _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]; ring
      have h2 : Φ z ≤ Real.log 2 + Real.log (‖z‖ ^ 2) + D := by
        have := log_add_one_le_log_two_add hz2
        rw [add_comm (‖z‖ ^ 2)] at this
        linarith [hD z]
      have h3 : n * Φ z ≤ n * (Real.log 2 + Real.log (‖z‖ ^ 2) + D) := by gcongr
      have h4 := hθ.up z
      calc t z = a * (f z + (n * Φ z + 2 * θ z) + (-(Real.log (2 * M)) - B)) := by
            simp only [ht]; ring
        _ ≤ a * ((Real.log (m ^ 2 + δ) + n * Real.log (‖z‖ ^ 2)) +
              (n * (Real.log 2 + Real.log (‖z‖ ^ 2) + D) + 2 * T) +
              (-(Real.log (2 * M)) - B)) := by gcongr
        _ = _ := by rw [ha]; field_simp; ring
  have hle : t z ≤ obstacle Q z := by
    have := le_obstacleSup hadm z
    rwa [← coe_obstacle hQ (log_sub_le_of_growth hg) z, EReal.coe_le_coe_iff] at this
  have h1 : f z + (n * Φ z + 2 * θ z) + (-(Real.log (2 * M)) - B) ≤ 2 * n * obstacle Q z := by
    calc _ = 2 * n * t z := by simp only [ht]; rw [ha]; field_simp
      _ ≤ _ := by gcongr
  have h2 : n * obstacle Q z ≤ n * Φ z := by gcongr; exact hΦ z
  have h3 : f z ≤ Real.log (2 * M) + (B - 2 * θ z + n * obstacle Q z) := by linarith
  calc ‖k.eval z‖ ^ 2 ≤ ‖k.eval z‖ ^ 2 + δ := by linarith
    _ = Real.exp (f z) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (Real.log (2 * M) + (B - 2 * θ z + n * obstacle Q z)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]

/-- **Pointwise decay on compact sets** (blueprint M18, 8.1). -/
theorem exists_norm_sq_eval_le_of_integral (hQ : ContDiff ℝ 2 Q) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (d ε A : ℝ) (w : ℂ) (θ : ℂ → ℝ), A ≤ 1 →
      IsDecayExponent d ε A n w θ → ∀ k : ℂ[X],
      Integrable (fun ζ => ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ)) → ∀ z ∈ K,
      ‖k.eval z‖ ^ 2 ≤ C * n * Real.exp (-2 * θ z + n * Q z) *
        ∫ ζ, ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sq_mul_weight_le hQ hK
  refine ⟨C * Real.exp 2, by positivity, fun n hn d ε A w θ hA hθ k hi z hz => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have _hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hQc := hQ.continuous
  have hkc := k.continuous
  have hloc : IntegrableOn (fun ζ => ‖k.eval ζ‖ ^ 2 * weight Q n ζ) (ball z (1 / √n)) :=
    (((hkc.norm.pow 2).mul (by unfold weight; fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall z (1 / √n))).mono_set ball_subset_closedBall
  have hvar : ∀ ζ ∈ ball z (1 / √(n : ℝ)), θ z - 1 ≤ θ ζ := fun ζ hζ => by
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := θ)
      (fun x _ => (hθ.contDiff.differentiable two_ne_zero) x) (fun x _ => hθ.fderiv_le x)
      (mem_univ z) (mem_univ ζ)
    have h2 : ‖ζ - z‖ ≤ 1 / √n := by simpa [dist_eq_norm] using (mem_ball.1 hζ).le
    have h3 : A * √n * ‖ζ - z‖ ≤ 1 := by
      calc _ ≤ 1 * √n * (1 / √n) := by gcongr
        _ = 1 := by field_simp
    have := (abs_le.1 (h1.trans h3)).1
    linarith
  have hint : ∫ ζ in ball z (1 / √n), ‖k.eval ζ‖ ^ 2 * weight Q n ζ ≤
      Real.exp (2 - 2 * θ z) * ∫ ζ, ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ) := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (g := fun ζ => Real.exp (2 - 2 * θ z) *
      (‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ))) hloc (hi.const_mul _).integrableOn
      measurableSet_ball fun ζ hζ => ?_).trans
        (setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun ζ => by positivity))
    change ‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ)) ≤
      Real.exp (2 - 2 * θ z) * (‖k.eval ζ‖ ^ 2 * Real.exp (-(n * Q ζ) + 2 * θ ζ))
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hvar ζ hζ])) (by positivity)
  have h6 : weight Q n z * Real.exp (n * Q z) = 1 := by rw [weight, ← Real.exp_add]; simp
  have h7 := h n hn z hz (fun ζ => k.eval ζ) k.differentiable.differentiableOn hloc
  calc ‖k.eval z‖ ^ 2 = ‖k.eval z‖ ^ 2 * weight Q n z * Real.exp (n * Q z) := by
        rw [mul_assoc, h6, mul_one]
    _ ≤ C * n * (Real.exp (2 - 2 * θ z) * ∫ ζ, ‖k.eval ζ‖ ^ 2 *
          Real.exp (-(n * Q ζ) + 2 * θ ζ)) * Real.exp (n * Q z) := by
        refine mul_le_mul_of_nonneg_right (h7.trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C * n * (Real.exp (2 - 2 * θ z) * Real.exp (n * Q z)) * ∫ ζ, ‖k.eval ζ‖ ^ 2 *
          Real.exp (-(n * Q ζ) + 2 * θ ζ) := by ring
    _ = C * n * (Real.exp 2 * Real.exp (-2 * θ z + n * Q z)) * ∫ ζ, ‖k.eval ζ‖ ^ 2 *
          Real.exp (-(n * Q ζ) + 2 * θ ζ) := by
        have : 2 - 2 * θ z + n * Q z = 2 + (-2 * θ z + n * Q z) := by ring
        rw [← Real.exp_add, ← Real.exp_add, this]
    _ = _ := by ring

/-- **(17)** (blueprint M18, 8.3), from the minorants of §2. -/
theorem exists_norm_corrKernel_le_offdiag (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {L L₂ : Set ℂ} (hL : IsCompact L) {d : ℝ} (hd : 0 < d) (hLL₂ : ∀ w ∈ L, closedBall w d ⊆ L₂)
    {c B : ℝ} (hc : 0 < c) {n₀ : ℕ}
    (hmin : ∀ n ≥ n₀, ∃ Φ, IsSmoothMinorant Q L₂ c B n Φ ∧ ∀ z, obstacle Q z ≤ Φ z)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    ∃ C ε d : ℝ, 0 < ε ∧ 0 < d ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ w ∈ L, ∀ z : ℂ,
      ‖corrKernel Q n (p n) z w‖ ≤ C * n * Real.exp (-(ε * √n * min d ‖z - w‖)) *
        Real.exp (-(n * (Q z - obstacle Q z)) / 2) := by
  obtain ⟨A₀, C₇, hA₀, hC₇, n₁, hn₁, hdec⟩ := exists_integral_decay_le hQ hL hd hLL₂ hc
    (fun n hn => (hmin n hn).imp fun Φ h => h.1) hp
  obtain ⟨Cθ, hCθ, hθex⟩ := exists_isDecayExponent hd
  set A := min 1 (min A₀ (c / 2)) with _hA
  have hA0 : 0 < A := by positivity
  set ε := min 1 (A / Cθ) with _hε
  have hε0 : 0 < ε := by positivity
  have hεA : ε * Cθ ≤ A := by
    calc ε * Cθ ≤ A / Cθ * Cθ := by gcongr; exact min_le_right _ _
      _ = A := by field_simp
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hA1 : A ≤ 1 := min_le_left _ _
  have hA2 : A ≤ A₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hA3 : A ≤ c / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the constants at infinity
  obtain ⟨S, hS⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    hQ.continuous.continuousOn
  set C₂ : ℝ := S + 4 * d with hC₂
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) + C₂ ≤ Q z := by
    obtain ⟨η, hη, R₀, hR₀⟩ := hg
    refine ⟨max (max R₀ 1) (Real.exp (C₂ / η)), (le_max_right _ _).trans (le_max_left _ _),
      fun z hz => ?_⟩
    have hz1 : 1 ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hz
    have h1 := hR₀ z (((le_max_left _ _).trans (le_max_left _ _)).trans hz)
    have h2 : C₂ / η ≤ Real.log ‖z‖ :=
      (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hz)
    have h3 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1
    rw [div_le_iff₀ hη] at h2
    rw [Real.log_pow] at h1 ⊢
    push_cast at h1 ⊢
    nlinarith
  obtain ⟨C₈, hC₈, hloc⟩ := exists_norm_sq_eval_le_of_integral hQ (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (16 / d ^ 2)
  refine ⟨√(2 * (C₈ * C₇) * Real.exp B), ε, 2 * d, hε0, by positivity, max (max n₀ n₁) n₂,
    fun n hn w hw z => ?_⟩
  have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnn₁ : n₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := hn₁.trans hnn₁
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnd : 16 / d ^ 2 ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  obtain ⟨Φ, hΦ, hΦQ⟩ := hmin n hnn₀
  obtain ⟨θ, hθ⟩ := hθex ε hε0 n hn1 hnd w
  obtain ⟨hJi, hJ⟩ := hdec n hnn₁ w hw ε (ε * Cθ) hε0 hε1 (hεA.trans hA2) θ hθ
  set k := kernelPoly n (p n) w with _hk
  have hkdeg : k.natDegree ≤ n :=
    natDegree_le_of_degree_le (degree_kernelPoly_lt (hp n) w).le
  set M : ℝ := C₈ * C₇ * n ^ 2 * Real.exp (n * Q w) with hM
  have hM0 : 0 < M := by positivity
  have hcomp : ∀ z : ℂ, ‖z‖ ≤ R → ‖k.eval z‖ ^ 2 ≤ M * Real.exp (-2 * θ z + n * Q z) :=
    fun z hz => by
      refine (hloc n hn1 d ε _ w θ (hεA.trans hA1) hθ k hJi z (by simpa using hz)).trans ?_
      calc _ ≤ C₈ * n * Real.exp (-2 * θ z + n * Q z) * (C₇ * n * Real.exp (n * Q w)) := by gcongr
        _ = _ := by rw [hM]; ring
  have hglob : ∀ z : ℂ, ‖k.eval z‖ ^ 2 ≤ M * Real.exp (-2 * θ z + n * Q z) := fun z => by
    rcases le_or_gt ‖z‖ R with hz | hz
    · exact hcomp z hz
    have hz1 : 1 ≤ ‖z‖ := hR1.trans hz.le
    set T := ε * √n * (2 * d) with hT
    have hTn : T ≤ n * (2 * d) := by
      have : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨hn0.le, by nlinarith⟩
      calc T ≤ 1 * n * (2 * d) := by rw [hT]; gcongr
        _ = _ := by ring
    set m : ℝ := √(M * Real.exp (n * S)) with _hm
    have hm2 : m ^ 2 = M * Real.exp (n * S) := Real.sq_sqrt (by positivity)
    have h1 : ∀ u : ℂ, ‖u‖ = 1 → ‖k.eval u‖ ≤ m := fun u hu => by
      refine Real.le_sqrt_of_sq_le ((hcomp u (hu.le.trans hR1)).trans ?_)
      have h2 : 0 ≤ θ u := le_trans (by positivity) (hθ.low u)
      have h3 : n * Q u ≤ n * S := by
        gcongr
        exact (abs_le.1 (hS u (by simpa using hu))).2
      gcongr
      linarith
    have h4 := norm_eval_le_mul_pow hkdeg h1 hz1
    have h5 : (‖z‖ ^ n) ^ 2 = Real.exp (n * Real.log (‖z‖ ^ 2)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity), ← pow_mul, ← pow_mul, mul_comm]
    calc ‖k.eval z‖ ^ 2 ≤ (m * ‖z‖ ^ n) ^ 2 := by gcongr
      _ = M * Real.exp (n * S + n * Real.log (‖z‖ ^ 2)) := by
          rw [mul_pow, hm2, h5, mul_assoc, ← Real.exp_add]
      _ ≤ _ := by
          have h6 := hθ.up z
          have h7 : n * (Real.log (‖z‖ ^ 2) + C₂) ≤ n * Q z := by gcongr; exact hR z hz.le
          rw [hC₂] at h7
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hM0.le
  have hobs := norm_sq_eval_le_exp_obstacle hQ.continuous hg hn1 hΦ hΦQ hθ (hLL₂ w hw)
    (hεA.trans hA3) hkdeg hM0 hglob z
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have e1 : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := fun x => by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [norm_sq_corrKernel_eq, mul_pow, mul_pow, mul_pow, e1, e1, Real.sq_sqrt (by positivity)]
  calc ‖k.eval z‖ ^ 2 * weight Q n z * weight Q n w ≤
        2 * M * Real.exp (B - 2 * θ z + n * obstacle Q z) * weight Q n z * weight Q n w := by
        unfold weight; gcongr
    _ = 2 * (C₈ * C₇) * n ^ 2 * (Real.exp (n * Q w) *
          Real.exp (B - 2 * θ z + n * obstacle Q z) * weight Q n z * weight Q n w) := by
        rw [hM]; ring
    _ = 2 * (C₈ * C₇) * n ^ 2 * Real.exp (B - 2 * θ z + n * obstacle Q z - n * Q z) := by
        rw [weight, weight, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * (C₈ * C₇) * n ^ 2 * Real.exp (B + 2 * (-(ε * √n * min (2 * d) ‖z - w‖)) +
          2 * (-(n * (Q z - obstacle Q z)) / 2)) := by
        have := hθ.low z
        gcongr
        linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end CS
