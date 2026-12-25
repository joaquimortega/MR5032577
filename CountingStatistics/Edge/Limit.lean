/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.KernelPoly
import CountingStatistics.Edge.LimitAux
import TauCeti.Analysis.Normed.Module.InfDist
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The variance of the microscopic dilations from the kernel limit and the decay

`blueprint/M19_EdgeKernel.md`, §8.2 and §8.5; `reviews/rv20_edge_B.md`, §2. The theorem
`CS.tendsto_numberVariance_edgeDilation` deduces Theorem 1.2 from the pointwise limit of the
rescaled kernel at `∂S` and the off-diagonal decay inside `S`: dominated convergence in the tubular
coordinates `z = γ s + ν(γ s) ξ / √(n ΔQ(γ s))` around `∂S`.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS
namespace Edge

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ}

/-! ## Bounds for the inner integral -/

/-- The disc around `z ∈ S` with radius the distance to `∂S` lies in the closed set `S`. -/
theorem closedBall_infDist_subset (hS : IsClosed S) {z : ℂ} (hz : z ∈ S) :
    closedBall z (infDist z (frontier S)) ⊆ S := by
  rw [TauCeti.infDist_frontier_eq_infDist_compl (subset_closure hz)]
  rcases eq_or_ne (infDist z Sᶜ) 0 with h0 | h0
  · rw [h0, closedBall_zero]; exact singleton_subset_iff.2 hz
  · rw [← closure_ball z h0]; exact hS.closure_subset_iff.2 ball_infDist_compl_subset

/-- The complement of `A_n(δ)` is far from the points of `S` of large depth. -/
theorem infDist_div_two_le_dist (hS : EdgeGeometry Q S ν γ L) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {δ : ℝ} {z w : ℂ} (hz : z ∈ S)
    (hzδ : 2 * (|δ| / √(2 * n * a₀)) ≤ infDist z (frontier S))
    (hw : w ∉ edgeDilation Q S ν n δ) : infDist z (frontier S) / 2 ≤ dist w z := by
  have h0 : 0 ≤ infDist z (frontier S) := infDist_nonneg
  by_cases hwS : w ∈ S
  · have hwt : w ∈ edgeTube Q S ν n δ := by
      by_contra h
      apply hw
      unfold edgeDilation
      split_ifs
      exacts [Or.inl hwS, ⟨hwS, h⟩]
    have h1 := infDist_lt_of_mem_edgeTube hS ha₀ ha hn hwt
    have h2 : infDist z (frontier S) ≤ infDist w (frontier S) + dist z w :=
      infDist_le_infDist_add_dist
    rw [dist_comm z w] at h2
    linarith
  · have h1 : ¬ dist w z ≤ infDist z (frontier S) := fun h =>
      hwS (closedBall_infDist_subset hS.isClosed hz h)
    linarith [not_le.1 h1]

/-- `J(z) ≤ K(z, z)`. -/
theorem edgeJ_le_diag {n : ℕ} {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) (A : Set ℂ)
    (z : ℂ) : edgeJ (corrKernel Q n p) A z ≤ ENNReal.ofReal ‖corrKernel Q n p z z‖ := by
  rw [ofReal_norm, ← lintegral_sq_enorm_corrKernel hp z]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun w => ?_)
  rw [← ofReal_norm, ← ofReal_norm, norm_corrKernel_swap]

/-- `J(z) ≤ b` if `|K(·, z)|²` has integral at most `b` off `B(z, d)` and `Aᶜ` avoids `B(z, d)`. -/
theorem edgeJ_le_of_integral_le {n : ℕ} {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    {A : Set ℂ} {z : ℂ} {d b : ℝ} (hA : ∀ w ∉ A, d ≤ dist w z)
    (hb : ∫ ζ in (ball z d)ᶜ, ‖corrKernel Q n p ζ z‖ ^ 2 ∂dA ≤ b) :
    edgeJ (corrKernel Q n p) A z ≤ ENNReal.ofReal b := by
  have h1 : edgeJ (corrKernel Q n p) A z ≤
      ∫⁻ w in (ball z d)ᶜ, ENNReal.ofReal (‖corrKernel Q n p w z‖ ^ 2) ∂dA := by
    refine (lintegral_mono_set fun w hw => ?_).trans (lintegral_mono fun w => ?_)
    · rw [mem_compl_iff, mem_ball, not_lt]; exact hA w hw
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_corrKernel_swap]
  refine h1.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_norm_corrKernel hp z).integrableOn
    (Eventually.of_forall fun w => by positivity)]
  exact ENNReal.ofReal_le_ofReal hb

/-- **The deep bound** (M19, 8.2): `J_n(z) ≤ C n e^{-c √n dist(z, ∂S)}` for the points `z ∈ S`
at distance `≥ M/√n` from `∂S`, uniformly for `|δ| ≤ D`. -/
theorem exists_edgeJ_le (hS : EdgeGeometry Q S ν γ L) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hD : ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ,
      C₀ / √n ≤ d → ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d))) (D : ℝ) :
    ∃ C c M : ℝ, 0 < C ∧ 0 < c ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, |δ| ≤ D → ∀ z ∈ S,
      M / √n ≤ infDist z (frontier S) →
        edgeJ (corrKernel Q n (p n)) (edgeDilation Q S ν n δ) z ≤
          ENNReal.ofReal (C * n * Real.exp (-(c * √n * infDist z (frontier S)))) := by
  obtain ⟨C, c, C₀, hC, hc, hC₀, n₁, hn₁, h⟩ := hD
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  refine ⟨C, c / 2, max (2 * D / √(2 * a₀)) (2 * C₀), hC, by positivity,
    lt_max_of_lt_right (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop n₁] with n hn δ hδ z hz hzM
  have hn0 : 0 < n := by omega
  have hrn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hd1 : C₀ / √n ≤ infDist z (frontier S) / 2 := by
    have : 2 * C₀ / √n ≤ infDist z (frontier S) :=
      (div_le_div_of_nonneg_right (le_max_right _ _) hrn.le).trans hzM
    rw [mul_div_assoc] at this; linarith
  have hd2 : 2 * (|δ| / √(2 * n * a₀)) ≤ infDist z (frontier S) := by
    refine le_trans ?_ ((div_le_div_of_nonneg_right (le_max_left _ _) hrn.le).trans hzM)
    have h1 : √(2 * n * a₀) = √(2 * a₀) * √n := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [h1, div_div, mul_div_assoc]
    gcongr
  refine (edgeJ_le_of_integral_le (hp n)
    (fun w hw => infDist_div_two_le_dist hS ha₀ (fun s => (ha s).1) hn0 hz hd2 hw)
    (h n hn _ hd1 z ?_)).trans (le_of_eq ?_)
  · rw [mul_div_cancel₀ _ two_ne_zero]
    exact closedBall_infDist_subset hS.isClosed hz
  · congr 3; ring

/-- The points of the tube of radius `r` in the coordinates `(s, ξ)`: depth. -/
theorem infDist_edgePoint_ge (hS : EdgeGeometry Q S ν γ L) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁) {n : ℕ}
    (hn : 0 < n) {s ξ : ℝ} (hξ : |ξ| < r * √(n * a₀)) :
    |ξ| / √(n * a₁) ≤ infDist (edgePoint Q ν n (γ s) ξ) (frontier S) := by
  by_contra hlt
  have hq : 0 < qLap Q (γ s) := ha₀.trans_le (ha s).1
  have hb0 : 0 < √(n * a₀) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √(n * qLap Q (γ s)) := Real.sqrt_pos.2 (by positivity)
  have hbb : √(n * a₀) ≤ √(n * qLap Q (γ s)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ha s).1 (by positivity))
  have hmem := mem_edgeTube_of_infDist_lt hS (fun s => (ha s).2) hn (not_le.1 hlt)
  rcases (abs_nonneg ξ).eq_or_lt with h0 | h0
  · rw [← h0, zero_div] at hlt
    exact hlt infDist_nonneg
  have h1 : |√2 * (|ξ|)| / √(2 * n * a₀) ≤ r := by
    rw [abs_sqrt_two_mul_div h0, div_le_iff₀ hb0]; exact hξ.le
  have h2 : |ξ / √(n * qLap Q (γ s))| < r := by
    rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb]
    exact hξ.trans_le (mul_le_mul_of_nonneg_left hbb hr.1.le)
  rw [edgePoint_eq, mem_edgeTube_iff hS hr ha₀ (fun s => (ha s).1) hn h1 h2,
    abs_div_mul_sqrt hq hn, abs_mul, abs_abs, abs_of_pos (by positivity : (0 : ℝ) < √2)] at hmem
  exact lt_irrefl _ hmem

/-- **The majorant** (M19, 8.5): in the tube of radius `r` the rescaled inner integral is at most
`C e^{-c|ξ|}` on `A_n(δ)`, uniformly in the boundary point and in `|δ| ≤ D`. -/
theorem exists_edgeJ_tube_le (hQ : ContDiff ℝ 2 Q) (hSc : IsCompact S)
    (hS : EdgeGeometry Q S ν γ L) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hD : ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ,
      C₀ / √n ≤ d → ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d))) (D : ℝ) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, |δ| ≤ D → ∀ s ξ : ℝ,
      |ξ| < r * √(n * a₀) → ξ < δ / √2 →
        ENNReal.ofReal (1 / (n * qLap Q (γ s))) *
            edgeJ (corrKernel Q n (p n)) (edgeDilation Q S ν n δ) (edgePoint Q ν n (γ s) ξ) ≤
          ENNReal.ofReal (C * Real.exp (-(c * |ξ|))) := by
  obtain ⟨C₁, c, M, hC₁, hc, -, hdeep⟩ := exists_edgeJ_le hS hp hD D
  obtain ⟨C₂, hC₂, hdiag⟩ := exists_norm_corrKernel_self_le hQ (hSc.cthickening (r := r))
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  set T := max (M * √a₁) D with hT
  refine ⟨C₁ / a₀ + C₂ / a₀ * Real.exp (c / √a₁ * T), c / √a₁, by positivity, by positivity, ?_⟩
  filter_upwards [hdeep, eventually_gt_atTop 0] with n hdeep hn δ hδ s ξ hξ hξδ
  have hq : 0 < qLap Q (γ s) := ha₀.trans_le (ha s).1
  have hrn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √(n * qLap Q (γ s)) := Real.sqrt_pos.2 (by positivity)
  have hρ : |ξ / √(n * qLap Q (γ s))| < r := by
    rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb]
    exact hξ.trans_le (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ha s).1 (by positivity))) hr.1.le)
  have hfac : ∀ B : ℝ, 0 ≤ B → 1 / (n * qLap Q (γ s)) * (B * n) ≤ B / a₀ := fun B hB => by
    have h1 : 1 / (n * qLap Q (γ s)) * (B * n) = B / qLap Q (γ s) := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_left hB ha₀ (ha s).1
  have hE : 0 < Real.exp (-(c / √a₁ * |ξ|)) := Real.exp_pos _
  by_cases hξT : |ξ| ≤ T
  · have hz : edgePoint Q ν n (γ s) ξ ∈ cthickening r S := by
      refine mem_cthickening_of_dist_le _ (γ s) _ _
        (hS.isClosed.frontier_subset (hS.range_eq ▸ mem_range_self s)) ?_
      rw [edgePoint_eq, dist_eq_norm, add_sub_cancel_left, norm_mul,
        hS.toIsEdgeParam.norm_normal, mul_one, norm_real]
      exact hρ.le
    refine (mul_le_mul_right ((edgeJ_le_diag (hp n) _ _).trans (ENNReal.ofReal_le_ofReal
      (hdiag n hn _ (hp n) _ hz))) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hfac C₂ hC₂.le).trans ?_)
    have h1 : 1 ≤ Real.exp (c / √a₁ * T) * Real.exp (-(c / √a₁ * |ξ|)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      rw [← sub_eq_add_neg, ← mul_sub]
      exact mul_nonneg (by positivity) (sub_nonneg.2 hξT)
    calc C₂ / a₀ ≤ C₂ / a₀ * (Real.exp (c / √a₁ * T) * Real.exp (-(c / √a₁ * |ξ|))) :=
          le_mul_of_one_le_right (by positivity) h1
      _ ≤ _ := by
          rw [add_mul, ← mul_assoc]
          exact le_add_of_nonneg_left (by positivity)
  · rw [not_le, hT, max_lt_iff] at hξT
    have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
    have hneg : ξ < 0 := by
      by_contra h0
      rw [abs_of_nonneg (not_lt.1 h0)] at hξT
      have h1 : δ / √2 ≤ |δ| := (div_le_div_of_nonneg_right (le_abs_self δ) (by positivity)).trans
        (div_le_self (abs_nonneg δ) h2)
      linarith [hξT.2]
    have hz : edgePoint Q ν n (γ s) ξ ∈ S := by
      rw [edgePoint_eq]
      exact (hr.2.1 s _ hρ).2 (div_nonpos_of_nonpos_of_nonneg hneg.le hb.le)
    have hdep := infDist_edgePoint_ge hS hr ha₀ ha hn (s := s) hξ
    rw [Real.sqrt_mul (Nat.cast_nonneg n)] at hdep
    have hMz : M / √n ≤ infDist (edgePoint Q ν n (γ s) ξ) (frontier S) := by
      refine le_trans ?_ hdep
      rw [div_le_div_iff₀ hrn (by positivity)]
      nlinarith [hξT.1]
    refine (mul_le_mul_right (hdeep δ hδ _ hz hMz) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(c * √n * infDist (edgePoint Q ν n (γ s) ξ) (frontier S))) ≤
        Real.exp (-(c / √a₁ * |ξ|)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h4 : c / √a₁ * |ξ| = c * √n * (|ξ| / (√n * √a₁)) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left hdep (by positivity)
    rw [← mul_assoc]
    refine (mul_le_mul (hfac C₁ hC₁.le) h3 (Real.exp_pos _).le (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE.le

/-! ## The near part: dominated convergence in tubular coordinates -/

/-- The inner integral is measurable. -/
theorem measurable_edgeJ {K : ℂ → ℂ → ℂ} (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2)
    (A : Set ℂ) : Measurable (edgeJ K A) := by
  have h : edgeJ K A = fun z => (ENNReal.ofReal π)⁻¹ * ∫⁻ w in Aᶜ, ‖K z w‖ₑ ^ 2 := by
    funext z; rw [edgeJ, setLIntegral_dA]
  rw [h]
  exact (measurable_lintegral_kernel (K := fun _ => K) (fun _ => hK) 0 Aᶜ).const_mul _

/-- The Jacobian is jointly measurable. -/
theorem measurable_edgeDet (hS : EdgeGeometry Q S ν γ L) (n : ℕ) :
    Measurable fun q : ℝ × ℝ => edgeDet Q γ n q.1 q.2 := by
  have h1 : Measurable fun p : ℝ × ℝ => p.2 / √(n * qLap Q (γ p.1)) :=
    measurable_snd.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.mul (hS.continuous_qLap.measurable.comp measurable_fst)))
  have h2 := Complex.measurableEquivRealProd.symm.measurable.comp (measurable_fst.prodMk h1)
  exact ENNReal.measurable_ofReal.comp
    ((continuous_det_tubeDeriv hS.toIsEdgeParam).abs.measurable.comp h2)

/-- The Jacobian tends to `1`. -/
theorem tendsto_edgeDet (hS : EdgeGeometry Q S ν γ L) (s ξ : ℝ) :
    Tendsto (fun n : ℕ => edgeDet Q γ n s ξ) atTop (𝓝 1) := by
  obtain ⟨Kc, -, hKc, -⟩ := hS.toIsEdgeParam.exists_deriv2_bound
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  have h1 : Tendsto (fun n : ℕ => Kc * ((|ξ| + 1) / √(n * a₀))) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_sqrt_mul ha₀).const_mul (|ξ| + 1)).const_mul Kc
    rw [mul_zero, mul_zero] at h
    exact h.congr fun n => by rw [mul_one_div]
  have hlo := (ENNReal.continuous_ofReal.tendsto _).comp (h1.const_sub 1)
  have hhi := (ENNReal.continuous_ofReal.tendsto _).comp (h1.const_add 1)
  rw [sub_zero, ENNReal.ofReal_one] at hlo
  rw [add_zero, ENNReal.ofReal_one] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (edgeDet_mem hS hKc ha₀ (fun s => (ha s).1) hn s (lt_add_one |ξ|)).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (edgeDet_mem hS hKc ha₀ (fun s => (ha s).1) hn s (lt_add_one |ξ|)).2

/-- `e^{-c|ξ|}` has finite integral. -/
theorem lintegral_exp_neg_abs_lt_top (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (C * Real.exp (-(c * |ξ|))) < ⊤ :=
  ((TauCeti.integrable_exp_neg_mul_abs hc).const_mul C).lintegral_lt_top

/-- The integrand of the near part of `n^{-1/2} Var` in the coordinates `(s, ξ)`: for `ξ` in
`(-ε, δ/√2)`, `√ΔQ(γ s)` times the Jacobian times `J_n / (n ΔQ(γ s))`. -/
noncomputable def edgePsi (Q : ℂ → ℝ) (S : Set ℂ) (ν : ℂ → ℂ) (γ : ℝ → ℂ) (K : ℂ → ℂ → ℂ)
    (n : ℕ) (ε δ s : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo (-ε) (δ / √2)).indicator fun ξ => ENNReal.ofReal √(qLap Q (γ s)) *
    (edgeDet Q γ n s ξ * (ENNReal.ofReal (1 / (n * qLap Q (γ s))) *
      edgeJ K (edgeDilation Q S ν n δ) (edgePoint Q ν n (γ s) ξ)))

/-- `edgePsi` is jointly measurable in `(s, ξ)`. -/
theorem measurable_edgePsi (hS : EdgeGeometry Q S ν γ L) {K : ℂ → ℂ → ℂ}
    (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2) (n : ℕ) (ε δ : ℝ) :
    Measurable fun q : ℝ × ℝ => edgePsi Q S ν γ K n ε δ q.1 q.2 := by
  have hq : Measurable fun q : ℝ × ℝ => qLap Q (γ q.1) :=
    hS.continuous_qLap.measurable.comp measurable_fst
  have h1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal √(qLap Q (γ q.1)) *
      (edgeDet Q γ n q.1 q.2 * (ENNReal.ofReal (1 / (n * qLap Q (γ q.1))) *
        edgeJ K (edgeDilation Q S ν n δ) (edgePoint Q ν n (γ q.1) q.2))) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hq)).mul
      ((measurable_edgeDet hS n).mul ((ENNReal.measurable_ofReal.comp
        (measurable_const.div (measurable_const.mul hq))).mul
          ((measurable_edgeJ hK _).comp (measurable_edgePoint hS n))))
  exact h1.indicator (measurable_snd (measurableSet_Ioo (a := -ε) (b := δ / √2)))

/-- `edgePsi` is measurable in `ξ`. -/
theorem measurable_edgePsi_right (hS : EdgeGeometry Q S ν γ L) {K : ℂ → ℂ → ℂ}
    (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2) (n : ℕ) (ε δ s : ℝ) :
    Measurable fun ξ : ℝ => edgePsi Q S ν γ K n ε δ s ξ := by
  have h : Measurable fun ξ : ℝ => ((s, ξ) : ℝ × ℝ) := measurable_prodMk_left
  have h1 := (measurable_edgePsi hS hK n ε δ).comp h
  simp only [Function.comp_def] at h1
  exact h1

/-- The integral of `edgePsi` in `ξ` is measurable in `s`. -/
theorem measurable_lintegral_edgePsi (hS : EdgeGeometry Q S ν γ L) {K : ℂ → ℂ → ℂ}
    (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2) (n : ℕ) (ε δ : ℝ) :
    Measurable fun s : ℝ => ∫⁻ ξ, edgePsi Q S ν γ K n ε δ s ξ :=
  (measurable_edgePsi hS hK n ε δ).lintegral_prod_right'

/-- The near part of `n^{-1/2} Var` in the coordinates `(s, ξ)`. -/
theorem lintegral_near_eq (hS : EdgeGeometry Q S ν γ L) {K : ℂ → ℂ → ℂ}
    (hK : Measurable fun x : ℂ × ℂ => K x.1 x.2) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s)) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hεr : ε / √(n * a₀) ≤ r) {δ : ℝ} (hδε : |δ| / √2 < ε)
    (hδr : |δ| / √(2 * n * a₀) ≤ r) :
    (ENNReal.ofReal √n)⁻¹ * ∫⁻ z in edgeDilation Q S ν n δ ∩ edgeTube Q S ν n (√2 * ε),
        edgeJ K (edgeDilation Q S ν n δ) z ∂dA =
      (ENNReal.ofReal π)⁻¹ * ∫⁻ s in Ico 0 L, ∫⁻ ξ, edgePsi Q S ν γ K n ε δ s ξ := by
  have hrn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hne : (ENNReal.ofReal √n)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hrn).ne'
  rw [setLIntegral_dA, lintegral_dilation_inter_edgeTube hS hr ha₀ ha hn hε hεr hδε hδr
    (measurable_edgeJ hK _), mul_left_comm, ← lintegral_const_mul' _ _ hne]
  congr 1
  refine lintegral_congr fun s => ?_
  have hq : 0 < qLap Q (γ s) := ha₀.trans_le (ha s)
  rw [← lintegral_const_mul' _ _ hne, edgePsi, lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun ξ => ?_
  have h1 : (ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal (1 / √(n * qLap Q (γ s))) =
      ENNReal.ofReal √(qLap Q (γ s)) * ENNReal.ofReal (1 / (n * qLap Q (γ s))) := by
    rw [← ENNReal.ofReal_inv_of_pos hrn, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    have h4 : qLap Q (γ s) = √(qLap Q (γ s)) * √(qLap Q (γ s)) := (Real.mul_self_sqrt hq.le).symm
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    rw [show 1 / ((n : ℝ) * qLap Q (γ s)) =
      1 / ((√n * √n) * (√(qLap Q (γ s)) * √(qLap Q (γ s)))) by rw [← h3, ← h4]]
    field_simp
  calc _ = ((ENNReal.ofReal √n)⁻¹ * ENNReal.ofReal (1 / √(n * qLap Q (γ s)))) *
        (edgeDet Q γ n s ξ * edgeJ K (edgeDilation Q S ν n δ) (edgePoint Q ν n (γ s) ξ)) := by
        ring
    _ = _ := by rw [h1]; ring

/-- An integrable majorant of `edgePsi`, uniform in the boundary point. -/
theorem exists_edgePsi_le (hQ : ContDiff ℝ 2 Q) (hSc : IsCompact S)
    (hS : EdgeGeometry Q S ν γ L) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hD : ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ,
      C₀ / √n ≤ d → ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d))) (D : ℝ) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁) :
    ∃ G : ℝ → ℝ≥0∞, ∫⁻ ξ, G ξ ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, |δ| ≤ D →
      |δ| / √2 < r * √(n * a₀) → ∀ s ξ : ℝ,
        edgePsi Q S ν γ (corrKernel Q n (p n)) n (r * √(n * a₀)) δ s ξ ≤ G ξ := by
  obtain ⟨C, c, -, hc, h⟩ := exists_edgeJ_tube_le hQ hSc hS hp hD D hr ha₀ ha
  obtain ⟨Kc, -, hKc, -⟩ := hS.toIsEdgeParam.exists_deriv2_bound
  refine ⟨fun ξ => ENNReal.ofReal √a₁ * (ENNReal.ofReal (1 + Kc * r) *
    ENNReal.ofReal (C * Real.exp (-(c * |ξ|)))), ?_, ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_exp_neg_abs_lt_top C hc).ne)
  filter_upwards [h, eventually_gt_atTop 0] with n h hn δ hδ hδε s ξ
  by_cases hξ : ξ ∈ Ioo (-(r * √(n * a₀))) (δ / √2)
  swap
  · exact (indicator_of_notMem hξ _).le.trans bot_le
  refine (indicator_of_mem hξ _).le.trans ?_
  have hb0 : 0 < √(n * a₀) := Real.sqrt_pos.2 (by positivity)
  have hξ' : |ξ| < r * √(n * a₀) := by
    refine abs_lt.2 ⟨hξ.1, hξ.2.trans_le ?_⟩
    exact (div_le_div_of_nonneg_right (le_abs_self δ) (by positivity)).trans hδε.le
  have h1 := (edgeDet_mem hS hKc ha₀ (fun s => (ha s).1) hn s hξ').2
  rw [mul_div_cancel_right₀ _ hb0.ne'] at h1
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (ha s).2))
    (mul_le_mul' h1 (h δ hδ s ξ hξ' hξ.2))

/-- `r √(n a₀) → ∞`. -/
theorem tendsto_mul_sqrt_atTop {r a₀ : ℝ} (hr : 0 < r) (ha₀ : 0 < a₀) :
    Tendsto (fun n : ℕ => r * √(n * a₀)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const ha₀)).const_mul_atTop hr

/-- The pointwise limit of `edgePsi` for `ξ ≠ δ₀/√2`. -/
theorem tendsto_edgePsi (hQ : Continuous Q) (hS : EdgeGeometry Q S ν γ L) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hL : ∀ z₀ ∈ frontier S, ∀ (ξ : ℝ) (η : ℂ),
      Tendsto (fun n : ℕ => ‖corrKernel Q n (p n) (edgePointC Q ν n z₀ ξ)
        (edgePointC Q ν n z₀ η)‖ / (n * qLap Q z₀)) atTop (𝓝 (edgeKer ξ η)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop atTop)
    (s : ℝ) {ξ : ℝ} (hξ : ξ ≠ δ₀ / √2) :
    Tendsto (fun n : ℕ => edgePsi Q S ν γ (corrKernel Q n (p n)) n (ε n) (δ n) s ξ) atTop
      (𝓝 ((Iio (δ₀ / √2)).indicator (fun ξ => ENNReal.ofReal √(qLap Q (γ s)) *
        ∫⁻ η in re ⁻¹' Ioi (δ₀ / √2), edgeSq ξ η ∂dA) ξ)) := by
  have hδ' : Tendsto (fun n => δ n / √2) atTop (𝓝 (δ₀ / √2)) := hδ.div_const _
  rcases lt_or_gt_of_ne hξ with h | h
  · rw [indicator_of_mem (mem_Iio.2 h)]
    have h1 := ENNReal.Tendsto.mul (tendsto_edgeDet hS s ξ) (Or.inl one_ne_zero)
      (tendsto_edgeJ hQ hS hp s ξ (hL _ (hS.range_eq ▸ mem_range_self s) ξ) hδ)
      (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at h1
    refine (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)).congr' ?_
    filter_upwards [hδ'.eventually_const_lt h, hε.eventually_gt_atTop (-ξ)] with n h2 h3
    have h4 : ξ ∈ Ioo (-ε n) (δ n / √2) := ⟨by linarith, h2⟩
    unfold edgePsi
    rw [indicator_of_mem h4]
  · rw [indicator_of_notMem (notMem_Iio.2 h.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ'.eventually_lt_const h] with n h2
    have h4 : ξ ∉ Ioo (-ε n) (δ n / √2) := fun h3 => h3.2.not_gt h2
    have h5 : edgePsi Q S ν γ (corrKernel Q n (p n)) n (ε n) (δ n) s ξ = 0 :=
      indicator_of_notMem h4 _
    exact h5.symm

/-- **The near part** (M19, 8.5): dominated convergence in `ξ` and in `s`. -/
theorem tendsto_lintegral_edgePsi (hQ : ContDiff ℝ 2 Q) (hSc : IsCompact S)
    (hS : EdgeGeometry Q S ν γ L) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hL : ∀ z₀ ∈ frontier S, ∀ (ξ : ℝ) (η : ℂ),
      Tendsto (fun n : ℕ => ‖corrKernel Q n (p n) (edgePointC Q ν n z₀ ξ)
        (edgePointC Q ν n z₀ η)‖ / (n * qLap Q z₀)) atTop (𝓝 (edgeKer ξ η)))
    (hD : ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ,
      C₀ / √n ≤ d → ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) {r : ℝ} (hr : IsTubeRadius S ν γ L r)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁) :
    Tendsto (fun n : ℕ => ∫⁻ s in Ico 0 L, ∫⁻ ξ,
        edgePsi Q S ν γ (corrKernel Q n (p n)) n (r * √(n * a₀)) (δ n) s ξ) atTop
      (𝓝 (∫⁻ s in Ico 0 L, ENNReal.ofReal √(qLap Q (γ s)) *
        ((ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (1 / 4) *
          ENNReal.ofReal (edgeLimit (δ₀ / √2)))))) := by
  have hε := tendsto_mul_sqrt_atTop hr.1 ha₀
  obtain ⟨G, hG, hle⟩ := exists_edgePsi_le hQ hSc hS hp hD (|δ₀| + 1) hr ha₀ ha
  have hev : ∀ᶠ n : ℕ in atTop, ∀ s ξ : ℝ,
      edgePsi Q S ν γ (corrKernel Q n (p n)) n (r * √(n * a₀)) (δ n) s ξ ≤ G ξ := by
    filter_upwards [hle, hδ.abs.eventually_le_const (lt_add_one |δ₀|),
      hε.eventually_gt_atTop ((|δ₀| + 1) / √2)] with n h1 h2 h3
    exact h1 (δ n) h2 ((div_le_div_of_nonneg_right h2 (by positivity)).trans_lt h3)
  have hK := fun n => measurable_corrKernel hQ.continuous.measurable n (p n)
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ∫⁻ ξ, G ξ)
    (Eventually.of_forall fun n => measurable_lintegral_edgePsi hS (hK n) n _ _)
    (hev.mono fun n hn => Eventually.of_forall fun s => lintegral_mono (hn s)) ?_
    (Eventually.of_forall fun s => ?_)
  · rw [setLIntegral_const, Real.volume_Ico]
    exact ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top
  · rw [← lintegral_lintegral_edgeSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Iio]
    refine tendsto_lintegral_filter_of_dominated_convergence G
      (Eventually.of_forall fun n => measurable_edgePsi_right hS (hK n) n _ _ s)
      (hev.mono fun n hn => Eventually.of_forall (hn s)) hG ?_
    filter_upwards [Measure.ae_ne volume (δ₀ / √2)] with ξ hξ
    exact tendsto_edgePsi hQ.continuous hS hp hL hδ hε s hξ

/-! ## The deep part -/

/-- `n^{-1/2} · C n e^{-c √n ρ} → 0`. -/
theorem tendsto_sqrt_mul_exp (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
      ENNReal.ofReal (C * n * Real.exp (-(c * √n)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => c * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1).const_mul (C / c)
  rw [mul_zero] at h2
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
  rw [ENNReal.ofReal_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hrn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← ENNReal.ofReal_inv_of_pos hrn, ← ENNReal.ofReal_mul (by positivity)]
  simp only [Function.comp_apply, pow_one]
  congr 1
  have h3 : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  calc C / c * (c * √n * Real.exp (-(c * √n))) = C * √n * Real.exp (-(c * √n)) := by field_simp
    _ = (√n)⁻¹ * (C * (√n * √n) * Real.exp (-(c * √n))) := by field_simp
    _ = _ := by rw [← h3]

/-- The points of `A_n(δ)` off the tube of radius `r` are deep points of `S`. -/
theorem mem_and_infDist_ge_of_notMem_tube (hS : EdgeGeometry Q S ν γ L) {a₀ a₁ r : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁) (hr : 0 < r) {n : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ : |δ| / √2 < r * √(n * a₀)) {z : ℂ}
    (hz : z ∈ edgeDilation Q S ν n δ)
    (hzt : z ∉ edgeTube Q S ν n (√2 * (r * √(n * a₀)))) :
    z ∈ S ∧ r * √(a₀ / a₁) ≤ infDist z (frontier S) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  have hle : |δ| ≤ |√2 * (r * √(n * a₀))| := by
    rw [abs_of_nonneg (a := √2 * (r * √(n * a₀))) (by positivity)]
    rw [div_lt_iff₀ h2] at hδ
    linarith
  refine ⟨?_, ?_⟩
  · unfold edgeDilation at hz
    split_ifs at hz
    · exact hz.resolve_right fun h => hzt (edgeTube_mono hle h)
    · exact hz.1
  · have h1 : r * √(a₀ / a₁) = r * √(n * a₀) / √(n * a₁) := by
      rw [mul_div_assoc, ← Real.sqrt_div (by positivity), mul_div_mul_left _ _ (by positivity)]
    rw [h1]
    exact not_lt.1 fun h => hzt (mem_edgeTube_of_infDist_lt hS (fun s => (ha s).2) hn h)

/-- **The deep part** (M19, 8.5) is `o(√n)`. -/
theorem tendsto_lintegral_far (hSc : IsCompact S) (hS : EdgeGeometry Q S ν γ L)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hD : ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ,
      C₀ / √n ≤ d → ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) {r : ℝ} (hr : 0 < r)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ s, a₀ ≤ qLap Q (γ s) ∧ qLap Q (γ s) ≤ a₁) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        ∫⁻ z in edgeDilation Q S ν n (δ n) \ edgeTube Q S ν n (√2 * (r * √(n * a₀))),
          edgeJ (corrKernel Q n (p n)) (edgeDilation Q S ν n (δ n)) z ∂dA) atTop (𝓝 0) := by
  obtain ⟨C, c, M, hC, hc, -, h⟩ := exists_edgeJ_le hS hp hD (|δ₀| + 1)
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  set ρ := r * √(a₀ / a₁)
  have hρ0 : 0 < ρ := by positivity
  have hSfin : dA S ≠ ⊤ := by
    rw [dA, smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne')
      hSc.measure_lt_top.ne
  have hlim := ENNReal.Tendsto.mul_const (tendsto_sqrt_mul_exp C (c := c * ρ) (by positivity))
    (Or.inr hSfin)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  have hM' : Tendsto (fun n : ℕ => M / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h, eventually_gt_atTop 0, hδ.abs.eventually_le_const (lt_add_one |δ₀|),
    (tendsto_mul_sqrt_atTop hr ha₀).eventually_gt_atTop ((|δ₀| + 1) / √2),
    hM'.eventually_le_const hρ0] with n h hn h2 h3 h4
  have h5 := (div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ √2)).trans_lt h3
  have hsub : ∀ z ∈ edgeDilation Q S ν n (δ n) \ edgeTube Q S ν n (√2 * (r * √(n * a₀))),
      z ∈ S ∧ ρ ≤ infDist z (frontier S) := fun z hz =>
    mem_and_infDist_ge_of_notMem_tube hS ha₀ ha hr hn h5 hz.1 hz.2
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  calc _ ≤ ∫⁻ _ in edgeDilation Q S ν n (δ n) \ edgeTube Q S ν n (√2 * (r * √(n * a₀))),
          ENNReal.ofReal (C * n * Real.exp (-(c * ρ * √n))) ∂dA := by
        refine setLIntegral_mono' ((measurableSet_edgeDilation hS n _).diff
          (measurableSet_edgeTube hS n _)) fun z hz => ?_
        obtain ⟨hzS, hzρ⟩ := hsub z hz
        refine (h (δ n) h2 z hzS (h4.trans hzρ)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left hzρ (by positivity)
    _ ≤ _ := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono fun z hz => (hsub z hz).1) _

end Edge

open Edge in
/-- M19, §8: the variance from the microscopic limit `hL` and the decay `hD`. -/
theorem tendsto_numberVariance_edgeDilation {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q) {S : Set ℂ}
    (hSc : IsCompact S) {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hL : ∀ z₀ ∈ frontier S, ∀ (ξ : ℝ) (η : ℂ),
      Tendsto (fun n : ℕ => ‖corrKernel Q n (p n) (edgePointC Q ν n z₀ ξ)
        (edgePointC Q ν n z₀ η)‖ / (n * qLap Q z₀)) atTop
        (𝓝 (1 / 2 * Real.exp (-‖(ξ : ℂ) - η‖ ^ 2 / 2) *
          ‖erfc (((ξ : ℂ) + conj η) / (√2 : ℂ))‖)))
    (hD : ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ,
      C₀ / √n ≤ d → ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q S ν n (δ n))) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := by
  obtain ⟨r, hr⟩ := hS.toIsEdgeParam.exists_isTubeRadius
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  have hπ : (ENNReal.ofReal π)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have h1 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal π)⁻¹)
    (tendsto_lintegral_edgePsi hQ hSc hS hp hL hD hδ hr ha₀ ha) (Or.inr hπ)
  have h2 := h1.add (tendsto_lintegral_far hSc hS hp hD hδ hr.1 ha₀ ha)
  have hconst : (ENNReal.ofReal π)⁻¹ * (∫⁻ s in Ico 0 L, ENNReal.ofReal √(qLap Q (γ s)) *
      ((ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal (1 / 4) *
        ENNReal.ofReal (edgeLimit (δ₀ / √2))))) + 0 =
      ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1] := by
    have h3 : ∀ s : ℝ, ENNReal.ofReal (√(qLap Q (γ s)) / 4) =
        ENNReal.ofReal √(qLap Q (γ s)) * ENNReal.ofReal (1 / 4) := fun s => by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; congr 1; ring
    have h4 : (ENNReal.ofReal π ^ 2)⁻¹ = (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal π)⁻¹ := by
      rw [ENNReal.inv_pow, sq]
    rw [← edge_constant_enn hS, add_zero, h4]
    simp_rw [h3]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _
      (ENNReal.mul_ne_top hπ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))]
    ring
  rw [hconst] at h2
  refine h2.congr' ?_
  have hε := tendsto_mul_sqrt_atTop hr.1 ha₀
  filter_upwards [eventually_gt_atTop 0, hδ.abs.eventually_le_const (lt_add_one |δ₀|),
    hε.eventually_gt_atTop ((|δ₀| + 1) / √2), eventually_abs_div_sqrt_le hδ ha₀ hr.1]
    with n hn h3 h4 h5
  have hb0 : 0 < √(n * a₀) := Real.sqrt_pos.2 (by positivity)
  have hK := measurable_corrKernel hQ.continuous.measurable n (p n)
  rw [← lintegral_near_eq hS hK hr ha₀ (fun s => (ha s).1) hn (mul_pos hr.1 hb0)
    (mul_div_cancel_right₀ _ hb0.ne').le
    ((div_le_div_of_nonneg_right h3 (by positivity)).trans_lt h4) h5, ← mul_add,
    lintegral_inter_add_sdiff _ _ (measurableSet_edgeTube hS n _),
    numberVariance_eq_kernelVariance (hp n) (measurableSet_edgeDilation hS n (δ n))]
  rfl

end CS
