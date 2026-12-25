/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.BulkKernel.SubMean
import CountingStatistics.OrthoPolys

/-!
# The reproducing kernel of the polynomials of degree `< n`

Blueprint: `blueprint/M18_BulkKernel.md`, notation and 4.2. `kernelPoly n p w` is the polynomial
`k_w(z) = ∑_{j<n} p_j(z) conj p_j(w)`, without weights.
-/

open MeasureTheory Metric Set Filter Complex Polynomial
open scoped Topology ComplexConjugate Real

namespace CS

variable {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}

/-- The polynomial `k_w(z) = ∑_{j<n} p_j(z) conj p_j(w)`. -/
noncomputable def kernelPoly (n : ℕ) (p : ℕ → ℂ[X]) (w : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range n, C (conj ((p j).eval w)) * p j

theorem eval_kernelPoly (n : ℕ) (p : ℕ → ℂ[X]) (w z : ℂ) :
    (kernelPoly n p w).eval z = ∑ j ∈ Finset.range n, (p j).eval z * conj ((p j).eval w) := by
  simp [kernelPoly, eval_finsetSum, mul_comm]

theorem corrKernel_eq_kernelPoly (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    corrKernel Q n p z w =
      (Real.exp (-(n * (Q z + Q w)) / 2) : ℂ) * (kernelPoly n p w).eval z := by
  rw [corrKernel, eval_kernelPoly]

theorem norm_corrKernel_eq (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ‖corrKernel Q n p z w‖ =
      Real.exp (-(n * (Q z + Q w)) / 2) * ‖(kernelPoly n p w).eval z‖ := by
  rw [corrKernel_eq_kernelPoly, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `|K_n(z, w)|² = |k_w(z)|² e^{-nQ(z)} e^{-nQ(w)}`. -/
theorem norm_sq_corrKernel_eq (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ‖corrKernel Q n p z w‖ ^ 2 =
      ‖(kernelPoly n p w).eval z‖ ^ 2 * weight Q n z * weight Q n w := by
  have h : Real.exp (-(n * (Q z + Q w)) / 2) ^ 2 = weight Q n z * weight Q n w := by
    rw [weight, weight, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [norm_corrKernel_eq, mul_pow, h]
  ring

/-- `k_w` is square integrable, and `∫ |k_w|² e^{-nQ} dA = K_n(w, w) e^{nQ(w)}`. -/
theorem integrable_norm_sq_kernelPoly (hp : IsOrthonormalPolys Q n p) (w : ℂ) :
    Integrable (fun z => ‖(kernelPoly n p w).eval z‖ ^ 2 * weight Q n z) dA ∧
      ∫ z, ‖(kernelPoly n p w).eval z‖ ^ 2 * weight Q n z ∂dA =
        ‖corrKernel Q n p w w‖ * Real.exp (n * Q w) := by
  have h1 : weight Q n w * Real.exp (n * Q w) = 1 := by rw [weight, ← Real.exp_add]; simp
  have h2 : ∀ z, ‖(kernelPoly n p w).eval z‖ ^ 2 * weight Q n z =
      ‖corrKernel Q n p z w‖ ^ 2 * Real.exp (n * Q w) := fun z => by
    rw [norm_sq_corrKernel_eq, mul_assoc _ (weight Q n w), h1, mul_one]
  simp only [h2]
  exact ⟨(integrable_sq_norm_corrKernel hp w).mul_const _, by
    rw [integral_mul_const, integral_sq_norm_corrKernel hp w]⟩

/-- A polynomial of degree `< n` is a combination of `p_0, …, p_{n-1}`. -/
theorem IsOrthonormalPolys.exists_eq_sum (hp : IsOrthonormalPolys Q n p) {q : ℂ[X]}
    (hq : q.degree < n) : ∃ c : ℕ → ℂ, q = ∑ j ∈ Finset.range n, C (c j) * p j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simpa [degree_eq_bot] using hq⟩
  have hdeg : q.natDegree < n := by
    rcases eq_or_ne q 0 with rfl | h0
    · simpa using hn
    · exact (natDegree_lt_iff_degree_lt h0).2 hq
  refine ⟨fun j => if hj : j < n then
    ∑ i : Fin n, q.coeff i * (coeffMatrix n p)⁻¹ i ⟨j, hj⟩ else 0, Polynomial.funext fun z => ?_⟩
  rw [eval_eq_sum_range' hdeg, eval_finsetSum, Finset.sum_range, Finset.sum_range]
  simp only [Fin.is_lt, dite_true, Fin.eta, eval_mul, eval_C, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp.pow_eq_sum i z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The reproducing property**: `q(w) = ∫ q conj(k_w) e^{-nQ} dA` for `deg q < n`. -/
theorem IsOrthonormalPolys.reproducing (hp : IsOrthonormalPolys Q n p) {q : ℂ[X]}
    (hq : q.degree < n) (w : ℂ) :
    Integrable (fun z => q.eval z * conj ((kernelPoly n p w).eval z) * (weight Q n z : ℂ)) dA ∧
      ∫ z, q.eval z * conj ((kernelPoly n p w).eval z) * (weight Q n z : ℂ) ∂dA = q.eval w := by
  obtain ⟨c, rfl⟩ := hp.exists_eq_sum hq
  have h : ∀ z, (∑ j ∈ Finset.range n, C (c j) * p j).eval z *
      conj ((kernelPoly n p w).eval z) * (weight Q n z : ℂ) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, c j * (p k).eval w *
        ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ)) := fun z => by
    rw [eval_kernelPoly, eval_finsetSum, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C, map_mul, conj_conj]
    ring
  simp only [h]
  have hi : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n, Integrable (fun z =>
      c j * (p k).eval w * ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ))) dA :=
    fun j hj k hk =>
      (hp.integrable j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk)).const_mul _
  refine ⟨integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hi j hj k hk, ?_⟩
  rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hi j hj k hk,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k hk => hi j hj k hk]
  rw [Finset.sum_eq_single j]
  · rw [integral_const_mul, hp.orthonormal j (Finset.mem_range.1 hj) j (Finset.mem_range.1 hj)]
    simp
  · intro k hk hkj
    rw [integral_const_mul, hp.orthonormal j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk),
      ite_eq_right (Ne.symm hkj), mul_zero]
  · exact fun h => absurd hj h

/-- **The diagonal bound** (blueprint M18, 4.2): `K_n(w, w) ≤ C n` on compact sets. -/
theorem exists_norm_corrKernel_self_le (hQ : ContDiff ℝ 2 Q) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p → ∀ w ∈ K,
      ‖corrKernel Q n p w w‖ ≤ C * n := by
  obtain ⟨C, hC, h⟩ := exists_norm_sq_mul_weight_le hQ hK
  refine ⟨C * π, by positivity, fun n hn p hp w hw => ?_⟩
  obtain ⟨hi, hI⟩ := integrable_norm_sq_kernelPoly hp w
  have hi' := integrable_dA_iff.1 hi
  have h1 := h n hn w hw (fun z => (kernelPoly n p w).eval z)
    (kernelPoly n p w).differentiable.differentiableOn hi'.integrableOn
  have h2 : ∫ z in ball w (1 / √n), ‖(kernelPoly n p w).eval z‖ ^ 2 * weight Q n z ≤
      π * (‖corrKernel Q n p w w‖ * Real.exp (n * Q w)) := by
    rw [← hI, integral_dA, smul_eq_mul, mul_inv_cancel_left₀ Real.pi_pos.ne']
    exact setIntegral_le_integral hi' (ae_of_all _ fun z => by unfold weight; positivity)
  have h3 := norm_sq_corrKernel_eq Q n p w w
  set N := ‖corrKernel Q n p w w‖
  have hw0 : 0 < weight Q n w := Real.exp_pos _
  have h4 : weight Q n w * Real.exp (n * Q w) = 1 := by rw [weight, ← Real.exp_add]; simp
  have h5 : N ^ 2 ≤ C * π * n * N := by
    calc N ^ 2 ≤ C * n * (π * (N * Real.exp (n * Q w))) * weight Q n w := by
          rw [h3]
          exact mul_le_mul_of_nonneg_right (h1.trans (by gcongr)) hw0.le
      _ = C * π * n * N * (weight Q n w * Real.exp (n * Q w)) := by ring
      _ = _ := by rw [h4, mul_one]
  rcases (norm_nonneg _ : 0 ≤ N).eq_or_lt with h0 | h0
  · have : 0 ≤ C * π * n := by positivity
    linarith
  · nlinarith

/-- `k_w` has degree `< n`. -/
theorem degree_kernelPoly_lt {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (w : ℂ) : (kernelPoly n p w).degree < n := by
  rw [kernelPoly]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  rw [← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans_lt (degree_le_natDegree.trans_lt ?_)
  rw [hp.natDegree_eq j hj']
  exact WithBot.coe_lt_coe.2 hj'

end CS
