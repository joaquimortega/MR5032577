/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Peeling
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The peeling lemma in a weighted `L²` space

Blueprint: `blueprint/M19_EdgeKernel.md`, 5.1, 5.2. `CS.Edge.peeling` for functions, with the scalar
product `∫ conj(f) g ω dμ`; the isometry `f ↦ √ω f` into `L²(μ)` avoids measures with density.
-/

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace CS
namespace Edge

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ω : α → ℝ}

/-- `√ω f` is in `L²` if `‖f‖² ω` is integrable. -/
theorem memLp_sqrt_mul (hω : ∀ a, 0 ≤ ω a) (hωm : AEStronglyMeasurable ω μ) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun a => ‖f a‖ ^ 2 * ω a) μ) :
    MemLp (fun a => (√(ω a) : ℂ) * f a) 2 μ := by
  have hm : AEStronglyMeasurable (fun a => (√(ω a) : ℂ) * f a) μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hωm)).mul hf
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine hi.congr (.of_forall fun a => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hω a)]
  ring

/-- The inner product of `√ω f` and `√ω g` in `L²` is `∫ conj f · g · ω`. -/
theorem inner_toLp_sqrt_mul (hω : ∀ a, 0 ≤ ω a) {f g : α → ℂ}
    (hf : MemLp (fun a => (√(ω a) : ℂ) * f a) 2 μ)
    (hg : MemLp (fun a => (√(ω a) : ℂ) * g a) 2 μ) :
    inner ℂ (hf.toLp _) (hg.toLp _) = ∫ a, conj (f a) * g a * (ω a : ℂ) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
  rw [h1, h2, RCLike.inner_apply]
  have : (ω a : ℂ) = (√(ω a) : ℂ) * (√(ω a) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hω a)]
  rw [this, map_mul, Complex.conj_ofReal]
  ring

/-- The squared norm of `√ω f` in `L²` is `∫ ‖f‖² ω`. -/
theorem norm_sq_toLp_sqrt_mul (hω : ∀ a, 0 ≤ ω a) {f : α → ℂ}
    (hf : MemLp (fun a => (√(ω a) : ℂ) * f a) 2 μ) :
    ‖hf.toLp _‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 * ω a ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp _)
  rw [inner_toLp_sqrt_mul hω hf hf] at h
  have e : ∫ a, conj (f a) * f a * (ω a : ℂ) ∂μ = ((∫ a, ‖f a‖ ^ 2 * ω a ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [Complex.conj_mul']
    push_cast
    rfl
  rw [e] at h
  refine (Complex.ofReal_injective (h.trans ?_)).symm
  push_cast
  rfl

/-- **The peeling lemma in the weighted space** (M19, 5.1). -/
theorem peeling_weighted (hω : ∀ a, 0 ≤ ω a) (hωm : AEStronglyMeasurable ω μ) {N : ℕ}
    {e x : ℕ → α → ℂ} {c : ℕ → ℂ} {ε δ : ℝ} (hε : 0 ≤ ε) (hN : √N * ε ≤ δ) (hεδ : ε ≤ δ)
    (hδ : δ ≤ 1 / 16) (hem : ∀ k, AEStronglyMeasurable (e k) μ)
    (hxm : ∀ k, AEStronglyMeasurable (x k) μ)
    (hei : ∀ k < N, Integrable (fun a => ‖e k a‖ ^ 2 * ω a) μ)
    (hxi : ∀ k ≤ N, Integrable (fun a => ‖x k a‖ ^ 2 * ω a) μ)
    (hx : ∀ k < N, ∀ᵐ a ∂μ, x k a = c k * e k a + x (k + 1) a)
    (he : ∀ k < N, |(∫ a, ‖e k a‖ ^ 2 * ω a ∂μ) - 1| ≤ ε)
    (hxe : ∀ k < N, ‖∫ a, conj (e k a) * x (k + 1) a * (ω a : ℂ) ∂μ‖ ≤
      ε * √(∫ a, ‖x (k + 1) a‖ ^ 2 * ω a ∂μ))
    (hee : ∀ k < N, ∀ b : ℕ → ℂ,
      ‖∫ a, conj (e k a) * (∑ j ∈ Finset.Ioo k N, b j * e j a) * (ω a : ℂ) ∂μ‖ ≤
        ε * √(∫ a, ‖∑ j ∈ Finset.Ioo k N, b j * e j a‖ ^ 2 * ω a ∂μ)) :
    ∫ a, ‖x N a‖ ^ 2 * ω a ∂μ ≤ 4 * ∫ a, ‖x 0 a‖ ^ 2 * ω a ∂μ ∧
      √(∑ k ∈ Finset.range N, ‖c k - ∫ a, conj (e k a) * x 0 a * (ω a : ℂ) ∂μ‖ ^ 2) ≤
        20 * δ * √(∫ a, ‖x 0 a‖ ^ 2 * ω a ∂μ) := by
  have me : ∀ k < N, MemLp (fun a => (√(ω a) : ℂ) * e k a) 2 μ := fun k hk =>
    memLp_sqrt_mul hω hωm (hem k) (hei k hk)
  have mx : ∀ k ≤ N, MemLp (fun a => (√(ω a) : ℂ) * x k a) 2 μ := fun k hk =>
    memLp_sqrt_mul hω hωm (hxm k) (hxi k hk)
  set e' : ℕ → Lp ℂ 2 μ := fun k => if h : k < N then (me k h).toLp _ else 0 with he'
  set x' : ℕ → Lp ℂ 2 μ := fun k => if h : k ≤ N then (mx k h).toLp _ else 0 with hx'
  have e1 : ∀ k (h : k < N), e' k = (me k h).toLp _ := fun k h => by simp [he', h]
  have x1 : ∀ k (h : k ≤ N), x' k = (mx k h).toLp _ := fun k h => by simp [hx', h]
  have nx : ∀ k ≤ N, ‖x' k‖ = √(∫ a, ‖x k a‖ ^ 2 * ω a ∂μ) := fun k hk => by
    rw [← norm_sq_toLp_sqrt_mul hω (mx k hk), Real.sqrt_sq (norm_nonneg _), x1 k hk]
  have ms : ∀ (k : ℕ) (b : ℕ → ℂ),
      MemLp (fun a => (√(ω a) : ℂ) * ∑ j ∈ Finset.Ioo k N, b j * e j a) 2 μ := fun k b => by
    have := memLp_finsetSum (Finset.Ioo k N) (p := 2) (μ := μ)
      (f := fun j a => b j * ((√(ω a) : ℂ) * e j a))
      fun j hj => (me j (Finset.mem_Ioo.1 hj).2).const_mul (b j)
    refine this.congr_norm ?_ (.of_forall fun a => ?_)
    · refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_sqrt.comp_aestronglyMeasurable hωm))).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hem j).const_mul (b j)
    · simp only [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
  have s1 : ∀ (k : ℕ) (b : ℕ → ℂ), ∑ j ∈ Finset.Ioo k N, b j • e' j = (ms k b).toLp _ :=
    fun k b => by
    refine Lp.ext ?_
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ a ∂μ, ∀ j ∈ Finset.Ioo k N,
        (b j • e' j : Lp ℂ 2 μ) a = b j * ((√(ω a) : ℂ) * e j a) := by
      rw [Filter.eventually_all_finset]
      intro j hj
      rw [e1 j (Finset.mem_Ioo.1 hj).2]
      filter_upwards [Lp.coeFn_smul (b j) ((me j (Finset.mem_Ioo.1 hj).2).toLp _),
        (me j (Finset.mem_Ioo.1 hj).2).coeFn_toLp] with a h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [h1, (ms k b).coeFn_toLp] with a h1 h2
    rw [h2, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [h1 j hj]; ring
  have key := peeling (e := e') (x := x') (c := c) hε hN hεδ hδ ?_ ?_ ?_ ?_
  · obtain ⟨k1, k2⟩ := key
    rw [nx N le_rfl, nx 0 (Nat.zero_le _)] at k1
    rw [nx 0 (Nat.zero_le _)] at k2
    constructor
    · have p0 : ∀ k, 0 ≤ ∫ a, ‖x k a‖ ^ 2 * ω a ∂μ := fun k =>
        integral_nonneg fun a => mul_nonneg (sq_nonneg _) (hω a)
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) k1 2
      rw [mul_pow, Real.sq_sqrt (p0 _), Real.sq_sqrt (p0 _)] at this
      linarith
    · refine le_trans (le_of_eq ?_) k2
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [e1 k (Finset.mem_range.1 hk), x1 0 (Nat.zero_le _), inner_toLp_sqrt_mul hω]
  · intro k hk
    rw [x1 k hk.le, x1 (k + 1) hk, e1 k hk, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [hx k hk] with a ha
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ha]
    ring
  · intro k hk
    rw [e1 k hk, norm_sq_toLp_sqrt_mul hω]
    exact he k hk
  · intro k hk
    rw [nx (k + 1) hk, e1 k hk, x1 (k + 1) hk, inner_toLp_sqrt_mul hω]
    exact hxe k hk
  · intro k hk b
    have h1 : ‖(ms k b).toLp _‖ =
        √(∫ a, ‖∑ j ∈ Finset.Ioo k N, b j * e j a‖ ^ 2 * ω a ∂μ) := by
      rw [← norm_sq_toLp_sqrt_mul hω (ms k b), Real.sqrt_sq (norm_nonneg _)]
    rw [s1, h1, e1 k hk, inner_toLp_sqrt_mul hω]
    exact hee k hk b

end Edge
end CS
