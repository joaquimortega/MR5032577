/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.Outer

/-!
# The expansion of a polynomial in the functions `F_k`: algebra

Blueprint: `blueprint/M19_EdgeKernel.md`, 5.2. For a polynomial `q` of degree `< n`,
`q(ψ(ζ)) = ζ^{n-1} Y_0(1/ζ)` with `Y_0` holomorphic at `0`, and dividing successively by the
functions `E_k` one gets `q ∘ ψ = ∑_{k ≤ N} c_k f_k + ζ^{n-N-1} Y_N(1/ζ)`.
-/

open Metric Set Filter Complex Polynomial Bornology
open scoped Topology

namespace CS
namespace Edge

/-- `s ψ(1/s)` extends to a holomorphic function at `0`. -/
theorem exists_chartP {ψ : ℂ → ℂ} {ρ₀ R : ℝ} (h0 : 0 < ρ₀) (hR0 : 0 < R) (hR : R ≤ ρ₀⁻¹)
    (hd : DifferentiableOn ℂ ψ {ζ | ρ₀ < ‖ζ‖})
    (ht : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun ζ => ψ ζ / ζ) (cobounded ℂ) (𝓝 c)) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (ball 0 R) ∧ ∀ s ≠ 0, P s = s * ψ s⁻¹ := by
  obtain ⟨c, -, hc⟩ := ht
  have hop : IsOpen {ζ : ℂ | ρ₀ < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨Function.update (fun s => s * ψ s⁻¹) 0 c, ?_, fun s hs => by simp [hs]⟩
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hR0)]
  constructor
  · have h1 : DifferentiableOn ℂ (fun s : ℂ => s * ψ s⁻¹) (ball 0 R \ {0}) := fun s hs => by
      have hs0 : s ≠ 0 := hs.2
      have h2 : ρ₀ < ‖s⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ h0 (norm_pos_iff.2 hs0)]
        exact (mem_ball_zero_iff.1 hs.1).trans_le hR
      exact (differentiableAt_id.mul (((hd _ h2).differentiableAt (hop.mem_nhds h2)).comp s
        (differentiableAt_inv hs0))).differentiableWithinAt
    exact h1.congr fun s hs => by simp [show s ≠ 0 from hs.2]
  · rw [continuousAt_update_same]
    refine (hc.comp tendsto_inv₀_nhdsNE_zero).congr fun s => ?_
    simp [div_inv_eq_mul, mul_comm]

/-- `Y_0(s) = s^{n-1} q(ψ(1/s))` is holomorphic. -/
theorem exists_edgeY {ψ : ℂ → ℂ} {ρ₀ R : ℝ} (h0 : 0 < ρ₀) (hR0 : 0 < R) (hR : R ≤ ρ₀⁻¹)
    (hd : DifferentiableOn ℂ ψ {ζ | ρ₀ < ‖ζ‖})
    (ht : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun ζ => ψ ζ / ζ) (cobounded ℂ) (𝓝 c))
    {q : ℂ[X]} {n : ℕ} (hq : q.degree < n) :
    ∃ Y : ℂ → ℂ, DifferentiableOn ℂ Y (ball 0 R) ∧
      ∀ ζ ≠ 0, q.eval (ψ ζ) = ζ ^ n * ζ⁻¹ * Y ζ⁻¹ := by
  obtain ⟨P, hP, hP'⟩ := exists_chartP h0 hR0 hR hd ht
  refine ⟨fun s => ∑ j ∈ Finset.range n, q.coeff j * s ^ (n - 1 - j) * P s ^ j,
    DifferentiableOn.fun_sum fun j _ =>
      ((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul (hP.pow _),
    fun ζ hζ => ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hq0).2 hq),
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [hP' _ (inv_ne_zero hζ), inv_inv, mul_pow]
    have e : ζ ^ n = ζ * ζ ^ (n - 1 - j) * ζ ^ j := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [e]
    have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
    have h2 : ∀ m : ℕ, ζ ^ m * ζ⁻¹ ^ m = 1 := fun m => by rw [← mul_pow, h1, one_pow]
    calc q.coeff j * ψ ζ ^ j = q.coeff j * ψ ζ ^ j * (ζ * ζ⁻¹) *
          (ζ ^ (n - 1 - j) * ζ⁻¹ ^ (n - 1 - j)) * (ζ ^ j * ζ⁻¹ ^ j) := by
          rw [h1, h2, h2]; ring
      _ = _ := by ring

/-- The successive quotients `Y_{j+1} = (Y_j - c_j E_{j+1}) / s`, `c_j = Y_j(0) / E_{j+1}(0)`. -/
noncomputable def peelY (E : ℕ → ℂ → ℂ) (Y : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => Y
  | j + 1 => dslope (fun s => peelY E Y j s - peelY E Y j 0 / E (j + 1) 0 * E (j + 1) s) 0

/-- The coefficients `c_j = Y_j(0) / E_{j+1}(0)`. -/
noncomputable def peelC (E : ℕ → ℂ → ℂ) (Y : ℂ → ℂ) (j : ℕ) : ℂ :=
  peelY E Y j 0 / E (j + 1) 0

variable {E : ℕ → ℂ → ℂ} {Y : ℂ → ℂ} {R : ℝ}

theorem differentiableOn_peelY (hR : 0 < R) (hE : ∀ k, DifferentiableOn ℂ (E k) (ball 0 R))
    (hY : DifferentiableOn ℂ Y (ball 0 R)) (j : ℕ) :
    DifferentiableOn ℂ (peelY E Y j) (ball 0 R) := by
  induction j with
  | zero => exact hY
  | succ j ih =>
    rw [peelY, Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)]
    exact ih.sub ((hE _).const_mul _)

theorem peelY_eq (hE0 : ∀ k, E k 0 ≠ 0) (j : ℕ) (s : ℂ) :
    peelY E Y j s = peelC E Y j * E (j + 1) s + s * peelY E Y (j + 1) s := by
  have h := sub_smul_dslope
    (fun s => peelY E Y j s - peelY E Y j 0 / E (j + 1) 0 * E (j + 1) s) 0 s
  rw [sub_zero, div_mul_cancel₀ _ (hE0 _), sub_self, sub_zero, smul_eq_mul] at h
  rw [peelY, h, peelC]
  ring

/-- The remainder after `j` steps, as a function of `ζ`. -/
noncomputable def peelX (E : ℕ → ℂ → ℂ) (Y : ℂ → ℂ) (n j : ℕ) (ζ : ℂ) : ℂ :=
  ζ ^ n * ζ⁻¹ ^ (j + 1) * peelY E Y j ζ⁻¹

theorem peelX_eq (hE0 : ∀ k, E k 0 ≠ 0) (n j : ℕ) (ζ : ℂ) :
    peelX E Y n j ζ = peelC E Y j * (ζ ^ n * ζ⁻¹ ^ (j + 1) * E (j + 1) ζ⁻¹) +
      peelX E Y n (j + 1) ζ := by
  rw [peelX, peelX, peelY_eq hE0]
  ring

/-- `x_{j+1} = f_{j+1} g(1/ζ)` with `g` holomorphic, `g(0) = 0`. -/
theorem exists_peelX_succ (hR : 0 < R) (hE : ∀ k, DifferentiableOn ℂ (E k) (ball 0 R))
    (hE0 : ∀ k s, E k s ≠ 0) (hY : DifferentiableOn ℂ Y (ball 0 R)) (n j : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ g 0 = 0 ∧ ∀ ζ,
      peelX E Y n (j + 1) ζ = (ζ ^ n * ζ⁻¹ ^ (j + 1) * E (j + 1) ζ⁻¹) * g ζ⁻¹ := by
  refine ⟨fun s => s * peelY E Y (j + 1) s / E (j + 1) s,
    (differentiableOn_id.mul (differentiableOn_peelY hR hE hY _)).div (hE _)
      fun s _ => hE0 _ s, by simp, fun ζ => ?_⟩
  rw [peelX]
  field_simp [hE0 (j + 1) ζ⁻¹]
  ring

/-- `∑_{j<i<N} b_i f_{i+1} = f_{j+1} g(1/ζ)` with `g` holomorphic, `g(0) = 0`. -/
theorem exists_sum_eq (hE : ∀ k, DifferentiableOn ℂ (E k) (ball 0 R))
    (hE0 : ∀ k s, E k s ≠ 0) (n j N : ℕ) (b : ℕ → ℂ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ g 0 = 0 ∧ ∀ ζ,
      ∑ i ∈ Finset.Ioo j N, b i * (ζ ^ n * ζ⁻¹ ^ (i + 1) * E (i + 1) ζ⁻¹) =
        (ζ ^ n * ζ⁻¹ ^ (j + 1) * E (j + 1) ζ⁻¹) * g ζ⁻¹ := by
  refine ⟨fun s => ∑ i ∈ Finset.Ioo j N, b i * s ^ (i - j) * (E (i + 1) s / E (j + 1) s),
    DifferentiableOn.fun_sum fun i _ => ((differentiableOn_const _).mul
      (differentiableOn_id.pow _)).mul ((hE _).div (hE _) fun s _ => hE0 _ s), ?_, fun ζ => ?_⟩
  · refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_Ioo.1 hi).1
    simp [show i - j ≠ 0 by omega]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_Ioo.1 hi).1
    have e : i + 1 = (j + 1) + (i - j) := by omega
    have e2 : ζ⁻¹ ^ (i + 1) = ζ⁻¹ ^ (j + 1) * ζ⁻¹ ^ (i - j) := by rw [← pow_add, ← e]
    have := hE0 (j + 1) ζ⁻¹
    rw [e2]
    calc _ = b i * (ζ ^ n * (ζ⁻¹ ^ (j + 1) * ζ⁻¹ ^ (i - j)) * E (i + 1) ζ⁻¹) *
          (E (j + 1) ζ⁻¹ / E (j + 1) ζ⁻¹) := by rw [div_self this, mul_one]
      _ = _ := by ring

end Edge
end CS
