/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Peeling an almost orthonormal family in a Hilbert space

Blueprint: `blueprint/M19_EdgeKernel.md`, 5.1.
-/

open Finset

namespace CS
namespace Edge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The norm of `c • e + y` when `y` is almost orthogonal to `e` and `e` is almost a unit vector:
a two-sided estimate of its square. -/
theorem abs_norm_sq_smul_add_sub_le {e y : H} {c : ℂ} {ε : ℝ} (he : |‖e‖ ^ 2 - 1| ≤ ε)
    (hy : ‖inner ℂ e y‖ ≤ ε * ‖y‖) :
    |‖c • e + y‖ ^ 2 - ‖c‖ ^ 2 - ‖y‖ ^ 2| ≤ ε * ‖c‖ ^ 2 + 2 * ε * ‖c‖ * ‖y‖ := by
  have h1 : ‖c • e + y‖ ^ 2 =
      ‖c‖ ^ 2 * ‖e‖ ^ 2 + 2 * RCLike.re (inner ℂ (c • e) y) + ‖y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow]
  have h2 : |RCLike.re (inner ℂ (c • e) y)| ≤ ‖c‖ * (ε * ‖y‖) := by
    refine (RCLike.abs_re_le_norm _).trans ?_
    rw [inner_smul_left, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg c)
  have h3 : |‖c‖ ^ 2 * (‖e‖ ^ 2 - 1)| ≤ ‖c‖ ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖c‖)]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  rw [abs_le] at h2 h3 ⊢
  rw [h1]
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

/-- Cauchy-Schwarz for a partial sum of at most `N` terms. -/
theorem sum_le_sqrt_mul_sqrt {d : ℕ → ℝ} {s : Finset ℕ} {N : ℕ} (hs : s ⊆ range N) :
    ∑ k ∈ s, d k ≤ √N * √(∑ k ∈ s, d k ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have := card_le_card hs
  rw [card_range] at this
  exact_mod_cast this

/-- The cross term in the telescoped inequalities. -/
theorem two_mul_sum_cross_le {N : ℕ} {d X : ℕ → ℝ} {ε δ m : ℝ} {s : Finset ℕ} (hs : s ⊆ range N)
    (hε : 0 ≤ ε) (hN : √N * ε ≤ δ) (hm : 0 ≤ m) (hd : ∀ k, 0 ≤ d k)
    (hX : ∀ k ∈ s, X (k + 1) ≤ m) :
    ∑ k ∈ s, 2 * ε * d k * X (k + 1) ≤ δ * (∑ k ∈ s, d k ^ 2 + m ^ 2) := by
  have hS : 0 ≤ ∑ k ∈ s, d k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hδ : 0 ≤ δ := le_trans (by positivity) hN
  have h1 : ∑ k ∈ s, 2 * ε * d k * X (k + 1) ≤ 2 * ε * m * ∑ k ∈ s, d k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have := mul_le_mul_of_nonneg_left (hX k hk) (mul_nonneg (mul_nonneg zero_le_two hε) (hd k))
    linarith
  have h2 : 2 * ε * m * ∑ k ∈ s, d k ≤ (√N * ε) * (2 * √(∑ k ∈ s, d k ^ 2) * m) := by
    have := mul_le_mul_of_nonneg_left (sum_le_sqrt_mul_sqrt (d := d) hs)
      (mul_nonneg (mul_nonneg zero_le_two hε) hm)
    linarith
  have h3 : 2 * √(∑ k ∈ s, d k ^ 2) * m ≤ ∑ k ∈ s, d k ^ 2 + m ^ 2 := by
    have := two_mul_le_add_sq (√(∑ k ∈ s, d k ^ 2)) m
    rwa [Real.sq_sqrt hS] at this
  calc ∑ k ∈ s, 2 * ε * d k * X (k + 1)
      ≤ (√N * ε) * (2 * √(∑ k ∈ s, d k ^ 2) * m) := h1.trans h2
    _ ≤ δ * (∑ k ∈ s, d k ^ 2 + m ^ 2) := mul_le_mul hN h3 (by positivity) hδ

/-- Telescoping a sum of differences over `Ico K M`. -/
theorem sum_Ico_sub_succ (f : ℕ → ℝ) {K M : ℕ} (h : K ≤ M) :
    ∑ k ∈ Ico K M, (f k - f (k + 1)) = f K - f M := by
  simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun i => -f i) h

/-- The real form of the lower estimate: `X` does not grow by more than a factor, and the
coefficients are square summable against `X 0`. -/
theorem le_of_sq_ge_recursion {N : ℕ} {d X : ℕ → ℝ} {ε δ : ℝ} (hε : 0 ≤ ε) (hN : √N * ε ≤ δ)
    (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 16) (hd : ∀ k, 0 ≤ d k) (hX : ∀ k, 0 ≤ X k)
    (h : ∀ k < N, (1 - ε) * d k ^ 2 + X (k + 1) ^ 2 - 2 * ε * d k * X (k + 1) ≤ X k ^ 2) :
    (∀ k ≤ N, X k ^ 2 ≤ 2 * X 0 ^ 2) ∧ ∑ k ∈ range N, d k ^ 2 ≤ 4 * X 0 ^ 2 := by
  obtain ⟨K, hK, hmax⟩ := exists_max_image (range (N + 1)) X ⟨0, by simp⟩
  have hKN : K ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hK)
  have hmax' : ∀ k ≤ N, X k ≤ X K := fun k hk => hmax k (mem_range.2 (Nat.lt_succ_of_le hk))
  have key : ∀ M ≤ N,
      (1 - ε - δ) * ∑ k ∈ range M, d k ^ 2 + X M ^ 2 - δ * X K ^ 2 ≤ X 0 ^ 2 := by
    intro M hM
    have h1 : ∑ k ∈ range M, ((1 - ε) * d k ^ 2 - 2 * ε * d k * X (k + 1)) ≤
        ∑ k ∈ range M, (X k ^ 2 - X (k + 1) ^ 2) :=
      sum_le_sum fun k hk => by
        have := h k (lt_of_lt_of_le (mem_range.1 hk) hM)
        linarith
    rw [sum_sub_distrib, ← mul_sum, sum_range_sub' (fun k => X k ^ 2)] at h1
    have h2 := two_mul_sum_cross_le (X := X) (m := X K) (range_mono hM) hε hN (hX K) hd
      (fun k hk => hmax' _ (le_trans (Nat.succ_le_of_lt (mem_range.1 hk)) hM))
    linarith
  have hsum : ∀ M, 0 ≤ (1 - ε - δ) * ∑ k ∈ range M, d k ^ 2 := fun M =>
    mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  have hm : X K ^ 2 ≤ 16 / 15 * X 0 ^ 2 := by
    have h1 := key K hKN
    have h2 := hsum K
    have h3 : δ * X K ^ 2 ≤ 1 / 16 * X K ^ 2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
    linarith
  refine ⟨fun k hk => ?_, ?_⟩
  · have := pow_le_pow_left₀ (hX k) (hmax' k hk) 2
    nlinarith [sq_nonneg (X 0)]
  · have h1 := key N le_rfl
    have h2 : 7 / 8 * ∑ k ∈ range N, d k ^ 2 ≤ (1 - ε - δ) * ∑ k ∈ range N, d k ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : δ * X K ^ 2 ≤ 1 / 16 * X K ^ 2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
    nlinarith [sq_nonneg (X N), sq_nonneg (X 0)]

/-- The real form of the upper estimate, for a sequence vanishing at `N`. -/
theorem sq_le_of_sq_le_recursion {N : ℕ} {d X : ℕ → ℝ} {ε δ : ℝ} (hε : 0 ≤ ε) (hN : √N * ε ≤ δ)
    (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 16) (hd : ∀ k, 0 ≤ d k) (hX : ∀ k, 0 ≤ X k) (hXN : X N = 0)
    (h : ∀ k < N, X k ^ 2 ≤ (1 + ε) * d k ^ 2 + X (k + 1) ^ 2 + 2 * ε * d k * X (k + 1)) :
    ∀ k ≤ N, X k ^ 2 ≤ 2 * ∑ j ∈ range N, d j ^ 2 := by
  obtain ⟨K, hK, hmax⟩ := exists_max_image (range (N + 1)) X ⟨0, by simp⟩
  have hKN : K ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hK)
  have hmax' : ∀ k ≤ N, X k ≤ X K := fun k hk => hmax k (mem_range.2 (Nat.lt_succ_of_le hk))
  have hsub : Ico K N ⊆ range N := fun k hk => mem_range.2 (mem_Ico.1 hk).2
  have h1 : ∑ k ∈ Ico K N, (X k ^ 2 - X (k + 1) ^ 2) ≤
      ∑ k ∈ Ico K N, ((1 + ε) * d k ^ 2 + 2 * ε * d k * X (k + 1)) :=
    sum_le_sum fun k hk => by
      have := h k (mem_Ico.1 hk).2
      linarith
  rw [sum_Ico_sub_succ (fun k => X k ^ 2) hKN, sum_add_distrib, ← mul_sum, hXN] at h1
  have h2 := two_mul_sum_cross_le (X := X) (m := X K) hsub hε hN (hX K) hd
    (fun k hk => hmax' _ (Nat.succ_le_of_lt (mem_Ico.1 hk).2))
  have h3 : ∑ k ∈ Ico K N, d k ^ 2 ≤ ∑ k ∈ range N, d k ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ k ∈ Ico K N, d k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h5 : (1 + ε + δ) * ∑ k ∈ Ico K N, d k ^ 2 ≤ 9 / 8 * ∑ k ∈ range N, d k ^ 2 :=
    mul_le_mul (by linarith) h3 h4 (by norm_num)
  have h6 : δ * X K ^ 2 ≤ 1 / 16 * X K ^ 2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have hm : X K ^ 2 ≤ 2 * ∑ j ∈ range N, d j ^ 2 := by
    have : 0 ≤ ∑ j ∈ range N, d j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  exact fun k hk => (pow_le_pow_left₀ (hX k) (hmax' k hk) 2).trans hm

/-- Combinations of the tail of an almost orthonormal family are bounded by the coefficients. -/
theorem norm_sq_sum_Ico_le {N : ℕ} {e : ℕ → H} {ε δ : ℝ} (hε : 0 ≤ ε) (hN : √N * ε ≤ δ)
    (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 16) (he : ∀ k < N, |‖e k‖ ^ 2 - 1| ≤ ε)
    (hee : ∀ k < N, ∀ b : ℕ → ℂ, ‖inner ℂ (e k) (∑ j ∈ Ioo k N, b j • e j)‖ ≤
      ε * ‖∑ j ∈ Ioo k N, b j • e j‖) (b : ℕ → ℂ) {k : ℕ} (hk : k ≤ N) :
    ‖∑ j ∈ Ico k N, b j • e j‖ ^ 2 ≤ 2 * ∑ j ∈ range N, ‖b j‖ ^ 2 := by
  refine sq_le_of_sq_le_recursion (d := fun j => ‖b j‖)
    (X := fun i => ‖∑ j ∈ Ico i N, b j • e j‖) hε hN hεδ hδ (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (by simp) (fun i hi => ?_) k hk
  have hI : Ico (i + 1) N = Ioo i N := by
    ext j
    simp only [mem_Ico, mem_Ioo, Nat.succ_le_iff]
  have h1 := abs_norm_sq_smul_add_sub_le (c := b i) (he i hi) (hee i hi b)
  rw [sum_eq_sum_Ico_succ_bot hi, hI]
  have h2 := (abs_le.1 h1).2
  linarith

/-- The off-diagonal Gram coefficients of one row are small in `ℓ²`. -/
theorem sum_norm_sq_inner_Ioo_le {N : ℕ} {e : ℕ → H} {ε δ : ℝ} (hε : 0 ≤ ε) (hN : √N * ε ≤ δ)
    (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 16) (he : ∀ k < N, |‖e k‖ ^ 2 - 1| ≤ ε)
    (hee : ∀ k < N, ∀ b : ℕ → ℂ, ‖inner ℂ (e k) (∑ j ∈ Ioo k N, b j • e j)‖ ≤
      ε * ‖∑ j ∈ Ioo k N, b j • e j‖) {k : ℕ} (hk : k < N) :
    ∑ j ∈ Ioo k N, ‖inner ℂ (e k) (e j)‖ ^ 2 ≤ 2 * ε ^ 2 := by
  set B := ∑ j ∈ Ioo k N, ‖inner ℂ (e k) (e j)‖ ^ 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  let b : ℕ → ℂ := fun j => if k < j then (starRingEnd ℂ) (inner ℂ (e k) (e j)) else 0
  set y := ∑ j ∈ Ioo k N, b j • e j with hy
  have hI : Ico (k + 1) N = Ioo k N := by
    ext j
    simp only [mem_Ico, mem_Ioo, Nat.succ_le_iff]
  have hinner : inner ℂ (e k) y = (B : ℂ) := by
    rw [hy, inner_sum, hB, Complex.ofReal_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [inner_smul_right]
    simp only [b, ite_eq_left (mem_Ioo.1 hj).1]
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have h1 : B ≤ ε * ‖y‖ := by
    have := hee k hk b
    rwa [← hy, hinner, Complex.norm_real, Real.norm_of_nonneg hB0] at this
  have h2 : ‖y‖ ^ 2 ≤ 2 * B := by
    have h := norm_sq_sum_Ico_le hε hN hεδ hδ he hee b (Nat.succ_le_of_lt hk)
    rw [Nat.succ_eq_add_one, hI, ← hy] at h
    have h' : ∑ j ∈ range N, ‖b j‖ ^ 2 = B := by
      rw [hB]
      symm
      refine sum_subset_zero_on_sdiff (fun j hj => mem_range.2 (mem_Ioo.1 hj).2)
        (fun j hj => ?_) (fun j hj => ?_)
      · rw [mem_sdiff, mem_range, mem_Ioo] at hj
        have : ¬ k < j := fun h => hj.2 ⟨h, hj.1⟩
        simp [b, this]
      · simp only [b, ite_eq_left (mem_Ioo.1 hj).1, RCLike.norm_conj]
    rwa [h'] at h
  have h3 : B ^ 2 ≤ (2 * ε ^ 2) * B := by
    have := pow_le_pow_left₀ hB0 h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)]
  rcases hB0.lt_or_eq with hpos | hz
  · exact le_of_mul_le_mul_right (by linarith [sq B]) hpos
  · rw [← hz]
    positivity

/-- The whole strictly lower triangular part of the Gram matrix in the Hilbert-Schmidt norm. -/
theorem sum_sum_norm_sq_inner_le {N : ℕ} {e : ℕ → H} {ε δ : ℝ} (hε : 0 ≤ ε) (hN : √N * ε ≤ δ)
    (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 16) (he : ∀ k < N, |‖e k‖ ^ 2 - 1| ≤ ε)
    (hee : ∀ k < N, ∀ b : ℕ → ℂ, ‖inner ℂ (e k) (∑ j ∈ Ioo k N, b j • e j)‖ ≤
      ε * ‖∑ j ∈ Ioo k N, b j • e j‖) :
    ∑ k ∈ range N, ∑ j ∈ range k, ‖inner ℂ (e k) (e j)‖ ^ 2 ≤ N * (2 * ε ^ 2) := by
  have hswap : ∑ k ∈ range N, ∑ j ∈ range k, ‖inner ℂ (e k) (e j)‖ ^ 2 =
      ∑ j ∈ range N, ∑ k ∈ Ioo j N, ‖inner ℂ (e j) (e k)‖ ^ 2 := by
    rw [sum_comm' (t' := range N) (s' := fun j => Ioo j N)]
    · exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [norm_inner_symm]
    · intro k j
      simp only [mem_range, mem_Ioo]
      omega
  rw [hswap]
  refine (sum_le_sum fun j hj =>
    sum_norm_sq_inner_Ioo_le hε hN hεδ hδ he hee (mem_range.1 hj)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- The expansion of `x 0` after `k` peeling steps. -/
theorem eq_sum_add_of_peel {N : ℕ} {e x : ℕ → H} {c : ℕ → ℂ}
    (hx : ∀ k < N, x k = c k • e k + x (k + 1)) {k : ℕ} (hk : k ≤ N) :
    x 0 = ∑ j ∈ range k, c j • e j + x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (Nat.le_of_succ_le hk), hx k (Nat.lt_of_succ_le hk), sum_range_succ, add_assoc]

/-- The error of one coefficient, split into the diagonal term, the previous coefficients and the
remainder. -/
theorem norm_sq_coeff_sub_inner_le {N : ℕ} {e x : ℕ → H} {c : ℕ → ℂ} {ε m : ℝ}
    (hx : ∀ k < N, x k = c k • e k + x (k + 1)) (he : ∀ k < N, |‖e k‖ ^ 2 - 1| ≤ ε)
    (hxe : ∀ k < N, ‖inner ℂ (e k) (x (k + 1))‖ ≤ ε * ‖x (k + 1)‖)
    (hm : ∀ k ≤ N, ‖x k‖ ^ 2 ≤ m) {k : ℕ} (hk : k < N) :
    ‖c k - inner ℂ (e k) (x 0)‖ ^ 2 ≤ 3 * (ε ^ 2 * ‖c k‖ ^ 2 +
      (∑ j ∈ range N, ‖c j‖ ^ 2) * (∑ j ∈ range k, ‖inner ℂ (e k) (e j)‖ ^ 2) +
      ε ^ 2 * m) := by
  set T₁ : ℂ := c k * (1 - (‖e k‖ : ℂ) ^ 2)
  set T₂ : ℂ := ∑ j ∈ range k, c j * inner ℂ (e k) (e j)
  set T₃ : ℂ := inner ℂ (e k) (x (k + 1))
  have hdec : c k - inner ℂ (e k) (x 0) = T₁ - T₂ - T₃ := by
    rw [eq_sum_add_of_peel hx hk.le, hx k hk, inner_add_right, inner_add_right,
      inner_smul_right, inner_sum, inner_self_eq_norm_sq_to_K]
    simp only [inner_smul_right, T₁, T₂, T₃, Complex.coe_algebraMap]
    ring
  have h1 : ‖T₁‖ ^ 2 ≤ ε ^ 2 * ‖c k‖ ^ 2 := by
    have : ‖(1 - (‖e k‖ : ℂ) ^ 2)‖ ≤ ε := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      exact he k hk
    rw [← mul_pow, mul_comm ε]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have h2 : ‖T₂‖ ^ 2 ≤ (∑ j ∈ range N, ‖c j‖ ^ 2) *
      (∑ j ∈ range k, ‖inner ℂ (e k) (e j)‖ ^ 2) := by
    have hT : ‖T₂‖ ≤ ∑ j ∈ range k, ‖c j‖ * ‖inner ℂ (e k) (e j)‖ :=
      (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => norm_mul _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans
      ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk.le) fun _ _ _ => sq_nonneg _
  have h3 : ‖T₃‖ ^ 2 ≤ ε ^ 2 * m := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hxe k hk) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hm _ (Nat.succ_le_of_lt hk)) (sq_nonneg _)
  have htri : ‖T₁ - T₂ - T₃‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  rw [hdec]
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  nlinarith [sq_nonneg (‖T₁‖ - ‖T₂‖), sq_nonneg (‖T₁‖ - ‖T₃‖), sq_nonneg (‖T₂‖ - ‖T₃‖)]

/-- **Peeling** (M19, 5.1): if the `e k` are almost orthonormal and `x 0` is peeled into
`∑ c k • e k + x N`, with almost orthogonal remainders, then the remainder is bounded by `x 0` and
the coefficients are close to the inner products with `x 0`. -/
theorem peeling {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {N : ℕ} {e x : ℕ → H}
    {c : ℕ → ℂ} {ε δ : ℝ} (hε : 0 ≤ ε) (hN : √N * ε ≤ δ) (hεδ : ε ≤ δ) (hδ : δ ≤ 1 / 16)
    (hx : ∀ k < N, x k = c k • e k + x (k + 1)) (he : ∀ k < N, |‖e k‖ ^ 2 - 1| ≤ ε)
    (hxe : ∀ k < N, ‖inner ℂ (e k) (x (k + 1))‖ ≤ ε * ‖x (k + 1)‖)
    (hee : ∀ k < N, ∀ b : ℕ → ℂ, ‖inner ℂ (e k) (∑ j ∈ Finset.Ioo k N, b j • e j)‖ ≤
      ε * ‖∑ j ∈ Finset.Ioo k N, b j • e j‖) :
    ‖x N‖ ≤ 2 * ‖x 0‖ ∧
      √(∑ k ∈ Finset.range N, ‖c k - inner ℂ (e k) (x 0)‖ ^ 2) ≤ 20 * δ * ‖x 0‖ := by
  have hδ0 : 0 ≤ δ := hε.trans hεδ
  obtain ⟨hX, hS⟩ := le_of_sq_ge_recursion (d := fun k => ‖c k‖) (X := fun k => ‖x k‖)
    hε hN hεδ hδ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun k hk => by
      have h := abs_norm_sq_smul_add_sub_le (c := c k) (he k hk) (hxe k hk)
      rw [← hx k hk] at h
      have := (abs_le.1 h).1
      linarith)
  refine ⟨?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    nlinarith [hX N le_rfl, sq_nonneg ‖x 0‖]
  have hNε : (N : ℝ) * ε ^ 2 ≤ δ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hN 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at this
  have hsum := sum_le_sum (s := range N) fun k hk =>
    norm_sq_coeff_sub_inner_le hx he hxe hX (mem_range.1 hk)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hG := sum_sum_norm_sq_inner_le hε hN hεδ hδ he hee
  set S := ∑ j ∈ range N, ‖c j‖ ^ 2
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hε2 : ε ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hε hεδ 2
  have h1 : ε ^ 2 * S ≤ δ ^ 2 * (4 * ‖x 0‖ ^ 2) := mul_le_mul hε2 hS hS0 (sq_nonneg _)
  have h2 : S * ∑ k ∈ range N, ∑ j ∈ range k, ‖inner ℂ (e k) (e j)‖ ^ 2 ≤
      (4 * ‖x 0‖ ^ 2) * (2 * δ ^ 2) :=
    mul_le_mul hS (hG.trans (by linarith))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have h3 : (N : ℝ) * (ε ^ 2 * (2 * ‖x 0‖ ^ 2)) ≤ δ ^ 2 * (2 * ‖x 0‖ ^ 2) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hNε (by positivity)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖x 0‖)]

end Edge
end CS
