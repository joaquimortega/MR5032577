/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs

/-!
# Truncated exponentials (module M07, auxiliary)

The Ginibre kernel is `𝒦_n(z,w) = n e^{-n(|z|²+|w|²)/2} e_{n-1}(n z w̄)` with the truncated
exponential `e_{n-1}(u) = ∑_{j<n} u^j / j!` (`CS.truncExp n u`).  This file contains the
elementary estimates on `e_{n-1}` used for the kernel estimates (14)–(15) and (17) of the
Ginibre ensemble (`Ginibre/Estimates.lean`):

* `e_{n-1}(x) ≤ e^x` and `|e^u - e_{n-1}(u)| ≤ e^{|u|} - e_{n-1}(|u|)`;
* Chernoff-type bounds `e^{ns} - e_{n-1}(ns) ≤ eⁿ sⁿ` for `0 ≤ s ≤ 1`, and
  `e_{n-1}(ns) ≤ eⁿ s^{n-1}` for `s ≥ 1`;
* the *decay factor* `h(x) = x e^{(1-x²)/2}`, with `0 ≤ h ≤ 1` on `[0, ∞)`, `h` increasing on
  `[0, 1]`, `h(x) < 1` for `x < 1`, and the identity
  `e^{-n(a²+b²)/2} eⁿ (ab)ⁿ = (h(a) h(b))ⁿ`, which turns the two bounds above into
  `e^{-n(a²+b²)/2} (e^{nab} - e_{n-1}(nab)) ≤ (h(a)h(b))ⁿ` (`ab ≤ 1`) and
  `e^{-n(a²+b²)/2} e_{n-1}(nab) ≤ (h(a)h(b))ⁿ` (`ab ≥ 1`);
* two sequence bounds: `n^k qⁿ` is bounded and `qⁿ ≤ e^{-εn}` for `0 ≤ q < 1`; and the
  Gaussian bound `e^{-nt²/2} ≤ e^{ε²/2} e^{-ε√n t}`.
-/

open Filter Finset
open scoped Topology Real Nat

namespace CS

/-- The truncated exponential `e_{n-1}(u) = ∑_{j<n} u^j / j!`. -/
def truncExp {𝕜 : Type*} [Field 𝕜] (n : ℕ) (u : 𝕜) : 𝕜 :=
  ∑ j ∈ range n, u ^ j / (j.factorial : 𝕜)

/-- `e_{-1} = 0` (empty sum). -/
lemma truncExp_zero_left {𝕜 : Type*} [Field 𝕜] (u : 𝕜) : truncExp 0 u = 0 := by
  simp [truncExp]

/-- `e_{n-1}` commutes with the inclusion `ℝ → ℂ`. -/
lemma ofReal_truncExp (n : ℕ) (x : ℝ) : ((truncExp n x : ℝ) : ℂ) = truncExp n (x : ℂ) := by
  simp [truncExp]

/-- `e_{n-1}(x) ≥ 0` for `x ≥ 0`. -/
lemma truncExp_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ truncExp n x :=
  sum_nonneg fun j _ => by positivity

/-- `e_{n-1}(x) ≥ 1` for `x ≥ 0` and `n ≥ 1` (the term `j = 0`). -/
lemma one_le_truncExp {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ truncExp n x := by
  have h0 : (0 : ℕ) ∈ range n := mem_range.2 hn
  calc (1 : ℝ) = x ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp
    _ ≤ truncExp n x :=
      single_le_sum (f := fun j => x ^ j / (j.factorial : ℝ)) (fun j _ => by positivity) h0

/-- `e_{n-1}(x) ≤ e^x` for `x ≥ 0`. -/
lemma truncExp_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : truncExp n x ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

/-- `|e_{n-1}(u)| ≤ e_{n-1}(|u|)`. -/
lemma norm_truncExp_le (n : ℕ) (u : ℂ) : ‖truncExp n u‖ ≤ truncExp n ‖u‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  simp [norm_pow]

/-- `|e^u - e_{n-1}(u)| ≤ e^{|u|} - e_{n-1}(|u|)`. -/
lemma norm_exp_sub_truncExp_le (n : ℕ) (u : ℂ) :
    ‖Complex.exp u - truncExp n u‖ ≤ Real.exp ‖u‖ - truncExp n ‖u‖ :=
  Complex.norm_exp_sub_sum_le_exp_norm_sub_sum u n

/-- Tail bound: `e^{ns} - e_{n-1}(ns) ≤ eⁿ sⁿ` for `0 ≤ s ≤ 1`. -/
lemma exp_sub_truncExp_le (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (n * s) - truncExp n ((n : ℝ) * s) ≤ Real.exp n * s ^ n := by
  have hsum : ∀ x : ℝ, HasSum (fun j => x ^ j / (j.factorial : ℝ)) (Real.exp x) := fun x => by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h1 := (hasSum_nat_add_iff' n).2 (hsum ((n : ℝ) * s))
  have h2 := ((hasSum_nat_add_iff' n).2 (hsum (n : ℝ))).mul_left (s ^ n)
  have hle := hasSum_le (fun j => ?_) h1 h2
  · have h3 : 0 ≤ ∑ i ∈ range n, (n : ℝ) ^ i / (i.factorial : ℝ) :=
      truncExp_nonneg n (Nat.cast_nonneg n)
    unfold truncExp
    nlinarith [mul_nonneg (pow_nonneg hs0 n) h3]
  · have hs' : s ^ (j + n) ≤ s ^ n :=
      calc s ^ (j + n) = s ^ j * s ^ n := pow_add s j n
        _ ≤ 1 * s ^ n := by gcongr; exact pow_le_one₀ hs0 hs1
        _ = s ^ n := one_mul _
    rw [mul_pow, ← mul_div_assoc, mul_comm (s ^ n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by positivity))
      (by positivity)

/-- Head bound: `e_{n-1}(ns) ≤ eⁿ s^{n-1}` for `s ≥ 1`. -/
lemma truncExp_le_of_one_le (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    truncExp n ((n : ℝ) * s) ≤ Real.exp n * s ^ (n - 1) := by
  calc truncExp n ((n : ℝ) * s) ≤ ∑ j ∈ range n, s ^ (n - 1) * ((n : ℝ) ^ j / j.factorial) := by
        refine sum_le_sum fun j hj => ?_
        rw [mul_pow, mul_comm ((n : ℝ) ^ j), mul_div_assoc]
        gcongr
        have := mem_range.1 hj
        omega
    _ = s ^ (n - 1) * truncExp n (n : ℝ) := by rw [← mul_sum]; rfl
    _ ≤ s ^ (n - 1) * Real.exp n := by
        gcongr
        exact truncExp_le_exp n (Nat.cast_nonneg n)
    _ = Real.exp n * s ^ (n - 1) := mul_comm _ _

/-! ## The decay factor `h(x) = x e^{(1-x²)/2}` -/

/-- The decay factor `h(x) = x e^{(1-x²)/2}`.  For `|z| > 1`,
`h(|z|)ⁿ = e^{-n(|z|² - 1 - log |z|²)/2} = e^{-n(Q - Q̌)(z)/2}` for the Ginibre potential. -/
noncomputable def decayFactor (x : ℝ) : ℝ := x * Real.exp ((1 - x ^ 2) / 2)

/-- `h(x) ≥ 0` for `x ≥ 0`. -/
lemma decayFactor_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ decayFactor x :=
  mul_nonneg hx (Real.exp_pos _).le

/-- `h(x) ≤ 1` (from `x² ≤ e^{x² - 1}`). -/
lemma decayFactor_le_one (x : ℝ) : decayFactor x ≤ 1 := by
  rcases lt_or_ge x 0 with hx | hx
  · exact (mul_neg_of_neg_of_pos hx (Real.exp_pos _)).le.trans zero_le_one
  · have h2 : decayFactor x ^ 2 ≤ 1 := by
      have hsq : decayFactor x ^ 2 = x ^ 2 * Real.exp (1 - x ^ 2) := by
        rw [decayFactor, mul_pow, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring
      rw [hsq]
      calc x ^ 2 * Real.exp (1 - x ^ 2) ≤ Real.exp (x ^ 2 - 1) * Real.exp (1 - x ^ 2) := by
            gcongr
            linarith [Real.add_one_le_exp (x ^ 2 - 1)]
        _ = 1 := by rw [← Real.exp_add]; simp
    exact (pow_le_one_iff_of_nonneg (decayFactor_nonneg hx) two_ne_zero).1 h2

/-- `h(x) < 1` for `0 ≤ x < 1`. -/
lemma decayFactor_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : decayFactor x < 1 := by
  have h2 : decayFactor x ^ 2 < 1 := by
    have hsq : decayFactor x ^ 2 = x ^ 2 * Real.exp (1 - x ^ 2) := by
      rw [decayFactor, mul_pow, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
    rw [hsq]
    calc x ^ 2 * Real.exp (1 - x ^ 2) < Real.exp (x ^ 2 - 1) * Real.exp (1 - x ^ 2) := by
          gcongr
          linarith [Real.add_one_lt_exp hx2]
      _ = 1 := by rw [← Real.exp_add]; simp
  exact (pow_lt_one_iff_of_nonneg (decayFactor_nonneg hx0) two_ne_zero).1 h2

/-- `h` is increasing on `[0, 1]`. -/
lemma decayFactor_le_decayFactor {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    decayFactor x ≤ decayFactor y := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have key : x ≤ y * Real.exp ((x ^ 2 - y ^ 2) / 2) := by
    have h1 := Real.add_one_le_exp ((x ^ 2 - y ^ 2) / 2)
    have h2 : x ≤ y * ((x ^ 2 - y ^ 2) / 2 + 1) := by
      have : 0 ≤ (y - x) * (1 - y * (y + x) / 2) :=
        mul_nonneg (sub_nonneg.2 hxy) (by nlinarith)
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hy0)
  unfold decayFactor
  calc x * Real.exp ((1 - x ^ 2) / 2)
      ≤ y * Real.exp ((x ^ 2 - y ^ 2) / 2) * Real.exp ((1 - x ^ 2) / 2) := by gcongr
    _ = y * Real.exp ((1 - y ^ 2) / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- `e^{-n(a²+b²)/2} eⁿ (ab)ⁿ = (h(a) h(b))ⁿ`. -/
lemma exp_mul_exp_mul_pow_eq (n : ℕ) (a b : ℝ) :
    Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) * (Real.exp n * (a * b) ^ n) =
      (decayFactor a * decayFactor b) ^ n := by
  have h : decayFactor a * decayFactor b = a * b * Real.exp (1 - (a ^ 2 + b ^ 2) / 2) := by
    rw [decayFactor, decayFactor, mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h, mul_pow (a * b) (Real.exp _) n, ← Real.exp_natCast_mul,
    show Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) * (Real.exp n * (a * b) ^ n) =
      (a * b) ^ n * (Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) * Real.exp n) by ring,
    ← Real.exp_add]
  congr 2
  ring

/-- `e^{-n(a²+b²)/2} (e^{nab} - e_{n-1}(nab)) ≤ (h(a)h(b))ⁿ` for `a, b ≥ 0`, `ab ≤ 1`. -/
lemma exp_mul_exp_sub_truncExp_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b ≤ 1) :
    Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) *
        (Real.exp (n * (a * b)) - truncExp n ((n : ℝ) * (a * b))) ≤
      (decayFactor a * decayFactor b) ^ n := by
  rw [← exp_mul_exp_mul_pow_eq]
  gcongr
  exact exp_sub_truncExp_le n (mul_nonneg ha hb) hab

/-- `e^{-n(a²+b²)/2} e_{n-1}(nab) ≤ (h(a)h(b))ⁿ` for `ab ≥ 1`. -/
lemma exp_mul_truncExp_le_of_one_le (n : ℕ) {a b : ℝ} (hab : 1 ≤ a * b) :
    Real.exp (-(n * (a ^ 2 + b ^ 2)) / 2) * truncExp n ((n : ℝ) * (a * b)) ≤
      (decayFactor a * decayFactor b) ^ n := by
  rw [← exp_mul_exp_mul_pow_eq]
  gcongr
  calc truncExp n ((n : ℝ) * (a * b)) ≤ Real.exp n * (a * b) ^ (n - 1) :=
        truncExp_le_of_one_le n hab
    _ ≤ Real.exp n * (a * b) ^ n := by
        gcongr
        exact Nat.sub_le n 1

/-! ## Sequence bounds -/

/-- `n^k qⁿ` is bounded for `0 ≤ q < 1`. -/
lemma exists_natCast_pow_mul_pow_le (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) ^ k * q ^ n ≤ C := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_nonneg hq0])
  obtain ⟨C, hC⟩ := h.bddAbove_range
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

/-- `qⁿ ≤ e^{-εn}` for some `ε > 0`, if `0 ≤ q < 1`. -/
lemma exists_pow_le_exp_neg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, q ^ n ≤ Real.exp (-(ε * n)) := by
  rcases hq0.eq_or_lt with hq | hq
  · refine ⟨1, one_pos, fun n => ?_⟩
    rcases n with _ | n
    · simp
    · rw [← hq, zero_pow n.succ_ne_zero]
      exact (Real.exp_pos _).le
  · refine ⟨-Real.log q, neg_pos.2 (Real.log_neg hq hq1), fun n => le_of_eq ?_⟩
    rw [← Real.exp_log hq, ← Real.exp_natCast_mul, Real.log_exp]
    ring_nf

/-- `e^{-nt²/2} ≤ e^{ε²/2} e^{-ε√n t}` (complete the square). -/
lemma exp_neg_sq_le (n : ℕ) (ε t : ℝ) :
    Real.exp (-(n * t ^ 2) / 2) ≤ Real.exp (ε ^ 2 / 2) * Real.exp (-(ε * √n * t)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith [sq_nonneg (ε - √n * t)]

end CS
