/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.StripDefs
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Pointwise estimates of the density in the strip

Blueprint: `blueprint/M19_EdgeKernel.md`, 3.3, 3.4. With `u = √n a(θ) v + t / (2 a(θ))`,
`t = k / √n`, the density `CS.Edge.stripW` is `κ √n a(θ) exp(-2u² + err)` with a small `err` for
`|u| ≤ c₁ √n`, and it is exponentially small in the rest of the strip.
-/

open MeasureTheory Metric Set Filter
open scoped Topology Real

namespace CS
namespace Edge

/-- The constant `κ = (2π)^{-1/2} π⁻¹`. -/
noncomputable def stripK : ℝ := (√(2 * π))⁻¹ * π⁻¹

/-- The constant `κ` is positive. -/
theorem stripK_pos : 0 < stripK := by unfold stripK; positivity

/-- The constant `κ` is at most `1`. -/
theorem stripK_le_one : stripK ≤ 1 := by
  have h1 : 1 ≤ √(2 * π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have h2 : 1 ≤ π := by linarith [Real.pi_gt_three]
  calc (√(2 * π))⁻¹ * π⁻¹ ≤ 1 * 1 := by
        gcongr
        exacts [inv_le_one_of_one_le₀ h1, inv_le_one_of_one_le₀ h2]
    _ = 1 := one_mul 1

variable {D L G : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {v₁ c₀ C a₀ a₂ : ℝ}

/-- The constant `C` of the strip data is positive. -/
theorem IsStripData.C_pos (h : IsStripData D L G a v₁ c₀ C a₀ a₂) : 0 < C :=
  h.a₀_pos.trans_le ((h.a_ge 0).trans (h.a_le 0))

/-- The function `a` of the strip data is positive. -/
theorem IsStripData.a_pos (h : IsStripData D L G a v₁ c₀ C a₀ a₂) (θ : ℝ) : 0 < a θ :=
  h.a₀_pos.trans_le (h.a_ge θ)

/-- The density in the strip is nonnegative. -/
theorem stripW_nonneg (n k : ℕ) (v θ : ℝ) : 0 ≤ stripW D L G n k v θ := by
  unfold stripW; positivity

/-- The density is continuous in the closed half-strip `v ≥ -v₁`. -/
theorem IsStripData.continuousOn_stripW (h : IsStripData D L G a v₁ c₀ C a₀ a₂) (n k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => stripW D L G n k p.1 p.2) (Ici (-v₁) ×ˢ univ) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Ici (-v₁) ×ˢ univ) := h.D_cont
  have h2 : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (Ici (-v₁) ×ˢ univ) := h.L_cont
  have h3 : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici (-v₁) ×ˢ univ) := h.G_cont
  unfold stripW
  fun_prop

/-- **The envelope** (M19, 3.4) of the density in the whole strip. -/
theorem IsStripData.stripW_le (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {M : ℝ} {n k : ℕ}
    (hn : 1 ≤ n) (hk : (k : ℝ) ≤ M * √n) {v θ : ℝ} (hv : -v₁ ≤ v) :
    stripW D L G n k v θ ≤ √n * Real.exp
      (-(c₀ * n * (v ^ 2 / (1 + |v|))) + 2 * M * √n * |v| + 2 * |v| + C * (1 + M ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change stripK * √n * _ ≤ _
  have e1 : stripK * √n ≤ √n := mul_le_of_le_one_left (Real.sqrt_nonneg _) stripK_le_one
  refine mul_le_mul e1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have h1 : c₀ * n * (v ^ 2 / (1 + |v|)) ≤ n * D v θ := by
    have := mul_le_mul_of_nonneg_left (h.D_ge v θ hv) hn0.le
    calc _ = n * (c₀ * v ^ 2 / (1 + |v|)) := by ring
      _ ≤ _ := this
  have h2 : -(2 * k * v) ≤ 2 * M * √n * |v| := by
    have h3 : -(2 * k * v) ≤ 2 * k * |v| := by
      nlinarith [neg_abs_le v]
    refine h3.trans ?_
    have := mul_le_mul_of_nonneg_right hk (abs_nonneg v)
    linarith
  have h4 : (k : ℝ) ^ 2 / n ≤ M ^ 2 := by
    rw [div_le_iff₀ hn0]
    calc (k : ℝ) ^ 2 ≤ (M * √n) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hn0.le]
  have h5 : (k : ℝ) ^ 2 / n * G v θ ≤ M ^ 2 * C := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2 / n)]
    exact mul_le_mul h4 (h.G_le v θ hv) (abs_nonneg _) (by positivity)
  have h6 := h.L_le v θ hv
  linarith

/-- Far from `v = 0` the density is small, of order `1/n`, and integrable (M19, 3.4). -/
theorem IsStripData.exists_stripW_le_far (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {M c : ℝ}
    (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ,
      (k : ℝ) ≤ M * √n → ∀ v θ, -v₁ ≤ v → c ≤ |v| →
        stripW D L G n k v θ ≤ K / n * Real.exp (-|v|) := by
  have hc₀ := h.c₀_pos
  set β := c₀ * (c / (1 + c)) with hβ
  have hβ0 : 0 < β := by positivity
  set α := β * c / 4 with hα
  have hα0 : 0 < α := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((8 * (M + 1) / β) ^ 2 + 4 / β + 1)
  refine ⟨2 / α ^ 2 * Real.exp (C * (1 + M ^ 2)), by positivity, max n₁ 1, le_max_right _ _, ?_⟩
  intro n hn k hk v θ hv hcv
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1'
  have hss : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have hsn : √(n : ℝ) ≤ n := by nlinarith
  have hs2 : 8 * (M + 1) / β ≤ √n := Real.le_sqrt_of_sq_le (by
    have : 0 < 4 / β := by positivity
    linarith)
  have hs3 : 8 * (M + 1) ≤ β * √n := by rwa [div_le_iff₀' hβ0] at hs2
  have hn4 : 4 ≤ β * n := by
    have : 4 / β ≤ n := by nlinarith [sq_nonneg (8 * (M + 1) / β)]
    rwa [div_le_iff₀' hβ0] at this
  have hv0 : 0 ≤ |v| := abs_nonneg v
  -- the main term
  have h1 : β * n * |v| ≤ c₀ * n * (v ^ 2 / (1 + |v|)) := by
    have : c / (1 + c) * |v| ≤ v ^ 2 / (1 + |v|) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs v]
      nlinarith [mul_nonneg hv0 (sub_nonneg.2 hcv)]
    calc _ = c₀ * n * (c / (1 + c) * |v|) := by rw [hβ]; ring
      _ ≤ _ := by gcongr
  have h2 : 2 * M * √n * |v| + 2 * |v| ≤ β * n / 4 * |v| := by
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hv0
    nlinarith
  have h3 : |v| ≤ β * n / 4 * |v| := le_mul_of_one_le_left hv0 (by linarith)
  have h4 : α * n ≤ β * n / 4 * |v| := by
    calc α * n = β * n / 4 * c := by rw [hα]; ring
      _ ≤ _ := by gcongr
  refine (h.stripW_le hn1 hk hv).trans ?_
  have h6 : Real.exp (-(c₀ * n * (v ^ 2 / (1 + |v|))) + 2 * M * √n * |v| + 2 * |v| +
      C * (1 + M ^ 2)) ≤ Real.exp (-(α * n)) * Real.exp (-|v|) * Real.exp (C * (1 + M ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h7 : √n * Real.exp (-(α * n)) ≤ 2 / α ^ 2 / n := by
    have h8 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ α * n)
    have h9 : 0 < α * n := by positivity
    have h10 : (α * n) ^ 2 / 2 ≤ Real.exp (α * n) := by linarith
    rw [Real.exp_neg]
    calc √n * (Real.exp (α * n))⁻¹ ≤ n * ((α * n) ^ 2 / 2)⁻¹ := by gcongr
      _ = _ := by field_simp
  calc _ ≤ √n * (Real.exp (-(α * n)) * Real.exp (-|v|) * Real.exp (C * (1 + M ^ 2))) := by gcongr
    _ = √n * Real.exp (-(α * n)) * (Real.exp (-|v|) * Real.exp (C * (1 + M ^ 2))) := by ring
    _ ≤ 2 / α ^ 2 / n * (Real.exp (-|v|) * Real.exp (C * (1 + M ^ 2))) := by gcongr
    _ = _ := by ring

/-- For `n` large the density is dominated by a multiple of `e^{-|v|}` in the strip. -/
theorem IsStripData.exists_stripW_le_exp (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {M : ℝ}
    (hM : 0 ≤ M) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
      (k : ℝ) ≤ M * √n → ∀ v θ, -v₁ ≤ v → stripW D L G n k v θ ≤ B * Real.exp (-|v|) := by
  obtain ⟨K, hK, n₀, hn₀, H⟩ := h.exists_stripW_le_far (M := M) one_pos
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hc₀ := h.c₀_pos
  refine ⟨K / n + √n * Real.exp (2 * M * √n + 3 + C * (1 + M ^ 2)), by positivity, ?_⟩
  intro k hk v θ hv
  rcases le_total 1 |v| with h1 | h1
  · refine (H n hn k hk v θ hv h1).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine (h.stripW_le hn1 hk hv).trans ?_
    rw [add_mul, mul_assoc √(n : ℝ), ← Real.exp_add]
    have h2 : 0 ≤ c₀ * n * (v ^ 2 / (1 + |v|)) := by positivity
    have h3 : 2 * M * √n * |v| ≤ 2 * M * √n := mul_le_of_le_one_right (by positivity) h1
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
    linarith

/-- The change of variables of M19, 3.3: `v` as a function of `u`, for fixed `θ`. -/
noncomputable def stripV (a : ℝ → ℝ) (n k : ℕ) (u θ : ℝ) : ℝ :=
  (u - k / √n / (2 * a θ)) / (√n * a θ)

/-- The density in the variable `u`, normalized to be close to `e^{-2u²}`. -/
noncomputable def stripw (D L G : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (n k : ℕ) (u θ : ℝ) : ℝ :=
  (stripK * (√n * a θ))⁻¹ * stripW D L G n k (stripV a n k u θ) θ

/-- The error in the exponent. -/
theorem IsStripData.stripw_eq (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) (u θ : ℝ) : stripw D L G a n k u θ = Real.exp (-2 * u ^ 2 +
      (-(n * (D (stripV a n k u θ) θ - 2 * a θ ^ 2 * stripV a n k u θ ^ 2)) +
        (L (stripV a n k u θ) θ - Real.log (a θ)) +
        (k : ℝ) ^ 2 / n * (G (stripV a n k u θ) θ + 1 / (2 * a θ ^ 2)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := h.a_pos θ
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hK := stripK_pos
  set v := stripV a n k u θ with hv
  have hu : u = √n * a θ * v + k / √n / (2 * a θ) := by
    rw [hv, stripV]; field_simp; ring
  have e : -(n * D v θ) - 2 * k * v + L v θ + (k : ℝ) ^ 2 / n * G v θ =
      Real.log (a θ) + (-2 * u ^ 2 + (-(n * (D v θ - 2 * a θ ^ 2 * v ^ 2)) +
        (L v θ - Real.log (a θ)) + (k : ℝ) ^ 2 / n * (G v θ + 1 / (2 * a θ ^ 2)))) := by
    have : u ^ 2 = n * a θ ^ 2 * v ^ 2 + k * v + (k : ℝ) ^ 2 / n / (4 * a θ ^ 2) := by
      rw [← hs2, hu]; field_simp; ring
    rw [this]; field_simp; ring
  have e2 : stripW D L G n k v θ = stripK * √n * Real.exp
    (-(n * D v θ) - 2 * k * v + L v θ + (k : ℝ) ^ 2 / n * G v θ) := rfl
  rw [stripw, ← hv, e2, e, Real.exp_add, Real.exp_log ha]
  field_simp

theorem IsStripData.abs_stripV_mul_le (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {M : ℝ}
    {n k : ℕ} (hn : 1 ≤ n) (hk : (k : ℝ) ≤ M * √n) (u θ : ℝ) :
    √n * |stripV a n k u θ| ≤ (|u| + M / (2 * a₀)) / a₀ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have ha := h.a_pos θ
  have ha0 := h.a₀_pos
  have hk' : (k : ℝ) / √n ≤ M := by rwa [div_le_iff₀ hs]
  have hM : 0 ≤ M := (div_nonneg (Nat.cast_nonneg k) hs.le).trans hk'
  rw [stripV, abs_div, abs_of_pos (by positivity : 0 < √n * a θ)]
  have h1 : |u - k / √n / (2 * a θ)| ≤ |u| + M / (2 * a₀) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / √n / (2 * a θ))]
    gcongr
    exact h.a_ge θ
  calc _ = |u - k / √n / (2 * a θ)| / a θ := by field_simp
    _ ≤ _ := by gcongr; exact h.a_ge θ

/-- **The region `|u| ≤ c₁ √n`** (M19, 3.3). The constant `c₁` does not depend on `M`. -/
theorem IsStripData.exists_near (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {v₂ : ℝ} (hv₂ : 0 < v₂)
    (hv₂₁ : v₂ ≤ v₁) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ, (k : ℝ) ≤ M * √n → ∀ u θ, |u| ≤ c₁ * √n →
        |stripV a n k u θ| ≤ v₂ ∧
        |stripw D L G a n k u θ - Real.exp (-2 * u ^ 2)| ≤
          K / √n * (1 + |u|) ^ 3 * Real.exp (-(3 / 2) * u ^ 2) ∧
        c * Real.exp (-(5 / 2) * u ^ 2) ≤ stripw D L G a n k u θ := by
  have hC := h.C_pos
  have ha0 := h.a₀_pos
  refine ⟨min (a₀ ^ 3 / (8 * C)) (a₀ * v₂ / 2), by positivity, fun M hM => ?_⟩
  set c₁ := min (a₀ ^ 3 / (8 * C)) (a₀ * v₂ / 2) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ * (8 * C) ≤ a₀ ^ 3 := by
    have := min_le_left (a₀ ^ 3 / (8 * C)) (a₀ * v₂ / 2)
    rwa [← hc₁, le_div_iff₀ (by positivity)] at this
  have hc₁2 : 2 * c₁ ≤ a₀ * v₂ := by
    have := min_le_right (a₀ ^ 3 / (8 * C)) (a₀ * v₂ / 2)
    linarith
  set m := M / (2 * a₀) with hm
  have hm0 : 0 ≤ m := by positivity
  set q := (1 + m) / a₀ with hq
  set B := m ^ 2 / 2 + C * (1 + M ^ 2) * v₂ with hB
  set K := C * (q ^ 3 + (1 + M ^ 2) * q) with hK
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((m / c₁) ^ 2)
  refine ⟨K * Real.exp B, Real.exp (-B), by positivity, by positivity, max n₁ 1,
    le_max_right _ _, ?_⟩
  intro n hn k hk u θ hu
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hms : m ≤ c₁ * √n := by
    have := Real.le_sqrt_of_sq_le (hn₁.trans hnn)
    rwa [div_le_iff₀' hc₁0] at this
  have hsv := h.abs_stripV_mul_le hn1 hk u θ
  rw [h.stripw_eq hn1]
  set v := stripV a n k u θ with hv
  rw [← hm] at hsv
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hva : |v| * a₀ ≤ 2 * c₁ := by
    rw [le_div_iff₀ ha0] at hsv
    have : √n * (|v| * a₀) ≤ √n * (2 * c₁) := by linarith
    exact le_of_mul_le_mul_left this hs
  have hvv₂ : |v| ≤ v₂ := by
    have : |v| * a₀ ≤ v₂ * a₀ := by linarith
    exact le_of_mul_le_mul_right this ha0
  have hvv₁ := hvv₂.trans hv₂₁
  -- the error
  have hkn : (k : ℝ) ^ 2 / n ≤ M ^ 2 := by
    rw [div_le_iff₀ hn0]
    calc (k : ℝ) ^ 2 ≤ (M * √n) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, hs2]
  set err := -(n * (D v θ - 2 * a θ ^ 2 * v ^ 2)) + (L v θ - Real.log (a θ)) +
    (k : ℝ) ^ 2 / n * (G v θ + 1 / (2 * a θ ^ 2)) with herr
  have he : |err| ≤ C * (n * |v| ^ 3) + C * (1 + M ^ 2) * |v| := by
    have e1 := h.D_near v θ hvv₁
    have e2 := h.L_near v θ hvv₁
    have e3 := h.G_near v θ hvv₁
    have e4 : |(k : ℝ) ^ 2 / n * (G v θ + 1 / (2 * a θ ^ 2))| ≤ M ^ 2 * (C * |v|) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2 / n)]
      gcongr
    have e5 : |-(n * (D v θ - 2 * a θ ^ 2 * v ^ 2))| ≤ n * (C * |v| ^ 3) := by
      rw [abs_neg, abs_mul, abs_of_pos hn0]
      gcongr
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have hsq : √n * |v| ≤ q * (1 + |u|) := by
    refine hsv.trans ?_
    rw [hq, div_mul_eq_mul_div]
    gcongr
    nlinarith
  have he1 : |err| ≤ K / √n * (1 + |u|) ^ 3 := by
    have h1 : (1 + |u|) ≤ (1 + |u|) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : √n * (n * |v| ^ 3) ≤ q ^ 3 * (1 + |u|) ^ 3 := by
      calc √n * (n * |v| ^ 3) = (√n * |v|) ^ 3 := by
            nth_rewrite 2 [← hs2]; ring
        _ ≤ (q * (1 + |u|)) ^ 3 := by gcongr
        _ = _ := by ring
    have h3 : √n * |v| ≤ q * (1 + |u|) ^ 3 := hsq.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    calc |err| * √n ≤ (C * (n * |v| ^ 3) + C * (1 + M ^ 2) * |v|) * √n := by gcongr
      _ = C * (√n * (n * |v| ^ 3)) + C * (1 + M ^ 2) * (√n * |v|) := by ring
      _ ≤ C * (q ^ 3 * (1 + |u|) ^ 3) + C * (1 + M ^ 2) * (q * (1 + |u|) ^ 3) := by gcongr
      _ = _ := by rw [hK]; ring
  have he2 : |err| ≤ u ^ 2 / 2 + B := by
    have h1 : n * |v| ^ 2 * a₀ ^ 2 ≤ 2 * u ^ 2 + 2 * m ^ 2 := by
      rw [le_div_iff₀ ha0] at hsv
      calc n * |v| ^ 2 * a₀ ^ 2 = (√n * |v| * a₀) ^ 2 := by rw [mul_pow, mul_pow, hs2]
        _ ≤ (|u| + m) ^ 2 := by gcongr
        _ ≤ 2 * u ^ 2 + 2 * m ^ 2 := by rw [← sq_abs u]; nlinarith [sq_nonneg (|u| - m)]
    have h2 : C * (n * |v| ^ 3) ≤ (u ^ 2 + m ^ 2) / 2 := by
      have h3 : C * (n * |v| ^ 3) * a₀ ^ 3 ≤ (u ^ 2 + m ^ 2) / 2 * a₀ ^ 3 := by
        calc C * (n * |v| ^ 3) * a₀ ^ 3 = C * (n * |v| ^ 2 * a₀ ^ 2) * (|v| * a₀) := by ring
          _ ≤ C * (2 * u ^ 2 + 2 * m ^ 2) * (2 * c₁) := by gcongr
          _ = (u ^ 2 + m ^ 2) / 2 * (c₁ * (8 * C)) := by ring
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_right h3 (by positivity)
    have h4 : C * (1 + M ^ 2) * |v| ≤ C * (1 + M ^ 2) * v₂ := by gcongr
    rw [hB]
    linarith
  refine ⟨hvv₂, ?_, ?_⟩
  · have e1 : Real.exp (-2 * u ^ 2 + err) - Real.exp (-2 * u ^ 2) =
        Real.exp (-2 * u ^ 2) * (Real.exp err - 1) := by rw [Real.exp_add]; ring
    rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have e2 : Real.exp |err| ≤ Real.exp (u ^ 2 / 2 + B) := Real.exp_le_exp.2 he2
    have e3 : Real.exp (-2 * u ^ 2) * Real.exp (u ^ 2 / 2 + B) =
        Real.exp B * Real.exp (-(3 / 2) * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ ≤ Real.exp (-2 * u ^ 2) * (|err| * Real.exp |err|) := by
          gcongr; exact TauCeti.abs_exp_sub_one_le_mul_exp_abs err
      _ ≤ Real.exp (-2 * u ^ 2) * (K / √n * (1 + |u|) ^ 3 * Real.exp (u ^ 2 / 2 + B)) := by
          gcongr
      _ = K / √n * (1 + |u|) ^ 3 * (Real.exp (-2 * u ^ 2) * Real.exp (u ^ 2 / 2 + B)) := by ring
      _ = _ := by rw [e3]; ring
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [neg_abs_le err]

/-- The derivative in `θ` of the curve `u = const` is small (M19, 4.3). -/
theorem IsStripData.exists_abs_deriv_stripV_le (h : IsStripData D L G a v₁ c₀ C a₀ a₂) {M : ℝ}
    (hM : 0 ≤ M) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, (k : ℝ) ≤ M * √n → ∀ u,
      ContDiff ℝ 1 (stripV a n k u) ∧ Function.Periodic (stripV a n k u) (2 * π) ∧
      ∀ θ, |deriv (stripV a n k u) θ| ≤ K / √n * (1 + |u|) := by
  have ha0 := h.a₀_pos
  have ha2 : 0 ≤ a₂ := (abs_nonneg _).trans (h.a_deriv 0)
  refine ⟨a₂ / a₀ ^ 2 + M * a₂ / a₀ ^ 3 + 1, by positivity, fun n hn k hk u => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hne : ∀ θ, a θ ≠ 0 := fun θ => (h.a_pos θ).ne'
  have e : stripV a n k u = fun θ => u / √n * (a θ)⁻¹ - k / √n / (2 * √n) * ((a θ)⁻¹) ^ 2 := by
    funext θ
    have := hne θ
    unfold stripV; field_simp
  refine ⟨?_, fun θ => by simp only [stripV, h.a_periodic θ], fun θ => ?_⟩
  · rw [e]
    have := h.a_contDiff.inv hne
    exact (contDiff_const.mul this).sub (contDiff_const.mul (this.pow 2))
  · have h1 : HasDerivAt a (deriv a θ) θ := (h.a_contDiff.differentiable one_ne_zero θ).hasDerivAt
    have h2 := h1.fun_inv (hne θ)
    have h3 := (h2.const_mul (u / √n)).sub ((h2.fun_pow 2).const_mul (k / √n / (2 * √n)))
    have h4 : deriv (stripV a n k u) θ =
        -(deriv a θ * (u / √n * (1 / a θ ^ 2) - k / √n / √n * (1 / a θ ^ 3))) := by
      rw [e]
      refine h3.deriv.trans ?_
      have := hne θ
      push_cast
      field_simp
      ring
    have ha := h.a_ge θ
    have ha' := h.a_pos θ
    have hk' : (k : ℝ) / √n ≤ M := by rwa [div_le_iff₀ hs]
    rw [h4, abs_neg, abs_mul]
    have h5 : |u / √n * (1 / a θ ^ 2) - k / √n / √n * (1 / a θ ^ 3)| ≤
        |u| / √n * (1 / a₀ ^ 2) + M / √n * (1 / a₀ ^ 3) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hs,
        abs_of_pos (by positivity : 0 < 1 / a θ ^ 2), abs_of_pos (by positivity : 0 < 1 / a θ ^ 3),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / √n / √n)]
      gcongr
    calc _ ≤ a₂ * (|u| / √n * (1 / a₀ ^ 2) + M / √n * (1 / a₀ ^ 3)) := by
          gcongr; exact h.a_deriv θ
      _ = (a₂ / a₀ ^ 2 * |u| + M * a₂ / a₀ ^ 3) / √n := by field_simp
      _ ≤ ((a₂ / a₀ ^ 2 + M * a₂ / a₀ ^ 3 + 1) * (1 + |u|)) / √n := by
          gcongr
          have : 0 ≤ a₂ / a₀ ^ 2 := by positivity
          have : 0 ≤ M * a₂ / a₀ ^ 3 := by positivity
          nlinarith [abs_nonneg u, mul_nonneg this (abs_nonneg u)]
      _ = _ := by ring

end Edge
end CS
