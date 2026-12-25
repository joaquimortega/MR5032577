/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Edge.MicroAux
import CountingStatistics.Edge.Remainder

/-!
# The microscopic limit of the edge expansion

Blueprint: `blueprint/M19_EdgeKernel.md`, 7.2. At the points `z = z₀ + ν(z₀) ξ / √(n ΔQ(z₀))`,
`w = z₀ + ν(z₀) η / √(n ΔQ(z₀))`, `z₀ ∈ ∂S`, the sum `∑ F_k(z) conj F_k(w)` over `k ≤ M √n`, with
the weights and divided by `n ΔQ(z₀)`, has a limit `L(M)`, and
`L(M) → ½ e^{-|ξ-η|²/2} |erfc((ξ + η̄)/√2)|` as `M → ∞`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace CS
namespace Edge

variable {Q : ℂ → ℝ} {ν ψ Qh Eh Gh : ℂ → ℂ} {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ}

theorem tendsto_sqrt_natCast : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- `e^{v+iθ}` with `v + iθ = l + iθ₀`. -/
theorem eexp_re_im (θ₀ : ℝ) (l : ℂ) : eexp l.re (θ₀ + l.im) = cexp (l + θ₀ * I) := by
  rw [eexp]
  congr 1
  conv_rhs => rw [← Complex.re_add_im l]
  push_cast
  ring

/-- A sequence with `√n l_n` convergent tends to `0`. -/
theorem tendsto_zero_of_sqrt_mul {l : ℕ → ℂ} {b : ℂ}
    (h : Tendsto (fun n : ℕ => (√n : ℂ) * l n) atTop (𝓝 b)) : Tendsto l atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (((√(n : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast)
  have h2 := h1.mul h
  rw [Complex.ofReal_zero, zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : (√(n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn : (0 : ℝ) < n)).ne'
  push_cast
  field_simp

/-- **The microscopic points in the coordinate `log ζ`** (M19, 7.2): `z₀ + ν(z₀) ξ/√(n ΔQ(z₀))` is
`ψ(ζ₀ e^{l_n})` with `√n l_n → ξ/a`, `a = √ΔQ(z₀) |ψ'(ζ₀)|`. -/
theorem exists_log_edgePointC {S : Set ℂ} (h : IsExteriorChart S ν ψ ρ₀) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1) (hq : 0 < qLap Q (ψ ζ₀)) (ξ : ℂ) :
    ∃ l : ℕ → ℂ, Tendsto (fun n : ℕ => (√n : ℂ) * l n) atTop
        (𝓝 (ξ / ((√(qLap Q (ψ ζ₀)) * ‖deriv ψ ζ₀‖ : ℝ) : ℂ))) ∧
      ∀ᶠ n : ℕ in atTop, ρ₀ < ‖ζ₀ * cexp (l n)‖ ∧
        ψ (ζ₀ * cexp (l n)) = edgePointC Q ν n (ψ ζ₀) ξ := by
  obtain ⟨φ, hφ⟩ := h.exists_inverse
  have hn : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₀
  have hρ : ρ₀ < ‖ζ₀‖ := by rw [hn]; exact h.radius_lt_one
  have h0 : ζ₀ ≠ 0 := by rintro rfl; simp at hn
  have hd0 : deriv ψ ζ₀ ≠ 0 := h.deriv_ne_zero hρ
  have hev : ∀ᶠ ω in 𝓝 ζ₀, ρ₀ < ‖ω‖ := h.isOpen_domain.mem_nhds hρ
  -- the derivative of the inverse
  have hφd : HasDerivAt φ (deriv ψ ζ₀)⁻¹ (ψ ζ₀) := by
    have h1 := (hφ ζ₀ hρ).2.hasDerivAt
    have h2 := h1.comp ζ₀ (h.hasStrictDerivAt hρ).hasDerivAt
    have h3 : HasDerivAt (φ ∘ ψ) 1 ζ₀ :=
      (hasDerivAt_id ζ₀).congr_of_eventuallyEq (hev.mono fun ω hω => (hφ ω hω).1)
    rwa [eq_inv_of_mul_eq_one_left (h2.unique h3)] at h1
  set u : ℂ := ν (ψ ζ₀) * (ξ / (√(qLap Q (ψ ζ₀)) : ℂ)) with hu
  set f : ℂ → ℂ := fun t => Complex.log (φ (ψ ζ₀ + t * u) / ζ₀) with hf
  have hline : HasDerivAt (fun t : ℂ => ψ ζ₀ + t * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const u).const_add (ψ ζ₀)
  have hin : HasDerivAt (fun t : ℂ => φ (ψ ζ₀ + t * u) / ζ₀) ((deriv ψ ζ₀)⁻¹ * u / ζ₀) 0 := by
    have : HasDerivAt φ (deriv ψ ζ₀)⁻¹ (ψ ζ₀ + 0 * u) := by rwa [zero_mul, add_zero]
    exact (this.comp (0 : ℂ) hline).div_const ζ₀
  have hin0 : φ (ψ ζ₀ + 0 * u) / ζ₀ = 1 := by
    rw [zero_mul, add_zero, (hφ ζ₀ hρ).1, div_self h0]
  have hfd : HasDerivAt f (ξ / ((√(qLap Q (ψ ζ₀)) * ‖deriv ψ ζ₀‖ : ℝ) : ℂ)) 0 := by
    have h1 := hin.clog (by rw [hin0]; exact Complex.one_mem_slitPlane)
    rw [hin0, div_one] at h1
    convert h1 using 1
    have hq0 : (√(qLap Q (ψ ζ₀)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
    have hN : (‖deriv ψ ζ₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd0
    rw [hu, h.normal_eq ζ₀ hζ₀]
    push_cast
    field_simp
  have hf0 : f 0 = 0 := by simp only [hf]; rw [hin0, Complex.log_one]
  -- the sequence `1/√n`
  have ht0 : Tendsto (fun n : ℕ => (((√(n : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast)
    rwa [Complex.ofReal_zero] at this
  have ht : Tendsto (fun n : ℕ => (((√(n : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ht0, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    exact mem_compl_singleton_iff.2 (by exact_mod_cast (inv_pos.2 this).ne')
  refine ⟨fun n => f (((√(n : ℝ))⁻¹ : ℝ) : ℂ), ?_, ?_⟩
  · refine (hfd.tendsto_slope_zero.comp ht).congr fun n => ?_
    simp only [Function.comp_apply, zero_add, hf0, sub_zero, smul_eq_mul, Complex.ofReal_inv,
      inv_inv]
  · have himg : ∀ᶠ y in 𝓝 (ψ ζ₀), y ∈ ψ '' {ζ | ρ₀ < ‖ζ‖} :=
      (h.isOpen_image h.isOpen_domain subset_rfl).mem_nhds ⟨ζ₀, hρ, rfl⟩
    have hl : Tendsto (fun t : ℂ => ψ ζ₀ + t * u) (𝓝 0) (𝓝 (ψ ζ₀)) := by
      have := hline.continuousAt.tendsto
      rwa [zero_mul, add_zero] at this
    filter_upwards [ht0.eventually (hl.eventually himg)] with n hn
    obtain ⟨ω, hω, hωe⟩ := hn
    have hω0 : ω ≠ 0 := norm_pos_iff.1 (h.radius_pos.trans hω)
    have e : ζ₀ * cexp (f (((√(n : ℝ))⁻¹ : ℝ) : ℂ)) = ω := by
      simp only [hf]
      rw [← hωe, (hφ ω hω).1, Complex.exp_log (div_ne_zero hω0 h0), mul_div_cancel₀ _ h0]
    rw [e]
    refine ⟨hω, hωe.trans ?_⟩
    rw [edgePointC, hu, Real.sqrt_mul (Nat.cast_nonneg n)]
    push_cast
    rw [div_mul_eq_div_div_swap]
    ring

/-- `n 𝔇(v_n, θ_n) → 2 a(θ₀)² s²` when `√n v_n → s` and `θ_n → θ₀`. -/
theorem IsEdgeModel.tendsto_mul_edgeD (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    {v θ : ℕ → ℝ} {s θ₀ : ℝ} (hv : Tendsto (fun n : ℕ => √n * v n) atTop (𝓝 s))
    (hv0 : Tendsto v atTop (𝓝 0)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ => n * edgeD Q ψ Qh (v n) (θ n)) atTop (𝓝 (2 * a θ₀ ^ 2 * s ^ 2)) := by
  have hd := h.stripData
  have h1 : Tendsto (fun n : ℕ => 2 * a (θ n) ^ 2 * (√n * v n) ^ 2) atTop
      (𝓝 (2 * a θ₀ ^ 2 * s ^ 2)) :=
    ((((hd.a_contDiff.continuous.tendsto θ₀).comp hθ).pow 2).const_mul 2).mul (hv.pow 2)
  have h2 : Tendsto (fun n : ℕ => C * |√n * v n| ^ 2 * |v n|) atTop (𝓝 0) := by
    have := ((hv.abs.pow 2).const_mul C).mul hv0.abs
    rwa [abs_zero, mul_zero] at this
  have h3 : Tendsto (fun n : ℕ => n * edgeD Q ψ Qh (v n) (θ n) -
      2 * a (θ n) ^ 2 * (√n * v n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    have hv1 := hv0.abs
    rw [abs_zero] at hv1
    filter_upwards [hv1.eventually (gt_mem_nhds hd.v₁_pos)] with n hn
    have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have e : n * edgeD Q ψ Qh (v n) (θ n) - 2 * a (θ n) ^ 2 * (√n * v n) ^ 2 =
        n * (edgeD Q ψ Qh (v n) (θ n) - 2 * a (θ n) ^ 2 * v n ^ 2) := by
      rw [mul_pow, hs]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_mul, mul_pow,
      abs_of_nonneg (Real.sqrt_nonneg _), hs]
    calc (n : ℝ) * _ ≤ n * (C * |v n| ^ 3) := by gcongr; exact hd.D_near _ _ hn.le
      _ = _ := by ring
  simpa using h3.add h1

/-- The exponent of `|F₀|² e^{-nQ}` converges. -/
theorem IsEdgeModel.tendsto_sqrt_factor (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    {v θ : ℕ → ℝ} {s θ₀ : ℝ} (hv : Tendsto (fun n : ℕ => √n * v n) atTop (𝓝 s))
    (hv0 : Tendsto v atTop (𝓝 0)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ => √((√(2 * π))⁻¹ * Real.exp (-(n * edgeD Q ψ Qh (v n) (θ n)) +
        2 * (Eh (eexp (-v n) (-θ n))).re))) atTop
      (𝓝 √((√(2 * π))⁻¹ * Real.exp (-(2 * a θ₀ ^ 2 * s ^ 2) +
        2 * (Eh (eexp (-0) (-θ₀))).re))) := by
  have hc : Continuous fun p : ℝ × ℝ => eexp (-p.1) (-p.2) := by unfold eexp; fun_prop
  have hR : eexp (-0) (-θ₀) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_eexp, neg_zero]
    exact (Real.exp_lt_exp.2 h.stripData.v₁_pos).trans h.exp_lt
  have hE := ((h.differentiableOn_Eh.differentiableAt (isOpen_ball.mem_nhds hR)).continuousAt
    (x := eexp (-0) (-θ₀))).tendsto.comp ((hc.tendsto (0, θ₀)).comp (hv0.prodMk_nhds hθ))
  have hE' := (Complex.continuous_re.tendsto _).comp hE
  exact (Real.continuous_sqrt.tendsto _).comp (((Real.continuous_exp.tendsto _).comp
    ((h.tendsto_mul_edgeD hv hv0 hθ).neg.add (hE'.const_mul 2))).const_mul _)

/-- `e^{2 Re E} = a / |ψ'|²` on the unit circle. -/
theorem IsEdgeModel.exp_two_mul_re_Eh (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    {θ₀ : ℝ} (hd : deriv ψ (eexp 0 θ₀) ≠ 0) :
    Real.exp (2 * (Eh (eexp (-0) (-θ₀))).re) = a θ₀ / ‖deriv ψ (eexp 0 θ₀)‖ ^ 2 := by
  have hs := h.stripData
  have h1 := hs.L_near 0 θ₀ (by rw [abs_zero]; exact hs.v₁_pos.le)
  rw [abs_zero, mul_zero] at h1
  have h2 := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  rw [edgeL] at h2
  have ha : 0 < a θ₀ := hs.a₀_pos.trans_le (hs.a_ge θ₀)
  have hN : 0 < ‖deriv ψ (eexp 0 θ₀)‖ ^ 2 := by positivity
  rw [show 2 * (Eh (eexp (-0) (-θ₀))).re =
    Real.log (a θ₀) - Real.log (‖deriv ψ (eexp 0 θ₀)‖ ^ 2) by linarith, Real.exp_sub,
    Real.exp_log ha, Real.exp_log hN]

/-- `G₁(1/z_n) + conj G₁(1/w_n) → -1/(2a²)`. -/
theorem IsEdgeModel.tendsto_Gh_add (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂)
    {θ₀ : ℝ} {l m : ℕ → ℂ} (hl : Tendsto l atTop (𝓝 0)) (hm : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun n => Gh (cexp (l n + θ₀ * I))⁻¹ + conj (Gh (cexp (m n + θ₀ * I))⁻¹)) atTop
      (𝓝 ((-(1 / (2 * a θ₀ ^ 2)) : ℝ) : ℂ)) := by
  have hs := h.stripData
  have e0 : (cexp (0 + θ₀ * I))⁻¹ = eexp (-0) (-θ₀) := by
    rw [← inv_eexp, eexp, Complex.ofReal_zero]
  have hR : (cexp (0 + θ₀ * I))⁻¹ ∈ ball (0 : ℂ) R := by
    rw [e0, mem_ball_zero_iff, norm_eexp, neg_zero]
    exact (Real.exp_lt_exp.2 hs.v₁_pos).trans h.exp_lt
  have hc : Continuous fun x : ℂ => (cexp (x + θ₀ * I))⁻¹ :=
    (by fun_prop : Continuous fun x : ℂ => cexp (x + θ₀ * I)).inv₀ fun _ => Complex.exp_ne_zero _
  have hG : Tendsto (fun x : ℂ => Gh (cexp (x + θ₀ * I))⁻¹) (𝓝 0)
      (𝓝 (Gh (cexp (0 + θ₀ * I))⁻¹)) :=
    ((h.differentiableOn_Gh.differentiableAt (isOpen_ball.mem_nhds hR)).continuousAt).tendsto.comp
      (hc.tendsto 0)
  have h1 := (hG.comp hl).add ((Complex.continuous_conj.tendsto _).comp (hG.comp hm))
  have h2 := hs.G_near 0 θ₀ (by rw [abs_zero]; exact hs.v₁_pos.le)
  rw [abs_zero, mul_zero] at h2
  have h3 := abs_nonpos_iff.1 h2
  have h4 : ((-(1 / (2 * a θ₀ ^ 2)) : ℝ) : ℂ) =
      Gh (cexp (0 + θ₀ * I))⁻¹ + conj (Gh (cexp (0 + θ₀ * I))⁻¹) := by
    rw [Complex.add_conj, e0]
    congr 1
    rw [edgeG] at h3
    linarith
  rw [h4]
  exact h1

/-- `F_k(z) conj F_k(w) = F₀(z) conj F₀(w) e^{k x + (k²/n) y}`. -/
theorem edgeF_mul_conj_eq (Qh Eh Gh : ℂ → ℂ) (n k : ℕ) (θ₀ : ℝ) (l m : ℂ) :
    edgeF Qh Eh Gh n k (cexp (l + θ₀ * I)) * conj (edgeF Qh Eh Gh n k (cexp (m + θ₀ * I))) =
      edgeF Qh Eh Gh n 0 (cexp (l + θ₀ * I)) *
        conj (edgeF Qh Eh Gh n 0 (cexp (m + θ₀ * I))) *
        cexp ((k : ℂ) * (-(l + conj m)) + (k : ℂ) ^ 2 / n *
          (Gh (cexp (l + θ₀ * I))⁻¹ + conj (Gh (cexp (m + θ₀ * I))⁻¹))) := by
  rw [edgeF_eq_zero_mul Qh Eh Gh n k, edgeF_eq_zero_mul Qh Eh Gh n k (cexp (m + θ₀ * I))]
  have e : cexp ((k : ℂ) * (-(l + conj m)) + (k : ℂ) ^ 2 / n *
          (Gh (cexp (l + θ₀ * I))⁻¹ + conj (Gh (cexp (m + θ₀ * I))⁻¹))) =
      ((cexp (l + θ₀ * I))⁻¹ ^ k * cexp ((k : ℂ) ^ 2 / n * Gh (cexp (l + θ₀ * I))⁻¹)) *
      conj ((cexp (m + θ₀ * I))⁻¹ ^ k * cexp ((k : ℂ) ^ 2 / n * Gh (cexp (m + θ₀ * I))⁻¹)) := by
    generalize Gh (cexp (l + θ₀ * I))⁻¹ = g₁
    generalize Gh (cexp (m + θ₀ * I))⁻¹ = g₂
    rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_add, map_mul, map_neg, map_div₀, map_pow, Complex.conj_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [e, map_mul]
  ring

/-- `|F₀(ζ)| e^{-nQ/2} = n^{1/4} (…)^{1/2}`. -/
theorem norm_edgeF_zero_mul_sqrt (Q : ℂ → ℝ) (ψ Qh Eh Gh : ℂ → ℂ) (n : ℕ) (v θ : ℝ) :
    ‖edgeF Qh Eh Gh n 0 (eexp v θ)‖ * √(weight Q n (ψ (eexp v θ))) = √√n *
      √((√(2 * π))⁻¹ * Real.exp (-(n * edgeD Q ψ Qh v θ) + 2 * (Eh (eexp (-v) (-θ))).re)) := by
  rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← mul_assoc, mul_comm (√(n : ℝ)),
    ← norm_sq_edgeF_zero_mul_weight Q ψ Qh Eh Gh, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- The real part of the exponent in the limit. -/
theorem re_sq_half_sub (ξ η : ℂ) :
    ((ξ + conj η) ^ 2 / 2).re - ξ.re ^ 2 - η.re ^ 2 = -‖ξ - η‖ ^ 2 / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have : ((ξ + conj η) ^ 2 / 2).re = ((ξ + conj η) ^ 2).re / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  rw [this, sq, Complex.mul_re]
  simp only [add_re, add_im, conj_re, conj_im, sub_re, sub_im]
  ring

private theorem sqrt_mul_sqrt_exp {c : ℝ} (hc : 0 ≤ c) (x y e : ℝ) :
    √(c * Real.exp (-(2 * x ^ 2) + 2 * e)) * √(c * Real.exp (-(2 * y ^ 2) + 2 * e)) =
      c * Real.exp (-x ^ 2 - y ^ 2) * Real.exp (2 * e) := by
  have h1 : ∀ t : ℝ, √(c * Real.exp (-(2 * t ^ 2) + 2 * e)) = √c * Real.exp (-t ^ 2 + e) := by
    intro t
    rw [Real.sqrt_mul hc, show -(2 * t ^ 2) + 2 * e = (-t ^ 2 + e) + (-t ^ 2 + e) by ring,
      Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [h1, h1, mul_mul_mul_comm, Real.mul_self_sqrt hc, ← Real.exp_add, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- The microscopic limit of the sum, for points given in the coordinate `log ζ`. -/
theorem IsEdgeModel.tendsto_edgeSum_log
    (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) {θ₀ : ℝ}
    (hd : deriv ψ (eexp 0 θ₀) ≠ 0) (hq : 0 < qLap Q (ψ (eexp 0 θ₀))) {ξ η : ℂ} {l m : ℕ → ℂ}
    (hl : Tendsto (fun n : ℕ => (√n : ℂ) * l n) atTop (𝓝 (ξ / (a θ₀ : ℂ))))
    (hm : Tendsto (fun n : ℕ => (√n : ℂ) * m n) atTop (𝓝 (η / (a θ₀ : ℂ))))
    {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n : ℕ => ‖∑ j ∈ Finset.range ⌊M * √n⌋₊,
        edgeF Qh Eh Gh n (j + 1) (cexp (l n + θ₀ * I)) *
          conj (edgeF Qh Eh Gh n (j + 1) (cexp (m n + θ₀ * I)))‖ *
        (√(weight Q n (ψ (cexp (l n + θ₀ * I)))) * √(weight Q n (ψ (cexp (m n + θ₀ * I))))) /
          (n * qLap Q (ψ (eexp 0 θ₀)))) atTop
      (𝓝 ((√(2 * π))⁻¹ * (a θ₀)⁻¹ * Real.exp (-ξ.re ^ 2 - η.re ^ 2) *
        ‖∫ t in (0 : ℝ)..M, cexp (-((ξ + conj η) / (a θ₀ : ℂ)) * t +
          ((-(1 / (2 * a θ₀ ^ 2)) : ℝ) : ℂ) * t ^ 2)‖)) := by
  have hs := h.stripData
  have ha : 0 < a θ₀ := hs.a₀_pos.trans_le (hs.a_ge θ₀)
  -- the coordinates of the points
  have key : ∀ {ω : ℂ} {p : ℕ → ℂ},
      Tendsto (fun n : ℕ => (√n : ℂ) * p n) atTop (𝓝 (ω / (a θ₀ : ℂ))) →
      Tendsto (fun n : ℕ => √((√(2 * π))⁻¹ * Real.exp (-(n * edgeD Q ψ Qh (p n).re
        (θ₀ + (p n).im)) + 2 * (Eh (eexp (-(p n).re) (-(θ₀ + (p n).im)))).re))) atTop
        (𝓝 √((√(2 * π))⁻¹ * Real.exp (-(2 * ω.re ^ 2) +
          2 * (Eh (eexp (-0) (-θ₀))).re))) := by
    intro ω p hp
    have hp0 := tendsto_zero_of_sqrt_mul hp
    have h1 : Tendsto (fun n : ℕ => √n * (p n).re) atTop (𝓝 (ω.re / a θ₀)) := by
      have := (Complex.continuous_re.tendsto _).comp hp
      rw [Complex.div_ofReal_re] at this
      exact this.congr fun n => Complex.re_ofReal_mul _ _
    have h2 : Tendsto (fun n => (p n).re) atTop (𝓝 0) :=
      (Complex.continuous_re.tendsto _).comp hp0
    have h3 : Tendsto (fun n => θ₀ + (p n).im) atTop (𝓝 θ₀) := by
      have := ((Complex.continuous_im.tendsto _).comp hp0).const_add θ₀
      rwa [Complex.zero_im, add_zero] at this
    have h4 := h.tendsto_sqrt_factor h1 h2 h3
    rwa [show 2 * a θ₀ ^ 2 * (ω.re / a θ₀) ^ 2 = 2 * ω.re ^ 2 by field_simp] at h4
  -- the sum
  have hx : Tendsto (fun n : ℕ => (√n : ℂ) * (-(l n + conj (m n)))) atTop
      (𝓝 (-((ξ + conj η) / (a θ₀ : ℂ)))) := by
    have h1 := (hl.add ((Complex.continuous_conj.tendsto _).comp hm)).neg
    rw [map_div₀, Complex.conj_ofReal, ← add_div] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, map_mul, Complex.conj_ofReal]
    ring
  have hy := h.tendsto_Gh_add (θ₀ := θ₀) (tendsto_zero_of_sqrt_mul hl)
    (tendsto_zero_of_sqrt_mul hm)
  have hsum := (tendsto_riemann_exp hx hy hM).norm
  have hall := (((key hl).mul (key hm)).mul hsum).div_const (qLap Q (ψ (eexp 0 θ₀)))
  rw [sqrt_mul_sqrt_exp (by positivity), h.exp_two_mul_re_Eh hd] at hall
  have hval : ∀ J : ℝ, (√(2 * π))⁻¹ * Real.exp (-ξ.re ^ 2 - η.re ^ 2) *
      (a θ₀ / ‖deriv ψ (eexp 0 θ₀)‖ ^ 2) * J / qLap Q (ψ (eexp 0 θ₀)) =
        (√(2 * π))⁻¹ * (a θ₀)⁻¹ * Real.exp (-ξ.re ^ 2 - η.re ^ 2) * J := by
    intro J
    have h1 : a θ₀ ^ 2 = qLap Q (ψ (eexp 0 θ₀)) * ‖deriv ψ (eexp 0 θ₀)‖ ^ 2 := by
      rw [h.a_eq, mul_pow, Real.sq_sqrt hq.le]
    have h2 : a θ₀ / ‖deriv ψ (eexp 0 θ₀)‖ ^ 2 / qLap Q (ψ (eexp 0 θ₀)) = (a θ₀)⁻¹ := by
      rw [div_div, mul_comm (‖deriv ψ (eexp 0 θ₀)‖ ^ 2), ← h1]
      field_simp
    rw [← h2]
    ring
  rw [hval] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [Finset.sum_congr rfl fun j _ => edgeF_mul_conj_eq Qh Eh Gh n (j + 1) θ₀ (l n) (m n),
    ← Finset.mul_sum, norm_mul, norm_mul, norm_mul (edgeF Qh Eh Gh n 0 _), RCLike.norm_conj,
    Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / √(n : ℝ))]
  have e1 := norm_edgeF_zero_mul_sqrt Q ψ Qh Eh Gh n (l n).re (θ₀ + (l n).im)
  have e2 := norm_edgeF_zero_mul_sqrt Q ψ Qh Eh Gh n (m n).re (θ₀ + (m n).im)
  rw [eexp_re_im] at e1 e2
  have e3 : √√(n : ℝ) * √√(n : ℝ) = √n := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have e4 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  generalize ‖(∑ j ∈ Finset.range ⌊M * √n⌋₊, _ : ℂ)‖ = J
  have e5 : ∀ A B u w : ℝ, A * B * J * (u * w) = (A * u) * (B * w) * J := by intros; ring
  rw [e5, e1, e2]
  have e6 : ∀ r x y : ℝ, r * x * (r * y) = r * r * (x * y) := by intros; ring
  rw [e6, e3]
  have e7 : ∀ x q : ℝ, √(n : ℝ) * x * J / (n * q) = x * (1 / √n * J) / q := by
    intro x q
    rw [show (n : ℝ) * q = √n * (√n * q) by rw [← mul_assoc, e4]]
    field_simp
  rw [e7]

/-- The bound for `log |z_n|`. -/
theorem eventually_abs_re_le {l : ℕ → ℂ} {b : ℂ}
    (hl : Tendsto (fun n : ℕ => (√n : ℂ) * l n) atTop (𝓝 b)) {T : ℝ} (hT : ‖b‖ < T) :
    ∀ᶠ n : ℕ in atTop, |(l n).re| ≤ T / √n := by
  filter_upwards [hl.norm.eventually (gt_mem_nhds hT), eventually_gt_atTop 0] with n h1 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsn.le] at h1
  rw [le_div_iff₀ hsn]
  nlinarith [Complex.abs_re_le_norm (l n)]

/-- The microscopic limit of the sum of the first `M √n` functions `F_k`. -/
theorem IsEdgeModel.exists_tendsto_edgeSum {Q : ℂ → ℝ} {ν ψ Qh Eh Gh : ℂ → ℂ}
    {ρ₀ R v₁ c₀ C a₀ a₂ : ℝ} {a : ℝ → ℝ} (hP : EdgePotential Q ν ψ ρ₀)
    (h : IsEdgeModel Q ψ ρ₀ Qh Eh Gh a R v₁ c₀ C a₀ a₂) {z₀ : ℂ}
    (hz₀ : z₀ ∈ frontier (droplet Q)) (ξ η : ℂ) :
    ∃ (z w : ℕ → ℂ) (T : ℝ) (L : ℝ → ℝ), 0 ≤ T ∧
      (∀ᶠ n : ℕ in atTop, ρ₀ < ‖z n‖ ∧ ψ (z n) = edgePointC Q ν n z₀ ξ ∧
        |Real.log ‖z n‖| ≤ T / √n) ∧
      (∀ᶠ n : ℕ in atTop, ρ₀ < ‖w n‖ ∧ ψ (w n) = edgePointC Q ν n z₀ η ∧
        |Real.log ‖w n‖| ≤ T / √n) ∧
      (∀ M : ℝ, 0 ≤ M → Tendsto (fun n : ℕ =>
        ‖∑ j ∈ Finset.range ⌊M * √n⌋₊,
          edgeF Qh Eh Gh n (j + 1) (z n) * conj (edgeF Qh Eh Gh n (j + 1) (w n))‖ *
          (√(weight Q n (ψ (z n))) * √(weight Q n (ψ (w n)))) / (n * qLap Q z₀)) atTop
        (𝓝 (L M))) ∧
      Tendsto L atTop (𝓝 (1 / 2 * Real.exp (-‖ξ - η‖ ^ 2 / 2) *
        ‖erfc ((ξ + conj η) / (√2 : ℂ))‖)) := by
  have hχ := hP.chart
  rw [← hχ.image_circle] at hz₀
  obtain ⟨ζ₀, hζ₀, rfl⟩ := hz₀
  have hn : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₀
  have hρ : ρ₀ < ‖ζ₀‖ := by rw [hn]; exact hχ.radius_lt_one
  have hq : 0 < qLap Q (ψ ζ₀) := by
    refine hP.qLap_pos _ (hχ.isClosed.frontier_subset ?_)
    rw [← hχ.image_circle]; exact ⟨ζ₀, hζ₀, rfl⟩
  have hd := hχ.deriv_ne_zero hρ
  obtain ⟨l, hl, hl'⟩ := exists_log_edgePointC hχ hζ₀ hq ξ
  obtain ⟨m, hm, hm'⟩ := exists_log_edgePointC hχ hζ₀ hq η
  obtain ⟨θ₀, -, hθ₀⟩ := exists_eexp (norm_pos_iff.1 (hn ▸ one_pos) : ζ₀ ≠ 0)
  rw [hn, Real.log_one] at hθ₀
  rw [hθ₀] at hl hm hd hq hl' hm' ⊢
  rw [← h.a_eq] at hl hm
  have ha : 0 < a θ₀ := h.stripData.a₀_pos.trans_le (h.stripData.a_ge θ₀)
  have ez : ∀ x : ℂ, eexp 0 θ₀ * cexp x = cexp (x + θ₀ * I) := fun x => by
    rw [eexp, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [ez] at hl' hm'
  have elog : ∀ x : ℂ, Real.log ‖cexp (x + θ₀ * I)‖ = x.re := fun x => by
    rw [Complex.norm_exp, Real.log_exp]; simp
  refine ⟨fun n => cexp (l n + θ₀ * I), fun n => cexp (m n + θ₀ * I),
    max ‖ξ / (a θ₀ : ℂ)‖ ‖η / (a θ₀ : ℂ)‖ + 1, _, by positivity, ?_, ?_,
    fun M hM => h.tendsto_edgeSum_log hd hq hl hm hM, ?_⟩
  · filter_upwards [hl', eventually_abs_re_le hl (lt_add_of_le_of_pos (le_max_left _ _) one_pos)]
      with n h1 h2
    exact ⟨h1.1, h1.2, by rw [elog]; exact h2⟩
  · filter_upwards [hm', eventually_abs_re_le hm (lt_add_of_le_of_pos (le_max_right _ _) one_pos)]
      with n h1 h2
    exact ⟨h1.1, h1.2, by rw [elog]; exact h2⟩
  · have h1 := (intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_edge ha (ξ + conj η)).integrableOn tendsto_id).norm.const_mul
        ((√(2 * π))⁻¹ * (a θ₀)⁻¹ * Real.exp (-ξ.re ^ 2 - η.re ^ 2))
    have e : ∀ x y z : ℝ, Real.exp (x - y - z) = Real.exp (-y - z) * Real.exp x := fun x y z => by
      rw [← Real.exp_add]; congr 1; ring
    refine (congrArg (fun x => Tendsto _ atTop (𝓝 x)) ?_).mp h1
    rw [integral_Ioi_exp_eq_erfc ha, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_exp, ← re_sq_half_sub,
      e, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    field_simp

end Edge
end CS
