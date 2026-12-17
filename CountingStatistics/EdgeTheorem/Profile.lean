/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.Defs
import CountingStatistics.EdgeIntegrals

/-!
# The one-dimensional analysis of Section 6 (Theorem 1.2, corrected)

`blueprint/M12_EdgeTheorem.md` §4.

* `edgeKernelProfile ξ η θ = ½ e^{-(ξ-η)²/2 - θ²/2} |erfc((ξ+η+iθ)/√2)|`, the main term of the
  corrected Lemma 1.3 after the substitution of Lemma 6.1; `0 ≤ · ≤ 1`, and its square is a
  quarter of the integrand of Lemma 6.2.
* `edgeTriple T ε δ`, the triple integral of Lemma 6.2 as a lower integral; it increases with
  `T`, is bounded by `edgeLimit δ = (π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt`, is Lipschitz in `δ`
  uniformly in `T, ε`, and tends to `edgeLimit δ₀` along `T = c√(log n)`, `ε_n → ∞`,
  `δ_n → δ₀` (`tendsto_edgeTriple`, from the pinned `lemma62`).
* `lintegral_edgeDecay_sq_le`: the "first fact" of the proof of Lemma 6.3 (p. 33): the square of
  the decay factor of the corrected Lemma 1.4 is integrable over `ξ < δ < η`, uniformly for
  `γ(z₀), γ(w₀)` in a compact subset of `(0, ∞)` and `δ` in a compact set.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

/-! ## A sandwich lemma in `ℝ≥0∞` -/

/-- If `a_n ≤ b_n + e_n`, `b_n ≤ a_n + e_n` eventually, `b_n → B` and `e_n → 0`, then
`a_n → B`. -/
theorem tendsto_of_le_add_of_le_add {a b e : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hb : Tendsto b atTop (𝓝 B))
    (he : Tendsto e atTop (𝓝 0)) (h₁ : ∀ᶠ n in atTop, a n ≤ b n + e n)
    (h₂ : ∀ᶠ n in atTop, b n ≤ a n + e n) : Tendsto a atTop (𝓝 B) := by
  have h1 : Tendsto (fun n => b n - e n) atTop (𝓝 B) := by
    simpa using ENNReal.Tendsto.sub hb he (Or.inr ENNReal.zero_ne_top)
  have h2 : Tendsto (fun n => b n + e n) atTop (𝓝 B) := by simpa using hb.add he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ h₁
  filter_upwards [h₂] with n hn
  exact tsub_le_iff_right.2 hn

/-! ## The main term of Lemma 1.3 -/

/-- `P(ξ, η, θ) = ½ e^{-(ξ-η)²/2 - θ²/2} |erfc((ξ + η + iθ)/√2)|`. -/
noncomputable def edgeKernelProfile (ξ η θ : ℝ) : ℝ :=
  1 / 2 * Real.exp (-(ξ - η) ^ 2 / 2 - θ ^ 2 / 2) * ‖erfc ((ξ + η + θ * I) / √2)‖

/-- The main term of `EdgeKernelAsymptotics` with `𝓛 / |φ'(z₀)| = i θ / √(n ΔQ(z₀))` is
`edgeKernelProfile ξ η θ`. -/
theorem edgeKernelProfile_eq (ξ η θ : ℝ) :
    1 / 2 * Real.exp (-‖((ξ - η : ℝ) : ℂ) + (θ : ℂ) * I‖ ^ 2 / 2) *
        ‖erfc (((ξ + η) / √2 : ℝ) + (θ : ℂ) * I / (√2 : ℂ))‖ = edgeKernelProfile ξ η θ := by
  have h1 : ‖((ξ - η : ℝ) : ℂ) + (θ : ℂ) * I‖ ^ 2 = (ξ - η) ^ 2 + θ ^ 2 := by
    rw [Complex.sq_norm, show ((ξ - η : ℝ) : ℂ) + (θ : ℂ) * I = ⟨ξ - η, θ⟩ by
      apply Complex.ext <;> simp, Complex.normSq_mk]
    ring
  have h2 : (((ξ + η) / √2 : ℝ) : ℂ) + (θ : ℂ) * I / (√2 : ℂ) = (ξ + η + θ * I) / √2 := by
    push_cast; ring
  unfold edgeKernelProfile
  rw [h1, h2, show -((ξ - η) ^ 2 + θ ^ 2) / 2 = -(ξ - η) ^ 2 / 2 - θ ^ 2 / 2 by ring]

theorem edgeKernelProfile_nonneg (ξ η θ : ℝ) : 0 ≤ edgeKernelProfile ξ η θ := by
  unfold edgeKernelProfile; positivity

/-- `P ≤ 1`, from `|erfc ζ| ≤ e^{(Im ζ)²} erfc(Re ζ) ≤ 2 e^{(Im ζ)²}` (`norm_erfc_le`). -/
theorem edgeKernelProfile_le_one (ξ η θ : ℝ) : edgeKernelProfile ξ η θ ≤ 1 := by
  have hζ : (ξ + η + θ * I) / (√2 : ℂ) = (((ξ + η) / √2 : ℝ) : ℂ) + ((θ / √2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hre : ((ξ + η + θ * I) / (√2 : ℂ)).re = (ξ + η) / √2 := by rw [hζ]; simp
  have him : ((ξ + η + θ * I) / (√2 : ℂ)).im = θ / √2 := by rw [hζ]; simp
  have h1 := norm_erfc_le ((ξ + η + θ * I) / (√2 : ℂ))
  rw [hre, him] at h1
  have h2 := re_erfc_le_two ((ξ + η) / √2)
  have h3 : (θ / √2) ^ 2 = θ ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [h3] at h1
  have h4 : ‖erfc ((ξ + η + θ * I) / (√2 : ℂ))‖ ≤ Real.exp (θ ^ 2 / 2) * 2 :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  unfold edgeKernelProfile
  calc 1 / 2 * Real.exp (-(ξ - η) ^ 2 / 2 - θ ^ 2 / 2) * ‖erfc ((ξ + η + θ * I) / (√2 : ℂ))‖
      ≤ 1 / 2 * Real.exp (-(ξ - η) ^ 2 / 2 - θ ^ 2 / 2) * (Real.exp (θ ^ 2 / 2) * 2) := by
        gcongr
    _ = Real.exp (-(ξ - η) ^ 2 / 2) := by
        have := Real.exp_add (-(ξ - η) ^ 2 / 2 - θ ^ 2 / 2) (θ ^ 2 / 2)
        rw [show -(ξ - η) ^ 2 / 2 - θ ^ 2 / 2 + θ ^ 2 / 2 = -(ξ - η) ^ 2 / 2 by ring] at this
        rw [this]
        ring
    _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (ξ - η)])

/-- `P² = ¼ e^{-(ξ-η)² - θ²} |erfc((ξ+η+iθ)/√2)|²`. -/
theorem edgeKernelProfile_sq (ξ η θ : ℝ) :
    edgeKernelProfile ξ η θ ^ 2 =
      1 / 4 * (Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) := by
  have h : Real.exp (-(ξ - η) ^ 2 / 2 - θ ^ 2 / 2) ^ 2 = Real.exp (-(ξ - η) ^ 2 - θ ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  unfold edgeKernelProfile
  rw [mul_pow, mul_pow, h]
  ring

theorem continuous_edgeKernelProfile :
    Continuous fun p : ℝ × ℝ × ℝ => edgeKernelProfile p.1 p.2.1 p.2.2 := by
  unfold edgeKernelProfile
  exact (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul
    ((continuous_erfc.comp (by fun_prop)).norm)

/-! ## The triple integral of Lemma 6.2 -/

/-- The integrand of Lemma 6.2, `e^{-(ξ-η)² - θ²} |erfc((ξ+η+iθ)/√2)|²`. -/
noncomputable def edgeIntegrand62 (ξ η θ : ℝ) : ℝ :=
  Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2

/-- The triple integral of Lemma 6.2 over `ξ ∈ (-ε, δ)`, `η ∈ (δ, ε)`, `θ ∈ [-T, T]`, as a lower
integral. -/
noncomputable def edgeTriple (T ε δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioo δ ε, ∫⁻ θ in Icc (-T) T, ENNReal.ofReal (edgeIntegrand62 ξ η θ)

/-- The limit in Lemma 6.2: `(π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt`. -/
noncomputable def edgeLimit (δ : ℝ) : ℝ :=
  π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re

theorem edgeLimit_nonneg (δ : ℝ) : 0 ≤ edgeLimit δ :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ =>
    re_erfc_mul_erfc_neg_nonneg t)

/-- `δ ↦ edgeLimit δ` is antitone. -/
theorem edgeLimit_antitone : Antitone edgeLimit := fun δ δ' h => by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_set integrable_re_erfc_mul_erfc_neg.integrableOn
    (Eventually.of_forall fun t => re_erfc_mul_erfc_neg_nonneg t) ?_
  exact Eventually.of_forall fun x hx =>
    Ioi_subset_Ioi (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) hx

/-! ### Auxiliary bounds for the triple integral -/

theorem edgeIntegrand62_nonneg (ξ η θ : ℝ) : 0 ≤ edgeIntegrand62 ξ η θ := by
  unfold edgeIntegrand62; positivity

theorem continuous_edgeIntegrand62 :
    Continuous fun p : ℝ × ℝ × ℝ => edgeIntegrand62 p.1 p.2.1 p.2.2 := by
  unfold edgeIntegrand62
  exact (Real.continuous_exp.comp (by fun_prop)).mul
    (((continuous_erfc.comp (by fun_prop)).norm).pow 2)

theorem edgeIntegrand62_eq (ξ η θ : ℝ) :
    edgeIntegrand62 ξ η θ = Real.exp (-(ξ - η) ^ 2) * (Real.exp (-θ ^ 2) *
      ‖erfc ((((ξ + η : ℝ) : ℂ) + θ * I) / √2)‖ ^ 2) := by
  unfold edgeIntegrand62
  rw [sub_eq_add_neg, Real.exp_add]
  push_cast
  ring

/-- (A): the full `θ`-integral. -/
theorem lintegral_edgeIntegrand62 (ξ η : ℝ) :
    ∫⁻ θ, ENNReal.ofReal (edgeIntegrand62 ξ η θ) =
      ENNReal.ofReal (Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc ((ξ + η : ℝ) : ℂ)).re)) := by
  have h := integral_exp_mul_norm_erfc_sq (ξ + η)
  have hi := (integrable_exp_mul_norm_erfc_sq (ξ + η)).const_mul (Real.exp (-(ξ - η) ^ 2))
  simp only [edgeIntegrand62_eq]
  rw [← h, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun θ => by positivity)]

/-- The `θ`-integral over `[-T, T]` of the integrand of Lemma 6.2, as a function of `(ξ, η)`. -/
noncomputable def edgeInnerL (T : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (-T) T, ENNReal.ofReal (edgeIntegrand62 p.1 p.2 θ)

theorem measurable_edgeInnerL (T : ℝ) : Measurable (edgeInnerL T) := by
  have : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (edgeIntegrand62 q.1.1 q.1.2 q.2) :=
    ENNReal.measurable_ofReal.comp (continuous_edgeIntegrand62.comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))).measurable
  exact this.lintegral_prod_right' (ν := volume.restrict (Icc (-T) T))

/-- (A'): `∫_{-T}^{T} ≤ 4√π e^{-(ξ-η)²}`. -/
theorem edgeInnerL_le (T : ℝ) (p : ℝ × ℝ) :
    edgeInnerL T p ≤ ENNReal.ofReal (4 * √π * Real.exp (-(p.1 - p.2) ^ 2)) := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_edgeIntegrand62]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := re_erfc_le_two ((p.1 + p.2 : ℝ))
  have hp : 0 ≤ √π := Real.sqrt_nonneg _
  have := Real.exp_pos (-(p.1 - p.2) ^ 2)
  nlinarith [mul_nonneg this.le (mul_nonneg hp (sub_nonneg.2 h2))]

/-- (B): `∫ e^{-(x-a)²} dx = √π`. -/
theorem lintegral_exp_neg_sq_sub (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(x - a) ^ 2)) = ENNReal.ofReal √π := by
  have hi : Integrable (fun x : ℝ => Real.exp (-(x - a) ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).comp_sub_right a
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  have := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => Real.exp (-1 * x ^ 2)) a
  simp only [neg_mul, one_mul] at this
  rw [this]
  simpa using integral_gaussian 1

theorem lintegral_bound_eta (ξ : ℝ) :
    ∫⁻ η, ENNReal.ofReal (4 * √π * Real.exp (-(ξ - η) ^ 2)) = ENNReal.ofReal (4 * π) := by
  have h : ∀ η, ENNReal.ofReal (4 * √π * Real.exp (-(ξ - η) ^ 2)) =
      ENNReal.ofReal (4 * √π) * ENNReal.ofReal (Real.exp (-(η - ξ) ^ 2)) := fun η => by
    rw [← ENNReal.ofReal_mul (by positivity), show (ξ - η) ^ 2 = (η - ξ) ^ 2 by ring]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_sq_sub,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]

theorem lintegral_bound_xi (η : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (4 * √π * Real.exp (-(ξ - η) ^ 2)) = ENNReal.ofReal (4 * π) := by
  rw [← lintegral_bound_eta η]
  refine lintegral_congr fun ξ => ?_
  rw [show (η - ξ) ^ 2 = (ξ - η) ^ 2 by ring]

/-- Strip bound, `ξ` in the strip `A`. -/
theorem lintegral_strip_xi (T : ℝ) (A X : Set ℝ) :
    ∫⁻ ξ in A, ∫⁻ η in X, edgeInnerL T (ξ, η) ≤ volume A * ENNReal.ofReal (4 * π) := by
  calc ∫⁻ ξ in A, ∫⁻ η in X, edgeInnerL T (ξ, η) ≤ ∫⁻ _ in A, ENNReal.ofReal (4 * π) := by
        refine lintegral_mono fun ξ => ?_
        calc ∫⁻ η in X, edgeInnerL T (ξ, η) ≤ ∫⁻ η in X, ENNReal.ofReal
              (4 * √π * Real.exp (-(ξ - η) ^ 2)) := lintegral_mono fun η => edgeInnerL_le T (ξ, η)
          _ ≤ ∫⁻ η, ENNReal.ofReal (4 * √π * Real.exp (-(ξ - η) ^ 2)) :=
              setLIntegral_le_lintegral _ _
          _ = _ := lintegral_bound_eta ξ
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- Strip bound, `η` in the strip `A`. -/
theorem lintegral_strip_eta (T : ℝ) (A X : Set ℝ) :
    ∫⁻ ξ in X, ∫⁻ η in A, edgeInnerL T (ξ, η) ≤ volume A * ENNReal.ofReal (4 * π) := by
  have hc : Continuous fun p : ℝ × ℝ => ENNReal.ofReal (4 * √π * Real.exp (-(p.1 - p.2) ^ 2)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp (by fun_prop)))
  calc ∫⁻ ξ in X, ∫⁻ η in A, edgeInnerL T (ξ, η) ≤ ∫⁻ ξ in X, ∫⁻ η in A, ENNReal.ofReal
        (4 * √π * Real.exp (-(ξ - η) ^ 2)) :=
        lintegral_mono fun ξ => lintegral_mono fun η => edgeInnerL_le T (ξ, η)
    _ = ∫⁻ η in A, ∫⁻ ξ in X, ENNReal.ofReal (4 * √π * Real.exp (-(ξ - η) ^ 2)) :=
        lintegral_lintegral_swap (f := fun ξ η => ENNReal.ofReal
          (4 * √π * Real.exp (-(ξ - η) ^ 2))) hc.measurable.aemeasurable
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (4 * π) := by
        refine lintegral_mono fun η => ?_
        exact (setLIntegral_le_lintegral _ _).trans (lintegral_bound_xi η).le
    _ = _ := by rw [setLIntegral_const, mul_comm]

theorem edgeTriple_mono {T T' ε : ℝ} (h : T ≤ T') (δ : ℝ) :
    edgeTriple T ε δ ≤ edgeTriple T' ε δ :=
  lintegral_mono fun _ => lintegral_mono fun _ =>
    lintegral_mono_set (Icc_subset_Icc (neg_le_neg h) h)

/-- `edgeTriple T ε δ ≤ edgeLimit δ` (the full integral over `ξ < δ < η`, `θ ∈ ℝ`; by (31) and
`lintegral_edgeInner`). -/
theorem edgeTriple_le_edgeLimit (T ε δ : ℝ) : edgeTriple T ε δ ≤ ENNReal.ofReal (edgeLimit δ) := by
  have hη : ∀ ξ : ℝ, ∫⁻ η in Ioi δ, ∫⁻ θ, ENNReal.ofReal (edgeIntegrand62 ξ η θ) =
      ENNReal.ofReal (edgeInner δ ξ) := fun ξ => by
    simp only [lintegral_edgeIntegrand62]
    rw [edgeInner, ofReal_integral_eq_lintegral_ofReal
      (integrable_edgeInner_integrand ξ).integrableOn (Eventually.of_forall fun η =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (re_erfc_nonneg _)))]
    refine lintegral_congr fun η => ?_
    rw [show (ξ - η) ^ 2 = (η - ξ) ^ 2 by ring, add_comm ξ η]
  calc edgeTriple T ε δ ≤ ∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioi δ, ∫⁻ θ,
        ENNReal.ofReal (edgeIntegrand62 ξ η θ) := by
        refine lintegral_mono fun ξ => ?_
        calc ∫⁻ η in Ioo δ ε, ∫⁻ θ in Icc (-T) T, ENNReal.ofReal (edgeIntegrand62 ξ η θ)
            ≤ ∫⁻ η in Ioo δ ε, ∫⁻ θ, ENNReal.ofReal (edgeIntegrand62 ξ η θ) :=
              lintegral_mono fun η => setLIntegral_le_lintegral _ _
          _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
    _ ≤ ∫⁻ ξ in Iic δ, ∫⁻ η in Ioi δ, ∫⁻ θ, ENNReal.ofReal (edgeIntegrand62 ξ η θ) :=
        lintegral_mono_set (Ioo_subset_Iio_self.trans Iio_subset_Iic_self)
    _ = ∫⁻ ξ in Iic δ, ENNReal.ofReal (edgeInner δ ξ) := lintegral_congr hη
    _ = _ := lintegral_edgeInner δ

/-- Lipschitz bound in `δ`, uniform in `T, ε`: moving `δ` changes the region by two strips of
width `|δ - δ'|`, on each of which the integral is at most `4π |δ - δ'|`. -/
theorem edgeTriple_le_add (T ε δ δ' : ℝ) :
    edgeTriple T ε δ ≤ edgeTriple T ε δ' + ENNReal.ofReal (8 * π * |δ - δ'|) := by
  have hT : ∀ a : ℝ, edgeTriple T ε a = ∫⁻ ξ in Ioo (-ε) a, ∫⁻ η in Ioo a ε,
      edgeInnerL T (ξ, η) := fun _ => rfl
  rcases le_or_gt δ δ' with h | h
  · have hsub : Ioo δ ε ⊆ Ioo δ' ε ∪ Ioc δ δ' := by
      intro x hx
      by_cases hx' : x ≤ δ'
      · exact Or.inr ⟨hx.1, hx'⟩
      · exact Or.inl ⟨not_le.1 hx', hx.2⟩
    have hmeas : Measurable fun ξ => ∫⁻ η in Ioo δ' ε, edgeInnerL T (ξ, η) :=
      (measurable_edgeInnerL T).lintegral_prod_right' (ν := volume.restrict (Ioo δ' ε))
    calc edgeTriple T ε δ ≤ ∫⁻ ξ in Ioo (-ε) δ, ((∫⁻ η in Ioo δ' ε, edgeInnerL T (ξ, η)) +
          ∫⁻ η in Ioc δ δ', edgeInnerL T (ξ, η)) := by
          rw [hT]
          exact lintegral_mono fun ξ => (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
      _ = (∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioo δ' ε, edgeInnerL T (ξ, η)) +
          ∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioc δ δ', edgeInnerL T (ξ, η) :=
          lintegral_add_left (μ := volume.restrict (Ioo (-ε) δ)) hmeas
            (fun ξ => ∫⁻ η in Ioc δ δ', edgeInnerL T (ξ, η))
      _ ≤ edgeTriple T ε δ' + volume (Ioc δ δ') * ENNReal.ofReal (4 * π) := by
          rw [hT δ']
          exact add_le_add (lintegral_mono_set (Ioo_subset_Ioo_right h))
            (lintegral_strip_eta T (Ioc δ δ') _)
      _ ≤ _ := by
          rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by linarith)]
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          rw [abs_of_nonpos (by linarith)]
          nlinarith [Real.pi_pos]
  · have hsub : Ioo (-ε) δ ⊆ Ioo (-ε) δ' ∪ Ico δ' δ := by
      intro x hx
      by_cases hx' : x < δ'
      · exact Or.inl ⟨hx.1, hx'⟩
      · exact Or.inr ⟨not_lt.1 hx', hx.2⟩
    calc edgeTriple T ε δ ≤ ∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioo δ' ε, edgeInnerL T (ξ, η) := by
          rw [hT]
          exact lintegral_mono fun ξ => lintegral_mono_set (Ioo_subset_Ioo_left h.le)
      _ ≤ ∫⁻ ξ in Ioo (-ε) δ' ∪ Ico δ' δ, ∫⁻ η in Ioo δ' ε, edgeInnerL T (ξ, η) :=
          lintegral_mono_set hsub
      _ ≤ (∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, edgeInnerL T (ξ, η)) +
          ∫⁻ ξ in Ico δ' δ, ∫⁻ η in Ioo δ' ε, edgeInnerL T (ξ, η) := lintegral_union_le _ _ _
      _ ≤ edgeTriple T ε δ' + volume (Ico δ' δ) * ENNReal.ofReal (4 * π) :=
          add_le_add (le_of_eq (hT δ').symm) (lintegral_strip_xi T _ _)
      _ ≤ _ := by
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith)]
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          rw [abs_of_pos (by linarith)]
          nlinarith [Real.pi_pos]

theorem lintegral_Ioo_ofReal_eq {h : ℝ → ℝ} (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) {a b : ℝ}
    (hab : a ≤ b) : ∫⁻ x in Ioo a b, ENNReal.ofReal (h x) = ENNReal.ofReal (∫ x in a..b, h x) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Ioc) (Eventually.of_forall hn)]
  exact setLIntegral_congr Ioo_ae_eq_Ioc

theorem lintegral_Icc_ofReal_eq {h : ℝ → ℝ} (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) {a b : ℝ}
    (hab : a ≤ b) : ∫⁻ x in Icc a b, ENNReal.ofReal (h x) = ENNReal.ofReal (∫ x in a..b, h x) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Ioc) (Eventually.of_forall hn)]
  exact (setLIntegral_congr Ioc_ae_eq_Icc).symm

theorem continuous_edgeIntegrand62' :
    Continuous fun q : (ℝ × ℝ) × ℝ => edgeIntegrand62 q.1.1 q.1.2 q.2 := by
  unfold edgeIntegrand62
  exact (Real.continuous_exp.comp (by fun_prop)).mul
    (((continuous_erfc.comp (by fun_prop)).norm).pow 2)

/-- `∫_{-T}^{T} I₆₂(ξ, η, θ) dθ`. -/
noncomputable def edgeI1 (T ξ η : ℝ) : ℝ := ∫ θ in -T..T, edgeIntegrand62 ξ η θ

theorem continuous_edgeI1 (T : ℝ) : Continuous fun p : ℝ × ℝ => edgeI1 T p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (θ : ℝ) => edgeIntegrand62 p.1 p.2 θ)
    (by exact continuous_edgeIntegrand62') (-T) T

theorem edgeI1_nonneg {T : ℝ} (hT : 0 ≤ T) (ξ η : ℝ) : 0 ≤ edgeI1 T ξ η :=
  intervalIntegral.integral_nonneg (by linarith) fun θ _ => edgeIntegrand62_nonneg _ _ _

/-- `∫_δ^ε ∫_{-T}^{T} I₆₂ dθ dη`. -/
noncomputable def edgeI2 (T ε δ ξ : ℝ) : ℝ := ∫ η in δ..ε, edgeI1 T ξ η

theorem edgeTriple_eq_ofReal' {T ε δ : ℝ} (hT : 0 ≤ T) (hδ : -ε ≤ δ) (hδ' : δ ≤ ε) :
    edgeTriple T ε δ = ENNReal.ofReal (∫ ξ in -ε..δ, edgeI2 T ε δ ξ) := by
  have hI1 := continuous_edgeI1 T
  have hI2 : Continuous (edgeI2 T ε δ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ξ η => edgeI1 T ξ η) (by exact hI1) δ ε
  have hI2n : ∀ ξ : ℝ, 0 ≤ edgeI2 T ε δ ξ := fun ξ =>
    intervalIntegral.integral_nonneg (by linarith) fun η _ => edgeI1_nonneg hT ξ η
  have e1 : ∀ ξ η : ℝ, ∫⁻ θ in Icc (-T) T, ENNReal.ofReal (edgeIntegrand62 ξ η θ) =
      ENNReal.ofReal (edgeI1 T ξ η) := fun ξ η =>
    lintegral_Icc_ofReal_eq (h := fun θ => edgeIntegrand62 ξ η θ)
      (by unfold edgeIntegrand62
          exact (Real.continuous_exp.comp (by fun_prop)).mul
            (((continuous_erfc.comp (by fun_prop)).norm).pow 2))
      (edgeIntegrand62_nonneg ξ η) (by linarith)
  have hc2 : ∀ ξ : ℝ, Continuous fun η : ℝ => edgeI1 T ξ η := fun ξ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (η θ : ℝ) => edgeIntegrand62 ξ η θ) (by
        change Continuous fun q : ℝ × ℝ => edgeIntegrand62 ξ q.1 q.2
        unfold edgeIntegrand62
        exact (Real.continuous_exp.comp (by fun_prop)).mul
          (((continuous_erfc.comp (by fun_prop)).norm).pow 2)) (-T) T
  have e2 : ∀ ξ : ℝ, ∫⁻ η in Ioo δ ε, ENNReal.ofReal (edgeI1 T ξ η) =
      ENNReal.ofReal (edgeI2 T ε δ ξ) := fun ξ =>
    lintegral_Ioo_ofReal_eq (h := fun η => edgeI1 T ξ η) (hc2 ξ) (edgeI1_nonneg hT ξ) hδ'
  calc edgeTriple T ε δ = ∫⁻ ξ in Ioo (-ε) δ, ∫⁻ η in Ioo δ ε, ENNReal.ofReal (edgeI1 T ξ η) :=
        lintegral_congr fun ξ => lintegral_congr fun η => e1 ξ η
    _ = ∫⁻ ξ in Ioo (-ε) δ, ENNReal.ofReal (edgeI2 T ε δ ξ) := lintegral_congr e2
    _ = _ := lintegral_Ioo_ofReal_eq hI2 hI2n (by linarith)

/-- `edgeTriple` is the expression of the pinned `lemma62` (variables renamed). -/
theorem edgeTriple_eq_ofReal {T ε δ : ℝ} (hT : 0 ≤ T) (hδ : -ε ≤ δ) (hδ' : δ ≤ ε) :
    edgeTriple T ε δ = ENNReal.ofReal (∫ η in -ε..δ, ∫ ξ in δ..ε, ∫ θ in -T..T,
      Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) := by
  have hsym : ∀ o i θ : ℝ, Real.exp (-(i - o) ^ 2 - θ ^ 2) * ‖erfc ((i + o + θ * I) / √2)‖ ^ 2 =
      edgeIntegrand62 o i θ := fun o i θ => by
    unfold edgeIntegrand62
    rw [show (o - i) ^ 2 = (i - o) ^ 2 by ring, add_comm (o : ℂ)]
  simp_rw [hsym]
  exact edgeTriple_eq_ofReal' hT hδ hδ'

/-- **Lemma 6.2, sequential form** (uniformity in `δ` on compact sets, p. 7 and p. 32). -/
theorem tendsto_edgeTriple {c : ℝ} (hc : 0 < c) {ε : ℕ → ℝ} (hε : Tendsto ε atTop atTop)
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => edgeTriple (c * √(Real.log n)) (ε n) (δ n)) atTop
      (𝓝 (ENNReal.ofReal (edgeLimit δ₀))) := by
  have hT : ∀ n : ℕ, 0 ≤ c * √(Real.log n) := fun n => by positivity
  have h1 : Tendsto (fun n : ℕ => edgeTriple (c * √(Real.log n)) (ε n) δ₀) atTop
      (𝓝 (ENNReal.ofReal (edgeLimit δ₀))) := by
    refine (ENNReal.tendsto_ofReal (lemma62 δ₀ c hc ε hε)).congr' ?_
    filter_upwards [hε.eventually_ge_atTop |δ₀|] with n hn
    rw [edgeTriple_eq_ofReal (hT n) (by linarith [neg_abs_le δ₀]) (by linarith [le_abs_self δ₀])]
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal (8 * π * |δ n - δ₀|)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => 8 * π * |δ n - δ₀|) atTop (𝓝 0) := by
      simpa using ((hδ.sub_const δ₀).abs).const_mul (8 * π)
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_le_add_of_le_add h1 he (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => ?_)
  · exact edgeTriple_le_add _ _ _ _
  · rw [abs_sub_comm]; exact edgeTriple_le_add _ _ _ _

/-! ## The decay factor of Lemma 1.4 -/

/-- Completing the square in `q(t) = (ξ + g₁ t)² + (η + g₂ t)²`. -/
theorem decay_quad {g₁ g₂ : ℝ} (hΓ : 0 < g₁ ^ 2 + g₂ ^ 2) (ξ η t : ℝ) :
    (ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2 =
      (g₁ ^ 2 + g₂ ^ 2) * (t - (-(g₁ * ξ + g₂ * η) / (g₁ ^ 2 + g₂ ^ 2))) ^ 2 +
        (g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2) := by
  field_simp
  ring

/-- `t e^{-q(t)} ≤ e^{-U} (Γ^{-1/2} + |t₀|) e^{-Γ (t - t₀)²/2}` for `t ≥ 0`. -/
theorem decay_pointwise {g₁ g₂ : ℝ} (hΓ : 0 < g₁ ^ 2 + g₂ ^ 2) (ξ η t : ℝ) :
    t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2)) ≤
      Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2))) *
        (1 / √(g₁ ^ 2 + g₂ ^ 2) + |(g₁ * ξ + g₂ * η) / (g₁ ^ 2 + g₂ ^ 2)|) *
          Real.exp (-((g₁ ^ 2 + g₂ ^ 2) / 2 * (t - (-(g₁ * ξ + g₂ * η) /
            (g₁ ^ 2 + g₂ ^ 2))) ^ 2)) := by
  set Γ := g₁ ^ 2 + g₂ ^ 2 with hΓdef
  set t₀ := -(g₁ * ξ + g₂ * η) / Γ with ht₀
  set U := (g₂ * ξ - g₁ * η) ^ 2 / Γ with hU
  have hsq : 0 < √Γ := Real.sqrt_pos.2 hΓ
  have hq := decay_quad hΓ ξ η t
  rw [← hΓdef, ← ht₀, ← hU] at hq
  rw [hq, neg_add, Real.exp_add]
  set v := t - t₀ with hv
  have h1 : |v| * Real.exp (-(Γ * v ^ 2)) ≤ 1 / √Γ * Real.exp (-(Γ * v ^ 2 / 2)) := by
    have := abs_mul_exp_neg_sq_le (√Γ * v)
    rw [mul_pow, Real.sq_sqrt hΓ.le, abs_mul, abs_of_pos hsq] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hsq]
    calc |v| * Real.exp (-(Γ * v ^ 2)) * √Γ = √Γ * |v| * Real.exp (-(Γ * v ^ 2)) := by ring
      _ ≤ Real.exp (-(Γ * v ^ 2) / 2) := this
      _ = 1 * Real.exp (-(Γ * v ^ 2 / 2)) := by rw [one_mul]; congr 1; ring
  have h2 : Real.exp (-(Γ * v ^ 2)) ≤ Real.exp (-(Γ * v ^ 2 / 2)) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg v, hΓ])
  have h3 : t ≤ |v| + |t₀| := by
    have := abs_add_le v t₀
    rw [show v + t₀ = t by rw [hv]; ring] at this
    exact (le_abs_self t).trans this
  have ht0abs : |(g₁ * ξ + g₂ * η) / Γ| = |t₀| := by rw [ht₀, neg_div, abs_neg]
  rw [ht0abs, show Γ / 2 * v ^ 2 = Γ * v ^ 2 / 2 by ring]
  have key : t * Real.exp (-(Γ * v ^ 2)) ≤ (1 / √Γ + |t₀|) * Real.exp (-(Γ * v ^ 2 / 2)) := by
    calc t * Real.exp (-(Γ * v ^ 2)) ≤ (|v| + |t₀|) * Real.exp (-(Γ * v ^ 2)) := by gcongr
      _ = |v| * Real.exp (-(Γ * v ^ 2)) + |t₀| * Real.exp (-(Γ * v ^ 2)) := by ring
      _ ≤ 1 / √Γ * Real.exp (-(Γ * v ^ 2 / 2)) + |t₀| * Real.exp (-(Γ * v ^ 2 / 2)) := by
          gcongr
      _ = _ := by ring
  calc t * (Real.exp (-(Γ * v ^ 2)) * Real.exp (-U)) = (t * Real.exp (-(Γ * v ^ 2))) *
        Real.exp (-U) := by ring
    _ ≤ ((1 / √Γ + |t₀|) * Real.exp (-(Γ * v ^ 2 / 2))) * Real.exp (-U) := by gcongr
    _ = _ := by ring

/-- The integral in `edgeDecay`, bounded by the Gaussian integral. -/
theorem decay_integral_le {g₁ g₂ : ℝ} (hΓ : 0 < g₁ ^ 2 + g₂ ^ 2) (ξ η : ℝ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2)) ≤
      Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2))) *
        ((1 / √(g₁ ^ 2 + g₂ ^ 2) + |(g₁ * ξ + g₂ * η) / (g₁ ^ 2 + g₂ ^ 2)|) *
          √(2 * π / (g₁ ^ 2 + g₂ ^ 2))) := by
  set Γ := g₁ ^ 2 + g₂ ^ 2
  set t₀ := -(g₁ * ξ + g₂ * η) / Γ
  set c := Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / Γ)) *
    (1 / √Γ + |(g₁ * ξ + g₂ * η) / Γ|) with hc
  have hM : Integrable (fun t : ℝ => c * Real.exp (-(Γ / 2 * (t - t₀) ^ 2))) := by
    have := ((integrable_exp_neg_mul_sq (b := Γ / 2) (by positivity)).comp_sub_right t₀)
    simpa only [neg_mul] using this.const_mul c
  have hI : ∫ t : ℝ, c * Real.exp (-(Γ / 2 * (t - t₀) ^ 2)) = c * √(2 * π / Γ) := by
    rw [integral_const_mul]
    congr 1
    have := integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ => Real.exp (-(Γ / 2) * t ^ 2)) t₀
    simp only [neg_mul] at this
    have hg := integral_gaussian (Γ / 2)
    simp only [neg_mul] at hg
    rw [this, hg]
    congr 1
    field_simp
  calc ∫ t in Ioi (0 : ℝ), t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2))
      ≤ ∫ t in Ioi (0 : ℝ), c * Real.exp (-(Γ / 2 * (t - t₀) ^ 2)) := by
        refine integral_mono_of_nonneg ?_ hM.integrableOn ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
        · exact Eventually.of_forall fun t => decay_pointwise hΓ ξ η t
    _ ≤ ∫ t : ℝ, c * Real.exp (-(Γ / 2 * (t - t₀) ^ 2)) :=
        setIntegral_le_integral hM (Eventually.of_forall fun t => by positivity)
    _ = c * √(2 * π / Γ) := hI
    _ = _ := by rw [hc]; ring

theorem edgeDecay_nonneg (g₁ g₂ ξ η : ℝ) : 0 ≤ edgeDecay g₁ g₂ ξ η := by
  unfold edgeDecay
  exact add_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)

/-- First bound for the decay factor: `edgeDecay ≤ e^{-U} (B₁ + B₂ (|ξ| + |η|))`. -/
theorem edgeDecay_le_aux {g₀ G : ℝ} (hg₀ : 0 < g₀) {g₁ g₂ : ℝ} (h1 : g₀ ≤ g₁) (h1' : g₁ ≤ G)
    (h2 : g₀ ≤ g₂) (h2' : g₂ ≤ G) (ξ η : ℝ) :
    edgeDecay g₁ g₂ ξ η ≤ Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2))) *
      ((1 + √(2 * π) / g₀ ^ 2) + √(2 * π) * G / g₀ ^ 3 * (|ξ| + |η|)) := by
  set Γ := g₁ ^ 2 + g₂ ^ 2 with hΓdef
  have hΓ : g₀ ^ 2 ≤ Γ := by nlinarith
  have hΓpos : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have hg₀G : 0 ≤ G := by linarith
  have hq := decay_quad hΓpos ξ η 0
  rw [← hΓdef] at hq
  simp only [mul_zero, add_zero, zero_sub, neg_sq] at hq
  have hU : (g₂ * ξ - g₁ * η) ^ 2 / Γ ≤ ξ ^ 2 + η ^ 2 := by
    rw [hq]; nlinarith [sq_nonneg (-(g₁ * ξ + g₂ * η) / Γ), hΓpos]
  have h3 := decay_integral_le hΓpos ξ η
  rw [← hΓdef] at h3
  have hsq : g₀ ≤ √Γ := by
    calc g₀ = √(g₀ ^ 2) := (Real.sqrt_sq hg₀.le).symm
      _ ≤ √Γ := Real.sqrt_le_sqrt hΓ
  have hF1 : 1 / √Γ ≤ 1 / g₀ := one_div_le_one_div_of_le hg₀ hsq
  have hF2 : |(g₁ * ξ + g₂ * η) / Γ| ≤ G * (|ξ| + |η|) / g₀ ^ 2 := by
    rw [abs_div, abs_of_pos hΓpos]
    refine div_le_div₀ (by positivity) ?_ (by positivity) hΓ
    calc |g₁ * ξ + g₂ * η| ≤ |g₁ * ξ| + |g₂ * η| := abs_add_le _ _
      _ = g₁ * |ξ| + g₂ * |η| := by rw [abs_mul, abs_mul, abs_of_pos (show 0 < g₁ by linarith),
          abs_of_pos (show 0 < g₂ by linarith)]
      _ ≤ G * (|ξ| + |η|) := by nlinarith [abs_nonneg ξ, abs_nonneg η]
  have hF3 : √(2 * π / Γ) ≤ √(2 * π) / g₀ := by
    calc √(2 * π / Γ) ≤ √(2 * π / g₀ ^ 2) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity) hΓ)
      _ = √(2 * π) / g₀ := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq hg₀.le]
  have hF : (1 / √Γ + |(g₁ * ξ + g₂ * η) / Γ|) * √(2 * π / Γ) ≤
      √(2 * π) / g₀ ^ 2 + √(2 * π) * G / g₀ ^ 3 * (|ξ| + |η|) := by
    calc (1 / √Γ + |(g₁ * ξ + g₂ * η) / Γ|) * √(2 * π / Γ)
        ≤ (1 / g₀ + G * (|ξ| + |η|) / g₀ ^ 2) * (√(2 * π) / g₀) :=
          mul_le_mul (add_le_add hF1 hF2) hF3 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by field_simp
  unfold edgeDecay
  calc Real.exp (-(ξ ^ 2 + η ^ 2)) + ∫ t in Ioi (0 : ℝ),
        t * Real.exp (-((ξ + g₁ * t) ^ 2 + (η + g₂ * t) ^ 2))
      ≤ Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / Γ)) + Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / Γ)) *
        ((1 / √Γ + |(g₁ * ξ + g₂ * η) / Γ|) * √(2 * π / Γ)) :=
        add_le_add (Real.exp_le_exp.2 (by linarith)) h3
    _ ≤ Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / Γ)) + Real.exp (-((g₂ * ξ - g₁ * η) ^ 2 / Γ)) *
        (√(2 * π) / g₀ ^ 2 + √(2 * π) * G / g₀ ^ 3 * (|ξ| + |η|)) := by gcongr
    _ = _ := by ring

/-- `(A + B x)² ≤ (2A² + 8B²/λ²) e^{λ x}` for `x ≥ 0`, `λ > 0`. -/
theorem poly_sq_le_exp (A B : ℝ) {l : ℝ} (hl : 0 < l) {x : ℝ} (hx : 0 ≤ x) :
    (A + B * x) ^ 2 ≤ (2 * A ^ 2 + 8 * B ^ 2 / l ^ 2) * Real.exp (l * x) := by
  have h1 : 1 ≤ Real.exp (l * x) := Real.one_le_exp (by positivity)
  have h2 : l * x / 2 + 1 ≤ Real.exp (l * x / 2) := Real.add_one_le_exp _
  have h3 : l * x / 2 ≤ Real.exp (l * x / 2) := by linarith
  have h4 : (l * x / 2) ^ 2 ≤ Real.exp (l * x) := by
    calc (l * x / 2) ^ 2 ≤ Real.exp (l * x / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = Real.exp (l * x) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h5 : x ^ 2 ≤ 4 / l ^ 2 * Real.exp (l * x) := by
    have : x ^ 2 = 4 / l ^ 2 * (l * x / 2) ^ 2 := by field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc (A + B * x) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * x ^ 2 := by nlinarith [sq_nonneg (A - B * x)]
    _ ≤ 2 * A ^ 2 * Real.exp (l * x) + 2 * B ^ 2 * (4 / l ^ 2 * Real.exp (l * x)) :=
        add_le_add (le_mul_of_one_le_right (by positivity) h1)
          (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = _ := by ring

/-- Lower bound of `U = (g₂ξ - g₁η)²/(g₁² + g₂²)` for `ξ < δ < η`, `|δ| ≤ D`. -/
theorem decay_U_ge {g₀ G D : ℝ} (hg₀ : 0 < g₀) {g₁ g₂ : ℝ} (h1 : g₀ ≤ g₁) (h1' : g₁ ≤ G)
    (h2 : g₀ ≤ g₂) (h2' : g₂ ≤ G) {δ : ℝ} (hδ : |δ| ≤ D) {ξ η : ℝ} (hξ : ξ < δ) (hη : δ < η) :
    g₀ / G * (η - ξ) - D - 1 / 4 ≤ 2 * ((g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2)) := by
  have hG : 0 < G := by linarith
  have hΓ : 0 < g₁ ^ 2 + g₂ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (hg₀.trans_le h1) 2) (sq_nonneg g₂)
  have hΓ2 : g₁ ^ 2 + g₂ ^ 2 ≤ 2 * G ^ 2 := by nlinarith
  have hdiff : |g₂ - g₁| ≤ G := by rw [abs_le]; constructor <;> linarith
  have hδd : (g₂ - g₁) * δ ≤ G * D := by
    calc (g₂ - g₁) * δ ≤ |(g₂ - g₁) * δ| := le_abs_self _
      _ = |g₂ - g₁| * |δ| := abs_mul _ _
      _ ≤ G * D := mul_le_mul hdiff hδ (abs_nonneg _) hG.le
  have hw : g₀ * (η - ξ) - G * D ≤ g₁ * η - g₂ * ξ := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hη.le),
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hξ.le)]
  set y := g₀ / G * (η - ξ) - D with hy
  have hGy : G * y = g₀ * (η - ξ) - G * D := by rw [hy]; field_simp
  rcases le_or_gt y 0 with hy0 | hy0
  · have : 0 ≤ 2 * ((g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2)) := by positivity
    linarith
  · have hw' : G * y ≤ g₁ * η - g₂ * ξ := by linarith
    have hw2 : (G * y) ^ 2 ≤ (g₂ * ξ - g₁ * η) ^ 2 := by
      rw [show (g₂ * ξ - g₁ * η) ^ 2 = (g₁ * η - g₂ * ξ) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hw' 2
    have h3 : y ^ 2 ≤ 2 * ((g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hΓ]
      nlinarith [sq_nonneg y, mul_le_mul_of_nonneg_left hΓ2 (sq_nonneg y)]
    nlinarith [sq_nonneg (y - 1 / 2)]

/-- Pointwise bound for the decay factor on `ξ < δ < η`: exponential decay in `δ - ξ` and
`η - δ`, uniformly for `g₁, g₂ ∈ [g₀, G]` and `|δ| ≤ D`. -/
theorem edgeDecay_sq_le {g₀ G D : ℝ} (hg₀ : 0 < g₀) :
    ∃ C c : ℝ, 0 < c ∧ ∀ g₁ g₂ : ℝ, g₀ ≤ g₁ → g₁ ≤ G → g₀ ≤ g₂ → g₂ ≤ G → ∀ δ : ℝ, |δ| ≤ D →
      ∀ ξ η : ℝ, ξ < δ → δ < η →
        edgeDecay g₁ g₂ ξ η ^ 2 ≤ C * Real.exp (-(c * (δ - ξ))) * Real.exp (-(c * (η - δ))) := by
  set G' := max G g₀
  set B₁ := 1 + √(2 * π) / g₀ ^ 2
  set B₂ := √(2 * π) * G' / g₀ ^ 3
  set A := B₁ + 2 * B₂ * D with hAdef
  set l := g₀ / G' / 2 with hl
  have hlpos : 0 < l := by positivity
  refine ⟨Real.exp (D + 1 / 4) * (2 * A ^ 2 + 8 * B₂ ^ 2 / l ^ 2), l, hlpos, ?_⟩
  intro g₁ g₂ h1 h1' h2 h2' δ hδ ξ η hξ hη
  have h1'' : g₁ ≤ G' := h1'.trans (le_max_left _ _)
  have h2'' : g₂ ≤ G' := h2'.trans (le_max_left _ _)
  have hB₂ : 0 ≤ B₂ := by positivity
  have hA := edgeDecay_le_aux hg₀ h1 h1'' h2 h2'' ξ η
  have hnn := edgeDecay_nonneg g₁ g₂ ξ η
  have hx : 0 ≤ η - ξ := by linarith
  have habs : |ξ| + |η| ≤ (η - ξ) + 2 * D := by
    have e1 : |ξ| ≤ |δ| + (δ - ξ) := by
      calc |ξ| = |δ - (δ - ξ)| := by ring_nf
        _ ≤ |δ| + |δ - ξ| := abs_sub _ _
        _ = |δ| + (δ - ξ) := by rw [abs_of_pos (show 0 < δ - ξ by linarith)]
    have e2 : |η| ≤ |δ| + (η - δ) := by
      calc |η| = |δ + (η - δ)| := by ring_nf
        _ ≤ |δ| + |η - δ| := abs_add_le _ _
        _ = |δ| + (η - δ) := by rw [abs_of_pos (show 0 < η - δ by linarith)]
    linarith
  have hU := decay_U_ge hg₀ h1 h1'' h2 h2'' hδ hξ hη
  set U := (g₂ * ξ - g₁ * η) ^ 2 / (g₁ ^ 2 + g₂ ^ 2)
  have hE : Real.exp (-U) ^ 2 ≤ Real.exp (D + 1 / 4) * Real.exp (-(g₀ / G' * (η - ξ))) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hbase : B₁ + B₂ * (|ξ| + |η|) ≤ A + B₂ * (η - ξ) := by
    rw [hAdef]; nlinarith [mul_le_mul_of_nonneg_left habs hB₂]
  have hbase0 : 0 ≤ B₁ + B₂ * (|ξ| + |η|) := by positivity
  have hpoly := (pow_le_pow_left₀ hbase0 hbase 2).trans (poly_sq_le_exp A B₂ hlpos hx)
  calc edgeDecay g₁ g₂ ξ η ^ 2 ≤ (Real.exp (-U) * (B₁ + B₂ * (|ξ| + |η|))) ^ 2 :=
        pow_le_pow_left₀ hnn hA 2
    _ = Real.exp (-U) ^ 2 * (B₁ + B₂ * (|ξ| + |η|)) ^ 2 := by rw [mul_pow]
    _ ≤ (Real.exp (D + 1 / 4) * Real.exp (-(g₀ / G' * (η - ξ)))) *
        ((2 * A ^ 2 + 8 * B₂ ^ 2 / l ^ 2) * Real.exp (l * (η - ξ))) :=
        mul_le_mul hE hpoly (by positivity) (by positivity)
    _ = _ := by
        have : Real.exp (-(g₀ / G' * (η - ξ))) * Real.exp (l * (η - ξ)) =
            Real.exp (-(l * (δ - ξ))) * Real.exp (-(l * (η - δ))) := by
          rw [← Real.exp_add, ← Real.exp_add, hl]; congr 1; ring
        calc (Real.exp (D + 1 / 4) * Real.exp (-(g₀ / G' * (η - ξ)))) *
            ((2 * A ^ 2 + 8 * B₂ ^ 2 / l ^ 2) * Real.exp (l * (η - ξ)))
            = Real.exp (D + 1 / 4) * (2 * A ^ 2 + 8 * B₂ ^ 2 / l ^ 2) *
              (Real.exp (-(g₀ / G' * (η - ξ))) * Real.exp (l * (η - ξ))) := by ring
          _ = _ := by rw [this]; ring

theorem lintegral_exp_neg_Iio {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    ∫⁻ ξ in Iio δ, ENNReal.ofReal (Real.exp (-(c * (δ - ξ)))) = ENNReal.ofReal (1 / c) := by
  have hf : ∀ ξ : ℝ, Real.exp (-(c * (δ - ξ))) = Real.exp (-(c * δ)) * Real.exp (c * ξ) :=
    fun ξ => by rw [← Real.exp_add]; congr 1; ring
  simp_rw [hf]
  rw [setLIntegral_congr (Iio_ae_eq_Iic (a := δ)),
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Iic hc δ).const_mul _) (Eventually.of_forall fun ξ => by positivity),
    integral_const_mul, integral_exp_mul_Iic hc]
  congr 1
  rw [← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_div]

theorem lintegral_exp_neg_Ioi {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    ∫⁻ η in Ioi δ, ENNReal.ofReal (Real.exp (-(c * (η - δ)))) = ENNReal.ofReal (1 / c) := by
  have hf : ∀ η : ℝ, Real.exp (-(c * (η - δ))) = Real.exp (c * δ) * Real.exp (-c * η) :=
    fun η => by rw [← Real.exp_add]; congr 1; ring
  simp_rw [hf]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) δ).const_mul _)
      (Eventually.of_forall fun ξ => by positivity),
    integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
  congr 1
  have : Real.exp (c * δ) * Real.exp (-c * δ) = 1 := by
    rw [← Real.exp_add, show c * δ + -c * δ = 0 by ring, Real.exp_zero]
  rw [neg_div_neg_eq, ← mul_div_assoc, this]

/-- **First fact of the proof of Lemma 6.3** (p. 33): `∫_{ξ<δ<η} (e^{-q(0)} + ∫_0^∞ t e^{-q})² ≤ C`
uniformly for `γ(z₀), γ(w₀) ∈ [g₀, G]` and `|δ| ≤ D`. -/
theorem lintegral_edgeDecay_sq_le {g₀ G D : ℝ} (hg₀ : 0 < g₀) :
    ∃ C : ℝ, ∀ g₁ g₂ : ℝ, g₀ ≤ g₁ → g₁ ≤ G → g₀ ≤ g₂ → g₂ ≤ G → ∀ δ : ℝ, |δ| ≤ D →
      ∫⁻ ξ in Iio δ, ∫⁻ η in Ioi δ, ENNReal.ofReal (edgeDecay g₁ g₂ ξ η ^ 2) ≤
        ENNReal.ofReal C := by
  obtain ⟨C₀, c, hc, h⟩ := edgeDecay_sq_le (g₀ := g₀) (G := G) (D := D) hg₀
  refine ⟨max C₀ 0 / c ^ 2, fun g₁ g₂ h1 h1' h2 h2' δ hδ => ?_⟩
  calc ∫⁻ ξ in Iio δ, ∫⁻ η in Ioi δ, ENNReal.ofReal (edgeDecay g₁ g₂ ξ η ^ 2)
      ≤ ∫⁻ ξ in Iio δ, ∫⁻ η in Ioi δ, ENNReal.ofReal (max C₀ 0) *
        (ENNReal.ofReal (Real.exp (-(c * (δ - ξ)))) *
          ENNReal.ofReal (Real.exp (-(c * (η - δ))))) := by
        refine setLIntegral_mono' measurableSet_Iio fun ξ hξ =>
          setLIntegral_mono' measurableSet_Ioi fun η hη => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (le_max_right _ _)]
        refine ENNReal.ofReal_le_ofReal ((h g₁ g₂ h1 h1' h2 h2' δ hδ ξ η hξ hη).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = ENNReal.ofReal (max C₀ 0) * ((∫⁻ ξ in Iio δ, ENNReal.ofReal (Real.exp (-(c * (δ - ξ))))) *
        ∫⁻ η in Ioi δ, ENNReal.ofReal (Real.exp (-(c * (η - δ))))) := by
        have hG : (∫⁻ η in Ioi δ, ENNReal.ofReal (Real.exp (-(c * (η - δ))))) ≠ ⊤ := by
          rw [lintegral_exp_neg_Ioi hc]; exact ENNReal.ofReal_ne_top
        calc _ = ∫⁻ ξ in Iio δ, (ENNReal.ofReal (max C₀ 0) *
              ENNReal.ofReal (Real.exp (-(c * (δ - ξ))))) *
              ∫⁻ η in Ioi δ, ENNReal.ofReal (Real.exp (-(c * (η - δ)))) := by
              refine lintegral_congr fun ξ => ?_
              simp_rw [← mul_assoc]
              exact lintegral_const_mul' _ _
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          _ = (∫⁻ ξ in Iio δ, ENNReal.ofReal (max C₀ 0) *
              ENNReal.ofReal (Real.exp (-(c * (δ - ξ))))) *
              ∫⁻ η in Ioi δ, ENNReal.ofReal (Real.exp (-(c * (η - δ)))) :=
              lintegral_mul_const' _ _ hG
          _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ = _ := by
        rw [lintegral_exp_neg_Iio hc, lintegral_exp_neg_Ioi hc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (le_max_right _ _)]
        congr 1
        field_simp

/-! ## Asymptotics of `log^k n / √n` -/

/-- `(log n)^k / √n → 0`. -/
theorem tendsto_log_pow_div_sqrt (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ k / √n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n ^ (k : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    h.comp tendsto_natCast_atTop_atTop
  refine h2.congr fun n => ?_
  rw [Real.rpow_natCast, Real.sqrt_eq_rpow]

theorem tendsto_sqrt_log_div : Tendsto (fun n : ℕ => √(Real.log n / n)) atTop (𝓝 0) := by
  have h := tendsto_log_pow_div_sqrt 1
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using h)
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : √n ≤ n := by
        calc √n ≤ √n * √n := le_mul_of_one_le_right (Real.sqrt_nonneg _)
              (Real.one_le_sqrt.2 h1)
          _ = n := Real.mul_self_sqrt (by positivity)
      have h4 := Real.log_natCast_nonneg n
      exact div_le_div_of_nonneg_left h4 (Real.sqrt_pos.2 (by positivity)) h3
  simpa using h2.sqrt

end CS
