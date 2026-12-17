/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CountingStatistics.EdgeTheorem.Near
import CountingStatistics.EdgeTheorem.Profile

/-!
# Lemma 6.3 (corrected): the region `d(z₀, w₀) > √(log n / n)`

`blueprint/M12_EdgeTheorem.md` §7. With the corrected Lemma 1.4 (NOTEBOOK N-07, N-18) in the
form `EdgeOffDiagonalBound`, the integrand of `Ĩ_n` is at most
`C |e^{i(τ s - τ s')} - 1|⁻² (e^{-q(0)} + ∫_0^∞ t e^{-q})²`; the `(ξ, η)`-integral of the second
factor is bounded (`lintegral_edgeDecay_sq_le`), and
`|e^{i(τ s - τ s')} - 1| ≥ (2/π) max(√(log n/n), m|s - s'|)` on the region (the threshold
`√(log n / n)` of NOTEBOOK N-10), whose `s'`-integral is `≤ 4π²/(4 m √(log n/n))`. Hence
`n^{-1/2} Ĩ_n(s) = O(1/√(log n))`, uniformly in `s` and in `δ'` on compact sets. The exact value
`2π cot(r/2)` of the integral of p. 33 (`lemma63_integral`) is not needed.
-/

open MeasureTheory Metric Set Filter Complex Function
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace CS

variable {Q : ℂ → ℝ} {S : Set ℂ} {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} {φ : ℂ → ℂ} {τ : ℝ → ℝ}
  {K : ℕ → ℂ → ℂ → ℂ}

/-- `∫_ℝ max(r, m|x|)⁻² dx = 4/(m r)`; we only need `≤`. -/
theorem lintegral_inv_max_sq_le {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (s : ℝ) :
    ∫⁻ s' : ℝ, ENNReal.ofReal ((max r (m * |s - s'|))⁻¹ ^ 2) ≤ ENNReal.ofReal (4 / (m * r)) := by
  set c := r / m with hc
  have hc0 : 0 < c := by positivity
  set Φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((max r (m * |x|))⁻¹ ^ 2) with hΦ
  have hsub : ∫⁻ s' : ℝ, ENNReal.ofReal ((max r (m * |s - s'|))⁻¹ ^ 2) = ∫⁻ x, Φ x :=
    lintegral_sub_left_eq_self Φ s
  rw [hsub]
  have hmc : m * c = r := by rw [hc]; field_simp
  -- the integral over `(0, c]`
  have h1 : ∫⁻ x in Ioc 0 c, Φ x = ENNReal.ofReal (1 / (m * r)) := by
    have : ∀ x ∈ Ioc 0 c, Φ x = ENNReal.ofReal (r⁻¹ ^ 2) := fun x hx => by
      simp only [hΦ]
      rw [abs_of_pos hx.1, max_eq_left]
      calc m * x ≤ m * c := mul_le_mul_of_nonneg_left hx.2 hm.le
        _ = r := hmc
    rw [setLIntegral_congr_fun measurableSet_Ioc this, setLIntegral_const, Real.volume_Ioc,
      sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hc]; field_simp
  -- the integral over `(c, ∞)`
  have h2 : ∫⁻ x in Ioi c, Φ x = ENNReal.ofReal (1 / (m * r)) := by
    have hx : ∀ x ∈ Ioi c, Φ x = ENNReal.ofReal (m⁻¹ ^ 2 * x ^ (-2 : ℝ)) := fun x hx => by
      have hxc : c < x := hx
      have hx0 : 0 < x := hc0.trans hxc
      have hmx : r < m * x := by
        calc r = m * c := hmc.symm
          _ < m * x := mul_lt_mul_of_pos_left hxc hm
      simp only [hΦ]
      rw [abs_of_pos hx0, max_eq_right hmx.le, Real.rpow_neg hx0.le, Real.rpow_two, mul_inv,
        mul_pow, inv_pow, inv_pow]
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc0).const_mul (m⁻¹ ^ 2)
    rw [setLIntegral_congr_fun measurableSet_Ioi hx, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        by have := hc0.trans hx; positivity), integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hc0]
    congr 1
    rw [hc]
    have : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    field_simp
  have heven : ∀ x, Φ (-x) = Φ x := fun x => by simp [hΦ]
  have hneg : ∫⁻ x in Iio 0, Φ x = ∫⁻ x in Ioi 0, Φ x := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding Φ (Ioi 0)
    simp only [heven] at this
    rw [← this]
    congr 1
    ext x; simp
  have hpos : ∫⁻ x in Ioi 0, Φ x = ENNReal.ofReal (2 / (m * r)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hc0.le, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl), h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  calc ∫⁻ x, Φ x = (∫⁻ x in Ioi 0, Φ x) + ∫⁻ x in (Ioi 0)ᶜ, Φ x :=
        (lintegral_add_compl Φ measurableSet_Ioi).symm
    _ = ENNReal.ofReal (2 / (m * r)) + ENNReal.ofReal (2 / (m * r)) := by
        rw [hpos, compl_Ioi, ← setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))), hneg, hpos]
    _ = ENNReal.ofReal (4 / (m * r)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ _ := le_rfl

/-- On the region of `Ĩ_n` (and in the window `|s - s'| ≤ L/2`):
`|φ(γ s) conj φ(γ s') - 1| ≥ (2/π) max(r, m |s - s'|)` when `r ≤ m L / 2`. -/
theorem norm_exp_sub_one_ge_max (hφ : IsBoundaryAngle φ γ L τ) {m : ℝ} (hm : 0 < m)
    (hτm : ∀ s, m ≤ deriv τ s) {r : ℝ} (hrL : r ≤ m * L / 2) {s s' : ℝ}
    (hs' : s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r) :
    2 / π * max r (m * |s - s'|) ≤ ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs'
  have hss : |s - s'| ≤ L / 2 := by rw [abs_le]; constructor <;> linarith
  have hd : Differentiable ℝ τ := hφ.contDiff.differentiable (by norm_num)
  have hr : r < |τ s - τ s'| := by
    by_contra hcon
    rw [not_lt, abs_le] at hcon
    exact h3 ⟨by linarith [hcon.2], by linarith [hcon.1]⟩
  have hmτ : m * |s - s'| ≤ |τ s - τ s'| := by
    rcases le_total s' s with h | h
    · have := mul_sub_le_image_sub_of_le_deriv hd hτm h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hφ.strictMono.monotone h])]
      exact this
    · have := mul_sub_le_image_sub_of_le_deriv hd hτm h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos
        (by linarith [hφ.strictMono.monotone h])]
      linarith
  have hmax : max r (m * |s - s'|) ≤ min |τ s - τ s'| (m * L / 2) := by
    refine max_le (le_min hr.le hrL) (le_min hmτ ?_)
    nlinarith
  exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans
    (hφ.norm_exp_sub_one_ge hτm hss)

/-- The corrected Lemma 1.4 in the coordinates of Section 6, on the region of `Ĩ_n`:
`edgeIntegrand ≤ C max(r_n, m|s - s'|)⁻² edgeDecay(g(s), g(s'), ξ, η)²`, with
`g(s) = τ'(s) / (2√ΔQ(γ s)) ∈ [g₀, G]`. -/
theorem edgeIntegrand_le_far (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) {m : ℝ} (hm : 0 < m) (hτm : ∀ s, m ≤ deriv τ s)
    (B : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s s' : ℝ,
      s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s (√(Real.log n / n)) →
      ∀ ξ η : ℝ, |ξ| ≤ B * √(Real.log n) → |η| ≤ B * √(Real.log n) →
        edgeIntegrand Q ν γ K n s ξ s' η ≤
          ENNReal.ofReal (C * (max (√(Real.log n / n)) (m * |s - s'|))⁻¹ ^ 2 *
            edgeDecay (deriv τ s / (2 * √(qLap Q (γ s))))
              (deriv τ s' / (2 * √(qLap Q (γ s')))) ξ η ^ 2) := by
  have hL := hS.length_pos
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  have hA : (0 : ℝ) < 2 / π := by positivity
  obtain ⟨C₁, n₁, h⟩ := h14 (2 / π) B hA
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1
    (tendsto_sqrt_log_div.eventually_lt_const (by positivity : (0 : ℝ) < m * L / 2))
  refine ⟨C₁ ^ 2 / ((2 / π) ^ 2 * a₀), max (max n₁ n₂) 2, fun n hn s s' hs' ξ η hξ hη => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn3)
  have hr : 0 < √(Real.log n / n) := Real.sqrt_pos.2 (by positivity)
  have h7 := norm_exp_sub_one_ge_max hφ hm hτm (hn₂ n hn2).le hs'
  have hmul := hφ.mul_conj_eq s s'
  have hthr : 2 / π * √(Real.log n / n) ≤ ‖φ (γ s) * conj (φ (γ s')) - 1‖ := by
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hA.le).trans h7
  have hK := h n hn1 (γ s) (hS.range_eq ▸ mem_range_self s) (γ s')
    (hS.range_eq ▸ mem_range_self s') hthr ξ η hξ hη
  rw [hφ.norm_deriv_eq hS.toIsEdgeParam, hφ.norm_deriv_eq hS.toIsEdgeParam, hmul] at hK
  rw [edgeIntegrand_eq hS hn0]
  refine ENNReal.ofReal_le_ofReal ?_
  set M := max √(Real.log n / n) (m * |s - s'|)
  set ρ := ‖cexp (((τ s - τ s' : ℝ) : ℂ) * I) - 1‖
  set dec := edgeDecay (deriv τ s / (2 * √(qLap Q (γ s))))
    (deriv τ s' / (2 * √(qLap Q (γ s')))) ξ η
  have hM : 0 < M := lt_max_of_lt_left hr
  have hρ : 2 / π * M ≤ ρ := h7
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have has := (ha s).1
  have has' := (ha s').1
  have hsq : a₀ ≤ √(qLap Q (γ s) * qLap Q (γ s')) := by
    rw [show a₀ = √(a₀ * a₀) by rw [Real.sqrt_mul_self ha₀.le]]
    exact Real.sqrt_le_sqrt (mul_le_mul has has' ha₀.le (ha₀.le.trans has))
  have hsq0 : 0 < √(qLap Q (γ s) * qLap Q (γ s')) := lt_of_lt_of_le ha₀ hsq
  have hK2 := pow_le_pow_left₀ (norm_nonneg _) hK 2
  calc ‖K n (edgePoint Q ν n (γ s) ξ) (edgePoint Q ν n (γ s') η)‖ ^ 2 /
        (n * √(qLap Q (γ s) * qLap Q (γ s')))
      ≤ (C₁ * √n / ρ * dec) ^ 2 / (n * √(qLap Q (γ s) * qLap Q (γ s'))) :=
        div_le_div_of_nonneg_right hK2 (by positivity)
    _ = C₁ ^ 2 * dec ^ 2 / (ρ ^ 2 * √(qLap Q (γ s) * qLap Q (γ s'))) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hnR.le]
        field_simp
    _ ≤ C₁ ^ 2 * dec ^ 2 / (((2 / π) * M) ^ 2 * a₀) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hρ 2) hsq ha₀.le (by positivity)
    _ = _ := by field_simp

/-- A triple integral of a product of functions of `ξ`, `η`, `s'`. -/
theorem lintegral_triple_mul (K0 : ℝ≥0∞) {g h f : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hh : Measurable h) (hf : Measurable f) (X Y Z : Set ℝ) :
    ∫⁻ ξ in X, ∫⁻ η in Y, ∫⁻ s' in Z, K0 * g ξ * h η * f s' =
      K0 * (∫⁻ ξ in X, g ξ) * (∫⁻ η in Y, h η) * ∫⁻ s' in Z, f s' := by
  have h1 : ∀ ξ η : ℝ, ∫⁻ s' in Z, K0 * g ξ * h η * f s' =
      K0 * g ξ * h η * ∫⁻ s' in Z, f s' := fun ξ η => lintegral_const_mul _ hf
  have h2 : ∀ ξ : ℝ, ∫⁻ η in Y, K0 * g ξ * h η * ∫⁻ s' in Z, f s' =
      K0 * g ξ * (∫⁻ s' in Z, f s') * ∫⁻ η in Y, h η := fun ξ => by
    have : ∀ η, K0 * g ξ * h η * ∫⁻ s' in Z, f s' =
        (K0 * g ξ * ∫⁻ s' in Z, f s') * h η := fun η => by ring
    simp_rw [this]
    exact lintegral_const_mul _ hh
  simp_rw [h1, h2]
  have : ∀ ξ, K0 * g ξ * (∫⁻ s' in Z, f s') * ∫⁻ η in Y, h η =
      (K0 * (∫⁻ s' in Z, f s') * ∫⁻ η in Y, h η) * g ξ := fun ξ => by ring
  simp_rw [this]
  rw [lintegral_const_mul _ hg]
  ring

/-- The far part is at most a product of three one-dimensional integrals once its integrand is
bounded by `K₀ e^{-c(δ' - ξ)} e^{-c(η - δ')} max(r, m|s - s'|)⁻²`:
`edgeFar ≤ K₀ c⁻² · 4/(m r)`. -/
theorem edgeFar_le_of_le (hφ : IsBoundaryAngle φ γ L τ) {n : ℕ} {ε δ' r s K0 c m : ℝ}
    (hr0 : 0 < r) (hm : 0 < m) (hc : 0 < c)
    (hpt : ∀ ξ ∈ Ioo (-ε) δ', ∀ η ∈ Ioo δ' ε,
      ∀ s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
      edgeIntegrand Q ν γ K n s ξ s' η ≤ ENNReal.ofReal K0 *
        ENNReal.ofReal (Real.exp (-(c * (δ' - ξ)))) *
          ENNReal.ofReal (Real.exp (-(c * (η - δ')))) *
            ENNReal.ofReal ((max r (m * |s - s'|))⁻¹ ^ 2)) :
    edgeFar Q ν γ L K τ n ε δ' r s ≤ ENNReal.ofReal K0 *
      ENNReal.ofReal (1 / c) * ENNReal.ofReal (1 / c) * ENNReal.ofReal (4 / (m * r)) := by
  set F : ℝ → ℝ := fun s' => (max r (m * |s - s'|))⁻¹ ^ 2
  have hmeasW : MeasurableSet (Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r) :=
    measurableSet_Ioc.diff (measurableSet_angleNear hφ s r)
  have hg1 : Measurable fun ξ : ℝ => ENNReal.ofReal (Real.exp (-(c * (δ' - ξ)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (by fun_prop)).measurable
  have hh1 : Measurable fun η : ℝ => ENNReal.ofReal (Real.exp (-(c * (η - δ')))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (by fun_prop)).measurable
  have hf1 : Measurable fun s' : ℝ => ENNReal.ofReal (F s') := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine (Continuous.pow (Continuous.inv₀ (continuous_const.max (by fun_prop))
      (fun x => (lt_max_of_lt_left hr0).ne')) 2).measurable
  unfold edgeFar
  calc _ ≤ ∫⁻ ξ in Ioo (-ε) δ', ∫⁻ η in Ioo δ' ε, ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \
        angleNear τ s r, ENNReal.ofReal K0 * ENNReal.ofReal (Real.exp (-(c * (δ' - ξ)))) *
          ENNReal.ofReal (Real.exp (-(c * (η - δ')))) * ENNReal.ofReal (F s') :=
        setLIntegral_mono' measurableSet_Ioo fun ξ hξ => setLIntegral_mono' measurableSet_Ioo
          fun η hη => setLIntegral_mono' hmeasW fun s' hs' => hpt ξ hξ η hη s' hs'
    _ = ENNReal.ofReal K0 * (∫⁻ ξ in Ioo (-ε) δ', ENNReal.ofReal (Real.exp (-(c * (δ' - ξ))))) *
        (∫⁻ η in Ioo δ' ε, ENNReal.ofReal (Real.exp (-(c * (η - δ'))))) *
          ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r, ENNReal.ofReal (F s') :=
        lintegral_triple_mul _ hg1 hh1 hf1 _ _ _
    _ ≤ _ := by
        have i1 : ∫⁻ ξ in Ioo (-ε) δ', ENNReal.ofReal (Real.exp (-(c * (δ' - ξ)))) ≤
            ENNReal.ofReal (1 / c) :=
          (lintegral_mono_set Ioo_subset_Iio_self).trans (lintegral_exp_neg_Iio hc δ').le
        have i2 : ∫⁻ η in Ioo δ' ε, ENNReal.ofReal (Real.exp (-(c * (η - δ')))) ≤
            ENNReal.ofReal (1 / c) :=
          (lintegral_mono_set Ioo_subset_Ioi_self).trans (lintegral_exp_neg_Ioi hc δ').le
        have i3 : ∫⁻ s' in Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
            ENNReal.ofReal (F s') ≤ ENNReal.ofReal (4 / (m * r)) :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_inv_max_sq_le hr0 hm s)
        gcongr

/-- `n^{-1/2} · K₀ c⁻² · 4/(m r) = K₀ c⁻² 4/m · (log n)^{-1/2}` for `r = √(log n / n)`. -/
theorem inv_sqrt_mul_edgeFar_bound_eq {n : ℕ} (hlog : 0 < Real.log n)
    {K0 c m : ℝ} (hK0 : 0 ≤ K0) (hc : 0 < c) (hm : 0 < m) :
    (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal K0 * ENNReal.ofReal (1 / c) *
        ENNReal.ofReal (1 / c) * ENNReal.ofReal (4 / (m * √(Real.log n / n)))) =
      ENNReal.ofReal (K0 * (1 / c) * (1 / c) * 4 / m / √(Real.log n)) := by
  have hnR : (0 : ℝ) < n := by
    have := (Real.log_pos_iff (Nat.cast_nonneg n)).1 hlog
    linarith
  have hrn : √n * √(Real.log n / n) = √(Real.log n) := by
    rw [← Real.sqrt_mul hnR.le]; congr 1; field_simp
  rw [← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hnR), ← ENNReal.ofReal_mul hK0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (√n)⁻¹ * (K0 * (1 / c) * (1 / c) * (4 / (m * √(Real.log n / n)))) =
      K0 * (1 / c) * (1 / c) * 4 / (m * (√n * √(Real.log n / n))) := by
    field_simp
  rw [this, hrn]
  field_simp

/-- **Lemma 6.3** (p. 32–33, corrected: Lemma 1.4 in its corrected form and the threshold
`√(log n / n)`; NOTEBOOK N-07, N-10, N-18): `n^{-1/2} Ĩ_n(s) = O(1/√(log n))`, uniformly in `s`
and in `|δ'| ≤ D`. -/
theorem lemma63 (hS : EdgeGeometry Q S ν γ L) (hφ : IsBoundaryAngle φ γ L τ)
    (h14 : EdgeOffDiagonalBound Q S ν φ K) (E D : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s δ' : ℝ, |δ'| ≤ D →
      (ENNReal.ofReal √n)⁻¹ *
          edgeFar Q ν γ L K τ n (E * √(Real.log n)) δ' (√(Real.log n / n)) s ≤
        ENNReal.ofReal (C / √(Real.log n)) := by
  obtain ⟨a₀, a₁, ha₀, ha⟩ := hS.exists_qLap_bounds
  obtain ⟨m, Mτ, hm, hmM⟩ := hφ.exists_deriv_bounds
  have ha₁ : 0 < a₁ := ha₀.trans_le ((ha 0).1.trans (ha 0).2)
  set g₀ := m / (2 * √a₁)
  set G := Mτ / (2 * √a₀)
  have hg₀ : 0 < g₀ := by positivity
  have hg : ∀ s, g₀ ≤ deriv τ s / (2 * √(qLap Q (γ s))) ∧
      deriv τ s / (2 * √(qLap Q (γ s))) ≤ G := fun s => by
    have has := ha s
    have hpos : 0 < qLap Q (γ s) := ha₀.trans_le has.1
    have h1 : √a₀ ≤ √(qLap Q (γ s)) := Real.sqrt_le_sqrt has.1
    have h2 : √(qLap Q (γ s)) ≤ √a₁ := Real.sqrt_le_sqrt has.2
    exact ⟨div_le_div₀ (hφ.deriv_pos s).le (hmM s).1 (by positivity) (by linarith),
      div_le_div₀ (hm.le.trans ((hmM s).1.trans (hmM s).2)) (hmM s).2 (by positivity)
        (by linarith)⟩
  obtain ⟨C₃, c, hc, hdec⟩ := edgeDecay_sq_le (g₀ := g₀) (G := G) (D := |D|) hg₀
  obtain ⟨Cf, nf, hf⟩ := edgeIntegrand_le_far hS hφ h14 hm (fun s => (hmM s).1) (|E| + |D|)
  set K0 := max Cf 0 * max C₃ 0 with hK0
  refine ⟨K0 * (1 / c) * (1 / c) * 4 / m, max nf 3, fun n hn s δ' hδ' => ?_⟩
  have hnf : nf ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnR]
    have := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hsl : 1 ≤ √(Real.log n) := Real.one_le_sqrt.2 hlog1
  set r := √(Real.log n / n)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  set ε := E * √(Real.log n)
  have hDabs : |δ'| ≤ |D| := hδ'.trans (le_abs_self D)
  have hEs : -(|E| * √(Real.log n)) ≤ ε := by
    have := neg_abs_le E
    nlinarith [Real.sqrt_nonneg (Real.log n)]
  have hEs' : ε ≤ |E| * √(Real.log n) := mul_le_mul_of_nonneg_right (le_abs_self E)
    (Real.sqrt_nonneg _)
  have hDs : |D| ≤ |D| * √(Real.log n) := le_mul_of_one_le_right (abs_nonneg D) hsl
  have hD0 : 0 ≤ |D| * √(Real.log n) := by positivity
  have hδ1 : δ' ≤ |D| := (le_abs_self δ').trans hDabs
  have hδ2 : -|D| ≤ δ' := by linarith [neg_abs_le δ']
  have hξB : ∀ x : ℝ, -ε < x → x < δ' → |x| ≤ (|E| + |D|) * √(Real.log n) := fun x h1 h2 => by
    rw [abs_le]
    constructor <;> linarith
  have hηB : ∀ x : ℝ, δ' < x → x < ε → |x| ≤ (|E| + |D|) * √(Real.log n) := fun x h1 h2 => by
    rw [abs_le]
    constructor <;> linarith
  have hK0nn : 0 ≤ K0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  set F : ℝ → ℝ := fun s' => (max r (m * |s - s'|))⁻¹ ^ 2
  have hF0 : ∀ s', 0 ≤ F s' := fun s' => by positivity
  have hpt : ∀ ξ ∈ Ioo (-ε) δ', ∀ η ∈ Ioo δ' ε,
      ∀ s' ∈ Ioc (s - L / 2) (s + L / 2) \ angleNear τ s r,
      edgeIntegrand Q ν γ K n s ξ s' η ≤ ENNReal.ofReal K0 *
        ENNReal.ofReal (Real.exp (-(c * (δ' - ξ)))) *
          ENNReal.ofReal (Real.exp (-(c * (η - δ')))) * ENNReal.ofReal (F s') := by
    intro ξ hξ η hη s' hs'
    refine (hf n hnf s s' hs' ξ η (hξB ξ hξ.1 hξ.2) (hηB η hη.1 hη.2)).trans ?_
    have hd := hdec _ _ (hg s).1 (hg s).2 (hg s').1 (hg s').2 δ' hDabs ξ η hξ.2 hη.1
    have hCf : Cf ≤ max Cf 0 := le_max_left _ _
    have hC3 : C₃ ≤ max C₃ 0 := le_max_left _ _
    have h1 : Cf * F s' * edgeDecay (deriv τ s / (2 * √(qLap Q (γ s))))
        (deriv τ s' / (2 * √(qLap Q (γ s')))) ξ η ^ 2 ≤
        K0 * Real.exp (-(c * (δ' - ξ))) * Real.exp (-(c * (η - δ'))) * F s' := by
      calc _ ≤ max Cf 0 * F s' * edgeDecay (deriv τ s / (2 * √(qLap Q (γ s))))
            (deriv τ s' / (2 * √(qLap Q (γ s')))) ξ η ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf (hF0 s'))
              (sq_nonneg _)
        _ ≤ max Cf 0 * F s' * (C₃ * Real.exp (-(c * (δ' - ξ))) * Real.exp (-(c * (η - δ')))) :=
            mul_le_mul_of_nonneg_left hd (mul_nonneg (le_max_right _ _) (hF0 s'))
        _ ≤ max Cf 0 * F s' * (max C₃ 0 * Real.exp (-(c * (δ' - ξ))) *
              Real.exp (-(c * (η - δ')))) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_max_right _ _) (hF0 s'))
            gcongr
        _ = _ := by rw [hK0]; ring
    rw [← ENNReal.ofReal_mul hK0nn, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  have hlog : 0 < Real.log n := by linarith
  calc (ENNReal.ofReal √n)⁻¹ * edgeFar Q ν γ L K τ n ε δ' r s
      ≤ (ENNReal.ofReal √n)⁻¹ * (ENNReal.ofReal K0 * ENNReal.ofReal (1 / c) *
        ENNReal.ofReal (1 / c) * ENNReal.ofReal (4 / (m * r))) :=
        mul_le_mul_right (edgeFar_le_of_le hφ hr0 hm hc hpt) _
    _ = _ := inv_sqrt_mul_edgeFar_bound_eq hlog hK0nn hc hm

end CS
