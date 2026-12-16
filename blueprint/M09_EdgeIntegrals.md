# M09 — The edge integrals of Section 6 (`CountingStatistics/EdgeIntegrals.lean`)

**Paper pages.** p. 7 (`f(δ)`, `f(-∞) = 1`, `f(0) = ½`, `f(∞) = 0`), p. 31 (Lemma 6.2, (30), (31)),
p. 32 (proof of Lemma 6.2: the "Hence" display, the derivative in `t`), p. 33 (the constant in
the proof of Theorem 1.2). The blueprint calls the identity (31) "(32)"; in print it is (31)
(see Requests).

**Depends on.**
* M00 `Defs.lean`: `erfc`, `edgeProfile`.
* M08 `Erfc.lean` (all proved): `erfc_eq_exp_mul_integral`, `continuous_erfc`,
  `continuous_re_erfc`, `hasDerivAt_re_erfc`, `hasDerivAt_re_erfc_neg`, `re_erfc_nonneg`,
  `re_erfc_le_two`, `re_erfc_le_exp`, `re_erfc_mul_erfc_neg`, `re_erfc_mul_erfc_neg_nonneg`,
  `re_erfc_mul_erfc_neg_le`, `integrable_re_erfc_mul_erfc_neg`, `erfc_zero`,
  `tendsto_re_erfc_atTop`, `tendsto_re_erfc_atBot`, `integrable_exp_neg_mul_add_sq`,
  `integral_Ioi_exp_neg_mul_add_sq`, `integral_Iic_exp_neg_mul_add_sq`.
* Tau Ceti `TauCeti.Analysis.Fourier.LpSpace` (Plancherel on `L¹ ∩ L²`):
  `MeasureTheory.Integrable.integral_norm_fourier_sq_eq (hf : Integrable f) (hf₂ : MemLp f 2) :
  ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`, `MeasureTheory.Integrable.memLp_fourier_two`,
  `MeasureTheory.Integrable.continuous_fourier`. (Mathlib's `L²` Fourier transform is not
  identified with the Fourier integral on `L¹ ∩ L²`; Tau Ceti does this.)
* Mathlib: `Real.fourier_real_eq_integral_exp_smul` (`𝓕 f w = ∫ v, cexp (↑(-2π v w) * I) • f v`),
  `memLp_two_iff_integrable_sq_norm`, `Measure.integral_comp_div`, `Integrable.comp_div`,
  `tendsto_integral_filter_of_dominated_convergence`, `intervalIntegral_tendsto_integral`,
  `lintegral_lintegral_swap`, `ofReal_integral_eq_lintegral_ofReal`,
  `integral_eq_lintegral_of_nonneg_ae`, `hasFiniteIntegral_iff_ofReal`,
  `StronglyMeasurable.integral_prod_right'`,
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`,
  `integral_Ioi_of_hasDerivAt_of_tendsto`, `integral_comp_mul_left_Ioi`.

**Provides.** Pinned: `integral_exp_mul_norm_erfc_sq` ((31)), `lemma62`, `edgeProfile_zero`
(used by M11 `theorem12_printed_false`), `tendsto_edgeProfile_atBot`, `tendsto_edgeProfile_atTop`,
`edge_constant`. Also `integrable_exp_mul_norm_erfc_sq`, `edgeProfile_eq`,
`integral_Ioi_re_erfc_mul_erfc_neg` (closed form of `∫_a^∞ erfc(t) erfc(-t) dt`).

**Status.** Every declaration of `EdgeIntegrals.lean` is **proved** (no `sorry`; the file builds
without warnings; `#print axioms` of the pinned results shows only `propext`, `Classical.choice`,
`Quot.sound`). The proofs follow the plan below; helper lemmas added while proving:
`integrable_norm_sq_fourier_edgeH`, `stronglyMeasurable_edgeInner`, `eight_mul_edge_ab`,
`tendsto_exp_neg_sq_div_two_atTop`, `tendsto_exp_neg_sq_div_two_atBot`. Implementers have nothing
to do in this module; the text documents the Lean proofs for the referees.

## 1. Overview and differences with the paper

Notation: `E(t) = erfc(t) erfc(-t)` (in Lean `(erfc t * erfc (-t)).re`), `e(x) = (erfc x).re`.

1. **Identity (31)**, `∫_ℝ e^{-θ²}|erfc((s+iθ)/√2)|² dθ = 2√π erfc(s)`. The paper writes `|erfc|²` as
   a double integral, changes variables, and invokes "Fourier inversion" for
   `x ↦ H(x) erfc(x+ξ+η) e^{-x²}`, which has a jump at `0` (the outer `θ`-integral is then only
   conditionally convergent; the value `H(0) = ½` comes from inversion at the jump). We use instead
   `erfc ζ = (2/√π) e^{-ζ²} ∫_0^∞ e^{-2ζt - t²} dt` (M08), which for `ζ = (s+iθ)/√2` says
   `erfc ζ = (2/√π) e^{-ζ²}·𝓕h_s(θ/(√2π))` with `h_s(t) = 𝟙_{t>0} e^{-√2 s t - t²}` (Mathlib's
   normalisation `𝓕h(w) = ∫ e^{-2πi v w} h(v) dv`); since `|e^{-ζ²}|² = e^{θ²-s²}`,
   `e^{-θ²}|erfc ζ|² = (4/π) e^{-s²} |𝓕h_s(θ/(√2π))|²`, and then **Plancherel on
   `L¹ ∩ L²`** (Tau Ceti): `∫|𝓕h_s|² = ∫|h_s|² = e^{s²}(√π/(2√2)) erfc(s)`. The substitution
   `θ = √2π ξ` gives the factor `√2π`, and `(4/π)·√2π·(√π/(2√2)) = 2√π`. This also proves that the
   integrand is integrable (the paper uses this tacitly). NOTEBOOK candidate 2.
2. **Lemma 6.2.** The pinned statement allows any `ε_n → ∞` (not necessarily monotone) and the
   `θ`-range `[-c√(log n), c√(log n)]`, `c > 0`. The integrand is `≥ 0`, but the boxes need not
   increase with `n`, so we use **dominated convergence twice** (in `ξ`, then in `η`), the `θ`
   integral being handled by `0 ≤ Φ_T(s) ≤ Φ_∞(s) = 2√π erfc(s)` (from (31)). The estimate (30) is
   not needed (N-14; it is moreover not uniform, N-23). The value is computed by **Tonelli** from
   the identity
   `e^{-(ξ-η)²}·2√π erfc(ξ+η) = 8∫_{t>δ} e^{-2(ξ-δ+t)²} e^{-2(δ-η-t)²} dt` (valid for all real
   `δ, ξ, η`), which factorises after exchanging the order of integration:
   `∫_{η≤δ}∫_{ξ>δ}… = 8∫_{t>δ} (√π/(2√2))² erfc(√2t) erfc(-√2t) dt = (π/√2)∫_{√2δ}^∞ E`.
   This replaces the differentiation under the integral sign and the limit `t → ∞` on p. 32
   (the paper's derivative identity is correct; we checked it).
3. **`f(δ)`.** The closed form `∫_a^∞ E = -F(a) + √(2/π) erfc(√2a)`,
   `F(t) = tE(t) - e^{-t²}(erfc(-t) - erfc(t))/√π` (`F' = E - (4/π)e^{-2t²}`, `F(±∞) = 0`), gives
   `f(0) = ½`, `f(-∞) = 1`, `f(∞) = 0` at once (the paper quotes them from [1]). NOTEBOOK
   candidate 6.

All integrals of the pinned statements are Bochner integrals of nonnegative integrable functions,
so no junk values occur; interval integrals `∫ in a..b` are only rewritten as set integrals over
`Ioc a b` when `a ≤ b`, which holds **eventually** in `n` (`ε n ≥ max δ (-δ)`); `T n = c√(log n) ≥ 0`
for **all** `n` (also `n = 0, 1`, where `log n = 0`).

## 2. Identity (31)

Throughout, `h_s = edgeH s = (Ioi 0).indicator (t ↦ ↑(e^{-(√2 s t) - t²}))` and
`ζ = (s + θ I)/√2`. Useful facts: `√2 * √2 = 2` (`Real.mul_self_sqrt`), `(√2:ℂ)^2 = 2`
(`← Complex.ofReal_pow`, `Real.sq_sqrt`), `√2 ≠ 0`, `√π ≠ 0`.

### 2.1 `norm_sq_edgeH`
`‖h_s t‖² = 𝟙_{t>0} e^{s²} e^{-2(t + s/√2)²}`. Unfold `edgeH`, `by_cases ht : t ∈ Ioi 0`,
`Set.indicator_of_mem` / `Set.indicator_of_notMem` on both sides. For `t > 0`:
`‖↑(e^u)‖ = e^u` (`Complex.norm_real`, `Real.norm_of_nonneg`), `(e^u)² = e^{2u}`
(`sq`, `← Real.exp_add`), and
`2(-(√2 s t) - t²) = s² - 2(t + s/√2)²` (expand: `2(t + s/√2)² = 2t² + 2√2 s t + s²`, using
`(s/√2)² = s²/2`; in Lean: `rw [← Real.exp_add]; congr 1; field_simp; ring_nf; rw [Real.sq_sqrt]; ring`
or `nlinarith`-free `linear_combination (…) * h2` with `h2 : √2 ^ 2 = 2`). For `t ≤ 0`: `0 = 0`
(`norm_zero`, `zero_pow`).

### 2.2 `integrable_edgeH`, `integrable_norm_sq_edgeH`, `memLp_edgeH`
* `integrable_edgeH`: `edgeH s = (Ioi 0).indicator g` with `g t = ↑(e^{-(√2st) - t²})`.
  `g` is integrable on `ℝ`: `e^{-(√2st) - t²} = e^{s²/2} e^{-(t + s/√2)²}` (same algebra as 2.1),
  so `g = fun t ↦ ↑(e^{s²/2} * e^{-1*(t + s/√2)²})` and
  `((integrable_exp_neg_mul_sq one_pos).comp_add_right (s/√2)).const_mul (e^{s²/2})` then
  `.ofReal` (`Integrable.ofReal`). Finally `Integrable.indicator _ measurableSet_Ioi`.
* `integrable_norm_sq_edgeH`: rewrite with `norm_sq_edgeH` (`funext`), then
  `((integrable_exp_neg_mul_add_sq two_pos (s/√2)).const_mul (e^{s²})).indicator measurableSet_Ioi`
  (M08 `integrable_exp_neg_mul_add_sq : Integrable (fun x => e^{-c(x+b)²})`).
* `memLp_edgeH`: `(memLp_two_iff_integrable_sq_norm (integrable_edgeH s).aestronglyMeasurable).2
  (integrable_norm_sq_edgeH s)`.

### 2.3 `integral_norm_sq_edgeH`
`∫ ‖h_s‖² = ∫_{t>0} e^{s²} e^{-2(t+s/√2)²}` (`norm_sq_edgeH`, `integral_indicator measurableSet_Ioi`)
`= e^{s²} (√π/(2√2)) e(√2(0 + s/√2))` (`integral_const_mul`, M08 `integral_Ioi_exp_neg_mul_add_sq`
with `c = 2`, `a = 0`, `b = s/√2`) and `√2 (0 + s/√2) = s` (`field_simp`). The result has
`erfc ↑(√2 * (0 + s/√2))`; rewrite the real argument to `s` before casting
(`congr` on the argument, or `show (√2 * (0 + s / √2)) = s` then `rw`).

### 2.4 `fourier_edgeH`
`𝓕 h_s (θ/(√2π)) = ∫_{t>0} e^{-(2ζt) - t²} dt`.
1. `Real.fourier_real_eq_integral_exp_smul`:
   `𝓕 h_s w = ∫ v, cexp (↑(-2π v w) * I) • h_s v`.
2. The integrand is `(Ioi 0).indicator (v ↦ cexp(↑(-2π v w) I) • g v) v` (`Set.indicator_smul_apply`
   or `by_cases` + `smul_zero`), then `integral_indicator measurableSet_Ioi`.
3. On `Ioi 0` (`setIntegral_congr_fun measurableSet_Ioi`, or for all `v` with `integral_congr_ae`):
   `cexp(↑(-2π v (θ/(√2π))) I) * ↑(e^{-(√2 s v) - v²}) = cexp(-(2ζv) - v²)`:
   `Complex.ofReal_exp`, `← Complex.exp_add`, `congr 1`, `push_cast`. Exponent check:
   `-2π v θ/(√2π) = -(2/√2) θ v = -√2 θ v` and `-(2ζ v) = -(2/√2)(s + θI) v = -√2 s v - √2 θ v I`.
   In Lean, with `h2 : ((√2:ℝ):ℂ)^2 = 2`, `hπ : (π:ℂ) ≠ 0`, `h0 : ((√2:ℝ):ℂ) ≠ 0`:
   `field_simp` then `linear_combination (k) * h2` for the appropriate polynomial `k`
   (or `ring_nf` then `rw [h2]`, `ring`).

### 2.5 `exp_mul_norm_erfc_sq_eq`
`e^{-θ²}‖erfc ζ‖² = (4/π) e^{-s²} ‖𝓕 h_s(θ/(√2π))‖²`.
1. M08 `erfc_eq_exp_mul_integral ζ` and 2.4: `erfc ζ = ↑(2/√π) * cexp(-ζ²) * 𝓕 h_s (θ/(√2π))`.
2. `norm_mul`, `mul_pow`: `‖erfc ζ‖² = (2/√π)² ‖cexp(-ζ²)‖² ‖𝓕…‖²`; `(2/√π)² = 4/π`
   (`div_pow`, `Real.sq_sqrt Real.pi_pos.le`).
3. `‖cexp(-ζ²)‖ = e^{Re(-ζ²)}` (`Complex.norm_exp`) and `Re(-ζ²) = (θ² - s²)/2`: write
   `ζ = ↑(s/√2) + ↑(θ/√2) * I` (`push_cast; ring`), then `Re((a + bI)²) = a² - b²`
   (`simp [sq, Complex.mul_re]`), `(s/√2)² = s²/2` (`div_pow`, `Real.sq_sqrt`). So
   `‖cexp(-ζ²)‖² = e^{θ² - s²}` (`sq` + `← Real.exp_add`).
4. `e^{-θ²} e^{θ²-s²} = e^{-s²}` (`← Real.exp_add`, `ring_nf`); `ring`.

### 2.6 `integrable_exp_mul_norm_erfc_sq`
Rewrite with 2.5 (`funext`, `exp_mul_norm_erfc_sq_eq`). Let
`hP := (integrable_edgeH s).memLp_fourier_two (memLp_edgeH s)` (Tau Ceti) and
`hI : Integrable (fun ξ ↦ ‖𝓕 (edgeH s) ξ‖ ^ 2) :=
(memLp_two_iff_integrable_sq_norm (integrable_edgeH s).continuous_fourier.aestronglyMeasurable).1 hP`.
Then `(hI.comp_div (by positivity : √2 * π ≠ 0)).const_mul (4/π * e^{-s²})` (`Integrable.comp_div`
gives `fun θ ↦ ‖𝓕 h (θ / (√2π))‖²`).

### 2.7 `integral_exp_mul_norm_erfc_sq` (pinned, (31))
`∫ e^{-θ²}‖erfc ζ‖² = ∫ (4/π)e^{-s²} ‖𝓕h(θ/(√2π))‖²` (`integral_congr_ae`/`simp_rw` with 2.5)
`= (4/π)e^{-s²} · |√2π| · ∫‖𝓕h‖²` (`integral_const_mul`,
`Measure.integral_comp_div (fun ξ ↦ ‖𝓕 (edgeH s) ξ‖ ^ 2) (√2 * π)`, `smul_eq_mul`,
`abs_of_pos`) `= (4/π)e^{-s²}·√2π·∫‖h_s‖²`
(`(integrable_edgeH s).integral_norm_fourier_sq_eq (memLp_edgeH s)`)
`= (4/π)e^{-s²}·√2π·e^{s²}(√π/(2√2)) e(s)` (2.3) `= 2√π e(s)`: `e^{-s²} e^{s²} = 1`
(`← Real.exp_add`, `neg_add_cancel`, `Real.exp_zero`), `field_simp`, `ring`.

## 3. Lemma 6.2

Notation: `Φ_T(s) = edgePhi T s = ∫_{-T}^{T} e^{-θ²}|erfc((s+iθ)/√2)|² dθ`;
`g_η(ξ) = e^{-(ξ-η)²}·2√π e(ξ+η)` (the integrand of `edgeInner`, with `e(ξ+η) = (erfc ↑(ξ+η)).re`);
`H_δ(η) = edgeInner δ η = ∫_{ξ>δ} g_η(ξ) dξ`; for a sequence `T`, `ε`:
`H_n(η) = ∫_{δ}^{ε n} e^{-(ξ-η)²} Φ_{T n}(ξ+η) dξ`.

Elementary facts (short proofs in the file): `continuous_edgePhi`, `edgePhi_nonneg (hT : 0 ≤ T)`, `edgePhi_le (hT : 0 ≤ T)`
(`Φ_T ≤ 2√π e`, via `setIntegral_le_integral` and (31)), `tendsto_edgePhi` (via
`intervalIntegral_tendsto_integral` and (31)), `intervalIntegral_lemma62_theta`
(`∫_{-T}^{T} e^{-(ξ-η)²-θ²}|erfc((ξ+η+θI)/√2)|² = e^{-(ξ-η)²} Φ_T(ξ+η)`),
`integrable_edgeInner_integrand` (`g_η ≤ 4√π e^{-(ξ-η)²}`), `integral_Ioi_exp_xi`,
`integral_Iic_exp_eta`.

### 3.1 `edgeInner_nonneg`
`setIntegral_nonneg measurableSet_Ioi`, pointwise `mul_nonneg (Real.exp_pos _).le
(mul_nonneg (by positivity) (re_erfc_nonneg _))`.

### 3.2 `intervalIntegral_le_edgeInner (hδb : δ ≤ b) (hT : 0 ≤ T) (η)`
Let `k ξ = e^{-(ξ-η)²} Φ_T(ξ+η)`; `k` is continuous (`continuous_edgePhi`), `0 ≤ k ≤ g_η`
(`edgePhi_nonneg hT`, `edgePhi_le hT`, `mul_le_mul_of_nonneg_left`).
* `0 ≤ ∫_δ^b k`: `intervalIntegral.integral_nonneg hδb`.
* `∫_δ^b k = ∫_{Ioc δ b} k` (`intervalIntegral.integral_of_le hδb`)
  `≤ ∫_{Ioc δ b} g_η` (`setIntegral_mono_on measurableSet_Ioc`; integrability on `Ioc δ b`:
  `k`: `(hk.integrableOn_Icc).mono_set Ioc_subset_Icc_self` (`Continuous.integrableOn_Icc`);
  `g_η`: `(integrable_edgeInner_integrand η).integrableOn`)
  `≤ ∫_{Ioi δ} g_η = H_δ(η)` (`setIntegral_mono_set` with `IntegrableOn g_η (Ioi δ)`,
  `0 ≤ᵐ[volume.restrict (Ioi δ)] g_η`, and `Eventually.of_forall Ioc_subset_Ioi_self`
  as the a.e. inclusion).

### 3.3 `tendsto_lemma62_xi (δ η) (hT) (hε)`
Dominated convergence on `ℝ` (`tendsto_integral_filter_of_dominated_convergence`, filter `atTop`
on `ℕ`):
* `F n ξ = (Ioc δ (ε n)).indicator (fun ξ ↦ e^{-(ξ-η)²} Φ_{T n}(ξ+η)) ξ`,
  `f ξ = (Ioi δ).indicator g_η ξ`, `bound ξ = 4√π e^{-(ξ-η)²}`
  (integrable: `((integrable_exp_neg_mul_sq one_pos).comp_sub_right η).const_mul _`, after
  `neg_mul, one_mul`).
* Rewriting: eventually (`hε.eventually_ge_atTop δ`), `∫_δ^{ε n} … = ∫ F n`
  (`intervalIntegral.integral_of_le`, `← integral_indicator measurableSet_Ioc`); and
  `H_δ(η) = ∫ f` (`integral_indicator measurableSet_Ioi`). Use `Tendsto.congr'` with the
  `EventuallyEq`.
* Measurability: `(Continuous.aestronglyMeasurable _).indicator measurableSet_Ioc` (continuity
  from `continuous_edgePhi`).
* Bound, for `n` with `0 ≤ T n` (`hT.eventually_ge_atTop 0`): `‖F n ξ‖ ≤ ‖k_n ξ‖`
  (`norm_indicator_le_norm_self`) `= k_n ξ ≤ e^{-(ξ-η)²}·2√π e(ξ+η) ≤ 4√π e^{-(ξ-η)²}`
  (`edgePhi_nonneg`, `edgePhi_le`, `re_erfc_le_two`).
* Pointwise limit, for every `ξ`: if `ξ ≤ δ`, both `F n ξ` and `f ξ` are `0`
  (`Set.indicator_of_notMem`, `not_lt.2`), `tendsto_const_nhds`. If `δ < ξ`: eventually
  `ξ ≤ ε n` (`hε.eventually_ge_atTop ξ`), so `F n ξ = e^{-(ξ-η)²} Φ_{T n}(ξ+η)` eventually, which
  tends to `e^{-(ξ-η)²}·2√π e(ξ+η) = f ξ` (`(tendsto_edgePhi hT (ξ+η)).const_mul _`,
  `Tendsto.congr'`).

### 3.4 `exp_mul_erfc_eq_integral (δ ξ η)` (the Tonelli identity)
`g_η(ξ) = ∫_{t>δ} 8 (e^{-2(ξ-δ+t)²} e^{-2(δ-η-t)²}) dt`.
1. Pointwise, for every `t`: `-2(ξ-δ+t)² - 2(δ-η-t)² = -(ξ-η)² - 4(t + ((ξ+η)/2 - δ))²`
   (with `p = ξ - δ`, `q = δ - η`: both sides equal `-2p² - 2q² - 4t² - 4pt + 4qt`; `ring`). So
   the integrand is `8 e^{-(ξ-η)²} · e^{-4(t + b)²}`, `b = (ξ+η)/2 - δ` (`← Real.exp_add`).
2. `integral_const_mul`; M08 `integral_Ioi_exp_neg_mul_add_sq (c := 4) (by norm_num) δ b`:
   `∫_{t>δ} e^{-4(t+b)²} = (√π/(2√4)) e(√4 (δ + b))`; `√4 = 2`
   (`Real.sqrt_eq_iff_mul_self_eq` or `show (4:ℝ) = 2^2; Real.sqrt_sq`), `2(δ + b) = ξ + η`.
3. `8 e^{-(ξ-η)²} (√π/4) e(ξ+η) = e^{-(ξ-η)²}·2√π e(ξ+η)`: `ring`.

### 3.5 `lintegral_triple_edge (δ)` (Tonelli)
Notation: `A ξ t = e^{-2(ξ-δ+t)²}`, `B η t = e^{-2(δ-η-t)²}`,
`a t = (√π/(2√2)) e(√2t)`, `b t = (√π/(2√2)) e(-(√2t))`; all functions below are continuous on
`ℝ²` (or `ℝ`), hence measurable: for `lintegral_lintegral_swap` use
`(ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).aemeasurable`
(for `a`, `b`: `continuous_re_erfc.comp (by fun_prop)`). The measures are
`volume.restrict (Ioi δ)` and `volume.restrict (Iic δ)` (s-finite).
1. For each `η`: `∫⁻_{ξ>δ}∫⁻_{t>δ} ofReal(8(A B)) = ∫⁻_{t>δ}∫⁻_{ξ>δ} ofReal(8(A B))`
   (`lintegral_congr` + `lintegral_lintegral_swap`).
2. For each `η, t`: `∫⁻_{ξ>δ} ofReal(8(A ξ t · B η t)) = ofReal(8 B η t) * ofReal(a t)`:
   `8(A B) = (8 B) A` (`ring`), `ENNReal.ofReal_mul (by positivity)`, `lintegral_const_mul'`
   (`ENNReal.ofReal_ne_top`), and
   `∫⁻_{ξ>δ} ofReal(A ξ t) = ofReal(∫_{ξ>δ} A ξ t) = ofReal(a t)`
   (`← ofReal_integral_eq_lintegral_ofReal` with
   `IntegrableOn (fun ξ ↦ A ξ t) (Ioi δ)`: `A ξ t = e^{-2(ξ + (t-δ))²}`,
   `(integrable_exp_neg_mul_add_sq two_pos (t - δ)).integrableOn` after `ring_nf`; nonneg;
   then `integral_Ioi_exp_xi`).
3. `∫⁻_{η≤δ}∫⁻_{t>δ} ofReal(8 B η t) ofReal(a t) = ∫⁻_{t>δ}∫⁻_{η≤δ} …`
   (`lintegral_lintegral_swap`).
4. For each `t`: `∫⁻_{η≤δ} ofReal(8 B η t)·ofReal(a t) = ofReal(8 (a t · b t))`: pull out
   `ofReal(a t)` and `ofReal 8` (`lintegral_mul_const'`, `ENNReal.ofReal_mul`), and
   `∫⁻_{η≤δ} ofReal(B η t) = ofReal(b t)` (as in 2, with `B η t = e^{-2(η + (t-δ))²}`,
   `integral_Iic_exp_eta`). Recombine with `ENNReal.ofReal_mul` and `ring_nf` inside `ofReal`
   (`congr 1`).
The right side of the statement is exactly `∫⁻_{t>δ} ofReal(8 (a t * b t))`.

### 3.6 `integral_Ioi_erfc_sqrt_two (δ)`
Pointwise `8 (a t · b t) = π E(√2 t)`: `(√π/(2√2))² = π/8` (`div_pow`, `mul_pow`,
`Real.sq_sqrt`), and `e(√2t)·e(-(√2t)) = (erfc ↑(√2t) * erfc (-↑(√2t))).re` (M08
`re_erfc_mul_erfc_neg (√2 * t)`, `Complex.ofReal_neg`). Then
`integral_comp_mul_left_Ioi (fun u ↦ π * (erfc u * erfc (-u)).re) δ (by positivity : 0 < √2)`:
`∫_{t>δ} π E(√2t) = (√2)⁻¹ • ∫_{u>√2δ} π E(u)`; `integral_const_mul`, `smul_eq_mul`, `ring`.
(Mind the casts: the integrand of `integral_comp_mul_left_Ioi` is `g (√2 * t)` with
`g u = π * (erfc ↑u * erfc (-↑u)).re`, i.e. `erfc ↑(√2 * t)`; push the casts accordingly.)

### 3.7 `lintegral_edgeInner (δ)`
1. For every `η`: `ofReal(H_δ(η)) = ∫⁻_{ξ>δ} ofReal(g_η ξ)` (`ofReal_integral_eq_lintegral_ofReal`,
   `(integrable_edgeInner_integrand η).integrableOn`, nonneg as in 3.1).
2. For every `η, ξ`: `ofReal(g_η ξ) = ∫⁻_{t>δ} ofReal(8(A ξ t · B η t))` (3.4 and
   `ofReal_integral_eq_lintegral_ofReal` with `IntegrableOn (t ↦ 8(A ξ t · B η t)) (Ioi δ)`:
   `Integrable.mono'` with bound `8·e^{-2(t + (ξ-δ))²}` (since `B ≤ 1`: `Real.exp_le_one_iff`),
   measurability by continuity).
3. `lintegral_congr` twice, then 3.5, then
   `∫⁻_{t>δ} ofReal(8 a b) = ofReal(∫_{t>δ} 8 a b)` (`← ofReal_integral_eq_lintegral_ofReal`;
   integrability on `Ioi δ`: by 3.6's pointwise identity it is `π E(√2 t)`, integrable by
   `(integrable_re_erfc_mul_erfc_neg.comp_mul_left' (√2 ≠ 0)).const_mul π` (or `Integrable.mono'`
   against `2π e^{-2t²}` using `re_erfc_mul_erfc_neg_le`)), and 3.6.

### 3.8 `integrableOn_edgeInner (δ)`, `integral_edgeInner (δ)`
* Measurability: `H_δ = fun η ↦ ∫ ξ, G (η, ξ) ∂(volume.restrict (Ioi δ))` with
  `G p = e^{-(p.2-p.1)²}·2√π e(p.2 + p.1)` continuous on `ℝ × ℝ` (`continuous_re_erfc.comp`), so
  `(StronglyMeasurable.integral_prod_right' (Continuous.stronglyMeasurable hG)).aestronglyMeasurable`.
* `integrableOn_edgeInner`: `⟨measurability, (hasFiniteIntegral_iff_ofReal (ae nonneg)).2 _⟩`,
  where `∫⁻_{η≤δ} ofReal(H_δ η) = ofReal(…) < ∞` by 3.7 (`ENNReal.ofReal_lt_top`).
* `integral_edgeInner`: `integral_eq_lintegral_of_nonneg_ae` (nonneg by 3.1, measurability as
  above), 3.7, `ENNReal.toReal_ofReal` (the value `(π/√2)∫_{u>√2δ} E ≥ 0`:
  `setIntegral_nonneg` with `re_erfc_mul_erfc_neg_nonneg`).

### 3.9 `tendsto_lemma62_eta (δ) (hT) (hε)`
Dominated convergence in `η` (as in 3.3):
* `G n η = (Ioc (-ε n) δ).indicator H_n η`; limit `(Iic δ).indicator H_δ η`;
  `bound = (Iic δ).indicator H_δ`, integrable: `(integrableOn_edgeInner δ).integrable_indicator
  measurableSet_Iic`.
* Rewriting: eventually `-ε n ≤ δ` (`hε.eventually_ge_atTop (-δ)`), so
  `∫_{-ε n}^{δ} H_n = ∫ G n` (`intervalIntegral.integral_of_le`, `integral_indicator`), and
  `∫_{Iic δ} H_δ = ∫ (Iic δ).indicator H_δ`.
* Measurability: `H_n` is continuous in `η`:
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` applied to
  `(η, ξ) ↦ e^{-(ξ-η)²} Φ_{T n}(ξ+η)` (continuous by `continuous_edgePhi`), then `.indicator`.
* Bound, for `n` with `δ ≤ ε n`, `-ε n ≤ δ`, `0 ≤ T n` (all eventual): if `η ∈ Ioc (-ε n) δ` then
  `η ∈ Iic δ` and `‖H_n η‖ = H_n η ≤ H_δ η` (3.2 with `b = ε n`; `Real.norm_of_nonneg`); otherwise
  `‖G n η‖ = 0 ≤ bound η` (`Set.indicator_nonneg`, 3.1).
* Pointwise: if `η ≤ δ`: eventually `-ε n < η` (`hε.eventually_gt_atTop (-η)`), so `G n η = H_n η`
  eventually, and `H_n η → H_δ η` by 3.3; the limit function at `η` is `H_δ η`
  (`Set.indicator_of_mem`). If `η > δ`: both are `0`.

### 3.10 `lemma62` (pinned)
Let `T n = c * √(Real.log n)`. Then `hT : Tendsto T atTop atTop :=
(Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hc`
(`Tendsto.const_mul_atTop`). For every `n`, rewrite the innermost integral with
`intervalIntegral_lemma62_theta (T n) ξ η` (`simp_rw` matches syntactically: the pinned bounds are
`-(c * √(Real.log ↑n))..(c * √(Real.log ↑n))`), so the sequence equals
`fun n ↦ ∫ η in -ε n..δ, ∫ ξ in δ..ε n, e^{-(ξ-η)²} Φ_{T n}(ξ+η)`; apply
`tendsto_lemma62_eta δ hT hε` and rewrite the limit with `integral_edgeInner δ`.
Every hypothesis is used: `hc` for `hT` (for `c ≤ 0` the statement is false: the `θ`-interval is
reversed or empty), `hε` for the domination/limits.

## 4. The function `f(δ)` (p. 7)

`F = edgeAntideriv`, `F(t) = t E(t) - e^{-t²}(e(-t) - e(t))/√π`.

### 4.1 `hasDerivAt_edgeAntideriv (t)`
`F' = E - (4/π) e^{-2t²}`. First rewrite `E t = e(t)·e(-t)` inside `F`
(`funext`, M08 `re_erfc_mul_erfc_neg`). Derivatives (M08): `e' = -(2/√π)e^{-t²}`
(`hasDerivAt_re_erfc`), `(t ↦ e(-t))' = (2/√π)e^{-t²}` (`hasDerivAt_re_erfc_neg`),
`(e^{-t²})' = -2t e^{-t²}` (`((hasDerivAt_id t).fun_pow 2).neg.exp` or `Real.hasDerivAt_exp`
composed). Build with `HasDerivAt.mul`, `.sub`, `.div_const`:
* `d/dt[t e(t) e(-t)] = e(t)e(-t) + t[-(2/√π)e^{-t²} e(-t) + e(t)(2/√π)e^{-t²}]`,
* `d/dt[e^{-t²}(e(-t) - e(t))/√π] = [-2t e^{-t²}(e(-t)-e(t)) + e^{-t²}·(4/√π) e^{-t²}]/√π`.
The difference is `e(t)e(-t) - (4/π)e^{-2t²}`: the `t`-terms cancel; use
`e^{-t²}e^{-t²} = e^{-2t²}` (`← Real.exp_add`, `ring_nf`) and `√π·√π = π`
(`Real.mul_self_sqrt Real.pi_pos.le`). Conclude with `HasDerivAt.congr_deriv` (or `convert … using 1`)
and `field_simp; ring`.

### 4.2 `abs_edgeAntideriv_le (t)` and the limits
`|F t| ≤ |t| E(t) + e^{-t²}|e(-t) - e(t)|/√π ≤ 2|t|e^{-t²} + 2e^{-t²} ≤ 2e^{-t²/2} + 2e^{-t²/2}`:
`abs_sub`, `abs_mul`; `0 ≤ E ≤ 2e^{-t²}` (M08); `|e(-t) - e(t)| ≤ 2` (`abs_sub_le_iff`, both in
`[0, 2]`); `1 ≤ √π` (`Real.one_le_sqrt.2`, `1 ≤ π` from `Real.pi_gt_three`), so dividing by `√π`
does not increase; `|t|e^{-t²} ≤ e^{-t²/2}` (`abs_mul_exp_neg_sq_le`, proved);
`e^{-t²} ≤ e^{-t²/2}` (`Real.exp_le_exp`, `t² ≥ 0`).
`tendsto_edgeAntideriv_atTop`/`atBot`: `squeeze_zero_norm (fun t ↦ …abs_edgeAntideriv_le t) h`
with `h : Tendsto (fun t ↦ 4 e^{-t²/2}) l (𝓝 0)`: `t²/2 → ∞` along `atTop`
(`(tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos`) and along `atBot` (compose with
`tendsto_neg_atBot_atTop` and `neg_sq`, as in M08 `lemma14_integral_not_isBigO`), then
`Real.tendsto_exp_neg_atTop_nhds_zero.comp`, `.const_mul 4`, `mul_zero`; rewrite
`-t²/2 = -(t²/2)` (`neg_div`).

### 4.3 `integral_Ioi_re_erfc_mul_erfc_neg (a)`
`∫_{t>a} E = -F(a) + (√2/√π) e(√2a)`.
1. `integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := fun t ↦ E t - 4/π e^{-2t²})`:
   continuity `(hasDerivAt_edgeAntideriv a).continuousAt.continuousWithinAt`; derivative 4.1;
   integrability `(integrable_re_erfc_mul_erfc_neg.sub
   ((integrable_exp_neg_mul_sq two_pos).const_mul (4/π))).integrableOn`; limit 4.2. Result:
   `∫_{t>a} (E t - (4/π)e^{-2t²}) = 0 - F a`.
2. `integral_sub` (both integrable on `Ioi a`), `integral_const_mul`:
   `∫_{t>a} E = -F a + (4/π)∫_{t>a} e^{-2t²}`.
3. `∫_{t>a} e^{-2t²} = (√π/(2√2)) e(√2(a + 0))` (M08 `integral_Ioi_exp_neg_mul_add_sq two_pos a 0`
   after `add_zero` inside), and `(4/π)(√π/(2√2)) = √2/√π`
   (`field_simp`; `√π² = π`, `√2² = 2`). Cast: the statement has `erfc (↑√2 * ↑a)`; rewrite
   `↑(√2 * (a + 0)) = ↑√2 * ↑a` (`add_zero`, `Complex.ofReal_mul`).

### 4.4 `edgeProfile_eq`, `edgeProfile_zero`, `edge_constant`
`edgeProfile_eq`: `integral_div`, 4.3, `ring`. `edgeProfile_zero`: `F 0 = 0` (`simp`),
`erfc 0 = 1`, `√(2π) = √2√π`, `(√(2π)/4)(√2/√π) = ½`. `edge_constant`: `integral_div`,
`Real.sqrt_mul`, `field_simp`, `Real.sq_sqrt`, `ring`
(`(1/π²)(1/4)(π/√2) I = √2√π (I/4)/(2π√π)`, i.e. `1/(4√2π) = √2/(8π)`).

### 4.5 `tendsto_edgeProfile_atBot`, `tendsto_edgeProfile_atTop`
Rewrite with `edgeProfile_eq` (`funext`). `e(√2δ)`: `(erfc (↑√2 * ↑δ)).re = (erfc ↑(√2 * δ)).re`
(`Complex.ofReal_mul`), and `√2δ → -∞` resp. `+∞` (`Filter.Tendsto.const_mul_atBot`/
`Filter.Tendsto.const_mul_atTop` applied to `tendsto_id` with `0 < √2`), so by M08 `tendsto_re_erfc_atBot`/`atTop` it tends to
`2` resp. `0`. With `tendsto_edgeAntideriv_atBot`/`atTop`:
`f(δ) → (√(2π)/4)(-0 + (√2/√π)·2) = 1` resp. `(√(2π)/4)(-0 + (√2/√π)·0) = 0`
(`Tendsto.const_mul`, `.add`, `.neg`, `.const_mul`; identify the limit with `convert … using 2`
and the algebra of 4.4).

## 5. Lean statements

Generated from `CountingStatistics/EdgeIntegrals.lean` (statements and docstrings, proofs
omitted; definitions with their bodies).

```lean
/-- The one-sided Gaussian `h_s(t) = 𝟙_{t>0} e^{-√2 s t - t²}`, whose Fourier transform at
`θ/(√2π)` is `(√π/2) e^{ζ²} erfc ζ`, `ζ = (s+iθ)/√2` (`fourier_edgeH`). -/
noncomputable def edgeH (s : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun t => ((Real.exp (-(√2 * s * t) - t ^ 2) : ℝ) : ℂ)

/-- `|h_s(t)|² = 𝟙_{t>0} e^{s²} e^{-2(t + s/√2)²}`. -/
theorem norm_sq_edgeH (s t : ℝ) :
    ‖edgeH s t‖ ^ 2 =
      (Ioi (0 : ℝ)).indicator (fun t => Real.exp (s ^ 2) * Real.exp (-2 * (t + s / √2) ^ 2)) t

/-- `h_s` is integrable. -/
theorem integrable_edgeH (s : ℝ) : Integrable (edgeH s)

/-- `|h_s|²` is integrable. -/
theorem integrable_norm_sq_edgeH (s : ℝ) : Integrable (fun t => ‖edgeH s t‖ ^ 2)

/-- `h_s ∈ L²`. -/
theorem memLp_edgeH (s : ℝ) : MemLp (edgeH s) 2

/-- `∫ |h_s|² = e^{s²} (√π/(2√2)) erfc(s)`. -/
theorem integral_norm_sq_edgeH (s : ℝ) :
    ∫ t : ℝ, ‖edgeH s t‖ ^ 2 = Real.exp (s ^ 2) * (√π / (2 * √2)) * (erfc s).re

/-- `𝓕 h_s (θ/(√2π)) = ∫_0^∞ e^{-2ζt - t²} dt` with `ζ = (s+iθ)/√2`. -/
theorem fourier_edgeH (s θ : ℝ) :
    𝓕 (edgeH s) (θ / (√2 * π)) =
      ∫ t in Ioi (0 : ℝ), cexp (-(2 * ((s + θ * I) / √2) * t) - t ^ 2)

/-- `e^{-θ²} |erfc((s+iθ)/√2)|² = (4/π) e^{-s²} |𝓕 h_s(θ/(√2π))|²`. -/
theorem exp_mul_norm_erfc_sq_eq (s θ : ℝ) :
    Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2 =
      4 / π * Real.exp (-s ^ 2) * ‖𝓕 (edgeH s) (θ / (√2 * π))‖ ^ 2

/-- `|𝓕 h_s|²` is integrable (Plancherel on `L¹ ∩ L²`, Tau Ceti). -/
theorem integrable_norm_sq_fourier_edgeH (s : ℝ) :
    Integrable (fun ξ : ℝ => ‖𝓕 (edgeH s) ξ‖ ^ 2)

/-- `θ ↦ e^{-θ²} |erfc((s+iθ)/√2)|²` is integrable on `ℝ`. -/
theorem integrable_exp_mul_norm_erfc_sq (s : ℝ) :
    Integrable (fun θ : ℝ => Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2)

/-- Identity (31) of the paper (p. 31):
`∫_ℝ e^{-θ²} |erfc((s+iθ)/√2)|² dθ = 2√π erfc(s)`.  Proved with Plancherel's identity for the
one-sided Gaussian `edgeH s` instead of the paper's Fourier inversion at a jump. -/
theorem integral_exp_mul_norm_erfc_sq (s : ℝ) :
    ∫ θ : ℝ, Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2 = 2 * √π * (erfc s).re

/-- The truncated `θ`-integral `Φ_T(s) = ∫_{-T}^{T} e^{-θ²} |erfc((s+iθ)/√2)|² dθ`. -/
noncomputable def edgePhi (T s : ℝ) : ℝ :=
  ∫ θ in -T..T, Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2

/-- `Φ_T` is continuous. -/
theorem continuous_edgePhi (T : ℝ) : Continuous (edgePhi T)

/-- `Φ_T(s) ≥ 0` for `T ≥ 0`. -/
theorem edgePhi_nonneg {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : 0 ≤ edgePhi T s

/-- `Φ_T(s) ≤ 2√π erfc(s)` for `T ≥ 0`. -/
theorem edgePhi_le {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : edgePhi T s ≤ 2 * √π * (erfc s).re

/-- `Φ_{T_n}(s) → 2√π erfc(s)` when `T_n → ∞`. -/
theorem tendsto_edgePhi {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (s : ℝ) :
    Tendsto (fun n => edgePhi (T n) s) atTop (𝓝 (2 * √π * (erfc s).re))

/-- The innermost integral of Lemma 6.2 in terms of `Φ_T`. -/
theorem intervalIntegral_lemma62_theta (T ξ η : ℝ) :
    ∫ θ in -T..T, Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2 =
      Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η)

/-- The limit of the two inner integrals of Lemma 6.2:
`H_δ(η) = ∫_{ξ>δ} e^{-(ξ-η)²} 2√π erfc(ξ+η) dξ`. -/
noncomputable def edgeInner (δ η : ℝ) : ℝ :=
  ∫ ξ in Ioi δ, Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re)

/-- The integrand of `H_δ(η)` is integrable on `ℝ` (it is at most `4√π e^{-(ξ-η)²}`). -/
theorem integrable_edgeInner_integrand (η : ℝ) :
    Integrable (fun ξ : ℝ => Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re))

/-- `H_δ(η) ≥ 0`. -/
theorem edgeInner_nonneg (δ η : ℝ) : 0 ≤ edgeInner δ η

/-- `H_δ` is strongly measurable (a parametric integral of a continuous function). -/
theorem stronglyMeasurable_edgeInner (δ : ℝ) : StronglyMeasurable (edgeInner δ)

/-- For `δ ≤ b` and `T ≥ 0`: `0 ≤ ∫_δ^b e^{-(ξ-η)²} Φ_T(ξ+η) dξ ≤ H_δ(η)`. -/
theorem intervalIntegral_le_edgeInner {δ b T : ℝ} (hδb : δ ≤ b) (hT : 0 ≤ T) (η : ℝ) :
    0 ≤ ∫ ξ in δ..b, Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η) ∧
      ∫ ξ in δ..b, Real.exp (-(ξ - η) ^ 2) * edgePhi T (ξ + η) ≤ edgeInner δ η

/-- The `ξ`-limit (dominated convergence; `ε_n`, `T_n` need not be monotone). -/
theorem tendsto_lemma62_xi (δ η : ℝ) {T ε : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n => ∫ ξ in δ..ε n, Real.exp (-(ξ - η) ^ 2) * edgePhi (T n) (ξ + η)) atTop
      (𝓝 (edgeInner δ η))

/-- The key identity for Tonelli: for all real `δ, ξ, η`,
`e^{-(ξ-η)²} 2√π erfc(ξ+η) = 8 ∫_{t>δ} e^{-2(ξ-δ+t)²} e^{-2(δ-η-t)²} dt`. -/
theorem exp_mul_erfc_eq_integral (δ ξ η : ℝ) :
    Real.exp (-(ξ - η) ^ 2) * (2 * √π * (erfc (ξ + η : ℝ)).re) =
      ∫ t in Ioi δ, 8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2))

/-- `∫_{ξ>δ} e^{-2(ξ-δ+t)²} dξ = (√π/(2√2)) erfc(√2 t)`. -/
theorem integral_Ioi_exp_xi (δ t : ℝ) :
    ∫ ξ in Ioi δ, Real.exp (-2 * (ξ - δ + t) ^ 2) = √π / (2 * √2) * (erfc (√2 * t : ℝ)).re

/-- `∫_{η<δ} e^{-2(δ-η-t)²} dη = (√π/(2√2)) erfc(-√2 t)`. -/
theorem integral_Iic_exp_eta (δ t : ℝ) :
    ∫ η in Iic δ, Real.exp (-2 * (δ - η - t) ^ 2) =
      √π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re

/-- After Tonelli: the triple integral factorises. -/
theorem lintegral_triple_edge (δ : ℝ) :
    ∫⁻ η in Iic δ, ∫⁻ ξ in Ioi δ, ∫⁻ t in Ioi δ,
        ENNReal.ofReal (8 * (Real.exp (-2 * (ξ - δ + t) ^ 2) * Real.exp (-2 * (δ - η - t) ^ 2))) =
      ∫⁻ t in Ioi δ, ENNReal.ofReal (8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
        (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re)))

/-- `∫_{t>δ} π erfc(√2t) erfc(-√2t) dt = (π/√2) ∫_{t>√2δ} erfc(t) erfc(-t) dt`. -/
theorem integral_Ioi_erfc_sqrt_two (δ : ℝ) :
    ∫ t in Ioi δ, 8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
        (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re)) =
      π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re

/-- `8 a(t) b(t) = π E(√2 t)`, with `a(t) = (√π/(2√2)) erfc(√2t)` and
`b(t) = (√π/(2√2)) erfc(-√2t)`. -/
theorem eight_mul_edge_ab (t : ℝ) :
    8 * ((√π / (2 * √2) * (erfc (√2 * t : ℝ)).re) *
      (√π / (2 * √2) * (erfc (-(√2 * t) : ℝ)).re)) =
      (fun u : ℝ => π * (erfc u * erfc (-u)).re) (√2 * t)

/-- The value of Lemma 6.2 as a lintegral (Tonelli). -/
theorem lintegral_edgeInner (δ : ℝ) :
    ∫⁻ η in Iic δ, ENNReal.ofReal (edgeInner δ η) =
      ENNReal.ofReal (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re)

/-- `H_δ` is integrable on `(-∞, δ]`. -/
theorem integrableOn_edgeInner (δ : ℝ) : IntegrableOn (edgeInner δ) (Iic δ)

/-- `∫_{η<δ} H_δ(η) dη = (π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt`. -/
theorem integral_edgeInner (δ : ℝ) :
    ∫ η in Iic δ, edgeInner δ η = π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re

/-- The `η`-limit (dominated convergence). -/
theorem tendsto_lemma62_eta (δ : ℝ) {T ε : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n => ∫ η in -ε n..δ, ∫ ξ in δ..ε n,
        Real.exp (-(ξ - η) ^ 2) * edgePhi (T n) (ξ + η)) atTop
      (𝓝 (∫ η in Iic δ, edgeInner δ η))

/-- Lemma 6.2 (p. 31), with `c = √ΔQ(z₀)/|φ'(z₀)|` and `ε_n = M √(log n) → ∞`.  The limit holds by
dominated convergence (NOTEBOOK N-14: the tail estimate (30) is not needed); its value is
computed by Tonelli instead of the differentiation in `t` on p. 32. -/
theorem lemma62 (δ c : ℝ) (hc : 0 < c) (ε : ℕ → ℝ) (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n : ℕ => ∫ η in -ε n..δ, ∫ ξ in δ..ε n,
        ∫ θ in -(c * √(Real.log n))..(c * √(Real.log n)),
          Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) atTop
      (𝓝 (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re))

/-- An antiderivative of `erfc(t) erfc(-t) - (4/π) e^{-2t²}`:
`F(t) = t erfc(t) erfc(-t) - e^{-t²} (erfc(-t) - erfc(t)) / √π`. -/
noncomputable def edgeAntideriv (t : ℝ) : ℝ :=
  t * (erfc t * erfc (-t)).re - Real.exp (-t ^ 2) * ((erfc (-t)).re - (erfc t).re) / √π

/-- `F' = erfc(t) erfc(-t) - (4/π) e^{-2t²}`. -/
theorem hasDerivAt_edgeAntideriv (t : ℝ) :
    HasDerivAt edgeAntideriv ((erfc t * erfc (-t)).re - 4 / π * Real.exp (-2 * t ^ 2)) t

/-- `|t| e^{-t²} ≤ e^{-t²/2}`. -/
theorem abs_mul_exp_neg_sq_le (t : ℝ) : |t| * Real.exp (-t ^ 2) ≤ Real.exp (-t ^ 2 / 2)

/-- `|F(t)| ≤ 4 e^{-t²/2}` (so `F → 0` at `±∞`). -/
theorem abs_edgeAntideriv_le (t : ℝ) : |edgeAntideriv t| ≤ 4 * Real.exp (-t ^ 2 / 2)

/-- `4 e^{-t²/2} → 0` as `t → +∞`. -/
theorem tendsto_exp_neg_sq_div_two_atTop :
    Tendsto (fun t : ℝ => 4 * Real.exp (-t ^ 2 / 2)) atTop (𝓝 0)

/-- `4 e^{-t²/2} → 0` as `t → -∞`. -/
theorem tendsto_exp_neg_sq_div_two_atBot :
    Tendsto (fun t : ℝ => 4 * Real.exp (-t ^ 2 / 2)) atBot (𝓝 0)

/-- `F(t) → 0` as `t → +∞`. -/
theorem tendsto_edgeAntideriv_atTop : Tendsto edgeAntideriv atTop (𝓝 0)

/-- `F(t) → 0` as `t → -∞`. -/
theorem tendsto_edgeAntideriv_atBot : Tendsto edgeAntideriv atBot (𝓝 0)

/-- Closed form: `∫_a^∞ erfc(t) erfc(-t) dt = -F(a) + √2/√π · erfc(√2 a)`. -/
theorem integral_Ioi_re_erfc_mul_erfc_neg (a : ℝ) :
    ∫ t in Ioi a, (erfc t * erfc (-t)).re = -edgeAntideriv a + √2 / √π * (erfc (√2 * a)).re

/-- Closed form of `f(δ) = √(2π) ∫_δ^∞ erfc(t) erfc(-t)/4 dt`. -/
theorem edgeProfile_eq (δ : ℝ) :
    edgeProfile δ = √(2 * π) / 4 * (-edgeAntideriv δ + √2 / √π * (erfc (√2 * δ)).re)

/-- `f(0) = 1/2` (p. 7). -/
theorem edgeProfile_zero : edgeProfile 0 = 1 / 2

/-- `f(δ) → 1` as `δ → -∞` (p. 7). -/
theorem tendsto_edgeProfile_atBot : Tendsto edgeProfile atBot (𝓝 1)

/-- `f(δ) → 0` as `δ → +∞` (p. 7). -/
theorem tendsto_edgeProfile_atTop : Tendsto edgeProfile atTop (𝓝 0)

/-- The constant in the proof of Theorem 1.2 (p. 33):
`(1/π²)(1/4)(π/√2) ∫_{√2δ}^∞ erfc(t) erfc(-t) dt = f(√2δ)/(2π√π)`. -/
theorem edge_constant (δ : ℝ) :
    1 / π ^ 2 * (1 / 4) * (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re) =
      edgeProfile (√2 * δ) / (2 * π * √π)
```

## 6. NOTEBOOK candidates

1. **(Equation numbers.)** The identity `∫ e^{-θ²}|erfc((ξ+η+iθ)/√2)|² dθ = 2√π erfc(ξ+η)` is (31)
   in print (p. 31), the tail estimate is (30); there is no (32). The blueprint/README call the
   identity "(32)".
2. **(E/S) p. 31, the derivation of (31).** (a) Line 2:
   `(4/π)∫e^{-θ²}∫_{-∞}^{∞}∫_{-∞}^{∞} e^{-(x-(ξ+η+iθ)/√2)²} e^{-(y-(ξ+η-iθ)/√2)²} dx dy` (no `dθ`):
   over full lines the inner integral is `π` (N-16, rv0 F6). (b) **Line 3 has the wrong sign**,
   which rv0 F6 does not record: its integrand `e^{-(x₊-ξ-η)²} e^{-x₋²} e^{2iθx₋}` over
   `x₊ > |x₋|` (i.e. `x, y > 0`) is the expansion of `|erfc(-ζ)|²`, not `|erfc ζ|²`; integrating
   `x₊` gives `(√π/2) erfc(|x₋| - (ξ+η))`, and line 3 evaluates to `2√π erfc(-(ξ+η))`
   (numerically, `ξ+η = 0.7`: `5.938` (truncation error `~10⁻²`) vs `2√π erfc(-0.7) = 5.948`, while
   `2√π erfc(0.7) = 1.142`). Consistent versions: `x, y ∈ (-∞, 0]` in line 2 and
   `x₊ ∈ (-∞, -|x₋|]` in line 3; or `e^{-(x+ζ)²}`, `x, y > 0` and `e^{-(x₊+ξ+η)²}` in line 3.
   (c) Line 3 → 4 replaces the even function `erfc(|x₋| + ξ + η)` by `2H(x₋) erfc(x₋+ξ+η)` (the
   factor `4/π → 4/√π` hides the `2`); this is legitimate only after symmetrising in `θ`, and makes
   the `θ`-integral conditionally convergent: the "Fourier inversion" of the last step is
   inversion at the jump `x₋ = 0` in the principal-value sense, which is where `H(0) = ½` enters.
   **Simplification.** Keeping `erfc(|x₋|+ξ+η) e^{-x₋²}` (continuous, with integrable Fourier
   transform) the last step is ordinary Fourier inversion at a continuity point: the result is
   `(4/π)(√π/2)·π·erfc(ξ+η) = 2√π erfc(ξ+η)`. Alternatively (formalized):
   `e^{-θ²}|erfc((s+iθ)/√2)|² = (4/π)e^{-s²}|𝓕h_s(θ/(√2π))|²` with
   `h_s = 𝟙_{t>0} e^{-√2st-t²}`, and Plancherel. The final identity (31) is correct.
3. **(G, refines N-23) p. 31, (30).** The claimed `O(e^{-(ξ+η)²}/((ξ+η)²+θ²))` uniformly for
   `ξ, η = O(√log n)` fails for `ξ + η ≪ -T`, `T = |φ'|⁻¹√(ΔQ log n)` (ratio tail/claimed bound at
   `ξ+η = -2T`: `3·10⁵` for `T = 2`, `10¹²` for `T = 3`, `10²¹` for `T = 4`). A correct uniform
   bound with explicit constant: for all real `s` and `T > 0`,
   `∫_T^∞ e^{-θ²}|erfc((s+iθ)/√2)|² dθ ≤ (8/(πT)) m(s)`, `m(s) = e^{-s²}` for `s ≥ 0` and
   `m(s) = 1` for `s < 0` (i.e. `m(s) = e^{-max(s,0)²}`). Proof: by the identity of candidate 2 the
   integrand is `(4/π)e^{-s²}|𝓕h_s(θ/(√2π))|²`, and one integration by parts gives
   `|𝓕h_s(ω)| ≤ (h_s(0⁺) + TV(h_s))/(2π|ω|)`, with `h_s(0⁺) + TV(h_s) = 2` for `s ≥ 0` and
   `2e^{s²/2}` for `s < 0` (`h_s` increases to `e^{s²/2}` at `t = -s/√2`, then decreases); so the
   integrand is `≤ 8e^{-s²}/(πθ²)` resp. `≤ 8/(πθ²)`. Numerically the bound holds with
   ratio tail/bound `0.22, 0.28, 0.013, 0.37, 0.10` at `(s, T) = (1.5, 2), (0, 3), (-4, 2), (-1, 1),
   (3, 1)`. Both tails `|θ| > T` together are `≤ 16 m(s)/(πT)`; since `m ≤ 1` and
   `∫∫_{η<δ<ξ} e^{-(ξ-η)²} dξ dη = ½`, the error in the "Hence" display is `≤ 8/(πT)`, i.e.
   `O(1/√log n)` as claimed.
4. **(S, confirms N-14) Lemma 6.2.** The limit holds by monotone convergence when `ε_n` and the
   `θ`-range increase (as for `ε_n = M√log n`); the formalization allows any `ε_n → ∞` and uses
   dominated convergence (majorant: the limit integrand). (30) is not needed.
5. **(S) p. 32, the evaluation.** The derivative identity
   `2√π ∂_t ∫∫_{[0,∞)²} e^{-(ξ+η)²} erfc(ξ-η+2t) = -8e^{-4t²}∫e^{-2ξ²-4tξ}∫e^{-2η²+4tη}
   = -π erfc(√2t) erfc(-√2t)` is correct. It can be replaced by the identity
   `e^{-(ξ-η)²} erfc(ξ+η) = (4/√π)∫_δ^∞ e^{-2(ξ-δ+t)²} e^{-2(δ-η-t)²} dt` (all real `δ, ξ, η`) and
   Tonelli: the double integral over `η < δ < ξ` factorises and equals
   `π∫_δ^∞ erfc(√2t) erfc(-√2t) dt` directly (no differentiation under the integral sign, no limit
   `t → ∞`). Numerically, `δ = 0.3`: both sides `0.897088`.
6. **(C/S) p. 7, `f(-∞) = 1`, `f(0) = ½`, `f(∞) = 0`** (quoted from [1]) follow from the closed form
   `f(δ) = (√(2π)/4)[-δ erfc(δ)erfc(-δ) + e^{-δ²}(erfc(-δ) - erfc(δ))/√π + √(2/π) erfc(√2δ)]`,
   i.e. `∫_δ^∞ erfc(t)erfc(-t) dt = -F(δ) + √(2/π) erfc(√2δ)` with
   `F(t) = t erfc(t)erfc(-t) - e^{-t²}(erfc(-t)-erfc(t))/√π`, `F' = erfc(t)erfc(-t) - (4/π)e^{-2t²}`.
   In particular `∫_ℝ erfc(t)erfc(-t) dt = 2√2/√π` (numerically `1.595769`).
7. **(E, confirms rv0 F7)** p. 32: the left side of the "Hence" display lacks `e^{-(ξ-η)²}`.

## 7. Requests

* README: §1 table and §3/§4 comments "(32)" → "(31)" (p. 31); "(26)" → "the closed form on p. 17
  (unnumbered)". Pinned names unchanged.
* Build note: `EdgeIntegrals.lean` imports `TauCeti.Analysis.Fourier.LpSpace` (16 Tau Ceti modules,
  built once into the shared package directory by `scripts/lbuild`, ~1 min). The former
  `EdgeIntegrals/Plancherel.lean` (own Gaussian-regularisation proof of Plancherel) was removed in
  favour of Tau Ceti's `MeasureTheory.Integrable.integral_norm_fourier_sq_eq`.
* No request to other modules.
