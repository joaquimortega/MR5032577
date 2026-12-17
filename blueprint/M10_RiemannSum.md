# M10 `RiemannSum.lean` — the trapezoid rule and Lemma 4.2

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** `tendsto_log_pow_div_sqrt` (§4.1)
> moved to `Asymptotics.lean`, shared with M04a, M11 and M12e.

**Paper:** Lemma 4.2 and its proof, PDF p. 17 (TeX lines 537–569); the sum it comes from, p. 16.
NOTEBOOK: N-09 (Lemma 4.2), N-17 (dropped additive error).
**Depends on:** Mathlib only (the file imports `CountingStatistics.Defs` but uses none of its
definitions).
**Provides:**
- ★ `lemma42` (corrected Lemma 4.2), ★ `lemma42_printed_false` (printed uniformity false),
  `lemma42_printed_endpoint_false` (the PDF form, without endpoint term, false; new, not pinned);
- `norm_trapezoid_le` (composite trapezoid rule for `C²` functions `ℝ → ℂ`);
- `tendsto_log_pow_div_sqrt` (`log^k n / √n → 0`), **used by M11** (`Printed.lean` imports this
  file).

Status of the scaffold: proved already — `trapezoid_cell_eq`, `hasDerivAt_gaussF`,
`hasDerivAt_gaussF'`, `norm_gaussF`, `lemma42_sum_eq`, `tendsto_log_pow_div_sqrt`. Everything else
is `sorry` with the proof below. Toolchain: Lean v4.37.0-rc2, Mathlib a7bad5ae (+ Tau Ceti, not
needed here).

## 0. Overview and notation

The paper (p. 16) reduces the kernel near the edge to the Riemann sum
`Σ_{j=1}^{m_n} γ₀/√n · F(jγ₀/√n)`, `F(t) = e^{-(a+t)² - (b+t)² + iβt}`, with `a = Re ξ`,
`b = Re η`, `β = √n α`, `γ₀ = |φ'(z₀)|/(2√ΔQ(z₀))`, `m_n = ⌊√n log n⌋`. Lemma 4.2 compares it with
`∫_0^∞ F`. Throughout:

| symbol | Lean |
|---|---|
| `N` | `(n : ℝ)` |
| `ℓ` | `Real.log n` |
| `h` | `γ / √n` (`γ > 0` plays the role of `γ₀`) |
| `m` | `⌊√n * Real.log n⌋₊` |
| `L` | `m * h` (`≈ γ ℓ`) |
| `F = F_{a,b,β}` | `gaussF a b β` |
| `S` | `|a| + |b| + |β| + ℓ` |

**What is proved, and how it differs from the paper.**
1. The paper's "general estimate" (p. 17) `|(1/m) Σ_{j=1}^m g(j/m) - ∫_0^1 g| ≤ sup|g''|/(12m²)` is
   false (take `g(t) = t`: the left side is `1/(2m)`). The correct statement is the composite
   trapezoid rule `|(1/m) Σ_{j=1}^m g(j/m) - (g(1) - g(0))/(2m) - ∫_0^1 g| ≤ sup|g''|/(12m²)`.
   We prove it directly with step `h` (no rescaling to `[0,1]`), for complex `F`, in Peano kernel
   form (§1). This also removes the mismatch `g_n(j/m_n) = f_n(j log n/m_n) ≠ f_n(j/√n)` of the
   paper (the nodes `j/√n` correspond to `t ↦ f(t log n)` only if `m_n = √n log n` exactly).
2. Consequently the corrected Lemma 4.2 has the endpoint term `-(h/2) F(0) = -(γ/(2√n)) e^{-a²-b²}`
   (absent from the PDF statement; present in the TeX with `Q(z₀)` for `ΔQ(z₀)`), and holds for
   `a ≥ -(γ/2) ℓ` (any `b`, `β`): the tail `∫_L^∞ F` is negligible because
   `|F(t)| ≤ e^{-(a+t)²}` and `a + L ≥ (γ/4) ℓ`. **The hypothesis on `b` of the pinned `lemma42`
   is never used** (see Requests).
3. The printed uniformity "for `ξ, η ∈ ℂ`" is false (§4.4, `a = b = -2γℓ`, `β = 0`; this choice
   needs no trapezoid rule, unlike `a = b = -L` mentioned in N-09); the printed form without
   endpoint term is false even for `a = b = β = 0` (§4.5).

## 1. The composite trapezoid rule

### 1.1 `trapezoid_cell_eq` (proved in the scaffold)
For `F F' F'' : ℝ → ℂ`, `c h : ℝ`, `0 ≤ h`, with `HasDerivAt F (F' t) t` and
`HasDerivAt F' (F'' t) t` for `t ∈ [c, c+h]`, `F''` continuous on `[c, c+h]`:
`(h/2)(F(c) + F(c+h)) - ∫_c^{c+h} F = ∫_c^{c+h} K(t) F''(t) dt`, `K(t) = (t-c)(c+h-t)/2`.

Proof (as in the scaffold). `Φ(t) = K(t) F'(t) - K'(t) F(t)` with `K'(t) = h/2 - (t-c)`,
`K'' = -1`; `Φ' = K'F' + KF'' - K''F - K'F' = K F'' + F`. FTC
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`, the integrand is continuous on
`uIcc c (c+h) = Icc c (c+h)`, `uIcc_of_le`) gives
`∫_c^{c+h} (K F'' + F) = Φ(c+h) - Φ(c) = (h/2) F(c+h) + (h/2) F(c)` since `K(c) = K(c+h) = 0`,
`K'(c) = h/2`, `K'(c+h) = -h/2`. Split with `intervalIntegral.integral_add`, then
`linear_combination`. Sanity check `F = t²`, `c = 0`, `h = 1`: `1/2 - 1/3 = 1/6 = ∫_0^1 t(1-t)`.

### 1.2 `norm_trapezoid_cell_le`
Same hypotheses plus `‖F'' t‖ ≤ M` on `[c, c+h]`. Claim:
`‖(h/2)(F c + F(c+h)) - ∫_c^{c+h} F‖ ≤ M h³/12`.
1. `rw [trapezoid_cell_eq hh hF hF' hF'']`.
2. `intervalIntegral.norm_integral_le_of_norm_le (by linarith : c ≤ c + h) h_ae h_int` with
   `g t = M * ((t - c) * (c + h - t) / 2)`.
   - `h_ae : ∀ᵐ t, t ∈ Ioc c (c+h) → ‖↑K(t) * F'' t‖ ≤ g t`: `Eventually.of_forall`; for
     `t ∈ Ioc c (c+h)` (so `t ∈ Icc c (c+h)` by `Ioc_subset_Icc_self`): `K(t) ≥ 0` (product of
     `t - c ≥ 0` and `c + h - t ≥ 0`, divided by 2); `norm_mul`, `Complex.norm_real`,
     `Real.norm_eq_abs`, `abs_of_nonneg`; then `K ‖F''‖ ≤ K M` (`mul_le_mul_of_nonneg_left`) and
     `mul_comm`.
   - `h_int`: `g` is a polynomial: `(by fun_prop : Continuous g).intervalIntegrable _ _`.
3. `∫_c^{c+h} M (t-c)(c+h-t)/2 dt = M h³/12`: FTC with
   `P(t) = M * ((t - c)^2 * h / 4 - (t - c)^3 / 6)`, `P'(t) = M (t-c)(c+h-t)/2` (derivative from
   `((hasDerivAt_id' t).sub_const c).pow 2` and `.pow 3`, `.mul_const`, `.div_const`, `.sub`,
   `.const_mul M`; `convert … using 1; ring`), `P(c+h) - P(c) = M(h³/4 - h³/6) = M h³/12` (`ring`).
   (Alternative: `intervalIntegral.integral_comp_sub_right` and `integral_pow`; `simp`; `ring`.)

### 1.3 `sum_trapezoid_weights` (pure algebra)
`Σ_{j<m} (h/2)(F(jh) + F(jh+h)) = h Σ_{j=1}^m F(jh) + (h/2)(F(0) - F(mh))`, any `F : ℝ → ℂ`.
Induction on `m`.
- `m = 0`: `Finset.range_zero`, `Finset.sum_empty`; `Finset.Icc 1 0 = ∅` (`Finset.Icc_eq_empty`,
  `by norm_num`); `Nat.cast_zero, zero_mul, sub_self, mul_zero, add_zero`.
- `m → m+1`: `Finset.sum_range_succ`, the induction hypothesis,
  `Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)`. Before `ring`, rewrite the argument
  `((m + 1 : ℕ) : ℝ) * h = m * h + h` (`push_cast; ring`) so that `F(↑(m+1) * h)` and
  `F(↑m * h + h)` are syntactically equal. Then
  `RHS(m+1) - RHS(m) = h F((m+1)h) + (h/2)(F(mh) - F((m+1)h)) = (h/2)(F(mh) + F((m+1)h))`; `ring`.

### 1.4 `trapezoid_sum_sub_integral`
For `0 ≤ h` and `F` continuous on `[0, mh]`:
`h Σ_{j=1}^m F(jh) - ∫_0^{mh} F + (h/2)(F 0 - F(mh)) = Σ_{j<m} ((h/2)(F(jh)+F(jh+h)) - ∫_{jh}^{jh+h} F)`.
1. `rw [Finset.sum_sub_distrib, sum_trapezoid_weights]`.
2. `intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * h)` gives
   `Σ_{k<m} ∫_{a k}^{a (k+1)} F = ∫_{a 0}^{a m} F`; rewrite `a (k+1) = k*h + h`
   (`Nat.cast_succ, add_mul, one_mul`) and `a 0 = 0` (`Nat.cast_zero, zero_mul`), e.g. via
   `Finset.sum_congr rfl` + `simp`.
   Hypothesis `∀ k < m, IntervalIntegrable F volume (k*h) ((k+1)*h)`:
   `ContinuousOn.intervalIntegrable` with `hF.mono`, using `uIcc (k h) ((k+1) h) ⊆ Icc 0 (m h)`:
   `0 ≤ k h` (`mul_nonneg`), `k h ≤ (k+1) h` (`hh`), `(k+1) h ≤ m h`
   (`mul_le_mul_of_nonneg_right`, `(k+1 : ℝ) ≤ m` from `k < m` by `exact_mod_cast`).
3. `ring` (or `abel`).

### 1.5 `norm_trapezoid_le` (composite trapezoid rule)
For `0 ≤ h`, `HasDerivAt F (F' t) t`, `HasDerivAt F' (F'' t) t`, `‖F'' t‖ ≤ M` for
`t ∈ [0, mh]`, `F''` continuous on `[0, mh]`:
`‖h Σ_{j=1}^m F(jh) - ∫_0^{mh} F + (h/2)(F 0 - F(mh))‖ ≤ m h · h² M / 12`.
1. `ContinuousOn F (Icc 0 (m h))` from `hF` (`HasDerivAt.continuousAt.continuousWithinAt`);
   `rw [trapezoid_sum_sub_integral hh this]`.
2. `norm_sum_le` then `Finset.sum_le_sum`: for `j ∈ range m`, apply `norm_trapezoid_cell_le hh`
   with `c = j h`; its hypotheses on `Icc (jh) (jh + h)` follow from those on `Icc 0 (mh)` since
   `Icc (jh) (jh+h) ⊆ Icc 0 (mh)` (as in 1.4 step 2; `Finset.mem_range`).
3. `Finset.sum_const, Finset.card_range, nsmul_eq_mul`: `m · (M h³/12) = m h · h² M/12` (`ring`).
   (No sign condition on `M` is needed.)

## 2. The integrand `gaussF`

Definitions (implemented): `gaussF a b β t = cexp (-(a+t)² - (b+t)² + β t I)`,
`gaussPhi' a b β t = -2(a+t) - 2(b+t) + β I`, `gaussF' = gaussPhi' · gaussF`,
`gaussF'' = (gaussPhi'² - 4) · gaussF`. **Coercion warning:** in every new statement write real
quantities inside `ℂ` as `((x : ℝ) : ℂ)` or let the binop elaborator insert the casts; never write
a bare `↑(-x)` whose target type is to be inferred (in M11 this produced a `whnf` timeout when the
hypothesis was later passed to a pinned statement).

- `hasDerivAt_gaussF`, `hasDerivAt_gaussF'`: proved (chain rule; `HasDerivAt.ofReal_comp`,
  `HasDerivAt.cexp`, `ring`).
- `continuous_gaussF`:
  `continuous_iff_continuousAt.2 fun t => (hasDerivAt_gaussF a b β t).continuousAt`.
- `continuous_gaussF''`: `unfold gaussF''`; `Continuous.mul` of
  `(by unfold gaussPhi'; fun_prop)` (or `continuity`) raised to `^ 2`, `sub` const, and
  `continuous_gaussF`.
- `norm_gaussF` (proved): `‖F(t)‖ = exp(-(a+t)² - (b+t)²)` (`Complex.norm_exp`).
- `norm_gaussF_le_exp`: `rw [norm_gaussF]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (b+t)])`.
- `norm_gaussF_le_one`:
  `(norm_gaussF_le_exp …).trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (a+t)]))`.
- `norm_gaussF''_le`: `‖F''(t)‖ ≤ (2|a+t| + 2|b+t| + |β|)² + 4`.
  1. Helper (add it, `private` is fine): `‖gaussPhi' a b β t‖ ≤ 2|a+t| + 2|b+t| + |β|`:
     `norm_add_le`, `norm_sub_le`, `norm_mul`; `‖(-2 : ℂ)‖ = 2`, `‖(2 : ℂ)‖ = 2` (`norm_neg`,
     `RCLike.norm_ofNat`); `‖(a : ℂ) + t‖ = |a + t|` (`← Complex.ofReal_add`,
     `Complex.norm_real`, `Real.norm_eq_abs`); `‖(β : ℂ) * I‖ = |β|` (`norm_mul`,
     `Complex.norm_I`, `mul_one`).
  2. `rw [gaussF'', norm_mul]`; `‖φ'² - 4‖ ≤ ‖φ'‖² + 4` (`norm_sub_le`, `norm_pow`,
     `‖(4:ℂ)‖ = 4`); `‖F‖ ≤ 1`; so `≤ (‖φ'‖² + 4) · 1`; then
     `pow_le_pow_left₀ (norm_nonneg _) step1 2`; `nlinarith`.
- `gaussF_zero`: `gaussF a b β 0 = ↑(exp(-a² - b²))`:
  `unfold gaussF; rw [Complex.ofReal_exp]; congr 1; push_cast; ring`.
- `integrable_gaussF`: `g t = exp(-1 * (t + a)²)` is integrable:
  `(integrable_exp_neg_mul_sq one_pos).comp_add_right a`. Then
  `Integrable.mono' this (continuous_gaussF a b β).aestronglyMeasurable (Eventually.of_forall fun t => …)`
  with `‖F t‖ ≤ exp(-(a+t)²) = exp(-1 * (t+a)²)` (`norm_gaussF_le_exp`, `congr 1; ring`).
- `norm_integral_Ioi_gaussF_le`: for `c := a + L > 0`, `‖∫_{Ioi L} F‖ ≤ exp(-c²)/c`.
  1. Pointwise for `t ∈ Ioi L`: `a + t > c > 0`, hence `(a+t)² ≥ c (a+t)` (`nlinarith`), so
     `‖F t‖ ≤ exp(-(a+t)²) ≤ exp(-c(a+t)) = exp(-c a) * exp((-c) * t)` (`Real.exp_le_exp`,
     `← Real.exp_add`, `ring_nf`).
  2. `MeasureTheory.norm_integral_le_of_norm_le` (measure `volume.restrict (Ioi L)`) with
     `g t = exp(-c a) * exp((-c) t)`, integrable:
     `(integrableOn_exp_mul_Ioi (by linarith : -c < 0) L).const_mul _`; the a.e. bound by
     `ae_restrict_of_forall_mem measurableSet_Ioi`.
  3. `∫_{Ioi L} exp(-c a) exp((-c) t) dt = exp(-c a) · (-exp(-c L)/(-c))`
     (`MeasureTheory.integral_const_mul`, `integral_exp_mul_Ioi (by linarith) L`)
     `= exp(-c(a+L))/c = exp(-c²)/c` (`neg_div_neg_eq`, `← Real.exp_add`; `ring_nf`).

## 3. Lemma 4.2, corrected

### 3.1 `lemma42_sum_eq` (proved)
The pinned summand `↑(γ/√n) * cexp(-(a + j γ/√n)² - …)` equals `↑(γ/√n) * gaussF a b β (j * (γ/√n))`
(`Finset.mul_sum`, `push_cast`, `ring_nf`). After `rw [lemma42_sum_eq]`, the pinned integrand
`cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I)` is definitionally `gaussF a b β t`
(`exact`/`change` work; tested).

### 3.2 `lemma42_decomp`
For all `a b β h`, `m`:
`h Σ F(jh) - (∫_0^∞ F - ↑(h/2 · e^{-a²-b²})) = [h Σ F(jh) - ∫_0^{mh} F + (h/2)(F 0 - F(mh))] + (h/2) F(mh) - ∫_{mh}^∞ F`.
`intervalIntegral.integral_interval_add_Ioi (integrable_gaussF a b β).integrableOn (integrable_gaussF a b β).integrableOn`
gives `∫_0^{mh} F + ∫_{Ioi (mh)} F = ∫_{Ioi 0} F` (no order condition needed).
`rw [← this, gaussF_zero]`, `push_cast`, `ring`.

### 3.3 `norm_trap_gaussF_le`
`‖h Σ_{j=1}^m F(jh) - ∫_0^{mh} F + (h/2)(F 0 - F(mh))‖ ≤ m h · h² ((2|a| + 2|b| + |β| + 4mh)² + 4)/12`
for `h ≥ 0`. Apply `norm_trapezoid_le hh` with `F' = gaussF' a b β`, `F'' = gaussF'' a b β`,
derivatives from §2 (`fun t _ => …`), `(continuous_gaussF'' a b β).continuousOn`, and the bound
for `t ∈ Icc 0 (m h)`: `norm_gaussF''_le`, then
`2|a+t| + 2|b+t| + |β| ≤ 2|a| + 2|b| + |β| + 4 m h` (`abs_add_le`, `|t| = t ≤ m h`), squared
(`pow_le_pow_left₀ (by positivity)`), `+ 4` (`add_le_add_right`).

### 3.4a `floor_mul_step_le`, `sub_lt_floor_mul_step` (the cut-off point `L = m h`)
- `floor_mul_step_le (hγ : 0 ≤ γ) (n)`: `L ≤ γℓ`, for every `n` (for `n = 0` both sides are `0`).
  `(m : ℝ) ≤ √N ℓ` (`Nat.floor_le`, `√N ℓ ≥ 0` as `Real.log_natCast_nonneg`); if `√N = 0` the left
  side is `m · 0 = 0 ≤ γℓ`; otherwise multiply by `γ/√N ≥ 0` (`mul_le_mul_of_nonneg_right`) and
  `√N ℓ · γ/√N = γℓ` (`field_simp`).
- `sub_lt_floor_mul_step (hγ : 0 < γ) (hn : 1 ≤ n)`: `γℓ - γ/√N < L`: `Nat.sub_one_lt_floor` gives
  `√N ℓ - 1 < m`; multiply by `γ/√N > 0` (`mul_lt_mul_of_pos_right`); `(√N ℓ - 1) γ/√N = γℓ - γ/√N`
  (`field_simp; ring`).

### 3.4b `lemma42_trap_le` (Step 3 below; hypothesis `1 ≤ ℓ`, so `N ≥ 2 > 0`, `S ≥ 1`)
`norm_trap_gaussF_le a b β (h := γ/√N) (by positivity) m`, then Step 3 below with
`L ≤ γℓ` from `floor_mul_step_le hγ.le n` and `h² = γ²/N`.

### 3.4c `lemma42_endpoint_tail_le` (Steps 4–6 below)
`‖↑(h/2) F(L)‖ + ‖∫_{Ioi L} F‖ ≤ (γ/2)/N + 1/N = (γ/2 + 1)/N`; uses Step 0 facts,
`sub_lt_floor_mul_step` (with `h ≤ γ/4`) for `a + L ≥ γℓ/4`, `norm_gaussF_le_exp`,
`norm_integral_Ioi_gaussF_le`.

### 3.4 `lemma42_bound` (fixed `n`)
**Reduction (compiled in a scratch file, with the helpers as above):**
```lean
  have hl1 : 1 ≤ Real.log n := …            -- Step 0
  rw [show γ / (2 * √n) = γ / √n / 2 by ring, lemma42_decomp]
  have hT := lemma42_trap_le hγ hl1 a b β
  have hE := lemma42_endpoint_tail_le hγ hn hlog ha b β
  have hS : 1 ≤ (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n := …
  have hN : (0 : ℝ) < n := by linarith
  have tri : ∀ x y z : ℂ, ‖x + y - z‖ ≤ ‖x‖ + (‖y‖ + ‖z‖) := fun x y z =>
    (norm_sub_le _ _).trans (by linarith [norm_add_le x y])
  refine (tri _ _ _).trans ?_
  have h2 : (γ / 2 + 1) / n ≤
      (γ / 2 + 1) * ((|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n) / n := by
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith
  have : (γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 + γ / 2 + 1) *
      (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n =
      γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 * (|a| + |b| + |β| + Real.log n) ^ 2 *
        Real.log n / n + (γ / 2 + 1) * ((|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n) / n := by
    ring
  rw [this]
  linarith
```
The mathematical steps (distributed over 3.4a–c):

Hypotheses: `0 < γ`, `16 ≤ N`, `4/γ + 16/γ² ≤ ℓ`, `-(γ/2) ℓ ≤ a`; `b, β` arbitrary.
Claim: `‖h Σ_{j=1}^m F(jh) - (∫_0^∞ F - ↑(γ/(2√N) e^{-a²-b²}))‖ ≤ C₀ S² ℓ / N` with
`C₀ = γ³ K/12 + γ/2 + 1`, `K = (2 + 4γ)² + 4`.

*Step 0 (elementary facts).*
- `N > 0`; `√N ≥ 4` (`Real.le_sqrt` or `Real.sqrt_le_sqrt` of `16 ≤ N` and `√16 = 4`);
  `h = γ/√N > 0`, `h ≤ γ/4` (`div_le_div_of_nonneg_left`), `h² = γ²/N` (`div_pow`,
  `Real.sq_sqrt`).
- `1 ≤ ℓ`: `Real.le_log_iff_exp_le (by positivity)`, `exp 1 < 2.7182818286 < 16`
  (`Real.exp_one_lt_d9`).
- `4/γ ≤ ℓ` and `16/γ² ≤ ℓ` (the other summand is `≥ 0`).
- `S ≥ ℓ ≥ 1`, hence `1 ≤ S² ℓ` (`one_le_pow₀`, `one_le_mul_of_one_le_of_one_le`).

*Step 1 (`m`, `L`).* `(m : ℝ) ≤ √N ℓ` (`Nat.floor_le (by positivity)`) and
`√N ℓ - 1 < m` (`Nat.sub_one_lt_floor`). Hence `0 ≤ L = m h ≤ √N ℓ · γ/√N = γℓ`
(`field_simp`) and `L > γℓ - h ≥ γℓ - γ/4`.

*Step 2 (decomposition).* `rw [show γ/(2 * √N) = γ/√N/2 by ring, lemma42_decomp]`; triangle
inequality `‖T + E - I‖ ≤ ‖T‖ + ‖E‖ + ‖I‖` (`norm_sub_le`, `norm_add_le`), where `T` is the
trapezoid error, `E = ↑(h/2) F(L)`, `I = ∫_{Ioi L} F`.

*Step 3 (trapezoid error).* By `norm_trap_gaussF_le`:
`‖T‖ ≤ L h² ((2|a| + 2|b| + |β| + 4L)² + 4)/12`.
Bound `2|a| + 2|b| + |β| + 4L ≤ 2|a| + 2|b| + |β| + 4γℓ ≤ (2 + 4γ) S` (each of `2|a|, 2|b|, |β|`
is `≤ (2+4γ)·`itself, and `4γ ℓ ≤ (2+4γ)ℓ`), so `(…)² + 4 ≤ (2+4γ)² S² + 4 S² = K S²` (`S ≥ 1`).
With `L ≤ γℓ` and `h² = γ²/N`: `‖T‖ ≤ γℓ · (γ²/N) · K S²/12 = (γ³K/12) S² ℓ / N`.
(All factors are `≥ 0`; `mul_le_mul` / `gcongr`.)

*Step 4 (geometry of the cut-off).* Put `c₁ = γℓ/4`. Then
`a + L ≥ -(γ/2)ℓ + γℓ - γ/4 = (γ/2)ℓ - γ/4 ≥ c₁` (as `γ/4 ≤ (γ/4) ℓ`); `c₁ ≥ 1` (from `ℓ ≥ 4/γ`);
`c₁² = γ²ℓ²/16 ≥ ℓ` (from `ℓ ≥ 16/γ²`: `γ² ℓ/16 ≥ 1`, times `ℓ ≥ 0`). So `(a+L)² ≥ c₁² ≥ ℓ`
(`pow_le_pow_left₀`) and `exp(-(a+L)²) ≤ exp(-ℓ) = 1/N` (`Real.exp_le_exp`, `Real.exp_neg`,
`Real.exp_log`).

*Step 5 (endpoint).* `‖E‖ = (h/2) ‖F(L)‖ ≤ (h/2) exp(-(a+L)²) ≤ (h/2)/N ≤ (γ/2)/N`
(`norm_mul`, `Complex.norm_real`, `norm_gaussF_le_exp`; `h ≤ γ`).

*Step 6 (tail).* `a + L ≥ c₁ ≥ 1 > 0`: `norm_integral_Ioi_gaussF_le` gives
`‖I‖ ≤ exp(-(a+L)²)/(a+L) ≤ exp(-(a+L)²) ≤ 1/N` (`div_le_self`).

*Step 7.* `‖T‖ + ‖E‖ + ‖I‖ ≤ (γ³K/12) S²ℓ/N + (γ/2 + 1)/N ≤ (γ³K/12 + γ/2 + 1) S² ℓ/N`, using
`1 ≤ S²ℓ` (`div_le_div_of_nonneg_right`, `le_mul_of_one_le_right`, `add_mul`, `add_div`,
`linarith`). The pinned right side parses as `((C₀ * S^2) * ℓ) / N`.

### 3.5 `lemma42` (pinned)
`C = C₀`, `n₀ = max 16 ⌈exp(4/γ + 16/γ²)⌉₊`. For `n ≥ n₀`: `16 ≤ N` (`le_of_max_le_left`,
`exact_mod_cast`), and `exp(4/γ + 16/γ²) ≤ ⌈…⌉₊ ≤ N` (`Nat.le_ceil`) so
`4/γ + 16/γ² ≤ ℓ` (`Real.le_log_iff_exp_le`). Then `rw [lemma42_sum_eq]` and
`exact lemma42_bound hγ h16 hlog ha`. This glue compiles (scratch test):
```lean
  refine ⟨γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 + γ / 2 + 1,
    max 16 ⌈Real.exp (4 / γ + 16 / γ ^ 2)⌉₊, fun n hn a b β ha => ?_⟩
  have hn16 : (16 : ℝ) ≤ n := by
    have : 16 ≤ n := le_of_max_le_left hn
    exact_mod_cast this
  have hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n := by
    have h1 : ⌈Real.exp (4 / γ + 16 / γ ^ 2)⌉₊ ≤ n := le_of_max_le_right hn
    have h2 : Real.exp (4 / γ + 16 / γ ^ 2) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rwa [Real.le_log_iff_exp_le (by linarith)]
  rw [lemma42_sum_eq]
  exact lemma42_bound hγ hn16 hlog ha
```
**Problem:** `hb : -(γ/2 * log n) ≤ b` is not used; `scripts/lbuild` reports "Variable name `hb`
is not explicitly referenced". The scaffold leaves `lemma42` as `sorry` until the coordinator
decides (Requests 1).

## 4. The printed forms are false

### 4.1 `tendsto_log_pow_div_sqrt` (proved)
`isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0:ℝ) < 1/2)`, `.tendsto_div_nhds_zero`,
composed with `tendsto_natCast_atTop_atTop`; `Real.rpow_natCast`, `Real.sqrt_eq_rpow`.

### 4.2 `gaussF_neg_neg_zero`
`gaussF (-c) (-c) 0 t = ↑(exp(-2(t-c)²))`:
`unfold gaussF; rw [Complex.ofReal_exp]; congr 1; push_cast; ring`.

### 4.3 `exp_neg_two_le_integral_Ioi` (`0 ≤ c`)
`f t = exp(-2(t-c)²) ≥ 0` is integrable: `(integrable_exp_neg_mul_sq two_pos).comp_sub_right c`.
1. `∫_{Ioi 0} f ≥ ∫_{Ioc c (c+1)} f`: `setIntegral_mono_set hf.integrableOn
   (ae_of_all _ fun t => (Real.exp_pos _).le)
   (ae_of_all _ (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hc)))` (the third argument is
   `Ioc c (c+1) ≤ᵐ[volume] Ioi 0`, i.e. an a.e. inclusion).
2. `∫_{Ioc c (c+1)} f = ∫_c^{c+1} f` (`intervalIntegral.integral_of_le`, symm).
3. `∫_c^{c+1} f ≥ ∫_c^{c+1} exp(-2) = exp(-2)`: `intervalIntegral.integral_mono_on (by linarith)
   intervalIntegrable_const (hf.intervalIntegrable _ _)` with, for `t ∈ [c, c+1]`,
   `(t-c)² ≤ 1` (`nlinarith`) so `exp(-2) ≤ exp(-2(t-c)²)`; `intervalIntegral.integral_const`,
   `smul_eq_mul`, `c + 1 - c = 1`.

### 4.4 `lemma42_printed_false` (pinned)
Assume `⟨C, n₀, H⟩`. Choose `n` by a filter argument (combine with `Filter.Eventually.and`, then
`.exists`; the same pattern is used, compiled, in M11's `lemma13_printed_false`):
- (E1) `n₀ ≤ n` (`eventually_ge_atTop`);
- (E2) `max 1 (2 exp 2 / γ) ≤ ℓ`
  (`(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _`);
- (E3) `|C| (4γ+1)² · (ℓ³/√N) < exp(-2)/4` (`(tendsto_log_pow_div_sqrt 3).const_mul _`,
  `mul_zero`, `.eventually_lt_const`);
- (E4) `(γ/2) · (ℓ⁰/√N) < exp(-2)/4` (same with `k = 0`; `pow_zero`).

From (E2) `N ≥ 1` (if `n = 0` then `ℓ = 0`). Put `c = 2γℓ`, `h = γ/√N`, `m`, `L` as before
(`L ≤ γℓ`, Step 1 of 3.4). Specialize `H n hn₀ (-c) (-c) 0`; `rw [lemma42_sum_eq]` and `change`
the integrand to `gaussF (-c) (-c) 0 t`. Write `Σ = h Σ_j F(jh)`, `I = ∫_{Ioi 0} F`,
`E = ↑(γ/(2√N) e^{-c²-c²})`, `D = Σ - (I - E)`.
- **(A) `exp(-2) ≤ ‖I‖`** (compiled):
  ```lean
  have HH := H n hn₀ (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0
  rw [lemma42_sum_eq] at HH
  change ‖_ - ((∫ t in Ioi (0 : ℝ), gaussF (-(2 * γ * Real.log n))
    (-(2 * γ * Real.log n)) 0 t) - _)‖ ≤ _ at HH
  have hA : Real.exp (-2) ≤ ‖∫ t in Ioi (0 : ℝ),
      gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 t‖ := by
    simp_rw [gaussF_neg_neg_zero]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs.2 (Or.inl (exp_neg_two_le_integral_Ioi (by positivity)))
  ```
- **(B) `‖Σ‖ ≤ exp(-2)/4`** — helper `norm_sum_gaussF_neg_neg_le` (`‖Σ‖ ≤ 1/(2γℓ)`), proof: for `j ∈ Icc 1 m`: `j h ≤ m h = L ≤ γℓ < c` so
  `(jh - c)² ≥ (c - L)² ≥ (γℓ)²` and `‖F(jh)‖ = exp(-2(jh-c)²) ≤ exp(-2γ²ℓ²)`
  (`gaussF_neg_neg_zero`, `Complex.norm_real`, `abs_of_pos`). `norm_mul`, `norm_sum_le`,
  `Finset.sum_le_sum`, `Finset.sum_const`, `Nat.card_Icc` (`m + 1 - 1 = m`):
  `‖Σ‖ ≤ h m e^{-2γ²ℓ²} ≤ γℓ e^{-2γ²ℓ²}`. With `x = 2γ²ℓ² > 0`: `e^{-x} ≤ 1/x`
  (`Real.add_one_le_exp x`, `Real.exp_neg`, `inv_anti₀`), so
  `‖Σ‖ ≤ γℓ/(2γ²ℓ²) = 1/(2γℓ) ≤ exp(-2)/4` because `ℓ ≥ 2 exp 2/γ` (i.e.
  `4 ≤ 2γℓ exp(-2)`; `Real.exp_neg`, `exp 2 · exp(-2) = 1`).
- **(C) `‖E‖ ≤ exp(-2)/4`:** `‖E‖ = γ/(2√N) · e^{-2c²} ≤ γ/(2√N) = (γ/2)(1/√N) < exp(-2)/4`
  (E4).
- **(D) right side:** `|−c| + |−c| + |0| + ℓ = (4γ+1)ℓ`, so the right side equals
  `C (4γ+1)² ℓ³ / N ≤ |C| (4γ+1)² ℓ³/√N < exp(-2)/4` (`le_abs_self`, `√N ≤ N` for `N ≥ 1`,
  (E3)).
- `I = (Σ - D) + E`, so `exp(-2) ≤ ‖I‖ ≤ ‖Σ‖ + ‖D‖ + ‖E‖ ≤ exp(-2)/2 + ‖D‖`, hence
  `‖D‖ ≥ exp(-2)/2 > exp(-2)/4 >` right side `≥ ‖D‖`: contradiction (`linarith`).

(Size of the counterexample: for `a = b = -2γℓ`, `∫_0^∞ F → √(π/2)`, the sum is `≈ 0`.)

### 4.5 `lemma42_printed_endpoint_false` (new, not pinned)
Assume `⟨C, n₀, H⟩`; `obtain ⟨C', n₁, H'⟩ := lemma42 hγ`. Choose `n` with `n₀ ≤ n`, `n₁ ≤ n`,
`1 ≤ ℓ`, and `(|C| + |C'|) (ℓ³/√N) < γ/2` (`tendsto_log_pow_div_sqrt 3`). Take `a = b = β = 0`
(the hypotheses `-(γ/2)ℓ ≤ 0` hold as `ℓ ≥ 0`). With `S = ℓ`:
`H : ‖Σ - I‖ ≤ C ℓ³/N`, `H' : ‖Σ - (I - E)‖ ≤ C' ℓ³/N`, `E = ↑(γ/(2√N) · e^{-0²-0²}) = ↑(γ/(2√N))`.
`E = (Σ - (I - E)) - (Σ - I)`, so `γ/(2√N) = ‖E‖ ≤ (|C| + |C'|) ℓ³/N`; multiply by
`N = √N · √N` (`Real.mul_self_sqrt`) and divide by `√N > 0`: `γ/2 ≤ (|C|+|C'|) ℓ³/√N`,
contradiction. The specialisation and the `generalize` steps compile as follows:
```lean
  have h0 : -(γ / 2 * Real.log n) ≤ 0 := by nlinarith
  have H1 := H n hn₀ 0 0 0 h0 h0
  have H2 := H' n hn₁ 0 0 0 h0 h0
  generalize ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
      cexp (-((0 : ℝ) + j * γ / √n) ^ 2 - ((0 : ℝ) + j * γ / √n) ^ 2 +
        (0 : ℝ) * (j * γ / √n) * I) = S at H1 H2
  generalize ∫ t in Ioi (0 : ℝ), cexp (-((0 : ℝ) + t) ^ 2 - ((0 : ℝ) + t) ^ 2 +
      (0 : ℝ) * t * I) = J at H1 H2
  have hE : ‖(((γ / (2 * √n) * Real.exp (-(0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ) : ℂ)‖ ≤
      ‖S - (J - (((γ / (2 * √n) * Real.exp (-(0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ) : ℂ))‖ +
        ‖S - J‖ := by
    have := norm_sub_le (S - (J - (((γ / (2 * √n) *
      Real.exp (-(0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ) : ℂ))) (S - J)
    convert this using 2
    ring
```

## 5. Lean statements (verbatim from `CountingStatistics/RiemannSum.lean`)

```lean
/-- The trapezoid rule on one cell `[c, c + h]` in Peano kernel form:
`(h/2)(F(c) + F(c+h)) - ∫_c^{c+h} F = ∫_c^{c+h} K F''` with `K(t) = (t-c)(c+h-t)/2 ≥ 0`. -/
theorem trapezoid_cell_eq {F F' F'' : ℝ → ℂ} {c h : ℝ} (hh : 0 ≤ h)
    (hF : ∀ t ∈ Icc c (c + h), HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Icc c (c + h), HasDerivAt F' (F'' t) t)
    (hF'' : ContinuousOn F'' (Icc c (c + h))) :
    ((h / 2 : ℝ) : ℂ) * (F c + F (c + h)) - ∫ t in c..c + h, F t =
      ∫ t in c..c + h, (((t - c) * (c + h - t) / 2 : ℝ) : ℂ) * F'' t

/-- The error of the trapezoid rule on one cell: `≤ M h³/12` if `‖F''‖ ≤ M` on the cell. -/
theorem norm_trapezoid_cell_le {F F' F'' : ℝ → ℂ} {c h M : ℝ} (hh : 0 ≤ h)
    (hF : ∀ t ∈ Icc c (c + h), HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Icc c (c + h), HasDerivAt F' (F'' t) t)
    (hF'' : ContinuousOn F'' (Icc c (c + h))) (hM : ∀ t ∈ Icc c (c + h), ‖F'' t‖ ≤ M) :
    ‖((h / 2 : ℝ) : ℂ) * (F c + F (c + h)) - ∫ t in c..c + h, F t‖ ≤ M * h ^ 3 / 12

/-- Telescoping the trapezoid weights: `∑_{j<m} (h/2)(F(jh) + F(jh+h)) =
h ∑_{j=1}^m F(jh) + (h/2)(F(0) - F(mh))`. -/
theorem sum_trapezoid_weights (F : ℝ → ℂ) (h : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((h / 2 : ℝ) : ℂ) * (F (j * h) + F (j * h + h)) =
      (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) + ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h))

/-- The composite trapezoid error as a sum of cell errors. -/
theorem trapezoid_sum_sub_integral {F : ℝ → ℂ} {h : ℝ} (hh : 0 ≤ h) {m : ℕ}
    (hF : ContinuousOn F (Icc 0 (m * h))) :
    (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) - (∫ t in (0 : ℝ)..m * h, F t) +
        ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h)) =
      ∑ j ∈ Finset.range m,
        (((h / 2 : ℝ) : ℂ) * (F (j * h) + F (j * h + h)) - ∫ t in (j * h)..(j * h + h), F t)

/-- **The composite trapezoid rule** (p. 17, corrected, NOTEBOOK N-09): for `F : ℝ → ℂ` of class
`C²` on `[0, L]`, `L = m h`, `h ≥ 0`,
`|h ∑_{j=1}^m F(jh) - ∫_0^L F + (h/2)(F(0) - F(L))| ≤ L h² sup_{[0,L]} |F''| / 12`. -/
theorem norm_trapezoid_le {F F' F'' : ℝ → ℂ} {h M : ℝ} {m : ℕ} (hh : 0 ≤ h)
    (hF : ∀ t ∈ Icc 0 (m * h), HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Icc 0 (m * h), HasDerivAt F' (F'' t) t)
    (hF'' : ContinuousOn F'' (Icc 0 (m * h))) (hM : ∀ t ∈ Icc 0 (m * h), ‖F'' t‖ ≤ M) :
    ‖(h : ℂ) * ∑ j ∈ Finset.Icc 1 m, F (j * h) - (∫ t in (0 : ℝ)..m * h, F t) +
        ((h / 2 : ℝ) : ℂ) * (F 0 - F (m * h))‖ ≤ m * h * h ^ 2 * M / 12

/-- The integrand `F(t) = exp(-(a+t)² - (b+t)² + iβt)` of Lemma 4.2 (p. 17), with `a = Re ξ`,
`b = Re η`, `β = √n α`. -/
noncomputable def gaussF (a b β t : ℝ) : ℂ := cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I)

/-- The derivative of the exponent of `gaussF`: `φ'(t) = -2(a+t) - 2(b+t) + iβ`. -/
noncomputable def gaussPhi' (a b β t : ℝ) : ℂ := -2 * (a + t) - 2 * (b + t) + β * I

/-- `F' = φ' F`. -/
noncomputable def gaussF' (a b β t : ℝ) : ℂ := gaussPhi' a b β t * gaussF a b β t

/-- `F'' = (φ'² + φ'') F = (φ'² - 4) F`. -/
noncomputable def gaussF'' (a b β t : ℝ) : ℂ := (gaussPhi' a b β t ^ 2 - 4) * gaussF a b β t

theorem hasDerivAt_gaussF (a b β t : ℝ) : HasDerivAt (gaussF a b β) (gaussF' a b β t) t

theorem hasDerivAt_gaussF' (a b β t : ℝ) : HasDerivAt (gaussF' a b β) (gaussF'' a b β t) t

theorem continuous_gaussF (a b β : ℝ) : Continuous (gaussF a b β)

theorem continuous_gaussF'' (a b β : ℝ) : Continuous (gaussF'' a b β)

theorem norm_gaussF (a b β t : ℝ) :
    ‖gaussF a b β t‖ = Real.exp (-(a + t) ^ 2 - (b + t) ^ 2)

theorem norm_gaussF_le_exp (a b β t : ℝ) : ‖gaussF a b β t‖ ≤ Real.exp (-(a + t) ^ 2)

theorem norm_gaussF_le_one (a b β t : ℝ) : ‖gaussF a b β t‖ ≤ 1

theorem norm_gaussF''_le (a b β t : ℝ) :
    ‖gaussF'' a b β t‖ ≤ (2 * |a + t| + 2 * |b + t| + |β|) ^ 2 + 4

theorem gaussF_zero (a b β : ℝ) : gaussF a b β 0 = ((Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ)

theorem integrable_gaussF (a b β : ℝ) : Integrable (gaussF a b β)

/-- The tail of the integral: `|∫_L^∞ F| ≤ e^{-(a+L)²}/(a+L)` when `a + L > 0`. -/
theorem norm_integral_Ioi_gaussF_le (a b β : ℝ) {L : ℝ} (hL : 0 < a + L) :
    ‖∫ t in Ioi L, gaussF a b β t‖ ≤ Real.exp (-(a + L) ^ 2) / (a + L)

/-- The sum of Lemma 4.2, written with `gaussF` and the step `h = γ/√n`. -/
theorem lemma42_sum_eq (γ a b β : ℝ) (n m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((γ / √n : ℝ) : ℂ) *
        cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I) =
      ((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * (γ / √n))

/-- The error of Lemma 4.2 = trapezoid error + right endpoint term - tail. -/
theorem lemma42_decomp (a b β h : ℝ) (m : ℕ) :
    (h : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * h) -
        ((∫ t in Ioi (0 : ℝ), gaussF a b β t) - ((h / 2 * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ)) =
      ((h : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * h) -
            (∫ t in (0 : ℝ)..m * h, gaussF a b β t) +
          ((h / 2 : ℝ) : ℂ) * (gaussF a b β 0 - gaussF a b β (m * h))) +
        ((h / 2 : ℝ) : ℂ) * gaussF a b β (m * h) - ∫ t in Ioi ((m : ℝ) * h), gaussF a b β t

/-- The trapezoid rule for `gaussF`, with `sup_{[0, mh]} |F''| ≤ (2|a| + 2|b| + |β| + 4mh)² + 4`. -/
theorem norm_trap_gaussF_le (a b β : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    ‖(h : ℂ) * ∑ j ∈ Finset.Icc 1 m, gaussF a b β (j * h) -
          (∫ t in (0 : ℝ)..m * h, gaussF a b β t) +
        ((h / 2 : ℝ) : ℂ) * (gaussF a b β 0 - gaussF a b β (m * h))‖ ≤
      m * h * h ^ 2 * ((2 * |a| + 2 * |b| + |β| + 4 * (m * h)) ^ 2 + 4) / 12

/-- The cut-off point `L = ⌊√n log n⌋₊ · γ/√n` satisfies `L ≤ γ log n`. -/
theorem floor_mul_step_le {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n) ≤ γ * Real.log n

/-- The cut-off point `L = ⌊√n log n⌋₊ · γ/√n` satisfies `L > γ log n - γ/√n`. -/
theorem sub_lt_floor_mul_step {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    γ * Real.log n - γ / √n < (⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n)

/-- The trapezoid part of the error of Lemma 4.2: `≤ (γ³((2+4γ)²+4)/12) S² log n / n`,
`S = |a| + |b| + |β| + log n`. -/
theorem lemma42_trap_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hlog : 1 ≤ Real.log n) (a b β : ℝ) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, gaussF a b β (j * (γ / √n)) -
          (∫ t in (0 : ℝ)..⌊√n * Real.log n⌋₊ * (γ / √n), gaussF a b β t) +
        ((γ / √n / 2 : ℝ) : ℂ) *
          (gaussF a b β 0 - gaussF a b β (⌊√n * Real.log n⌋₊ * (γ / √n)))‖ ≤
      γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 * (|a| + |b| + |β| + Real.log n) ^ 2 *
        Real.log n / n

/-- The right endpoint term and the tail `∫_L^∞` of Lemma 4.2 are `≤ (γ/2 + 1)/n` when
`a ≥ -(γ/2) log n` (then `a + L ≥ (γ/4) log n`). -/
theorem lemma42_endpoint_tail_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : (16 : ℝ) ≤ n)
    (hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n) {a : ℝ} (ha : -(γ / 2 * Real.log n) ≤ a)
    (b β : ℝ) :
    ‖((γ / √n / 2 : ℝ) : ℂ) * gaussF a b β (⌊√n * Real.log n⌋₊ * (γ / √n))‖ +
        ‖∫ t in Ioi ((⌊√n * Real.log n⌋₊ : ℝ) * (γ / √n)), gaussF a b β t‖ ≤
      (γ / 2 + 1) / n

/-- Lemma 4.2 for one `n`, with explicit constant `C₀ = γ³((2+4γ)² + 4)/12 + γ/2 + 1`, under
`n ≥ 16` and `log n ≥ 4/γ + 16/γ²`.  Only the lower bound on `a` is used. -/
theorem lemma42_bound {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : (16 : ℝ) ≤ n)
    (hlog : 4 / γ + 16 / γ ^ 2 ≤ Real.log n) {a b β : ℝ} (ha : -(γ / 2 * Real.log n) ≤ a) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, gaussF a b β (j * (γ / √n))
        - ((∫ t in Ioi (0 : ℝ), gaussF a b β t)
          - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
      (γ ^ 3 * ((2 + 4 * γ) ^ 2 + 4) / 12 + γ / 2 + 1) *
        (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n

/-- **Lemma 4.2, corrected** (p. 17; NOTEBOOK N-09, N-17).  With `h = γ/√n`,
`m = ⌊√n log n⌋₊`, uniformly for `a, b ≥ -(γ/2) log n` and `β ∈ ℝ`:
`h ∑_{j=1}^m F(jh) = ∫_0^∞ F - (γ/(2√n)) e^{-a²-b²} + O((|a|+|b|+|β|+log n)² log n / n)`.
The printed statement omits the endpoint term `-(γ/(2√n)) e^{-a²-b²}` (the TeX has it, with the
wrong sign in its Euler–Maclaurin display) and claims uniformity for all `ξ, η ∈ ℂ`. -/
theorem lemma42 {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ, -(γ / 2 * Real.log n) ≤ a →
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n

/-- `log^k n / √n → 0`. -/
theorem tendsto_log_pow_div_sqrt (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ k / √n) atTop (𝓝 0)

/-- For `a = b = -c`, `β = 0` the integrand is the real Gaussian `e^{-2(t-c)²}`. -/
theorem gaussF_neg_neg_zero (c t : ℝ) :
    gaussF (-c) (-c) 0 t = ((Real.exp (-2 * (t - c) ^ 2) : ℝ) : ℂ)

/-- `∫_0^∞ e^{-2(t-c)²} dt ≥ ∫_c^{c+1} e^{-2(t-c)²} dt ≥ e^{-2}` for `c ≥ 0`. -/
theorem exp_neg_two_le_integral_Ioi {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-2) ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (t - c) ^ 2)

/-- For `a = b = -2γ log n`, `β = 0` the Riemann sum is `≤ 1/(2γ log n)`: every node lies at
distance `≥ γ log n` to the left of the peak. -/
theorem norm_sum_gaussF_neg_neg_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hlog : 0 < Real.log n) :
    ‖((γ / √n : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊,
        gaussF (-(2 * γ * Real.log n)) (-(2 * γ * Real.log n)) 0 (j * (γ / √n))‖ ≤
      1 / (2 * γ * Real.log n)

/-- **Lemma 4.2 as stated ("uniformly for `ξ, η ∈ ℂ`") is false** (p. 17; NOTEBOOK N-09):
for `a = b = -2γ log n`, `β = 0` the sum is `O(e^{-2γ² log² n})` while `∫_0^∞ F ≥ e^{-2}`,
and the right side tends to `0`.  (The endpoint term is the corrected one; without it the
statement is false as well, see `lemma42_printed_endpoint_false`.) -/
theorem lemma42_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ,
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n

/-- **Lemma 4.2 exactly as printed in the PDF is false** (p. 17; NOTEBOOK N-09): without the
endpoint term `-(γ/(2√n)) e^{-a²-b²}` the estimate fails already at `a = b = β = 0`, even in the
corrected range `a, b ≥ -(γ/2) log n`: the error is `γ/(2√n) + O(log³ n / n)`. -/
theorem lemma42_printed_endpoint_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ, -(γ / 2 * Real.log n) ≤ a →
      -(γ / 2 * Real.log n) ≤ b →
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I)‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n
```

## 6. NOTEBOOK candidates (checked against the PDF, p. 16–17)

1. **N-09 needs one correction: the PDF *statement* of Lemma 4.2 has no endpoint term either.**
   p. 17 (verified on a 200 dpi rendering): "`Σ_{j=1}^{m_n} … = ∫_0^∞ e^{-(Reξ+t)²-(Reη+t)²+i√nαt} dt
   + O((|Reξ| + |Reη| + √n|α| + log n)² log n / n)`". N-09 currently says "the lemma's endpoint term
   `-(γ₀/(2√n)) e^{…}` is right" — that describes the TeX (line 544), not the print. In the PDF
   the term is missing both in the statement and in the Euler–Maclaurin display, so the printed
   lemma is false already for `ξ = η = 0`, `α = 0`: the error is `γ₀/(2√n) + O(log³n/n)`, not
   `O(log³n/n)` (rv0 D4 has the numbers). Formal: `lemma42_printed_endpoint_false`.
2. **N-09, the displayed estimate.** p. 17: `|(1/m_n) Σ g_n(j/m_n) - ∫_0^1 g_n| ≤ sup|g_n''|/(12m_n²)`
   is false (`g(t) = t`); correct: subtract `(g(1) - g(0))/(2m)` inside. The TeX has
   `+(g(1)-g(0))/(2m)` (wrong sign) and `Q(z₀)` for `ΔQ(z₀)`.
3. **N-09, uniformity.** "Uniformly for `ξ, η ∈ ℂ`" is false: `a = b = -2γ₀ log n`, `α = 0` gives a
   sum `≈ 0` and an integral `≈ √(π/2)` (formal: `lemma42_printed_false`, which uses this choice;
   N-09's "Formalization" line mentions `Re ξ = Re η = -γ₀ m/√n` — please update). Remark: rv0 D4
   gives `≈ √(π/8)` for `-2γ₀ log n`; `√(π/8)` is the value for `a = b = -L = -m_nγ₀/√n` (peak at
   the cut-off); for `-2γ₀ log n` the value is `√(π/2)`. Numerically (`γ = 1`, `a = b = -L`,
   `β = 0`) the error is 0.577, 0.611, 0.622 at `n = 10², 10³, 10⁴` (→ `√(π/8) = 0.6267`).
4. **N-09, simplification (new).** Only *one* real part needs a lower bound: the cut-off is
   negligible as soon as `Re ξ ≥ -(1-ε)γ₀ log n` *or* `Re η ≥ -(1-ε)γ₀ log n`, because
   `|f_n(t)| ≤ e^{-(Re ξ + γ₀ t)²}`; the second-derivative bound needs no lower bound (`|f_n| ≤ 1`).
5. **Nodes (rv0 D4).** p. 17: with `g_n(t) = f_n(t log n)`, `g_n(j/m_n) = f_n(j log n/m_n)`, which
   equals `f_n(j/√n)` only if `m_n = √n log n` exactly. Fix: trapezoid rule with step `1/√n` on
   `[0, m_n/√n]` directly (as here), or `g_n(t) = f_n(t m_n/√n)`.
6. **Second derivative (clarification).** "`sup_{[0, log n]} |f_n''| = O((|Re ξ| + |Re η| + √n|α| + log n)²)`":
   `f_n'' = γ₀²((−2(Re ξ+γ₀t) − 2(Re η+γ₀t) + i√nα)² − 4) f_n` and `|f_n| ≤ 1`, so
   `|f_n''| ≤ γ₀²((2|Re ξ| + 2|Re η| + √n|α| + 4γ₀ log n)² + 4)`; the `+4` is absorbed for
   `log n ≥ 1`.
7. **Tail (clarification).** "changing the integration bound from log n to ∞ yields a contribution
   that goes to 0 faster than any power of n": true under item 4's condition (we get
   `≤ e^{-(γ₀ log n/4)²}` for `Re ξ ≥ -(γ₀/2) log n`), false without it (item 3).

## 7. Requests

1. **`lemma42`: unused hypothesis — RESOLVED by the coordinator: option (a), the hypothesis on `b`
   is dropped from the pinned statement (stronger theorem).** Original request: `-(γ / 2 * Real.log n) ≤ b` is not needed (NOTEBOOK
   candidate 4); the unused-variables linter flags it (checked with `scripts/lbuild`). Options:
   (a) drop it from the pinned statement (a stronger theorem; the glue of §3.5 then has no `hb`),
   or (b) keep the symmetric statement and allow the binder `_`. The scaffold keeps the pinned
   form and leaves `lemma42` as `sorry`.
2. **New theorem `lemma42_printed_endpoint_false`** (§4.5): the PDF form of Lemma 4.2 is false
   even in the corrected range. The pinned `lemma42_printed_false` refutes the TeX form (with
   endpoint term) under the printed uniformity. Consider pinning it / marking it ★ and adding it
   to the README table (row "Lemma 4.2").
3. `tendsto_log_pow_div_sqrt` is used by M11; `Printed.lean` imports `RiemannSum.lean` (README §3:
   M11 depends on M10 too).

## Review rv2 (applied by the coordinator)

`reviews/rv2_M10_M11.md`: M10 minor fixes. For implementers:
- F7: in §4.5 pass `h0` once: `H' n hn₁ 0 0 0 h0` (the pinned `lemma42` has no hypothesis on `b`).
- F8: in §4.3 write `hf.intervalIntegrable` (no explicit arguments).
- F10: `lemma42_printed_endpoint_false` is pinned (main result); ignore the paragraph
  "Problem: hb" and the resolved Requests.
- F11: §4.4 (D) uses `norm_trapezoid_le` and the tail bounds of §4.2.

## Implementation notes

All 25 `sorry`s of `RiemannSum.lean` are replaced; the proofs follow the blueprint with these
deviations / additions.
- New helpers: `one_le_log_of_sixteen_le` (`n ≥ 16 → 1 ≤ log n`, from `Real.exp_one_lt_d9`) and
  `printed_false_aux` (the final `linarith` step of `lemma42_printed_false`).
- `lemma42_printed_false`: the contradiction is `exp(-2) ≤ ‖I‖ ≤ ‖S‖ + ‖D‖ + ‖E‖ < 3/4 exp(-2)`
  (all three of `S`, `E`, `D` are `< exp(-2)/4`), slightly simpler than the final line of §4.4.
- `lemma42_printed_endpoint_false`: `H'` is applied with a single `h0` (rv2 F7).
- Some `norm_num`/`field_simp` closers of the blueprint were replaced by explicit `rw` chains;
  no mathematical change.
