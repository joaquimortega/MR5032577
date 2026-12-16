# M08 — The complementary error function (`CountingStatistics/Erfc.lean`)

**Paper pages.** p. 8 (definition of `erfc`), p. 17 (the unnumbered closed form at the bottom of the
page), p. 18 ((27)), p. 21 (the integral in the proof of
Lemma 1.4). Section 6 (pp. 31–33) uses the toolbox through M09.

**Status.** Every declaration of `Erfc.lean` is **proved** in the scaffold (no `sorry`; the file
builds without warnings). Implementers have nothing to do in this module; the proofs below document
what the Lean code does, for the referees and for M09/M11.

**Depends on.** M00 `Defs.lean`: `CS.erfc`. Mathlib only (Gaussian integrals
`integral_cexp_quadratic`, `integrable_cexp_quadratic`, `integral_gaussian_Ioi`,
`integrable_exp_neg_mul_sq`, `integrable_mul_exp_neg_mul_sq`; substitutions
`integral_comp_mul_left_Ioi`, `integral_comp_neg_Ioi`, `integral_comp_neg_Iic`,
`integral_add_left_eq_self`; FTC `integral_Ioi_of_hasDerivAt_of_tendsto`,
`intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_interval_add_Ioi`,
`intervalIntegral.integral_Iic_add_Ioi`; `continuousAt_of_dominated`).

**Provides** (used by M09 `EdgeIntegrals.lean`, M11 `Printed.lean`):
`integral_Ioi_comp_add`, `norm_cexp_neg_add_sq`, `integrable_cexp_neg_add_sq`,
`integral_cexp_neg_add_sq`, `erfc_ofReal`, `erfc_ofReal_im`, `ofReal_re_erfc`, `re_erfc_ofReal`,
`integral_Ioi_exp_neg_sq`, `re_erfc_eq_integral_add`, `erfc_zero`, `erfc_conj`, `erfc_add_erfc_neg`,
`re_erfc_mul_I`, `erfc_eq_exp_mul_integral`, `norm_erfc_le`, `continuous_erfc`,
`integral_cexp_neg_add_mul_sq`, `re_erfc_add_re_erfc_neg`, `re_erfc_nonneg`, `re_erfc_le_two`,
`re_erfc_le_exp`, `re_erfc_le_one`, `one_le_re_erfc`, `hasDerivAt_re_erfc`,
`hasDerivAt_re_erfc_neg`, `continuous_re_erfc`, `strictAnti_re_erfc`, `tendsto_re_erfc_atTop`,
`tendsto_re_erfc_atBot`, `re_erfc_pos`, `integrable_exp_neg_mul_add_sq`,
`integral_Ioi_exp_neg_mul_add_sq`, `integral_Iic_exp_neg_mul_add_sq`, `re_erfc_mul_erfc_neg`,
`re_erfc_mul_erfc_neg_nonneg`, `re_erfc_mul_erfc_neg_le`, `continuous_re_erfc_mul_erfc_neg`,
`integrable_re_erfc_mul_erfc_neg`; pinned: `erfc_ofReal`, `re_erfc_mul_I`, `integral_exp_quadratic_eq_erfc`,
`integral_exp_quadratic_eq_erfc_printed_false`, `lemma14_integral`, `lemma14_integral_not_isBigO`.

## 1. Overview

`CS.erfc ζ = (2/√π) ∫_{t>0} e^{-(ζ+t)²} dt` is the paper's `(2/√π)∫_ζ^∞ e^{-z²} dz` along the
horizontal half-line from `ζ` (the paper does not say which path; every path that ends in the
sector `|arg z| < π/4` gives the same entire function, so this is only a clarification). With this
definition no contour integration is needed anywhere in M08/M09:

* `erfc ζ + erfc(-ζ) = 2` because the two half-lines `ζ + [0,∞)` and `ζ + (-∞,0]` make up the line
  `ζ + ℝ`, on which `∫ e^{-z²} = √π` (Mathlib's `integral_cexp_quadratic`, which already contains
  the contour shift).
* `Re erfc(iy) = 1` follows from this and `erfc(conj ζ) = conj(erfc ζ)` (instead of the Gaussian
  cosine transform `∫_0^∞ e^{-t²} cos(2yt) dt = (√π/2) e^{-y²}`).
* The closed form of p. 17 is completing the square plus the real substitution `u = √2 t`.

Real `erfc`: we never introduce a real-valued function; `(erfc x).re` with `x : ℝ` coerced to `ℂ`
is the real error function. Elaboration note: `erfc (√2 * x)` elaborates to `erfc (↑√2 * ↑x)` and
`erfc (-t)` to `erfc (-↑t)`; the lemmas with arguments written `(erfc (y : ℝ)).re` take
`erfc ↑y`; `push_cast` / `Complex.ofReal_mul` / `Complex.ofReal_neg` convert.

## 2. Proofs

### 2.1 Gaussian integrals with a complex shift

**`integral_Ioi_comp_add`** (Mathlib has no translation lemma for `Ioi`):
`∫_{t>a} f(c+t) dt = ∫_{u>c+a} f(u) du`. Write both sides as integrals over `ℝ` of indicators
(`integral_indicator measurableSet_Ioi`), apply `integral_add_left_eq_self` to the right side
(`∫ g = ∫ g(c + t) dt`), and compare pointwise: `c + a < c + t ↔ a < t` (`add_lt_add_iff_left`).

**`norm_cexp_neg_add_sq`**: `|e^{-(ζ+t)²}| = e^{Re(-(ζ+t)²)}` (`Complex.norm_exp`) and
`Re(-(ζ+t)²) = (Im ζ)² - (Re ζ + t)²`; `Real.exp_add`.

**`integrable_cexp_neg_add_sq`**: `-(ζ+t)² = -1·t² + (-2ζ)t + (-ζ²)`; `integrable_cexp_quadratic`
with `b = 1`.

**`integral_cexp_neg_add_sq`**: `integral_cexp_quadratic` with `b = -1`, `c = -2ζ`, `d = -ζ²` gives
`(π/1)^{1/2} e^{d - c²/(4b)} = π^{1/2}`; `Complex.ofReal_cpow` and `Real.sqrt_eq_rpow` turn
`(π : ℂ)^{(1/2 : ℂ)}` into `↑√π`.

### 2.2 `erfc` on `ℂ`

**`erfc_ofReal`** (pinned): `integral_Ioi_comp_add` with `f u = e^{-u²}`, `a = 0`, `c = x`, then
`integral_complex_ofReal` (`∫ ↑(g t) = ↑(∫ g)`). **`erfc_ofReal_im`**, **`ofReal_re_erfc`**,
**`re_erfc_ofReal`**, **`integral_Ioi_exp_neg_sq`**, **`re_erfc_eq_integral_add`**: immediate
rewritings of `erfc_ofReal` (the last one with `integral_Ioi_comp_add` again).

**`erfc_zero`**: `erfc_ofReal 0` and `integral_gaussian_Ioi 1` (`∫_{t>0} e^{-t²} = √π/2`).

**`erfc_conj`**: `conj(e^{-(ζ+t)²}) = e^{-(conj ζ + t)²}` (`Complex.exp_conj`, `map_neg`, `map_pow`,
`map_add`, `Complex.conj_ofReal`) and `integral_conj`.

**`erfc_add_erfc_neg`**: `erfc(-ζ) = (2/√π)∫_{t>0} e^{-(ζ-t)²} = (2/√π)∫_{t≤0} e^{-(ζ+t)²}`
(`integral_comp_neg_Ioi`), so `erfc ζ + erfc(-ζ) = (2/√π) ∫_ℝ e^{-(ζ+t)²}`
(`intervalIntegral.integral_Iic_add_Ioi` with `integrable_cexp_neg_add_sq`) `= (2/√π)√π = 2`.

**`re_erfc_mul_I`** (pinned): `-(iy) = conj(iy)`, so `erfc(iy) + conj(erfc(iy)) = 2`
(`erfc_add_erfc_neg`, `erfc_conj`), i.e. `2 Re erfc(iy) = 2` (`Complex.add_conj`).

**`erfc_eq_exp_mul_integral`**: `-(ζ+t)² = -ζ² + (-(2ζt) - t²)`, `Complex.exp_add`,
`integral_const_mul`. (Used by M09 to identify `erfc((s+iθ)/√2)` with a Fourier transform.)

**`norm_erfc_le`**: `‖∫ g‖ ≤ ∫ ‖g‖` and `norm_cexp_neg_add_sq`, then `re_erfc_eq_integral_add`.

**`continuous_erfc`**: `continuousAt_of_dominated` at each `ζ₀`, for `ζ` in the ball `B(ζ₀, 1)`,
with the majorant `e^M e^{-t²/2}`, `M = (|Im ζ₀|+1)² + (|Re ζ₀|+1)²`: by `norm_cexp_neg_add_sq` it
suffices that `(Im ζ)² - (Re ζ + t)² ≤ M - t²/2`, which follows from `(Im ζ)² ≤ (|Im ζ₀|+1)²`,
`(Re ζ)² ≤ (|Re ζ₀|+1)²` and `(a + t)² ≥ t²/2 - a²` (i.e. `(t + 2a)² ≥ 0`).

**`integral_cexp_neg_add_mul_sq`**: `integral_comp_mul_left_Ioi` with `g u = e^{-(ζ+u)²}`, `b = k`:
`∫_{t>0} g(kt) = k⁻¹ ∫_{u>0} g(u) = k⁻¹ (√π/2) erfc ζ`.

### 2.3 `erfc` on `ℝ`

* **`re_erfc_add_re_erfc_neg`**: real part of `erfc_add_erfc_neg`.
* **`re_erfc_nonneg`**: `re_erfc_ofReal` and `setIntegral_nonneg`. **`re_erfc_le_two`**: from the two.
* **`re_erfc_le_exp`** (`x ≥ 0`): `(x+t)² ≥ x² + t²` for `x, t ≥ 0`, so
  `∫_{t>0} e^{-(x+t)²} ≤ e^{-x²} ∫_{t>0} e^{-t²} = e^{-x²} √π/2` (`setIntegral_mono_on`,
  `integral_gaussian_Ioi`). **`re_erfc_le_one`**, **`one_le_re_erfc`**: consequences.
* **`hasDerivAt_re_erfc`**: `erfc x = (2/√π)(∫_{t>0} e^{-t²} - ∫_0^x e^{-t²})`
  (`intervalIntegral.integral_interval_add_Ioi`) and `intervalIntegral.integral_hasDerivAt_right`.
  **`hasDerivAt_re_erfc_neg`**: chain rule with `hasDerivAt_neg`.
* **`continuous_re_erfc`**, **`strictAnti_re_erfc`** (`strictAnti_of_deriv_neg`),
  **`tendsto_re_erfc_atTop`** (squeeze `0 ≤ erfc x ≤ e^{-x²}`), **`tendsto_re_erfc_atBot`**
  (`erfc x = 2 - erfc(-x)`), **`re_erfc_pos`** (`erfc x > erfc (x+1) ≥ 0`).

### 2.4 Gaussian integrals over half-lines

**`integral_Ioi_exp_neg_mul_add_sq`** (`c > 0`):
`∫_{x>a} e^{-c(x+b)²} dx = (√π/(2√c)) erfc(√c (a+b))`: `e^{-c y²} = e^{-(√c y)²}`; translate by `b`
(`integral_Ioi_comp_add`), substitute `u = √c y` (`integral_comp_mul_left_Ioi`), and
`integral_Ioi_exp_neg_sq`. **`integral_Iic_exp_neg_mul_add_sq`**: reflect (`integral_comp_neg_Iic`)
and apply the previous lemma with `b ↦ -b`. **`integrable_exp_neg_mul_add_sq`**:
`integrable_exp_neg_mul_sq` translated (`Integrable.comp_add_right`).

### 2.5 `E(t) = erfc(t) erfc(-t)`

**`re_erfc_mul_erfc_neg`**: both factors are real (`erfc_ofReal_im`), so `Re(uv) = Re u Re v`.
**`re_erfc_mul_erfc_neg_le`**: `E(t) ≤ 2 e^{-t²}`: for `t ≥ 0`, `erfc t ≤ e^{-t²}` and
`erfc(-t) ≤ 2`; for `t ≤ 0` symmetrically. **`continuous_re_erfc_mul_erfc_neg`**,
**`integrable_re_erfc_mul_erfc_neg`** (`Integrable.mono'` against `2 e^{-t²}`).

### 2.6 The closed form of p. 17

**`neg_add_sq_sub_add_sq`** (completing the square, as an identity in `ℂ`): with
`K = -(a-b)²/2 - iβ(a+b)/2 - β²/8` and `ζ = (a+b)/√2 - iβ/(2√2) = √2 c`, `c = (a+b)/2 - iβ/4`,
`-(a+t)² - (b+t)² + iβt = K - (ζ + √2 t)²`. Check: `(ζ + √2t)² = 2(c+t)² = 2c² + 4ct + 2t²`,
`2c² = (a+b)²/2 - iβ(a+b)/2 - β²/8`, `4ct = 2(a+b)t - iβt`, and
`K - 2c² = -(a-b)²/2 - (a+b)²/2 = -a² - b²`. Lean: rewrite `(a+b)/√2 = √2·(a+b)/2` and
`β/(2√2) i = √2·(β/4) i` (`field_simp` and `√2² = 2`), factor `√2`, `ring_nf`, `I_sq`.

**`integral_exp_quadratic_eq_erfc`** (pinned): pointwise `e^{K - (ζ+√2t)²} = e^K e^{-(ζ+√2t)²}`,
`integral_const_mul`, `integral_cexp_neg_add_mul_sq ζ (k := √2)`; the constant
`(2√2/√π)·(√π/(2√2)) = 1` (`field_simp`).

**`integral_exp_quadratic_eq_erfc_printed_false`** (pinned): if the printed identity held for `a = b = 0`, `β = 2`,
comparing with `integral_exp_quadratic_eq_erfc` gives `e^{-1/2} erfc(-i/√2) = e^{1/2} erfc(-i/√2)`; since
`Re erfc(-i/√2) = 1` (`re_erfc_mul_I`), `erfc(-i/√2) ≠ 0` and `e^{-1/2} = e^{1/2}`, false.

### 2.7 The integral in the proof of Lemma 1.4 (p. 21)

**`integral_Ioi_add_mul_exp_neg_two_mul_add_sq`**: `∫_{t>0} (x+t) e^{-2(x+t)²} dt = e^{-2x²}/4` by
`integral_Ioi_of_hasDerivAt_of_tendsto` with antiderivative `-e^{-2(x+t)²}/4` (which tends to `0`);
integrability from `integrable_mul_exp_neg_mul_sq` translated.

**`lemma14_integral`** (pinned): `t = (x+t) - x`; the first part is the previous lemma, the second
is `x ∫_{t>0} e^{-2(t+x)²} = x (√π/(2√2)) erfc(√2 x)` (`integral_Ioi_exp_neg_mul_add_sq` with
`c = 2`, `a = 0`, `b = x`).

**`le_lemma14_integral`** (`x ≤ 0`): `erfc(√2 x) ≥ 1` (`one_le_re_erfc`) and `-x ≥ 0`, so the
integral is `≥ e^{-2x²}/4 + (√π/(2√2))(-x) ≥ (√π/(2√2))|x|`.

**`lemma14_integral_not_isBigO`** (pinned): if `F = O(e^{-2x²})` at `-∞`, then `F → 0` there
(`IsBigO.trans_tendsto`, `e^{-2x²} → 0` at `atBot`), but `F(x) ≥ √π/(2√2) > 0` for `x ≤ -1`.

## 3. Lean statements

Generated from `CountingStatistics/Erfc.lean` (statements and docstrings, proofs omitted).

```lean
/-- Translation invariance of Lebesgue measure on half-lines:
`∫_{t>a} f(c + t) dt = ∫_{u>c+a} f(u) du`. -/
theorem integral_Ioi_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a c : ℝ) : ∫ t in Ioi a, f (c + t) = ∫ u in Ioi (c + a), f u

/-- `|e^{-(ζ+t)²}| = e^{(Im ζ)²} e^{-(Re ζ + t)²}` for real `t`. -/
theorem norm_cexp_neg_add_sq (ζ : ℂ) (t : ℝ) :
    ‖cexp (-(ζ + t) ^ 2)‖ = Real.exp (ζ.im ^ 2) * Real.exp (-(ζ.re + t) ^ 2)

/-- `t ↦ e^{-(ζ+t)²}` is integrable on `ℝ`. -/
theorem integrable_cexp_neg_add_sq (ζ : ℂ) :
    Integrable (fun t : ℝ => cexp (-(ζ + t) ^ 2))

/-- `∫_ℝ e^{-(ζ+t)²} dt = √π` for every `ζ ∈ ℂ`. -/
theorem integral_cexp_neg_add_sq (ζ : ℂ) : ∫ t : ℝ, cexp (-(ζ + t) ^ 2) = (√π : ℝ)

/-- `erfc` of a real number `x` is `(2/√π) ∫_x^∞ e^{-t²} dt` (substitution `s = x + t`), the
usual real complementary error function (definition on p. 8). -/
theorem erfc_ofReal (x : ℝ) :
    erfc x = (((2 / √π) * ∫ t in Ioi x, Real.exp (-t ^ 2) : ℝ) : ℂ)

/-- `erfc` of a real number is real. -/
theorem erfc_ofReal_im (x : ℝ) : (erfc x).im = 0

/-- `erfc` of a real number is the coercion of its real part. -/
theorem ofReal_re_erfc (x : ℝ) : (((erfc x).re : ℝ) : ℂ) = erfc x

/-- The real part of `erfc x`, `x` real. -/
theorem re_erfc_ofReal (x : ℝ) : (erfc x).re = 2 / √π * ∫ t in Ioi x, Real.exp (-t ^ 2)

/-- `∫_x^∞ e^{-t²} dt = (√π/2) erfc x`. -/
theorem integral_Ioi_exp_neg_sq (x : ℝ) :
    ∫ t in Ioi x, Real.exp (-t ^ 2) = √π / 2 * (erfc x).re

/-- `erfc x = (2/√π) ∫_0^∞ e^{-(x+t)²} dt` (real form of the definition). -/
theorem re_erfc_eq_integral_add (x : ℝ) :
    (erfc x).re = 2 / √π * ∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2)

/-- `erfc 0 = 1`. -/
theorem erfc_zero : erfc 0 = 1

/-- `erfc (conj ζ) = conj (erfc ζ)`. -/
theorem erfc_conj (ζ : ℂ) : erfc (conj ζ) = conj (erfc ζ)

/-- `erfc ζ + erfc (-ζ) = 2` for every `ζ ∈ ℂ` (the two half-lines make up `ζ + ℝ`). -/
theorem erfc_add_erfc_neg (ζ : ℂ) : erfc ζ + erfc (-ζ) = 2

/-- `Re erfc(iy) = 1` for real `y` (`erfc` as defined on p. 8): `erfc(-iy) = conj (erfc (iy))` and
the two add up to `2`.  Used to show that the printed closed form of p. 17 is false. -/
theorem re_erfc_mul_I (y : ℝ) : (erfc (y * I)).re = 1

/-- `erfc ζ = (2/√π) e^{-ζ²} ∫_0^∞ e^{-2ζt - t²} dt` (expand the square). -/
theorem erfc_eq_exp_mul_integral (ζ : ℂ) :
    erfc ζ = ((2 / √π : ℝ) : ℂ) * cexp (-ζ ^ 2) *
      ∫ t in Ioi (0 : ℝ), cexp (-(2 * ζ * t) - t ^ 2)

/-- `|erfc ζ| ≤ e^{(Im ζ)²} erfc(Re ζ)`. -/
theorem norm_erfc_le (ζ : ℂ) : ‖erfc ζ‖ ≤ Real.exp (ζ.im ^ 2) * (erfc ζ.re).re

/-- `erfc` is continuous on `ℂ` (dominated convergence, locally uniform Gaussian majorant). -/
theorem continuous_erfc : Continuous erfc

/-- `∫_0^∞ e^{-(ζ + k t)²} dt = (√π / (2k)) erfc ζ` for `k > 0` (substitution `u = k t`). -/
theorem integral_cexp_neg_add_mul_sq (ζ : ℂ) {k : ℝ} (hk : 0 < k) :
    ∫ t in Ioi (0 : ℝ), cexp (-(ζ + k * t) ^ 2) = ((√π / (2 * k) : ℝ) : ℂ) * erfc ζ

/-- `erfc x + erfc (-x) = 2` (real parts). -/
theorem re_erfc_add_re_erfc_neg (x : ℝ) : (erfc x).re + (erfc (-x)).re = 2

/-- `erfc x ≥ 0` for real `x`. -/
theorem re_erfc_nonneg (x : ℝ) : 0 ≤ (erfc x).re

/-- `erfc x ≤ 2` for real `x`. -/
theorem re_erfc_le_two (x : ℝ) : (erfc x).re ≤ 2

/-- `erfc x ≤ e^{-x²}` for `x ≥ 0` (from `(x+t)² ≥ x² + t²`). -/
theorem re_erfc_le_exp {x : ℝ} (hx : 0 ≤ x) : (erfc x).re ≤ Real.exp (-x ^ 2)

/-- `erfc x ≤ 1` for `x ≥ 0`. -/
theorem re_erfc_le_one {x : ℝ} (hx : 0 ≤ x) : (erfc x).re ≤ 1

/-- `erfc x ≥ 1` for `x ≤ 0`. -/
theorem one_le_re_erfc {x : ℝ} (hx : x ≤ 0) : 1 ≤ (erfc x).re

/-- `d/dx erfc x = -(2/√π) e^{-x²}`. -/
theorem hasDerivAt_re_erfc (x : ℝ) :
    HasDerivAt (fun y : ℝ => (erfc y).re) (-(2 / √π * Real.exp (-x ^ 2))) x

/-- `d/dx erfc(-x) = (2/√π) e^{-x²}`. -/
theorem hasDerivAt_re_erfc_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => (erfc (-y)).re) (2 / √π * Real.exp (-x ^ 2)) x

/-- The real `erfc` is continuous. -/
theorem continuous_re_erfc : Continuous (fun x : ℝ => (erfc x).re)

/-- The real `erfc` is strictly decreasing. -/
theorem strictAnti_re_erfc : StrictAnti (fun x : ℝ => (erfc x).re)

/-- `erfc x → 0` as `x → +∞`. -/
theorem tendsto_re_erfc_atTop : Tendsto (fun x : ℝ => (erfc x).re) atTop (𝓝 0)

/-- `erfc x → 2` as `x → -∞`. -/
theorem tendsto_re_erfc_atBot : Tendsto (fun x : ℝ => (erfc x).re) atBot (𝓝 2)

/-- `erfc x > 0` for real `x`. -/
theorem re_erfc_pos (x : ℝ) : 0 < (erfc x).re

/-- `x ↦ e^{-c(x+b)²}` is integrable on `ℝ` for `c > 0`. -/
theorem integrable_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-c * (x + b) ^ 2))

/-- `∫_{x>a} e^{-c(x+b)²} dx = (√π/(2√c)) erfc(√c (a+b))` for `c > 0`. -/
theorem integral_Ioi_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ x in Ioi a, Real.exp (-c * (x + b) ^ 2) =
      √π / (2 * √c) * (erfc (√c * (a + b) : ℝ)).re

/-- `∫_{x<a} e^{-c(x+b)²} dx = (√π/(2√c)) erfc(-√c (a+b))` for `c > 0`. -/
theorem integral_Iic_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ x in Iic a, Real.exp (-c * (x + b) ^ 2) =
      √π / (2 * √c) * (erfc (-(√c * (a + b)) : ℝ)).re

/-- `Re (erfc t · erfc (-t)) = erfc(t) · erfc(-t)` (both factors are real). -/
theorem re_erfc_mul_erfc_neg (t : ℝ) :
    (erfc t * erfc (-t)).re = (erfc t).re * (erfc (-t)).re

/-- `erfc(t) erfc(-t) ≥ 0`. -/
theorem re_erfc_mul_erfc_neg_nonneg (t : ℝ) : 0 ≤ (erfc t * erfc (-t)).re

/-- `erfc(t) erfc(-t) ≤ 2 e^{-t²}`. -/
theorem re_erfc_mul_erfc_neg_le (t : ℝ) : (erfc t * erfc (-t)).re ≤ 2 * Real.exp (-t ^ 2)

/-- `t ↦ erfc(t) erfc(-t)` is continuous. -/
theorem continuous_re_erfc_mul_erfc_neg :
    Continuous (fun t : ℝ => (erfc t * erfc (-t)).re)

/-- `t ↦ erfc(t) erfc(-t)` is integrable on `ℝ`. -/
theorem integrable_re_erfc_mul_erfc_neg :
    Integrable (fun t : ℝ => (erfc t * erfc (-t)).re)

/-- Completing the square: `-(a+t)² - (b+t)² + iβt = K - (ζ + √2 t)²` with
`K = -(a-b)²/2 - iβ(a+b)/2 - β²/8` and `ζ = (a+b)/√2 - iβ/(2√2)`. -/
theorem neg_add_sq_sub_add_sq (a b β t : ℝ) :
    -((a : ℂ) + t) ^ 2 - (b + t) ^ 2 + β * t * I =
      (-(a - b) ^ 2 / 2 - β * (a + b) / 2 * I - β ^ 2 / 8) +
        -(((a + b) / √2 - β / (2 * √2) * I) + (√2 : ℝ) * t) ^ 2

/-- The closed form of `∫_0^∞ e^{-(a+t)²-(b+t)²+iβt} dt`, corrected (NOTEBOOK N-06): the
unnumbered display at the bottom of p. 17 (with `a = Re ξ`, `b = Re η`, `β = √n α`), called
The printed exponent `-a²/2 - b²/2 - i(a+b)β/2 + β²/8` must be
`-(a-b)²/2 - iβ(a+b)/2 - β²/8`. -/
theorem integral_exp_quadratic_eq_erfc (a b β : ℝ) :
    ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-(a - b) ^ 2 / 2 - β * (a + b) / 2 * I - β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I)

/-- The closed form at the bottom of p. 17 as printed is false (NOTEBOOK N-06): for
`a = b = 0`, `β = 2` it is `e` times the correct value, and `erfc(-i/√2) ≠ 0`. -/
theorem integral_exp_quadratic_eq_erfc_printed_false :
    ¬ ∀ a b β : ℝ, ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-a ^ 2 / 2 - b ^ 2 / 2 - (a + b) * β / 2 * I + β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I)

/-- `∫_0^∞ (x+t) e^{-2(x+t)²} dt = e^{-2x²}/4` (antiderivative `-e^{-2(x+t)²}/4`). -/
theorem integral_Ioi_add_mul_exp_neg_two_mul_add_sq (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (x + t) * Real.exp (-2 * (x + t) ^ 2) = Real.exp (-2 * x ^ 2) / 4

/-- The integral of the proof of Lemma 1.4 (p. 21):
`∫_0^∞ t e^{-2(x+t)²} dt = e^{-2x²}/4 - (√π/(2√2)) x erfc(√2 x)`. -/
theorem lemma14_integral (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2) =
      Real.exp (-2 * x ^ 2) / 4 - √π / (2 * √2) * x * (erfc (√2 * x)).re

/-- For `x ≤ 0` the integral of the proof of Lemma 1.4 is at least `(√π/(2√2)) |x|`. -/
theorem le_lemma14_integral {x : ℝ} (hx : x ≤ 0) :
    √π / (2 * √2) * (-x) ≤ ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2)

/-- The integral of the proof of Lemma 1.4 is not `O(e^{-2x²})` as `x → -∞`, contrary to the
claim on p. 21 (NOTEBOOK N-07): it is at least `(√π/(2√2)) |x|` for `x ≤ 0`. -/
theorem lemma14_integral_not_isBigO :
    ¬ (fun x : ℝ => ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2)) =O[atBot]
      (fun x => Real.exp (-2 * x ^ 2))
```

## 4. NOTEBOOK candidates

1. **(C) p. 8, definition of `erfc` for complex `ζ`.** "`erfc(ζ) = (2/√π)∫_ζ^∞ e^{-z²} dz`": the
   path is not specified. Any path from `ζ` that ends in `|arg z| < π/4` gives the same entire
   function; the formalization uses the horizontal ray `ζ + [0,∞)`
   (`erfc ζ = (2/√π)∫_0^∞ e^{-(ζ+t)²} dt`), with which `erfc ζ + erfc(-ζ) = 2`,
   `erfc(conj ζ) = conj(erfc ζ)` and the closed form below are proved without contour arguments.
2. **(E, confirms N-06) p. 17, the closed form (unnumbered).** Printed:
   `(2√2/√π)∫_0^∞ e^{-(a+t)²-(b+t)²+iβt} dt = (2√2/√π) e^{-a²/2-b²/2-(a+b)iβ/2+β²/4} ∫_0^∞ e^{-2(t+c)²} dt
   = e^{-a²/2-b²/2-(a+b)iβ/2+β²/8} erfc((a+b)/√2 - iβ/(2√2))` (`a = Re ξ`, `b = Re η`, `β = √n α`,
   `c = (a+b)/2 - iβ/4`). Correct: the exponent is `-(a-b)²/2 - iβ(a+b)/2 - β²/8` in both lines.
   So the printed exponent misses `+ab`, has `+β²/8` for `-β²/8`, and the middle line has a third,
   internally inconsistent value `+β²/4` (`= nα²/4`) where the last line has `nα²/8`. The factor
   `(2√2/√π)·(1/√2)(√π/2) = 1` and the argument of `erfc` are right. Counterexample
   (`integral_exp_quadratic_eq_erfc_printed_false`): `a = b = 0`, `β = 2`: printed `= e^{1/2} erfc(-i/√2)`, correct
   `= e^{-1/2} erfc(-i/√2)`, and `Re erfc(-i/√2) = 1`. Numerically (`a = 0.3`, `b = -0.7`,
   `β = 1.9`): left side `0.41525 + 0.49811i` = corrected form; printed form `1.26316 + 1.51522i`.
3. **(E, confirms N-06) p. 18, (27)** lacks the factor `½` (from
   `√2 n π^{-1/2} · √π/(2√2) = n/2`), consistently with Lemma 1.3.
4. **(N-07, precise form) p. 21.** `∫_0^∞ t e^{-2(x+t)²} dt = e^{-2x²}/4 - (√π/(2√2)) x erfc(√2x)` is
   right, but "`= O(e^{-2x²})`" is false as `x = Re ξ → -∞`: the integral is
   `≥ (√π/(2√2))|x|` for every `x ≤ 0` (`le_lemma14_integral`; numerically `3.7599` at `x = -3`).
   It is `O(e^{-2x²}/x²)` for `x → +∞`.
5. **(Equation numbers.)** In the printed paper (26) is `dist(z, S^c_{Q,τ}) = O(√(log n/n))`
   (p. 14), the closed form on p. 17 is unnumbered, and (27) is on p. 18. The blueprint's names
   "(26)" (`integral_exp_quadratic_eq_erfc`) refer to the p. 17 display; docstrings cite "the unnumbered display at
   the bottom of p. 17".

## 5. Requests

* README §1 table and §3: "Equation (26) (closed form …)" should read "the closed form on p. 17
  (unnumbered; called (26) in the blueprint)"; printed (26) is the condition on `dist(z, S^c)`.
  The pinned name `integral_exp_quadratic_eq_erfc` can stay.
* For M11 (`Printed.lean`): available bounds are `norm_erfc_le` (`|erfc ζ| ≤ e^{(Im ζ)²} erfc(Re ζ)`),
  `continuous_erfc`, `re_erfc_mul_I`, and the real toolbox of §2.3. Nothing else was requested.
