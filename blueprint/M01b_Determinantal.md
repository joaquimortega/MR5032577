# M01b — The eigenvalue law (3) as a determinantal process; identities (8) and (9)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** The instance `sigmaFinite_dA`
> (`Law.lean`) no longer exists: Lean infers `SigmaFinite dA` from the instance
> `CS.isAddHaarMeasure_dA` of `Kernel.lean` (the `dA` API is in `Kernel.lean`). Andreief's identity
> (`integrable_det_mul_det`, `integral_det_mul_det`, with `det_of_apply_eq_sum`,
> `det_mul_det_eq_sum` and Algebra's `sum_sum_sign_mul_prod`) is Tau Ceti's
> `MeasureTheory.integrable_det_mul_det` / `integral_det_mul_det`.

**Paper.** Marzo–Molag–Ortega-Cerdà, JLMS 113 (2026) e70462, **pp. 2–4**: the law (3) of the
eigenvalues, the correlation kernel (5), the orthonormality conditions (p. 3), the linear
statistic (7), and the identities (8), (9) (which the paper quotes as standard, N-25).

**Files.**
- `CountingStatistics/Determinantal/Algebra.lean`: pure algebra (Andreief's permutation sum,
  Vandermonde, the coefficients of `t` and `t²` in `det (1 + tM)` and in `∏ (1 + t aᵢ)`).
- `CountingStatistics/Determinantal/Andreief.lean`: Andreief's identity for `Measure.pi`, iterated
  integrals of separated sums, and the lintegral/Bochner conversion.
- `CountingStatistics/Determinantal/Law.lean`: the Gram matrix `gram`, the Vandermonde form of
  (3), the normalisation, `eigenvalueLaw` as a probability measure, the generating function, the
  first two moments, and the trace form of the variance.
- `CountingStatistics/Determinantal.lean`: the expansion of `|𝒦_n|²`, the bilinear identity, and
  the pinned (8), (9).

**Status.** Every declaration is **proved** except the two pinned theorems. Their proofs, which
are 5 and 12 lines long, are given verbatim in §3.4.4 and §3.4.9. They compile, but the
`unusedVariables` linter then flags `hQ : Continuous Q` in both: the hypothesis is not needed
(Request R1). They are therefore left `sorry` until the coordinator decides. `lbuild
CountingStatistics.Determinantal` succeeds with exactly two warnings, `declaration uses 'sorry'`,
at the two pinned theorems. The other `sorry` warnings it prints come from the stub
`Kernel.lean`, which is not this module's.

**Depends on.**
- M00 `Defs.lean`: `dA`, `weight`, `IsOrthonormalPolys` (fields `natDegree_eq`,
  `leadingCoeff_pos`, `integrable`, `orthonormal`), `corrKernel`, `kernelVariance`,
  `jointDensity`, `eigenvalueLaw`, `linearStatistic`, `numberVariance`.
- M01 `Kernel.lean`: imported, as in README §3, but **no declaration of it is used**. In
  particular neither `isReproducingFamily_corrKernel` (a family statement, `∀ n`, which cannot be
  instantiated at a single `n`) nor the reproducing property is needed.
- Mathlib only. Tau Ceti is not used: it has a discrete Cauchy–Binet formula
  (`TauCeti.det_mul_transpose_eq_sum_plucker_mul`) but no Andreief identity and nothing on the
  coefficients of `det (1 + tM)`.

**Provides** (for M06 `Bulk.lean`, M07b, M11 and the main theorems):
- `variance_linearStatistic` ★ (8)
- `numberVariance_eq_kernelVariance` ★ (9), used in the proofs of `theorem11`, `cor58`,
  `theorem11_ginibre`
- reusable: `isProbabilityMeasure_eigenvalueLaw`, `integral_eigenvalueLaw`,
  `integral_prod_eigenvalueLaw`, `memLp_linearStatistic`, `sigmaFinite_dA` (instance),
  `integral_det_mul_det` (Andreief), `lintegral_lintegral_ofReal_eq`.

## 1. Overview

Fix `n`, a potential `Q`, and `p : ℕ → ℂ[X]` with `IsOrthonormalPolys Q n p`. Write
`w = weight Q n = e^{-nQ}`, `μ = Measure.pi (fun _ : Fin n => dA)`, `κ = ∏_{j<n} lc(p_j)`, and
for a test function `h : ℂ → ℂ`

    G_h = gram Q n p h = [ ∫ p_j(x) conj(p_k(x)) w(x) h(x) dA(x) ]_{j,k<n}.

By orthonormality `G_1 = I`, and `G_{1+tg} = I + t G_g`.

**Route (not the paper's: the paper quotes (8), (9) as standard, N-25).** It uses neither the
correlation functions (4) nor Gaudin's lemma nor the reproducing property. Everything reduces to
finite sums and to one-variable integrals of products `p_j conj(p_k) w h`, which are integrable
by the field `integrable` of `IsOrthonormalPolys`.

1. *Vandermonde.* `det[p_j(z_i)] = κ ∏_{i<j}(z_j − z_i)`. Hence
   `jointDensity(z) ∏ h(z_i) = |κ|⁻² det[p_j(z_i) w(z_i) h(z_i)] · det[conj p_j(z_i)]`.
2. *Andreief.* For σ-finite `μ` and `F_j G_k ∈ L¹`:
   `∫ det[F_j(z_i)] det[G_j(z_i)] dμ^{⊗n} = n! det[∫ F_j G_k dμ]`. Expand both determinants by
   Leibniz, integrate the products by Fubini (`integral_fintype_prod_eq_prod`), and use
   `Σ_{σ,τ} sgn σ sgn τ ∏_i M_{σi,τi} = n! det M`.
3. Hence `∫ jointDensity · ∏ h(z_i) dμ = (n!/|κ|²) det G_h`. With `h = 1`:
   `Z_n = n!/|κ|² ∈ (0,∞)`. So `eigenvalueLaw Q n` is a probability measure, and
   `𝔼 ∏ h(z_i) = det G_h` (the generating function).
4. *Coefficients.* Take `h = 1 + t g` with `t ∈ ℂ`:
   `Σ_{S⊆[n]} 𝔼[∏_{i∈S} g(z_i)] t^{|S|} = 𝔼 ∏(1 + t g(z_i)) = det(I + t G_g)`.
   Both sides are polynomials in `t`, equal on `ℂ`, so their coefficients agree
   (`Polynomial.funext`).
   - Coefficient of `t`: `𝔼 Σ g(z_i) = tr G_g`.
   - Coefficient of `t²`: `2 e₂(G) = (tr G)² − tr(G²)`, so
     `𝔼(Σ g(z_i))² = tr G_{g²} + (tr G_g)² − tr(G_g²)`.
5. *Trace form of the variance.* For real bounded measurable `f`:
   `Var 𝔛_n(f) = tr G_{f²} − tr(G_f²)`.
6. *Kernel side.* `|𝒦_n(z,w)|² = Σ_{j,k} a_{jk}(z) a_{kj}(w)` with
   `a_{jk} = p_j conj(p_k) w`. Hence
   `∫∫ g₁(z) g₂(w) |𝒦_n(z,w)|² dA(w) dA(z) = tr(G_{g₁} G_{g₂})`, with no Fubini needed (iterated
   integrals of finite sums of products).
   - (8): `(f(z) − f(w))² = f(z)²·1 + 1·f(w)² + f(z)·(−2f(w))`, so the right side of (8) is
     `½(tr G_{f²} + tr G_{f²} − 2 tr(G_f²))`, which equals the trace form.
   - (9): `∫_A∫_{Aᶜ}|𝒦_n|² = tr(G_A G_{Aᶜ}) = tr(G_A(I − G_A)) = tr G_A − tr(G_A²)`, which is the
     trace form with `f = 𝟙_A`, since `𝟙_A² = 𝟙_A`. This proves (9) directly, without (8) and
     without the symmetry `|𝒦(z,w)| = |𝒦(w,z)|` or Tonelli's swap. The lintegral `kernelVariance`
     is converted by `ofReal_integral_eq_lintegral_ofReal`, and `numberVariance` (an `evariance`)
     by `ofReal_variance`.

**Hypotheses actually used.** Only `IsOrthonormalPolys Q n p`, the measurability and
boundedness of `f`, and the measurability of `A`. Measurability of the joint density comes from
its integrability (Andreief), via `integral_withDensity_eq_integral_toReal_smul₀`. Continuity of
`Q` is never used (R1).

**Edge cases.**
- `n = 0`: everything is uniform. `Fin 0 → ℂ` carries the Dirac measure, `jointDensity = 1`,
  `Z = 1`, `𝒦 = 0`, and both sides of (8), (9) are `0`. No case split is needed.
- `ℝ≥0∞` normalisation: `Z = ofReal(n!/|κ|²)` is neither `0` nor `⊤`
  (`sq_norm_prod_leadingCoeff_pos`).
- Junk values: every Bochner integral appearing is of an integrable function. The pinned right
  side of (8) is a genuine integral, by `integrable_sq_norm_corrKernel_right` and the boundedness
  of `f`.

## 2. Conventions in the files

- Plain files, `namespace CS`, Mathlib `open`s as in each file.
- Bounds on test functions are called `B` in the helper lemmas, because `C` is
  `Polynomial.C` under `open Polynomial`. The pinned statements keep `C`.
- Section variables:
  - `Algebra.lean`: `{R : Type*} [CommRing R]`; `{m : Type*} [Fintype m] [DecidableEq m]`
    (section `DetCoeff`); `{ι : Type*}` and later `[Fintype ι]` (section `ProdCoeff`).
  - `Andreief.lean`: `{α β : Type*}`; `[MeasurableSpace α] {μ : Measure α}`;
    `[MeasurableSpace β] {ν : Measure β}`.
  - `Law.lean`, `Determinantal.lean`: `{Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}`.

## 3. Proofs

All Mathlib names below were checked by compilation against the project's Mathlib
(`a7bad5ae`, Lean `v4.37.0-rc2`).

### 3.1 `Determinantal/Algebra.lean`

**3.1.1 `sum_sum_sign_mul_prod`** — `Σ_σ Σ_τ ε(σ) ε(τ) ∏_i M_{σi,τi} = n! det M`, where
`ε(σ) = ((sign σ : ℤ) : R)`.

Fix `σ`. We show `Σ_τ ε(σ)ε(τ) ∏_i M_{σi,τi} = det M`.
1. Write `det M = det Mᵀ = Σ_ρ ε(ρ) ∏_i M_{i,ρ i}` (`det_transpose`, `det_apply'`).
2. Reindex the sum over `τ` by `τ = ρ * σ`
   (`← Equiv.sum_comp (Equiv.mulRight σ)`, `Equiv.coe_mulRight`).
3. Then `∏_i M_{σi, ρ(σ i)} = ∏_j M_{j, ρ j}` (`Equiv.prod_comp σ (fun j => M j (ρ j))`).
4. `ε(ρσ) = ε(ρ)ε(σ)` (`Equiv.Perm.sign_mul`, `Units.val_mul`, `Int.cast_mul`).
5. `ε(σ)² = 1` (`Int.units_mul_self`), then `linear_combination`.

Summing over `σ`: `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_perm`,
`Fintype.card_fin`, `nsmul_eq_mul`.

**3.1.2 `det_eval_eq_prod_leadingCoeff_mul`** (Vandermonde for `deg p_j = j`). Only the degrees
are used, not monicity.
1. `Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials` (needs
   `natDegree ≤ j`) gives `[p_j(z_i)] = V(z) · [coeff (p_j) i]`.
2. Take determinants: `det_mul`, `det_vandermonde` (gives `∏_i ∏_{j ∈ Ioi i} (z_j − z_i)`, exactly
   the shape of `jointDensity`).
3. The coefficient matrix is upper triangular (`Matrix.matrixOfPolynomials_isUpperTriangular`),
   so its determinant is the product of the diagonal (`Matrix.det_of_isUpperTriangular`).
4. Its diagonal is `coeff (p_j) j = lc(p_j)` (`leadingCoeff`, `hdeg`).

**3.1.3 `eval_det_one_add_X_smul`** — `eval t (det(1 + X•M.map C)) = det(1 + t•M)`.
`← coe_evalRingHom`, `RingHom.map_det`, then entrywise
`by_cases h : i = j <;> simp [h] <;> ring`.

**3.1.4 `coeff_zero_det_one_add_X_smul`** — `coeff_zero_eq_eval_zero`, 3.1.3 at `t = 0`,
`det_one`.

**3.1.5 `coeff_two_det_one_add_X_smul_neg`** — Mathlib's
`coeff_det_one_add_X_smul_eq_sum_minors` gives `c₂(M) = Σ_{|s|=2} det M_{ss}`. For `|s| = 2`,
`det (−M)_{ss} = (−1)² det M_{ss}` (`submatrix_neg`, `Pi.neg_apply`, `det_neg`,
`Fintype.card_coe`, `Finset.mem_powersetCard`, `norm_num`).

**3.1.6 `det_one_add_X_smul_mul_neg`** — `det(1+XA)·det(1−XA) = expand₂ det(1 + X·(−M²))`,
where `A = M.map C`.
1. `(−N).map C = −(N.map C)` by `Matrix.ext`.
2. `(expand R 2).mapMatrix (1 + X•N') = 1 + X²•N'`, entrywise by `simp`.
3. `← det_mul`, `AlgHom.map_det`, `Matrix.map_mul`.
4. `(1 + XA)(1 + X(−A)) = 1 + X²(−(AA))`: `simp only [mul_add, add_mul, …,
   smul_mul_smul_comm, sq]`, then `abel`.

**3.1.7 `two_mul_coeff_two_det_one_add_X_smul`** — `2c₂(M) = (tr M)² − tr(M²)`.
1. Take the `X²` coefficient of 3.1.6.
2. Right side: `coeff_expand_mul` with `2 = 1·2` gives `c₁(−M²) = tr(−M²)`
   (`coeff_det_one_add_X_smul_one`).
3. Left side: `coeff_mul` and `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`, expanded by
   `Finset.sum_range_succ`, give `c₀c₂(−M) + c₁c₁(−M) + c₂c₀(−M)`.
4. Use `c₀ = 1` (3.1.4), `c₁ = tr` (Mathlib), `c₂(−M) = c₂(M)` (3.1.5), `trace_neg`, then
   `linear_combination h`.

**3.1.8 `prod_one_add_X_mul_C`** — `∏_{i∈s}(1 + X·C aᵢ) = Σ_{S⊆s} C(∏_S aᵢ) X^{|S|}`:
`Finset.prod_one_add`, `Finset.prod_mul_distrib`, `Finset.prod_const`, `map_prod`, `mul_comm`.

**3.1.9 `prod_one_add_X_mul_C_eq_det`** — `1 + X•(diagonal a).map C =
diagonal (1 + X·C aᵢ)` entrywise, then `det_diagonal`.

**3.1.10, 3.1.11 `coeff_one_prod_one_add_X_mul_C`, `two_mul_coeff_two_prod_one_add_X_mul_C`** —
apply 3.1.9, then `coeff_det_one_add_X_smul_one` (resp. 3.1.7), with `trace_diagonal` and
`diagonal_mul_diagonal`. These use `classical` because the statements carry no `DecidableEq`.

### 3.2 `Determinantal/Andreief.lean`

**3.2.1 `det_of_apply_eq_sum`** — `det [F_j(z_i)] = Σ_σ ε(σ) ∏_i F_{σi}(z_i)`:
`← det_transpose`, `det_apply'`, `rfl`.

**3.2.2 `det_mul_det_eq_sum`** — 3.2.1 twice, then `Finset.sum_mul_sum`,
`Finset.prod_mul_distrib`, `ring`.

**3.2.3 `integrable_det_mul_det`** — rewrite by 3.2.2. Each term is a constant times
`z ↦ ∏_i f_i(z_i)` with `f_i = F_{σi}·G_{τi} ∈ L¹(μ)`. Use `Integrable.fintype_prod`
(Mathlib, `MeasureTheory/Integral/Pi.lean`; needs `[SigmaFinite μ]`), `.const_mul`, and
`integrable_finsetSum` twice.

**3.2.4 `integral_det_mul_det`** (**Andreief**).
1. Rewrite by 3.2.2 and apply `integral_finsetSum` twice, with the integrability of 3.2.3.
2. Then `integral_const_mul` and
   `integral_fintype_prod_eq_prod (fun i x => F (σ i) x * G (τ i) x)`, which gives
   `∏_i (∫ F_j G_k)_{σi,τi}`.
3. Conclude with `← sum_sum_sign_mul_prod` (3.1.1).

**3.2.5–3.2.8 Separated sums.** For finite `s`, `u_i ∈ L¹(μ)`, `v_i ∈ L¹(ν)`:
- `integrable_sum_mul_right`: `w ↦ Σ uᵢ(z)vᵢ(w)` is integrable (`integrable_finsetSum`,
  `.const_mul`).
- `integral_sum_mul_right`: the inner integral is `Σ uᵢ(z) ∫vᵢ` (`integral_finsetSum`,
  `integral_const_mul`).
- `integrable_integral_sum_mul`: `z ↦ Σ uᵢ(z) ∫ vᵢ` is integrable (`.mul_const`).
- `integral_integral_sum_mul`: `∫∫ Σ uᵢ(z)vᵢ(w) = Σ (∫uᵢ)(∫vᵢ)`
  (`integral_finsetSum`, `integral_mul_const`).

No Fubini is involved: these are iterated integrals.

**3.2.9 `lintegral_lintegral_ofReal_eq`** — for `F ≥ 0` with integrable sections and integrable
inner integral: `∫⁻∫⁻ ofReal F = ofReal ∫∫ F`. Apply `ofReal_integral_eq_lintegral_ofReal`
outside (nonnegativity from `integral_nonneg`) and inside, using `lintegral_congr`.

### 3.3 `Determinantal/Law.lean`

**`sigmaFinite_dA`** (instance) — `dA ≤ volume`, since `(ofReal π)⁻¹ ≤ 1`.
`Measure.sigmaFinite_of_le volume`, `Measure.le_iff'`, `smul_apply`, `mul_le_of_le_one_left`,
`ENNReal.inv_le_one`, `ENNReal.one_le_ofReal`, `Real.pi_gt_three`. Note that
`SMul.sigmaFinite` only covers `ℝ≥0` scalars. See R2 for the duplication with M01's
`sFinite_dA`.

**`gram`** (definition, above). **`integrable_gram_integrand`** —
`(hp.integrable j j.isLt k k.isLt).mul_bdd hh.aestronglyMeasurable (ae_of_all _ hB)`.

**`gram_one`** — entrywise, `hp.orthonormal`, `Matrix.one_apply`, `Fin.val_inj`.
**`gram_const_mul`** — `← integral_const_mul`, `ring` (no integrability needed).
**`gram_one_add_mul`** — split the integrand into `…·1 + t(…·g)`, then `integral_add` (both
pieces integrable by `integrable_gram_integrand`), `integral_const_mul`, and `gram_one`
entrywise.

**`jointDensity_nonneg`** — `positivity`. **`sq_norm_prod_leadingCoeff_pos`** —
`pow_pos`, `norm_pos_iff`, `Finset.prod_ne_zero_iff`, `hp.leadingCoeff_pos` (needs
`open scoped ComplexOrder`).

**`ofReal_jointDensity_mul_prod`** — with `V = ∏_{i<j}(z_j − z_i)`:
- `det[p_j(z_i)] = κV` (3.1.2);
- `det[p_j(z_i)·(w(z_i)h(z_i))] = (∏_i w(z_i)h(z_i))·κV` (`← det_mul_column`, entrywise `ring`);
- `det[conj p_j(z_i)] = conj(κV)` (`RingHom.map_det` for `starRingEnd ℂ`, then `rfl`);
- `(jointDensity : ℂ) = ‖V‖²·∏ w(z_i)` (`norm_prod`, `Finset.prod_pow`, casts);
- `κV·conj(κV) = ‖κ‖²‖V‖²` (`Complex.mul_conj'`, `norm_mul`).

Conclude with `inv_mul_eq_iff_eq_mul₀`, `Finset.prod_mul_distrib`, and `linear_combination`.

**`integrable_jointDensity_mul_prod`, `integral_jointDensity_mul_prod`** — 3.2.3, 3.2.4 with
`F_j(x) = p_j(x)(w(x)h(x))` and `G_k(x) = conj p_k(x)`. The integrability of `F_j G_k` is
`integrable_gram_integrand` up to `ring`. Rewrite the integrand by `ofReal_jointDensity_mul_prod`
(`simp_rw`), then `integral_const_mul`. The Andreief matrix equals `gram Q n p h` entrywise
(`ring`). Finish with `push_cast` and `ring`.

**`integrable_jointDensity`** — the case `h = 1`, `.re`, `simp`.
**`integral_jointDensity`** — the case `h = 1` with `gram_one`, `det_one`,
`integral_complex_ofReal`, `exact_mod_cast`.
**`lintegral_jointDensity`** — `ofReal_integral_eq_lintegral_ofReal`.

**`isProbabilityMeasure_eigenvalueLaw`** — `smul_apply`,
`withDensity_apply _ MeasurableSet.univ`, `Measure.restrict_univ`, `lintegral_jointDensity`,
`ENNReal.inv_mul_cancel` (with `ENNReal.ofReal_pos` of `n!/|κ|² > 0` and
`ENNReal.ofReal_ne_top`).

**`integral_eigenvalueLaw`** — `integral_smul_measure`, then
`integral_withDensity_eq_integral_toReal_smul₀`. Its measurability side condition is
`(integrable_jointDensity hp).aemeasurable.ennreal_ofReal`: this is where continuity of `Q` is
avoided. Then `ENNReal.toReal_inv`, `ENNReal.toReal_ofReal`, `inv_div`, and pointwise
`toReal_ofReal (jointDensity_nonneg …)`.

**`integral_prod_eigenvalueLaw`** — `integral_eigenvalueLaw`, `Complex.real_smul`,
`integral_jointDensity_mul_prod`. The scalars cancel: `div_mul_div_comm`, `div_self`.

**`integrable_prod_eigenvalueLaw`** — `Integrable.of_bound` (probability measure) with the bound
`B^{|S|}`: `norm_prod`, `Finset.prod_le_prod₀` (not `Finset.prod_le_prod`, which is the monoid
version in this Mathlib). Measurability by `Finset.measurable_prod`, `measurable_pi_apply`.

**`sum_powerset_eq_det_one_add_X_smul`** — `Polynomial.funext`.
1. Right side: `eval t` is `det(1 + t G_g)` by 3.1.3, which is `det G_{1+tg}` by
   `gram_one_add_mul`, which is `𝔼 ∏(1 + t g(z_i))` by `integral_prod_eigenvalueLaw`. The bound
   is `‖1 + t g‖ ≤ 1 + ‖t‖B`: `norm_add_le`, `norm_mul`, `gcongr`.
2. Left side: `eval_finsetSum`, `eval_mul`/`eval_C`/`eval_pow`/`eval_X`,
   `← integral_mul_const`, `← integral_finsetSum` (integrability:
   `integrable_prod_eigenvalueLaw`).
3. Pointwise: `Finset.prod_one_add`, `Finset.prod_mul_distrib`, `Finset.prod_const`.

**`integrable_coeff_prod_eigenvalueLaw`, `integral_coeff_prod_eigenvalueLaw`** — rewrite
`coeff k ∏(1 + X C g(z_i))` by 3.1.8, `finsetSum_coeff`, `coeff_C_mul_X_pow` (the condition
`k = |S|` does not depend on `z`), then `integral_finsetSum` and `split_ifs`. For the second, use
`← sum_powerset_eq_det_one_add_X_smul`.

**`integral_sum_eigenvalueLaw`** — the case `k = 1`, with 3.1.10 and
`coeff_det_one_add_X_smul_one`.

**`integral_sum_sq_eigenvalueLaw`** — pointwise, `(Σg)² = Σg² + 2c₂(∏(1 + X C g))` (3.1.11).
Integrate with `integral_add` and `integral_const_mul`. Apply `integral_sum_eigenvalueLaw` to
`g²` (bound `B²`, `pow_le_pow_left₀`) and the case `k = 2`. Conclude with
`linear_combination two_mul_coeff_two_det_one_add_X_smul (gram Q n p g)`.

**`memLp_linearStatistic`** — `MemLp.of_bound`, bound `nB` (`Finset.abs_sum_le_sum_abs`,
`Finset.sum_le_sum`, `simp`).

**`ofReal_variance_linearStatistic`** — `ProbabilityTheory.variance_eq_sub` with
`memLp_linearStatistic`, casts (`← integral_complex_ofReal`), then the two moment lemmas with
`g = ofReal ∘ f` (`‖(f x : ℂ)‖ = |f x|`: `Complex.norm_real`, `Real.norm_eq_abs`), and `ring`.

### 3.4 `Determinantal.lean`

**3.4.1 `ofReal_sq_norm_corrKernel_eq_sum_fin`** — `|𝒦|² = 𝒦·conj 𝒦` (`Complex.mul_conj'`).
Write `𝒦 = E·Σ_j p_j(z)conj p_j(w)` with `E = e^{-n(Q(z)+Q(w))/2}` and `E² = w(z)w(w)`
(`Real.exp_add`). Switch the `range n` sums to `Fin n` sums (`Fin.sum_univ_eq_sum_range`), then
`Finset.sum_mul_sum`, `Finset.mul_sum`, `ring`. This is the `Fin n` version of M01's
`ofReal_sq_norm_corrKernel` (R2).

**3.4.2 `integral_integral_sum_mul_sq_norm_corrKernel`** (the bilinear identity). Index by
`x = (i, j, k) ∈ s ×ˢ univ ×ˢ univ`, with
`u_x(z) = p_j(z) conj p_k(z) w(z) g₁ᵢ(z)` and `v_x(w) = p_k(w) conj p_j(w) w(w) g₂ᵢ(w)`.
1. Pointwise, `(Σᵢ g₁ᵢ(z)g₂ᵢ(w))|𝒦|² = Σ_x u_x(z) v_x(w)`: 3.4.1, `Finset.sum_product`,
   `Finset.sum_mul`, `Finset.mul_sum`, `ring`.
2. Apply 3.2.8. The integrability of `u_x`, `v_x` is `integrable_gram_integrand`, with the bound
   obtained from the existential hypotheses.
3. Then `∫u_x = G_{g₁ᵢ}[j,k]`, `∫v_x = G_{g₂ᵢ}[k,j]` (definitional, `rfl`), and
   `tr(G G') = Σ_j Σ_k G[j,k] G'[k,j]` (`Matrix.trace`, `Matrix.diag_apply`, `Matrix.mul_apply`).

**3.4.3 `ofReal_integral_integral_sq_sub_mul`** — take
`g₁ = ![f², 1, −2f]` and `g₂ = ![1, f², f]` (as functions to `ℂ`).
1. Measurability and bounds by `fin_cases`. The bounds are `B²`, `1`, `2B`; for the last,
   `simp [g₁]` then `linarith [hB x]`.
2. Cast the real double integral to `ℂ` (`← integral_complex_ofReal` twice, under
   `integral_congr_ae`). Pointwise `Fin.sum_univ_three`, `push_cast`, `ring`.
3. Apply 3.4.2, then `gram_one`, `gram_const_mul`, `Matrix.one_mul`, `Matrix.mul_one`,
   `Matrix.smul_mul`, `Matrix.trace_smul`, `ring`.

**3.4.4 `variance_linearStatistic`** (pinned, (8); `hQ` dropped by the coordinator, R1). The proof:

```lean
  apply Complex.ofReal_injective
  rw [ofReal_variance_linearStatistic hp hf hC, Complex.ofReal_mul,
    ofReal_integral_integral_sq_sub_mul hp hf hC]
  push_cast
  ring
```

**3.4.5 `integrable_sq_norm_corrKernel_right`** — the complex cast of `w ↦ ‖𝒦(z,w)‖²` is, by
3.4.1, `Σ_{j,k} c_{jk}·(p_k conj p_j w)(w)`, which is integrable (`hp.integrable k _ j _`,
`.const_mul`, `integrable_finsetSum`). Then `.re` and `Complex.ofReal_re`.

**3.4.6 `integrable_setIntegral_sq_norm_corrKernel`** — for every `E`, the cast of
`∫_E ‖𝒦(z,·)‖²` is `Σ_{j,k} a_{jk}(z) ∫_E a_{kj}`: `← integral_complex_ofReal`, 3.4.1,
`integral_finsetSum` (integrability `.restrict`; give the binders the type `Fin n` explicitly),
`integral_const_mul`. It is integrable in `z` (`hp.integrable j _ k _`, `.mul_const`). Then `.re`.

**3.4.7 `kernelVariance_corrKernel_eq_ofReal`** — `kernelVariance` unfolded. Apply 3.2.9 with
`μ = dA.restrict A` and `ν = dA.restrict Aᶜ`, using 3.4.5 and 3.4.6 with `.restrict`. Pointwise
`ENNReal.ofReal_pow`, `ofReal_norm`. No measurability of `A` is needed.

**3.4.8 `ofReal_setIntegral_setIntegral_sq_norm_corrKernel`** — set `g = ofReal ∘ 𝟙_A`. Then
`ofReal ∘ 𝟙_{Aᶜ} = 1 + (−1)·g` pointwise (`by_cases`).
1. Cast, and replace set integrals by indicators (`← integral_indicator hA`, `hA.compl`,
   `indicator_of_mem`, `indicator_of_notMem`). This gives
   `∫∫ (Σ_{_ : Unit} g(z)·𝟙_{Aᶜ}(w))|𝒦|²`.
2. Apply 3.4.2 with `Finset.univ : Finset Unit` (`Finset.univ_unique`,
   `Finset.sum_singleton`).
3. Then `gram_one_add_mul` gives `G_{Aᶜ} = I − G_A`. Finish with `Matrix.mul_add`,
   `Matrix.mul_one`, `Matrix.mul_smul`, `Matrix.trace_add`, `Matrix.trace_smul`, `ring`.

**3.4.9 `numberVariance_eq_kernelVariance`** (pinned, (9); `hQ` dropped, R1). The proof (the former warning on `hQ`
unused):

```lean
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hfB : ∀ z, |A.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := fun z => by
    by_cases hz : z ∈ A <;> simp [hz]
  have := isProbabilityMeasure_eigenvalueLaw hp
  rw [numberVariance, ← ProbabilityTheory.ofReal_variance (memLp_linearStatistic hp hf hfB),
    kernelVariance_corrKernel_eq_ofReal hp A]
  congr 1
  apply Complex.ofReal_injective
  rw [ofReal_variance_linearStatistic hp hf hfB,
    ofReal_setIntegral_setIntegral_sq_norm_corrKernel hp hA]
  congr 3
  funext x
  by_cases hx : x ∈ A <;> simp [hx]
```

The last `congr 3` and `funext` identify `G_{𝟙_A²}` with `G_{𝟙_A}`.

## 4. Lean statements (verbatim; section variables as in §2)

```lean
-- CountingStatistics/Determinantal/Algebra.lean
/-- The combinatorial core of Andreief's identity:
`∑_{σ, τ} sgn σ sgn τ ∏_i M (σ i) (τ i) = n! · det M`. -/
theorem sum_sum_sign_mul_prod {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, M (σ i) (τ i) =
      (n.factorial : R) * M.det

/-- **Vandermonde.** If `deg p_j = j` for `j < n`, then
`det [p_j(z_i)]_{i,j<n} = (∏_{j<n} lc(p_j)) ∏_{i<j} (z_j - z_i)`. -/
theorem det_eval_eq_prod_leadingCoeff_mul {n : ℕ} (p : ℕ → R[X])
    (hdeg : ∀ j < n, (p j).natDegree = j) (z : Fin n → R) :
    det (of fun i j : Fin n => (p j).eval (z i)) =
      (∏ j : Fin n, (p j).leadingCoeff) * ∏ i : Fin n, ∏ j ∈ Ioi i, (z j - z i)

/-- Evaluating `det (1 + X • M)` at `t` gives `det (1 + t • M)`. -/
theorem eval_det_one_add_X_smul (M : Matrix m m R) (t : R) :
    (det (1 + (X : R[X]) • M.map C)).eval t = det (1 + t • M)

/-- The constant coefficient of `det (1 + X • M)` is `1`. -/
theorem coeff_zero_det_one_add_X_smul (M : Matrix m m R) :
    (det (1 + (X : R[X]) • M.map C)).coeff 0 = 1

/-- The `X²` coefficient of `det (1 + X • M)` is even in `M` (it is the sum of the `2 × 2`
principal minors). -/
theorem coeff_two_det_one_add_X_smul_neg (M : Matrix m m R) :
    (det (1 + (X : R[X]) • (-M).map C)).coeff 2 = (det (1 + (X : R[X]) • M.map C)).coeff 2

/-- `det (1 + X M) det (1 - X M) = det (1 - X² M²)`, written with `Polynomial.expand`. -/
theorem det_one_add_X_smul_mul_neg (M : Matrix m m R) :
    det (1 + (X : R[X]) • M.map C) * det (1 + (X : R[X]) • (-M).map C) =
      expand R 2 (det (1 + (X : R[X]) • (-(M * M)).map C))

/-- The `X²` coefficient of `det (1 + X • M)`: `2 c₂ = (tr M)² - tr (M²)`. -/
theorem two_mul_coeff_two_det_one_add_X_smul (M : Matrix m m R) :
    2 * (det (1 + (X : R[X]) • M.map C)).coeff 2 = trace M ^ 2 - trace (M * M)

/-- Expansion of `∏_{i ∈ s} (1 + a_i X)` over the subsets of `s`. -/
theorem prod_one_add_X_mul_C (s : Finset ι) (a : ι → R) :
    ∏ i ∈ s, (1 + X * C (a i)) = ∑ S ∈ s.powerset, C (∏ i ∈ S, a i) * X ^ S.card

/-- `∏_i (1 + a_i X) = det (1 + X • diag a)`. -/
theorem prod_one_add_X_mul_C_eq_det [DecidableEq ι] (a : ι → R) :
    ∏ i, (1 + X * C (a i)) = det (1 + (X : R[X]) • (diagonal a).map C)

/-- The `X` coefficient of `∏_i (1 + a_i X)` is `∑_i a_i`. -/
theorem coeff_one_prod_one_add_X_mul_C (a : ι → R) :
    (∏ i, (1 + X * C (a i))).coeff 1 = ∑ i, a i

/-- The `X²` coefficient of `∏_i (1 + a_i X)`: `2 e₂(a) = (∑ a_i)² - ∑ a_i²`. -/
theorem two_mul_coeff_two_prod_one_add_X_mul_C (a : ι → R) :
    2 * (∏ i, (1 + X * C (a i))).coeff 2 = (∑ i, a i) ^ 2 - ∑ i, a i ^ 2

-- CountingStatistics/Determinantal/Andreief.lean
/-- Leibniz expansion of `det [F_j(z_i)]_{i,j}`: `∑_σ sgn σ ∏_i F_{σ i}(z_i)`. -/
theorem det_of_apply_eq_sum {R : Type*} [CommRing R] {n : ℕ} (F : Fin n → α → R)
    (z : Fin n → α) :
    det (of fun i j => F j (z i)) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, F (σ i) (z i)

/-- `det [F_j(z_i)] det [G_j(z_i)] = ∑_{σ,τ} sgn σ sgn τ ∏_i F_{σ i}(z_i) G_{τ i}(z_i)`. -/
theorem det_mul_det_eq_sum {n : ℕ} (F G : Fin n → α → ℂ) (z : Fin n → α) :
    det (of fun i j => F j (z i)) * det (of fun i j => G j (z i)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i, (F (σ i) (z i) * G (τ i) (z i))

/-- The integrand of Andreief's identity is integrable for the product measure. -/
theorem integrable_det_mul_det [SigmaFinite μ] {n : ℕ} (F G : Fin n → α → ℂ)
    (hFG : ∀ j k, Integrable (fun x => F j x * G k x) μ) :
    Integrable (fun z : Fin n → α =>
      det (of fun i j => F j (z i)) * det (of fun i j => G j (z i))) (Measure.pi fun _ => μ)

/-- **Andreief's identity**:
`∫ det [F_j(z_i)] det [G_j(z_i)] dμ^{⊗n}(z) = n! det [∫ F_j G_k dμ]_{j,k}`. -/
theorem integral_det_mul_det [SigmaFinite μ] {n : ℕ} (F G : Fin n → α → ℂ)
    (hFG : ∀ j k, Integrable (fun x => F j x * G k x) μ) :
    ∫ z, det (of fun i j => F j (z i)) * det (of fun i j => G j (z i))
        ∂(Measure.pi fun _ => μ) =
      n.factorial * det (of fun j k => ∫ x, F j x * G k x ∂μ)

/-- For fixed `z`, `w ↦ ∑_i u_i(z) v_i(w)` is `ν`-integrable. -/
theorem integrable_sum_mul_right {ι : Type*} (s : Finset ι) (u : ι → α → ℂ) {v : ι → β → ℂ}
    (hv : ∀ i ∈ s, Integrable (v i) ν) (z : α) :
    Integrable (fun w => ∑ i ∈ s, u i z * v i w) ν

/-- The inner integral `∫ ∑_i u_i(z) v_i(w) dν(w) = ∑_i u_i(z) ∫ v_i dν`. -/
theorem integral_sum_mul_right {ι : Type*} (s : Finset ι) (u : ι → α → ℂ) {v : ι → β → ℂ}
    (hv : ∀ i ∈ s, Integrable (v i) ν) (z : α) :
    ∫ w, ∑ i ∈ s, u i z * v i w ∂ν = ∑ i ∈ s, u i z * ∫ w, v i w ∂ν

/-- `z ↦ ∫ ∑_i u_i(z) v_i(w) dν(w)` is `μ`-integrable. -/
theorem integrable_integral_sum_mul {ι : Type*} (s : Finset ι) {u : ι → α → ℂ}
    {v : ι → β → ℂ} (hu : ∀ i ∈ s, Integrable (u i) μ) (hv : ∀ i ∈ s, Integrable (v i) ν) :
    Integrable (fun z => ∫ w, ∑ i ∈ s, u i z * v i w ∂ν) μ

/-- `∫∫ ∑_i u_i(z) v_i(w) dν(w) dμ(z) = ∑_i (∫ u_i dμ) (∫ v_i dν)`. -/
theorem integral_integral_sum_mul {ι : Type*} (s : Finset ι) {u : ι → α → ℂ}
    {v : ι → β → ℂ} (hu : ∀ i ∈ s, Integrable (u i) μ) (hv : ∀ i ∈ s, Integrable (v i) ν) :
    ∫ z, ∫ w, ∑ i ∈ s, u i z * v i w ∂ν ∂μ =
      ∑ i ∈ s, (∫ z, u i z ∂μ) * ∫ w, v i w ∂ν

/-- An iterated lintegral of a nonnegative function with integrable sections and integrable
inner integral is the `ofReal` of the iterated Bochner integral. -/
theorem lintegral_lintegral_ofReal_eq {F : α → β → ℝ} (hF : ∀ z w, 0 ≤ F z w)
    (hFi : ∀ z, Integrable (F z) ν) (hFo : Integrable (fun z => ∫ w, F z w ∂ν) μ) :
    ∫⁻ z, ∫⁻ w, ENNReal.ofReal (F z w) ∂ν ∂μ = ENNReal.ofReal (∫ z, ∫ w, F z w ∂ν ∂μ)

-- CountingStatistics/Determinantal/Law.lean
/-- `dA = π⁻¹ • volume` is σ-finite (needed for `Measure.pi` and Fubini). -/
instance sigmaFinite_dA : SigmaFinite dA

/-- The Gram matrix `G_h = [∫ p_j conj(p_k) e^{-nQ} h dA]_{j,k<n}` of a test function
`h : ℂ → ℂ`; by orthonormality `G_1 = 1` (`CS.gram_one`). -/
noncomputable def gram (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (h : ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun j k => ∫ x, (p j).eval x * conj ((p k).eval x) * (weight Q n x : ℂ) * h x ∂dA

/-- The integrand of `G_h` is integrable for bounded measurable `h`. -/
theorem integrable_gram_integrand (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (j k : Fin n) :
    Integrable (fun x => (p j).eval x * conj ((p k).eval x) * (weight Q n x : ℂ) * h x) dA

/-- Orthonormality: `G_1 = 1`. -/
theorem gram_one (hp : IsOrthonormalPolys Q n p) : gram Q n p (fun _ => 1) = 1

/-- `G_{c h} = c G_h`. -/
theorem gram_const_mul (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (c : ℂ) (h : ℂ → ℂ) :
    gram Q n p (fun x => c * h x) = c • gram Q n p h

/-- `G_{1 + t g} = 1 + t G_g` for bounded measurable `g`. -/
theorem gram_one_add_mul (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (t : ℂ) :
    gram Q n p (fun x => 1 + t * g x) = 1 + t • gram Q n p g

/-- The joint density (3) is nonnegative. -/
theorem jointDensity_nonneg (Q : ℂ → ℝ) (n : ℕ) (z : Fin n → ℂ) : 0 ≤ jointDensity Q n z

/-- The leading coefficients of an orthonormal system do not vanish:
`0 < |∏_{j<n} lc(p_j)|²`. -/
theorem sq_norm_prod_leadingCoeff_pos (hp : IsOrthonormalPolys Q n p) :
    0 < ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2

/-- **Vandermonde form of (3)**:
`jointDensity(z) ∏_i h(z_i) = |∏_j lc(p_j)|⁻² det [p_j(z_i) e^{-nQ(z_i)} h(z_i)]`
`· det [conj p_j(z_i)]`. -/
theorem ofReal_jointDensity_mul_prod (hp : IsOrthonormalPolys Q n p) (h : ℂ → ℂ)
    (z : Fin n → ℂ) :
    (jointDensity Q n z : ℂ) * ∏ i, h (z i) =
      (((‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (det (of fun i j : Fin n => (p j).eval (z i) * ((weight Q n (z i) : ℂ) * h (z i))) *
          det (of fun i j : Fin n => conj ((p j).eval (z i))))

/-- `z ↦ jointDensity(z) ∏_i h(z_i)` is integrable for `dA^{⊗n}`, `h` bounded measurable. -/
theorem integrable_jointDensity_mul_prod (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    Integrable (fun z => (jointDensity Q n z : ℂ) * ∏ i, h (z i)) (Measure.pi fun _ => dA)

/-- **Andreief's identity for (3)**:
`∫ jointDensity(z) ∏_i h(z_i) dA^{⊗n}(z) = n! |∏_j lc(p_j)|⁻² det G_h`. -/
theorem integral_jointDensity_mul_prod (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ z, (jointDensity Q n z : ℂ) * ∏ i, h (z i) ∂(Measure.pi fun _ => dA) =
      ((n.factorial / ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2 : ℝ) : ℂ) * det (gram Q n p h)

/-- The joint density (3) is integrable for `dA^{⊗n}`. -/
theorem integrable_jointDensity (hp : IsOrthonormalPolys Q n p) :
    Integrable (jointDensity Q n) (Measure.pi fun _ => dA)

/-- The normalisation constant: `∫ jointDensity dA^{⊗n} = n! |∏_j lc(p_j)|⁻²`. -/
theorem integral_jointDensity (hp : IsOrthonormalPolys Q n p) :
    ∫ z, jointDensity Q n z ∂(Measure.pi fun _ => dA) =
      n.factorial / ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2

/-- The normalisation constant `Z_n` of (3), as the `ℝ≥0∞` integral of `eigenvalueLaw`. -/
theorem lintegral_jointDensity (hp : IsOrthonormalPolys Q n p) :
    ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) =
      ENNReal.ofReal (n.factorial / ‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2)

/-- The eigenvalue law (3) is a probability measure. -/
theorem isProbabilityMeasure_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) :
    IsProbabilityMeasure (eigenvalueLaw Q n)

/-- Expectations under (3):
`∫ g d(eigenvalueLaw Q n) = |∏_j lc(p_j)|² / n! · ∫ jointDensity(z) g(z) dA^{⊗n}(z)`. -/
theorem integral_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Fin n → ℂ) → E) :
    ∫ z, g z ∂(eigenvalueLaw Q n) =
      (‖∏ j : Fin n, (p j).leadingCoeff‖ ^ 2 / n.factorial) •
        ∫ z, jointDensity Q n z • g z ∂(Measure.pi fun _ => dA)

/-- **The generating function**: `𝔼 ∏_i h(z_i) = det G_h` for bounded measurable `h`. -/
theorem integral_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {h : ℂ → ℂ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ z, ∏ i, h (z i) ∂(eigenvalueLaw Q n) = det (gram Q n p h)

/-- Products of a bounded measurable function over a set of coordinates are integrable for (3). -/
theorem integrable_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (S : Finset (Fin n)) :
    Integrable (fun z : Fin n → ℂ => ∏ i ∈ S, g (z i)) (eigenvalueLaw Q n)

/-- The polynomial identity in `t`: `∑_S 𝔼[∏_{i∈S} g(z_i)] t^{|S|} = det (1 + t G_g)`. -/
theorem sum_powerset_eq_det_one_add_X_smul (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        Polynomial.C (∫ z, ∏ i ∈ S, g (z i) ∂(eigenvalueLaw Q n)) * X ^ S.card =
      det (1 + (X : ℂ[X]) • (gram Q n p g).map Polynomial.C)

/-- The coefficients of `∏_i (1 + g(z_i) X)` are integrable for (3). -/
theorem integrable_coeff_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (k : ℕ) :
    Integrable (fun z : Fin n → ℂ => (∏ i, (1 + X * Polynomial.C (g (z i)))).coeff k)
      (eigenvalueLaw Q n)

/-- Coefficientwise: `𝔼 [t^k-coefficient of ∏_i (1 + t g(z_i))] = t^k-coefficient of
det (1 + t G_g)`. -/
theorem integral_coeff_prod_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (k : ℕ) :
    ∫ z, (∏ i, (1 + X * Polynomial.C (g (z i)))).coeff k ∂(eigenvalueLaw Q n) =
      (det (1 + (X : ℂ[X]) • (gram Q n p g).map Polynomial.C)).coeff k

/-- **First moment**: `𝔼 ∑_i g(z_i) = tr G_g`. -/
theorem integral_sum_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∫ z, ∑ i, g (z i) ∂(eigenvalueLaw Q n) = trace (gram Q n p g)

/-- **Second moment**: `𝔼 (∑_i g(z_i))² = tr G_{g²} + (tr G_g)² - tr (G_g²)`. -/
theorem integral_sum_sq_eigenvalueLaw (hp : IsOrthonormalPolys Q n p) {g : ℂ → ℂ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∫ z, (∑ i, g (z i)) ^ 2 ∂(eigenvalueLaw Q n) =
      trace (gram Q n p fun x => g x ^ 2) + trace (gram Q n p g) ^ 2 -
        trace (gram Q n p g * gram Q n p g)

/-- A bounded measurable linear statistic is in `L²` of (3). -/
theorem memLp_linearStatistic (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    MemLp (linearStatistic f) 2 (eigenvalueLaw Q n)

/-- **Trace form of the variance**: `Var 𝔛_n(f) = tr G_{f²} - tr (G_f²)` for bounded measurable
real `f`. -/
theorem ofReal_variance_linearStatistic (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    ((ProbabilityTheory.variance (linearStatistic f) (eigenvalueLaw Q n) : ℝ) : ℂ) =
      trace (gram Q n p fun x => (f x : ℂ) ^ 2) -
        trace (gram Q n p (fun x => (f x : ℂ)) * gram Q n p (fun x => (f x : ℂ)))

-- CountingStatistics/Determinantal.lean
/-- Expansion of `|𝒦_n(z,w)|²` (5) as a sum of separated products:
`∑_{j,k<n} [p_j(z) conj(p_k(z)) e^{-nQ(z)}] [p_k(w) conj(p_j(w)) e^{-nQ(w)}]`. -/
theorem ofReal_sq_norm_corrKernel_eq_sum_fin (Q : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ[X]) (z w : ℂ) :
    ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n,
        ((p j).eval z * conj ((p k).eval z) * (weight Q n z : ℂ)) *
          ((p k).eval w * conj ((p j).eval w) * (weight Q n w : ℂ))

/-- **The bilinear identity**: for bounded measurable `g₁ i, g₂ i`,
`∫∫ (∑_i g₁ i (z) g₂ i (w)) |𝒦_n(z,w)|² dA(w) dA(z) = ∑_i tr (G_{g₁ i} G_{g₂ i})`. -/
theorem integral_integral_sum_mul_sq_norm_corrKernel (hp : IsOrthonormalPolys Q n p)
    {ι : Type*} (s : Finset ι) {g₁ g₂ : ι → ℂ → ℂ} (hg₁ : ∀ i ∈ s, Measurable (g₁ i))
    (hg₂ : ∀ i ∈ s, Measurable (g₂ i)) (hB₁ : ∀ i ∈ s, ∃ B : ℝ, ∀ x, ‖g₁ i x‖ ≤ B)
    (hB₂ : ∀ i ∈ s, ∃ B : ℝ, ∀ x, ‖g₂ i x‖ ≤ B) :
    ∫ z, ∫ w, (∑ i ∈ s, g₁ i z * g₂ i w) * ((‖corrKernel Q n p z w‖ ^ 2 : ℝ) : ℂ) ∂dA ∂dA =
      ∑ i ∈ s, Matrix.trace (gram Q n p (g₁ i) * gram Q n p (g₂ i))

/-- The right side of (8), cast to `ℂ`:
`∫∫ (f(z) - f(w))² |𝒦_n(z,w)|² dA dA = 2 (tr G_{f²} - tr (G_f²))`. -/
theorem ofReal_integral_integral_sq_sub_mul (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    ((∫ z, ∫ w, (f z - f w) ^ 2 * ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA : ℝ) : ℂ) =
      2 * (Matrix.trace (gram Q n p fun x => (f x : ℂ) ^ 2) -
        Matrix.trace (gram Q n p (fun x => (f x : ℂ)) * gram Q n p (fun x => (f x : ℂ))))

/-- **(8)** (p. 4; NOTEBOOK N-25): the variance of a bounded linear statistic is
`Var 𝔛_n(f) = ½ ∫∫ |f(z) - f(w)|² |𝒦_n(z,w)|² dA(z) dA(w)`. -/
theorem variance_linearStatistic {Q : ℂ → ℝ} (hQ : Continuous Q) {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) :
    ProbabilityTheory.variance (linearStatistic f) (eigenvalueLaw Q n) =
      1 / 2 * ∫ z, ∫ w, (f z - f w) ^ 2 * ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA

/-- For fixed `z`, `w ↦ |𝒦_n(z,w)|²` is `dA`-integrable. -/
theorem integrable_sq_norm_corrKernel_right (hp : IsOrthonormalPolys Q n p) (z : ℂ) :
    Integrable (fun w => ‖corrKernel Q n p z w‖ ^ 2) dA

/-- `z ↦ ∫_E |𝒦_n(z,w)|² dA(w)` is `dA`-integrable, for every set `E`. -/
theorem integrable_setIntegral_sq_norm_corrKernel (hp : IsOrthonormalPolys Q n p) (E : Set ℂ) :
    Integrable (fun z => ∫ w in E, ‖corrKernel Q n p z w‖ ^ 2 ∂dA) dA

/-- The kernel side of (9) as the `ofReal` of a Bochner integral. -/
theorem kernelVariance_corrKernel_eq_ofReal (hp : IsOrthonormalPolys Q n p) (A : Set ℂ) :
    kernelVariance (corrKernel Q n p) A =
      ENNReal.ofReal (∫ z in A, ∫ w in Aᶜ, ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA)

/-- The kernel side of (9) in trace form: `∫_A ∫_{Aᶜ} |𝒦_n|² = tr G_A - tr (G_A²)`. -/
theorem ofReal_setIntegral_setIntegral_sq_norm_corrKernel (hp : IsOrthonormalPolys Q n p)
    {A : Set ℂ} (hA : MeasurableSet A) :
    ((∫ z in A, ∫ w in Aᶜ, ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA : ℝ) : ℂ) =
      Matrix.trace (gram Q n p fun x => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) -
        Matrix.trace ((gram Q n p fun x => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)) *
          gram Q n p fun x => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ))

/-- **(9)** (p. 4; NOTEBOOK N-25): `Var N_A^{(n)} = ∫_A ∫_{Aᶜ} |𝒦_n(z,w)|² dA(w) dA(z)`. -/
theorem numberVariance_eq_kernelVariance {Q : ℂ → ℝ} (hQ : Continuous Q) {n : ℕ}
    {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) {A : Set ℂ} (hA : MeasurableSet A) :
    numberVariance Q n A = kernelVariance (corrKernel Q n p) A

```

## 5. NOTEBOOK candidates (pp. 2–4, checked against the PDF page images)

**NB-1 (E, p. 4). New: not in NOTEBOOK nor in rv0.**

*Printed:* "lim_{n→∞} (1/n) N_A^{(n)} = ∫_A ΔQ(z) dA(z), for any measurable set A", inferred
"using the weak convergence of (1/n)ρ_{n,1}".

*Correction:* `lim 𝔼 N_A^{(n)}/n = ∫_{A ∩ S_Q} ΔQ dA`. The limit of `(1/n)ρ_{n,1}` (display on
p. 3) vanishes off `S_Q`.

*Counterexample:* Ginibre, `Q = |z|²`, `ΔQ = 1`, `S_Q` the closed unit disc, `A = B(0,2)`. Then
`N_A ≤ n`, so `N_A/n ≤ 1`, while `∫_A ΔQ dA = |A|/π = 4`.

*Side remarks (not formalized, not checked beyond the reasoning given):*
- `N_A^{(n)}` is random, and the mode of convergence is not stated. Weak convergence alone gives
  `𝔼N_A/n → μ_eq(A)` only for `μ_eq`-continuity sets.
- For every measurable `A`, the pointwise convergence of the densities on p. 3 together with
  Scheffé's lemma would suffice: the densities `(1/n)ρ_{n,1} ≥ 0` have integral 1, so they
  converge in `L¹`.
- Convergence in probability would then follow from (9): `Var(N_A/n) = n⁻² ∫_A∫_{Aᶜ}|𝒦_n|²
  ≤ n⁻² ∫_A 𝒦_n(z,z) dA ≤ 1/n`, by `kernelVariance_le_lintegral_diag` and `∫ 𝒦_n(z,z) dA = n`.

**NB-2 (C, p. 3).**
- The polynomials `p_j` depend on `n`, through the weight `e^{-nQ}`: `p_j = p_{n,j}`. The
  notation suppresses this. The formalization uses one system `p : ℕ → ℂ[X]` for each `n`
  (`p n` in Theorem 1.1).
- Complements N-24. The orthonormal system up to degree `n − 1` exists by Gram–Schmidt:
  - the moments `∫|z|^{2j} e^{-nQ} dA`, `j ≤ n − 1`, are finite by (2);
  - the form is positive definite since `e^{-nQ} > 0`.
- The formalization takes the system as a hypothesis (`IsOrthonormalPolys`), as the paper does
  implicitly.

**NB-3 (C, p. 2, (3)).** The normalisation constant has the explicit value
`Z_n = n! ∏_{j<n} κ_j^{-2}` with respect to `dA^{⊗n}`, where `κ_j > 0` are the leading
coefficients. This follows from Vandermonde and Andreief: `integral_jointDensity`,
`lintegral_jointDensity`. These lemmas assume the system exists. (Side remark, not
formalized: conversely, if `Z_n < ∞` then the moments up to degree `2(n−1)` are finite and the
system exists.)
*Checked, no issue:* `𝒵_n` in (1) and `Z_n` in (3) are different constants (matrix law vs
eigenvalue density), consistently named.

**NB-4 (C, p. 4, (8)).**
- No hypothesis on `f` is stated. It is formalized for bounded measurable real `f`, the case
  the paper uses (`f = 𝟙_A`). (Side remark, not formalized: the same proof should extend to `f`
  with `𝔛_n(f) ∈ L²`.)
- The proof gives the intermediate trace form `Var 𝔛_n(f) = tr G_{f²} − tr(G_f²)`, with
  `G_h = [∫ h p_j conj(p_k) e^{-nQ} dA]`. Since `tr(G_f²) = Σ_{j,k}|G_f[j,k]|²`, this shows
  `0 ≤ Var 𝔛_n(f) ≤ ∫ f² 𝒦_n(z,z) dA` directly.

**NB-5 (C, p. 4, (9)).**
- The first line of (9) writes `|𝟙_A(z) − 𝟙_A(w)|` without the square of (8). This is
  harmless: the values lie in `{0,1}`.
- In the second line, `∫_A ∫_{Aᶜ} … dA(z) dA(w)` leaves the attribution of the variables to the
  domains ambiguous. Both readings agree by the symmetry `|𝒦_n(z,w)| = |𝒦_n(w,z)|`.
- In Lean, `kernelVariance` integrates `z ∈ A` outside and `w ∈ Aᶜ` inside.

**NB-6 (S, pp. 2–4; refines N-25).**
- (8) and (9) follow from (3) by finite-dimensional linear algebra: Vandermonde, Andreief, and
  the coefficients of `t`, `t²` in `𝔼∏(1 + t f(z_i)) = det(I + t G_f)`.
- This needs neither the correlation functions (4) (Gaudin's lemma) nor the reproducing property
  nor the symmetry of `𝒦_n`.
- (9) follows directly from `∫_A∫_{Aᶜ}|𝒦_n|² = tr(G_A(I − G_A))`, without passing through (8).
- N-25 currently says "(Vandermonde, Andreief's identity, the reproducing property)". The
  reproducing property is not used, and the description can say "Gram matrices" instead.

**NB-7 (C, formalization).** (8) and (9) need no regularity of `Q` beyond the existence of the
orthonormal system. In particular continuity of `Q` is not needed (R1).

## 6. Requests

**R1 (coordinator; pinned statements).** Drop `(hQ : Continuous Q)` from both pinned
statements, `variance_linearStatistic` and `numberVariance_eq_kernelVariance`.
- The hypothesis is unused. Measurability comes from `IsOrthonormalPolys.integrable` via
  Andreief.
- With the complete proofs (§3.4.4, §3.4.9) the build reports
  `unused variable hQ` at both theorems. This is why they are left `sorry` in the scaffold.
- After the change the implementer only pastes the two proofs, nothing else changes. Downstream
  callers (M06 `theorem11`, `cor58`, M07b) just drop the argument.
- If `hQ` is kept, the linter warning cannot be fixed honestly.

**R2 (coordinator / M01, deduplication; optional).** No name clashes: all 54 names were checked
against every `bp/*` branch. Overlaps with M01 (branch `bp/g1-kernel-ginibre`, commit 63a3f17):
- `sigmaFinite_dA` (instance, here in `Law.lean`) next to M01's `sFinite_dA`. `SigmaFinite`
  implies `SFinite`, so M01 could host `sigmaFinite_dA` with the rest of the `dA` API. Prop
  instances do not conflict, but one is enough.
- `ofReal_sq_norm_corrKernel_eq_sum_fin` (`Fin n`-indexed; factor order matched to `gram`) next
  to M01's `ofReal_sq_norm_corrKernel` (`range n`-indexed).
- `integrable_sq_norm_corrKernel_right` (second variable) next to M01's
  `integrable_sq_norm_corrKernel` (first variable).

Both versions may stay. They are independent proofs.

**R3 (README).** M01b imports `Kernel.lean` as in the module table, but uses none of its
declarations, so the dependency M01b → M01 is nominal.
