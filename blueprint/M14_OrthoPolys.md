# M14 — Existence and uniqueness of the planar orthonormal polynomials

**Paper.** Marzo–Molag–Ortega-Cerdà, JLMS 113 (2026) e70462, **pp. 2–3**: the growth condition
(2), the law (3) with its normalisation `Z_n`, the correlation kernel (5) and the planar orthonormal
polynomials `p_j` ("complex polynomials of degree `j` and positive leading coefficient satisfying
`∫ p_j p̄_k e^{-nQ} dA = δ_{jk}`", p. 3; checked against the PDF page image).

**Goal.** Remove the parameter `p` (an orthonormal system assumed to exist,
`hp : ∀ n, IsOrthonormalPolys Q n (p n)`) from the main theorems. To that end we prove that the
system exists, that it is unique (`j < n`), and we define the canonical system `orthoPolys Q n`.

**Files.**
- `CountingStatistics/OrthoPolys/Basic.lean`: coefficient rows (`rowPoly`), families from a
  coefficient matrix (`polysOfCoeff`) and back (`coeffMatrix`), the moment matrix
  (`momentMatrix`), and the expansion of the weighted inner product of two rows as
  `a ⬝ᵥ (S *ᵥ star b)`. Imports `Kernel.lean` (for `integrable_dA_iff`).
- `CountingStatistics/OrthoPolys/Moments.lean`: finite moments under (2), positivity of
  `∫ |P|² e^{-nQ} dA`, and positive definiteness of the moment matrix (both directions).
- `CountingStatistics/OrthoPolys/Cholesky.lean`: pure linear algebra over `ℂ`. It gives existence
  (from Mathlib's LDL decomposition plus two Tau Ceti facts) and uniqueness of a lower triangular
  `A` with positive diagonal and `A S Aᴴ = 1`.
- `CountingStatistics/OrthoPolys.lean`: the dictionary between orthonormal systems and such `A`,
  existence (an iff), uniqueness, the canonical `orthoPolys`, `Z_n ∈ (0, ∞)`, and the
  `BulkPotential` corollaries.
- `CountingStatistics/Canonical.lean`: `prop51`, `prop51_printed_false`, `theorem11`,
  `theorem11_hausdorff` and `cor58` for the canonical kernels, without `p`; and the Ginibre
  identification `orthoPolys ginibreQ n j = ginibrePoly n j`.

**Status.** **Everything is proved.** No `sorry`, `axiom` or `set_option` appears in any of the
five files. `scripts/lbuild CountingStatistics.OrthoPolys CountingStatistics.Canonical` succeeds
with no warning from these files. `Canonical.lean` depends on the statements of `Bulk.lean`,
which are still `sorry` on this branch. Size: Basic 170, Moments 243, Cholesky 173,
OrthoPolys 273, Canonical 109 lines (968 in all, 73 declarations, each proof ≤ 35 lines).

**Depends on.**
- M00 `Defs.lean`: `dA`, `weight`, `IsOrthonormalPolys` (all four fields), `corrKernel`,
  `jointDensity`, `eigenvalueLaw`, `BulkPotential` (`contDiff`, `growth`), `KernelEstimates`,
  `IsReproducingFamily`, `ginibreQ`, `ginibreQc`, `ginibrePoly`.
- M01 `Kernel.lean`: `integrable_dA_iff`, `isReproducingFamily_corrKernel`.
- M01b `Determinantal/Law.lean`: `lintegral_jointDensity`, `sq_norm_prod_leadingCoeff_pos`,
  `isProbabilityMeasure_eigenvalueLaw`.
- M06 `Bulk.lean` (only in `Canonical.lean`): `prop51`, `prop51_printed_false`, `theorem11`,
  `theorem11_hausdorff`, `cor58`.
- M07 `Ginibre.lean` (only in `Canonical.lean`, via `GinibreBulk.lean`):
  `ginibre_isOrthonormalPolys`, `ginibre_kernelEstimates`.
- Mathlib: `LDL.lowerInv`, `LDL.diagEntries`, `LDL.diag`, `LDL.diag_eq_lowerInv_conj`,
  `LDL.isLowerTriangular_lowerInv`, `Matrix.PosDef` API, `integrable_one_add_norm`,
  `integral_pos_iff_support_of_nonneg`, `Polynomial.finite_setOfPred_isRoot` (and the other names
  in §3).
- Tau Ceti (new imports `TauCeti.Analysis.Matrix.LDL`, `TauCeti.LinearAlgebra.Matrix.Triangular`;
  built into the shared package directory by this task): `LDL.lowerInv_apply_diag`
  (`L⁻¹` has `1` on the diagonal), `LDL.diagEntries_pos`,
  `Matrix.mul_apply_diag_of_isLowerTriangular`, `Matrix.inv_apply_diag_mul_of_isLowerTriangular`.

**Provides.** `orthoPolys`, `isOrthonormalPolys_orthoPolys`,
`BulkPotential.isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys`,
`corrKernel_eq_of_isOrthonormalPolys`, `IsOrthonormalPolys.orthoPolys_eq`,
`exists_isOrthonormalPolys`, `exists_isOrthonormalPolys_iff`, `posDef_momentMatrix`,
`integrable_one_add_norm_pow_mul_weight`, `lintegral_jointDensity_pos_lt_top`,
`isProbabilityMeasure_eigenvalueLaw_of_growth`, `isReproducingFamily_corrKernel_orthoPolys`,
`prop51_canonical`, `prop51_printed_false_canonical`, `theorem11_canonical`,
`theorem11_hausdorff_canonical`, `cor58_canonical`, `orthoPolys_ginibreQ`,
`ginibre_kernelEstimates_orthoPolys`.

## 1. Overview

### 1.1 What is proved

1. **Finite moments** (task item 1). Let `Q` be continuous with `(1+η) log|z|² ≤ Q(z)` for
   `|z| ≥ R`. Then `(1+|z|)^m e^{-nQ(z)}` is `dA`-integrable whenever `m + 2 < 2n(1+η)`
   (`integrable_one_add_norm_pow_mul_weight`; the hypothesis `η > 0` is not needed for this
   lemma).
   - **Range.** For the moment `∫ |z|^{2k} e^{-nQ}` the condition reads `k + 1 < n(1+η)`, i.e.
     `k < n(1+η) - 1`. (The task's "`k < n + ηn`" is off by one; N-24 already states this
     range.) The range is sharp: for `Q = (1+η) log(1+|z|²)` the moment is finite iff
     `2k - 2n(1+η) < -2`.
   - **What is needed.** The products `p_j p̄_k`, `j, k < n`, have total degree `m = j + k`
     (possibly odd), with `m ≤ 2n - 2`. Then `m + 2 ≤ 2n < 2n(1+η)` as soon as `n ≥ 1` and
     `η > 0` (`integrable_moment_of_growth`, which takes the existential form of
     `BulkPotential.growth` verbatim).
   - **`n = 0`.** The weight is `1` and no moment is finite, but none is needed: the matrices
     are empty and `IsOrthonormalPolys Q 0 _` is vacuous.
   - **Continuity.** (2) says nothing near `0`, so local boundedness of `e^{-nQ}` is needed.
     Continuity supplies it.
2. **Positivity** (item 2). `0 < ∫ |P|² e^{-nQ} dA` for every polynomial `P ≠ 0` whose integrand
   is integrable (`integral_norm_sq_eval_mul_weight_pos`). No hypothesis on `Q` is needed: the
   zero set of `P` is finite, hence null, and `e^{-nQ} > 0`. The integrability hypothesis cannot
   be dropped, because of the junk value `0` of the Bochner integral.
3. **Existence and the canonical system** (item 3).
   - The moment matrix `S_{ik} = ∫ z^i z̄^k e^{-nQ} dA` (`i, k < n`) is positive definite iff
     an orthonormal system exists (`exists_isOrthonormalPolys_iff`). It is positive definite
     under (2) for continuous `Q` (`posDef_momentMatrix`), and as soon as its entries exist
     (`posDef_momentMatrix_of_integrable`).
   - The system is built from the inverse Cholesky factor of `S`, which is Gram–Schmidt of the
     monomials.
   - `orthoPolys Q n` is defined as *an* orthonormal system, chosen (`Classical.choose`), and `0`
     if none exists. By uniqueness its members `j < n` do not depend on the choice.
   - `isOrthonormalPolys_orthoPolys` holds under (2) for continuous `Q`.
     `BulkPotential.isOrthonormalPolys_orthoPolys` is the version for the potentials of
     Theorem 1.1, and `exists_isOrthonormalPolys` gives the bare existence.
4. **Uniqueness** (item 4). `eq_of_isOrthonormalPolys : IsOrthonormalPolys Q n p →
   IsOrthonormalPolys Q n q → j < n → p j = q j` needs no hypothesis on `Q`. Its corollaries:
   - `corrKernel_eq_of_isOrthonormalPolys`, by `Finset.sum_congr`;
   - `IsOrthonormalPolys.orthoPolys_eq`;
   - `IsOrthonormalPolys.corrKernel_orthoPolys`.
5. **`Z_n ∈ (0, ∞)`** (item 5).
   - Under `hp`, `Determinantal/Law.lean` already gives `Z_n = n!/|∏ lc(p_j)|²`
     (`lintegral_jointDensity`) and the probability law (`isProbabilityMeasure_eigenvalueLaw`).
   - With item 3 these become unconditional under (2): `lintegral_jointDensity_pos_lt_top`,
     `isProbabilityMeasure_eigenvalueLaw_of_growth`, and
     `BulkPotential.isProbabilityMeasure_eigenvalueLaw`.
6. **The main theorems without `p`** (item 6, `Canonical.lean`). The five statements of
   `Bulk.lean` that mention a kernel or `p` are copied exactly, except for the `p` part:
   `prop51_canonical`, `prop51_printed_false_canonical`, `theorem11_canonical`,
   `theorem11_hausdorff_canonical`, `cor58_canonical`.
   - Each keeps the hypotheses `hQ : BulkPotential Q Qc U` and
     `hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n))`. Each is a
     one-line application of the `Bulk.lean` theorem with `p := orthoPolys Q` (or
     `K := fun n => corrKernel Q n (orthoPolys Q n)`). `hp`, resp. `hK`, is discharged by
     `BulkPotential.isOrthonormalPolys_orthoPolys`, resp.
     `BulkPotential.isReproducingFamily_corrKernel_orthoPolys`.
   - **Ginibre.** The Ginibre statements (`theorem11_ginibre`, `prop51_printed_false_ginibre`,
     `ginibre_kernelEstimates`, `corrKernel_ginibre`, …) take no `p`: they use the explicit
     `ginibrePoly`. So no Ginibre restatement is needed. Uniqueness nevertheless gives
     `orthoPolys_ginibreQ : j < n → orthoPolys ginibreQ n j = ginibrePoly n j`, hence
     `corrKernel_orthoPolys_ginibreQ` and `ginibre_kernelEstimates_orthoPolys`. These show that
     the canonical hypothesis `hE` is not vacuous (it holds for Ginibre).

### 1.2 Choice of the construction route, and why

The construction lives in the moment matrix `S`. A family `p_0, …, p_{n-1}` with `deg p_j = j`
corresponds to its coefficient matrix `A_{ji} = coeff(p_j, i)`, which is lower triangular with
diagonal `lc(p_j)`. When the moments exist, `∫ p_j p̄_k e^{-nQ} dA = (A S Aᴴ)_{jk}`. So

> `p` is an orthonormal system ⟺ `A` is lower triangular with positive diagonal and `A S Aᴴ = 1`

(`isOrthonormalPolys_polysOfCoeff` and `IsOrthonormalPolys.coeffMatrix_mul_mul_conjTranspose`).

**Existence.** For positive definite `S`, Mathlib's LDL decomposition gives `L⁻¹ S L⁻ᴴ = D`
(`LDL.diag_eq_lowerInv_conj`). Here `L⁻¹ = LDL.lowerInv` is *by definition* the Gram–Schmidt
orthogonalisation of the standard basis for the inner product given by `S`, i.e. Gram–Schmidt of
the monomials. Tau Ceti adds that its diagonal is `1` and that `D > 0`. Then
`A = D^{-1/2} L⁻¹` (`ldlCoeff`) is the required matrix.

**Uniqueness** is uniqueness of this `A` (inverse Cholesky factor): if `B` is another, then
`V = B A⁻¹` is lower triangular with positive diagonal and `V Vᴴ = 1`, hence `V = 1`.

**Why this route.** It reduces all the measure theory to one finite expansion lemma
(`integral_rowPoly_mul_conj_mul_weight`). The rest is finite linear algebra with ready-made
Mathlib/Tau Ceti API. The alternatives considered were worse:
- Gram–Schmidt in `Lp ℂ 2 (dA.withDensity e^{-nQ})`: the outputs have to be pulled back to
  polynomials through an injective linear map, and degree/leading-coefficient bookkeeping is
  needed on the `Lp` side.
- Gram–Schmidt on `ℂ[X]` by well-founded recursion: it needs a sesquilinear API for the
  junk-valued Bochner pairing (with degree/integrability side conditions in every lemma), an
  orthogonality induction and a monic-degree induction. Its uniqueness proof additionally needs a
  span lemma.

**Why define `orthoPolys` by choice.**
- It is route-independent: the definition mentions only `IsOrthonormalPolys`. So it could move
  to `Defs.lean` (Request R2), and the canonical theorems could be checked by comparator.
- It matches the paper's "the orthonormal polynomials", which is justified by uniqueness.
- It needs no `dite` on `PosDef` and no proof-dependent terms in a definition.

## 2. Conventions in the files

`namespace CS`. `open MeasureTheory Polynomial Matrix` (plus `Metric` in Moments, `Set Filter
Complex` in Canonical) and `open scoped ComplexConjugate ComplexOrder` (`0 < z` in `ℂ` means
`z` is real and positive; `Complex.pos_iff : 0 < z ↔ 0 < z.re ∧ 0 = z.im`).

The moment hypothesis appears in the form
`hS : ∀ i k : Fin n, Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA`
(the integrand of `momentMatrix`). Square matrices are indexed by `Fin n`. This avoids clashes
between the `DecidableEq` instances of `Fin n` and of a `LinearOrder` in the identity matrix.

## 3. Proofs (as formalized)

### 3.1 `OrthoPolys/Basic.lean`

- `rowPoly a = ∑_{i : Fin n} C (a i) * X ^ i`. `eval_rowPoly`: `simp [eval_finsetSum]`.
  `coeff_rowPoly`, `coeff_rowPoly_of_le`: `finsetSum_coeff`, `coeff_C_mul_X_pow`, `Fin.val_inj`
  (the second uses `ite_eq_right` with `omega`, since `i < n ≤ l`). `rowPoly_ne_zero`: a nonzero
  entry `a i` is the coefficient `i`.
- `natDegree_rowPoly`, `leadingCoeff_rowPoly` (hypotheses `a j ≠ 0`, `a i = 0` for `i > j`):
  `natDegree_eq_of_le_of_coeff_ne_zero`, with `natDegree_le_iff_coeff_eq_zero` and a case split
  `N < n` (an index of `Fin n`, `hlt`) / `N ≥ n` (`coeff_rowPoly_of_le`). The leading
  coefficient is `coeff (natDegree)`.
- `polysOfCoeff A j = if hj : j < n then rowPoly (A ⟨j, hj⟩) else 0` (`polysOfCoeff_of_lt`:
  `dite_eq_left`). `coeffMatrix n p = of fun j i => (p j).coeff i`.
- `rowPoly_coeffMatrix` (hypothesis `natDegree (p j) < n`): `as_sum_range'`,
  `C_mul_X_pow_eq_monomial`, `Fin.sum_univ_eq_sum_range`.
- `isLowerTriangular_coeffMatrix`: `IsLowerTriangular = BlockTriangular · toDual`. After
  `OrderDual.toDual_lt_toDual`, `coeff_eq_zero_of_natDegree_lt`. `coeffMatrix_apply_self`:
  unfold `leadingCoeff`, `hdeg`.
- `isHermitian_momentMatrix` needs **no integrability**: `IsHermitian.ext` and
  `← integral_conj` (`∫ conj f = conj ∫ f` holds for every `f`), `map_mul`, `map_pow`,
  `Complex.conj_conj`, `Complex.conj_ofReal`, `ring`.
- `eval_rowPoly_mul_conj_mul_weight`: `map_sum`, `Finset.sum_mul_sum`, `Finset.sum_mul`, `ring`.
  `integrable_…`/`integral_rowPoly_mul_conj_mul_weight`: rewrite pointwise, then
  `integrable_finsetSum`/`integral_finsetSum` (twice), `integral_const_mul`. Unfolding
  `dotProduct`, `mulVec`, `Pi.star_apply`, `Complex.star_def` gives
  `∑_i ∑_k a_i S_ik conj(b_k)`.
- `mul_mul_conjTranspose_apply`: `Matrix.mul_mul_apply`. `(Aᴴ)ᵀ k = star (A k)` holds
  definitionally (`congr 2`).

### 3.2 `OrthoPolys/Moments.lean`

1. `weight_le_rpow` (`R ≤ |z|`, `0 < |z|`): `e^{-nQ(z)} ≤ e^{log|z| · (-2n(1+η))} = |z|^{-2n(1+η)}`
   (`Real.rpow_def_of_pos`, `Real.exp_le_exp`). Here `n · (1+η) · 2 log|z| ≤ n Q(z)` follows
   from the growth hypothesis multiplied by `n ≥ 0`, with `Real.log_pow`, then `linarith`.
2. `one_add_norm_pow_mul_weight_le` (`|z| ≥ R`, `|z| ≥ 1`, `0 ≤ 1 + η`; for every `n`, `m`).
   Put `s = 2n(1+η) ≥ 0`. In item 3, `0 ≤ 1 + η` follows from `m + 2 < 2n(1+η)` (`nlinarith`).
   - `|z|^{-s} ≤ ((1+|z|)/2)^{-s}`, since `(1+|z|)/2 ≤ |z|` and `-s ≤ 0`
     (`Real.rpow_le_rpow_of_nonpos`).
   - `((1+|z|)/2)^{-s} = 2^s (1+|z|)^{-s}` (`Real.div_rpow`, `Real.rpow_neg`, `div_inv_eq_mul`).
   - `(1+|z|)^m (1+|z|)^{-s} = (1+|z|)^{-(s-m)}` (`← Real.rpow_natCast`, `← Real.rpow_add`).
   - Bound: `2^{2n(1+η)} (1+|z|)^{-(2n(1+η)-m)}`.
3. `exists_one_add_norm_pow_mul_weight_le`. Bound `g(z) = (1+|z|)^m e^{-nQ(z)}` (continuous,
   `fun_prop` after `unfold weight`) by `M` on `closedBall 0 (max R 1)`
   (`IsCompact.exists_bound_of_continuousOn`). Take
   `C = max (2^s) (max M 0 · (1 + max R 1)^{s-m})`.
   - Inside the ball, `1 ≤ (1+max R 1)^{s-m} (1+|z|)^{-(s-m)}` (`Real.rpow_neg`, `one_le_div`,
     `Real.rpow_le_rpow`).
   - Outside it, use item 2.
4. `integrable_one_add_norm_pow_mul_weight`. Use `integrable_dA_iff`, then
   `(integrable_one_add_norm hfr).const_mul C` and `Integrable.mono'`. Here
   `hfr : finrank ℝ ℂ = 2 < 2n(1+η) - m` (`Complex.finrank_real_complex`).
5. `integrable_moment_of_growth`.
   - Since `i < n`, `n ≥ 1`. From `i + k + 2 ≤ 2n` (`omega`) and `η > 0`,
     `(i+k) + 2 < 2n(1+η)` (`nlinarith`).
   - Domination: `|z^i z̄^k e^{-nQ}| = |z|^{i+k} e^{-nQ} ≤ (1+|z|)^{i+k} e^{-nQ}`
     (`pow_le_pow_left₀`).
   - Measurability by continuity (`Complex.continuous_conj`, `Real.continuous_exp`).
6. `integral_norm_sq_eval_mul_weight_pos`.
   - Apply `integral_pos_iff_support_of_nonneg` (with `f` given explicitly, so that `weight`
     is not unfolded).
   - The support is `{z | IsRoot P z}ᶜ`: `simp` with `weight`, `Real.exp_ne_zero`,
     `IsRoot.def`.
   - That set has `dA`-null complement: `Polynomial.finite_setOfPred_isRoot` and
     `Set.Finite.measure_zero` for `volume` (the instance `IsAddHaarMeasure.nullSingletonClass`);
     `dA = c • volume` (`smul_apply`). Hence `measure_congr (ae_eq_univ.2 _)`.
   - Finally `0 < dA univ`: `ENNReal.mul_pos` with `measure_ball_pos`.
7. `integrable_norm_sq_rowPoly_mul_weight`: the real part of the complex integrand of §3.1 with
   `a = b` (`Integrable.re`, `Complex.mul_conj'`, `norm_cast`).
   `star_dotProduct_momentMatrix_mulVec`: §3.1 with `a = b = star x`, `star_star`,
   `integral_complex_ofReal`.
8. `posDef_momentMatrix_of_integrable`: `PosDef.of_dotProduct_mulVec_pos` with
   `isHermitian_momentMatrix`. The quadratic form is `∫ |rowPoly (star x)|² e^{-nQ}`, which is
   `> 0` by 6, since `rowPoly (star x) ≠ 0` (`star_ne_zero`). `posDef_momentMatrix` follows
   from 5 and 8.
9. `integrable_moment_of_posDef` (the converse).
   - Diagonal: `PosDef.diag_pos` gives `S_ii ≠ 0`, so the diagonal integrand is integrable
     (`Integrable.of_integral_ne_zero`: a non-integrable function has Bochner integral `0`).
   - Measurability: the `(0,0)` integrand is `e^{-nQ}` itself (`simpa`), which makes `e^{-nQ}`
     a.e.-strongly measurable.
   - Domination: `|z|^{i+k} ≤ |z|^{2i} + |z|^{2k}` (`two_mul_le_add_sq`, `nlinarith`) gives
     `Integrable.mono'` by the sum of the two diagonal norms.

### 3.3 `OrthoPolys/Cholesky.lean` (all `Fin n`, over `ℂ`)

- `eq_one_of_isLowerTriangular_of_mul_conjTranspose_self_eq_one`: column induction
  (`WellFoundedLT.induction`). This is the complex form of Tau Ceti's real
  `IsLowerTriangular.eq_one_of_mul_transpose_self_eq_one`.
  - If the columns `k < j` are those of `1`, then `(V Vᴴ)_{ij} = V_{ij} conj(V_{jj})`: for
    `k < j`, `V_{jk} = 0` by induction; for `k > j`, by triangularity.
  - Then `V_{jj} conj V_{jj} = 1` and `V_{jj} > 0`. Write `V_{jj} = ↑re`; then
    `re · re = 1` and `re > 0` give `re = 1` (`mul_self_eq_one_iff`).
  - For `i ≠ j`, `V_{ij} = 0`.
- `isUnit_det_of_mul_mul_conjTranspose_eq_one`: take `det` of `A S Aᴴ = 1` (`IsUnit.of_mul_eq_one`).
  `eq_inv_mul_conjTranspose_inv_of_mul_mul_conjTranspose_eq_one`:
  `S = (A⁻¹A) S (Aᴴ Aᴴ⁻¹) = A⁻¹ Aᴴ⁻¹ = A⁻¹ (A⁻¹)ᴴ` (`nonsing_inv_mul`, `mul_nonsing_inv`,
  `det_conjTranspose`, `conjTranspose_nonsing_inv`).
  `posDef_of_mul_mul_conjTranspose_eq_one`: `IsUnit.posDef_star_right_conjugate_iff` with `U = A⁻¹`
  and `x = 1` (`PosDef.one`).
- `eq_of_isLowerTriangular_of_mul_mul_conjTranspose_eq_one`.
  - `A` is invertible (`invertibleOfIsUnitDet`), and `A⁻¹` is lower triangular
    (`blockTriangular_inv_of_blockTriangular`).
  - `V = B A⁻¹` is lower triangular. Its diagonal is `B_jj (A_jj)⁻¹ > 0`
    (`mul_apply_diag_of_isLowerTriangular`, `inv_apply_diag_mul_of_isLowerTriangular`,
    `RCLike.inv_pos`, `mul_pos` in `ℂ`).
  - `V Vᴴ = B (A⁻¹ A⁻ᴴ) Bᴴ = B S Bᴴ = 1`. Hence `V = 1` and `A = B`.
- `ldlCoeff hS = diagonal (fun j => ((√(D_j).re)⁻¹ : ℂ)) * LDL.lowerInv hS`.
  - It is lower triangular (`blockTriangular_diagonal`, `.mul`).
  - Its diagonal is `(√ re D_j)⁻¹` (`diagonal_mul`, `LDL.lowerInv_apply_diag`), which is
    positive (`LDL.diagEntries_pos`, `Complex.pos_iff`).
  - `A S Aᴴ = diag(d) D diag(d̄) = 1` (`LDL.diag_eq_lowerInv_conj`, `diagonal_conjTranspose`,
    `diagonal_mul_diagonal`): `D_j = ↑r` with `r > 0`, and `(√r)⁻¹ r (√r)⁻¹ = 1`
    (`field_simp`, `Real.sq_sqrt`). Template: Tau Ceti's
    `Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one`.

### 3.4 `OrthoPolys.lean`

- `isOrthonormalPolys_polysOfCoeff` (no moment hypothesis). `A S Aᴴ = 1` gives `S` positive
  definite, so the moments exist (§3.3, §3.2.9). Then for each field:
  - degree and leading coefficient: `natDegree_rowPoly`, `leadingCoeff_rowPoly`, with
    `hA : A J i = 0` for `J < i`;
  - integrability: §3.1;
  - orthonormality: `integral_rowPoly_mul_conj_mul_weight`, `← mul_mul_conjTranspose_apply`,
    `h1`, `Matrix.one_apply`, `Fin.ext_iff`.
- `IsOrthonormalPolys.isUnit_det_coeffMatrix`: `det_of_isLowerTriangular`, product of the
  positive leading coefficients.
- `IsOrthonormalPolys.pow_eq_sum`: `z^i = ∑_j (A⁻¹)_{ij} p_j(z)`. Write
  `p_j(z) = ∑_l A_jl z^l` (`rowPoly_coeffMatrix`, `eval_rowPoly`), then `Finset.sum_comm`,
  `← Matrix.mul_apply`, `nonsing_inv_mul`, `one_apply`.
- `IsOrthonormalPolys.integrable_moment`: by `pow_eq_sum` (with `← map_pow` for `z̄^k`),
  `z^i z̄^k e^{-nQ} = ∑_{j,l} (A⁻¹)_{ij} conj((A⁻¹)_{kl}) p_j p̄_l e^{-nQ}`, a finite combination
  of the integrable `hp.integrable j l`.
- `IsOrthonormalPolys.coeffMatrix_mul_mul_conjTranspose`: entrywise by §3.1 and
  `hp.orthonormal`.
- `eq_of_isOrthonormalPolys`: the two coefficient matrices are lower triangular with positive
  diagonals and satisfy `A S Aᴴ = 1`. They are equal by §3.3, and `p j = rowPoly (A ⟨j,_⟩) = q j`.
- The remaining declarations are one-liners: `posDef_momentMatrix`, the `iff`, `orthoPolys`
  (`dite_eq_left`, `Exists.choose_spec`), the `Z_n` bounds (`lintegral_jointDensity`,
  `sq_norm_prod_leadingCoeff_pos`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_lt_top`), and the
  `BulkPotential` corollaries (`hQ.contDiff.continuous`, `hQ.growth`). Inside the namespace
  `BulkPotential`, the root-level lemmas must be written `CS.…`.

### 3.5 `Canonical.lean`

One-line applications (§1.1 item 6). `ginibre_kernelEstimates_orthoPolys`:
`simpa only [corrKernel_orthoPolys_ginibreQ] using ginibre_kernelEstimates`.

## 4. Lean statements (verbatim; proofs elided as `…`)

Section variables: `variable {n : ℕ}` in `OrthoPolys/Cholesky.lean` and
`variable {Q : ℂ → ℝ} {n : ℕ}` in `OrthoPolys.lean` (they bind the free `n`, `Q` below); the other
files have none.

```lean
-- CountingStatistics/OrthoPolys/Basic.lean
/-- The polynomial `∑_{i<n} a_i X^i` with coefficient row `a : Fin n → ℂ`. -/
noncomputable def rowPoly {n : ℕ} (a : Fin n → ℂ) : ℂ[X] :=
  ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- `(∑_{i<n} a_i X^i)(z) = ∑_{i<n} a_i z^i`. -/
theorem eval_rowPoly {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    (rowPoly a).eval z = ∑ i : Fin n, a i * z ^ (i : ℕ) := …

/-- The coefficients of `rowPoly a` of index `< n` are the entries of `a`. -/
theorem coeff_rowPoly {n : ℕ} (a : Fin n → ℂ) (i : Fin n) : (rowPoly a).coeff i = a i := …

/-- The coefficients of `rowPoly a` of index `≥ n` vanish. -/
theorem coeff_rowPoly_of_le {n : ℕ} (a : Fin n → ℂ) {l : ℕ} (hl : n ≤ l) :
    (rowPoly a).coeff l = 0 := …

/-- A nonzero row gives a nonzero polynomial. -/
theorem rowPoly_ne_zero {n : ℕ} {a : Fin n → ℂ} (ha : a ≠ 0) : rowPoly a ≠ 0 := …

/-- If `a_j ≠ 0` and `a_i = 0` for `i > j`, then `rowPoly a` has degree `j`. -/
theorem natDegree_rowPoly {n : ℕ} {a : Fin n → ℂ} {j : Fin n} (hj : a j ≠ 0)
    (hlt : ∀ i, j < i → a i = 0) : (rowPoly a).natDegree = j := …

/-- If `a_j ≠ 0` and `a_i = 0` for `i > j`, then the leading coefficient of `rowPoly a` is
`a_j`. -/
theorem leadingCoeff_rowPoly {n : ℕ} {a : Fin n → ℂ} {j : Fin n} (hj : a j ≠ 0)
    (hlt : ∀ i, j < i → a i = 0) : (rowPoly a).leadingCoeff = a j := …

/-- The family of polynomials whose `j`-th member (`j < n`) has coefficient row `A j`; junk value
`0` for `j ≥ n`. -/
noncomputable def polysOfCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) : ℂ[X] :=
  if hj : j < n then rowPoly (A ⟨j, hj⟩) else 0

/-- The members `j < n` of `polysOfCoeff A`. -/
theorem polysOfCoeff_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {j : ℕ} (hj : j < n) :
    polysOfCoeff A j = rowPoly (A ⟨j, hj⟩) := …

/-- The coefficient matrix `[coeff (p j) i]_{j,i<n}` of a family of polynomials. -/
noncomputable def coeffMatrix (n : ℕ) (p : ℕ → ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j i => (p j).coeff i

/-- A polynomial of degree `< n` is the `rowPoly` of its row in the coefficient matrix. -/
theorem rowPoly_coeffMatrix {n : ℕ} {p : ℕ → ℂ[X]} (j : Fin n) (hj : (p j).natDegree < n) :
    rowPoly (coeffMatrix n p j) = p j := …

/-- If `deg p_j = j` for `j < n`, the coefficient matrix is lower triangular. -/
theorem isLowerTriangular_coeffMatrix {n : ℕ} {p : ℕ → ℂ[X]}
    (hdeg : ∀ j < n, (p j).natDegree = j) : (coeffMatrix n p).IsLowerTriangular := …

/-- If `deg p_j = j`, the diagonal of the coefficient matrix carries the leading coefficients. -/
theorem coeffMatrix_apply_self {n : ℕ} {p : ℕ → ℂ[X]} (hdeg : ∀ j < n, (p j).natDegree = j)
    (j : Fin n) : coeffMatrix n p j j = (p j).leadingCoeff := …

/-- The moment matrix `S_{ik} = ∫ z^i conj(z)^k e^{-nQ(z)} dA(z)`, `i, k < n`, of the weight
`e^{-nQ} dA` (a Bochner integral: `0` if the moment does not exist). -/
noncomputable def momentMatrix (Q : ℂ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => ∫ z, z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ) ∂dA

/-- The moment matrix is Hermitian (no integrability needed: `∫ conj f = conj ∫ f`). -/
theorem isHermitian_momentMatrix (Q : ℂ → ℝ) (n : ℕ) : (momentMatrix Q n).IsHermitian := …

/-- Pointwise expansion of the integrand of the inner product of two rows. -/
theorem eval_rowPoly_mul_conj_mul_weight (Q : ℂ → ℝ) {n : ℕ} (a b : Fin n → ℂ) (z : ℂ) :
    (rowPoly a).eval z * conj ((rowPoly b).eval z) * (weight Q n z : ℂ) =
      ∑ i : Fin n, ∑ k : Fin n,
        a i * conj (b k) * (z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) := …

/-- If the moments `i, k < n` exist, the inner product integrand of two rows is integrable. -/
theorem integrable_rowPoly_mul_conj_mul_weight {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (a b : Fin n → ℂ) :
    Integrable (fun z => (rowPoly a).eval z * conj ((rowPoly b).eval z) * (weight Q n z : ℂ))
      dA := …

/-- If the moments `i, k < n` exist, the weighted inner product of two rows is
`∫ (∑ a_i z^i) conj(∑ b_k z^k) e^{-nQ} dA = a ⬝ᵥ (S *ᵥ star b)`. -/
theorem integral_rowPoly_mul_conj_mul_weight {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (a b : Fin n → ℂ) :
    ∫ z, (rowPoly a).eval z * conj ((rowPoly b).eval z) * (weight Q n z : ℂ) ∂dA =
      a ⬝ᵥ (momentMatrix Q n *ᵥ star b) := …

/-- The entries of `A S Aᴴ`: `(A S Aᴴ)_{jk} = A_j ⬝ᵥ (S *ᵥ star A_k)`. -/
theorem mul_mul_conjTranspose_apply {m : Type*} [Fintype m] (A S : Matrix m m ℂ) (j k : m) :
    (A * S * Aᴴ) j k = A j ⬝ᵥ (S *ᵥ star (A k)) := …

-- CountingStatistics/OrthoPolys/Moments.lean
/-- The growth condition gives `e^{-nQ(z)} ≤ |z|^{-2n(1+η)}` for `|z| ≥ R`, `z ≠ 0`. -/
theorem weight_le_rpow {Q : ℂ → ℝ} {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (n : ℕ) {z : ℂ}
    (hzR : R ≤ ‖z‖) (hz : 0 < ‖z‖) :
    weight Q n z ≤ ‖z‖ ^ (-(2 * n * (1 + η))) := …

/-- The tail bound: for `|z| ≥ max R 1`,
`(1 + |z|)^m e^{-nQ(z)} ≤ 2^{2n(1+η)} (1 + |z|)^{-(2n(1+η) - m)}`. -/
theorem one_add_norm_pow_mul_weight_le {Q : ℂ → ℝ} {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (hη : 0 ≤ 1 + η) (n m : ℕ)
    {z : ℂ} (hzR : R ≤ ‖z‖) (hz1 : 1 ≤ ‖z‖) :
    (1 + ‖z‖) ^ m * weight Q n z ≤
      2 ^ (2 * n * (1 + η)) * (1 + ‖z‖) ^ (-(2 * n * (1 + η) - m)) := …

/-- A global bound `(1 + |z|)^m e^{-nQ(z)} ≤ C (1 + |z|)^{-(2n(1+η) - m)}`: the tail bound outside
the disc of radius `max R 1`, continuity on the disc. -/
theorem exists_one_add_norm_pow_mul_weight_le {Q : ℂ → ℝ} (hQ : Continuous Q) {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) {n m : ℕ}
    (hm : (m : ℝ) + 2 < 2 * n * (1 + η)) :
    ∃ C : ℝ, ∀ z : ℂ,
      (1 + ‖z‖) ^ m * weight Q n z ≤ C * (1 + ‖z‖) ^ (-(2 * n * (1 + η) - m)) := …

/-- **Finite moments** (p. 2, after (2)): if `Q` is continuous and `(1 + η) log |z|² ≤ Q(z)` for
`|z| ≥ R`, then `(1 + |z|)^m e^{-nQ(z)}` is `dA`-integrable for `m + 2 < 2n(1 + η)`. -/
theorem integrable_one_add_norm_pow_mul_weight {Q : ℂ → ℝ} (hQ : Continuous Q) {η R : ℝ}
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) {n m : ℕ}
    (hm : (m : ℝ) + 2 < 2 * n * (1 + η)) :
    Integrable (fun z => (1 + ‖z‖) ^ m * weight Q n z) dA := …

/-- Under (2) (`BulkPotential.growth`) and continuity, the moments
`∫ z^i conj(z)^k e^{-nQ} dA`, `i, k < n`, exist. -/
theorem integrable_moment_of_growth {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {n : ℕ} (i k : Fin n) :
    Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA := …

/-- **Positivity**: `∫ |P|² e^{-nQ} dA > 0` for a nonzero polynomial `P` (when the integrand is
integrable): the zero set of `P` is finite, hence `dA`-null, and `e^{-nQ} > 0`. -/
theorem integral_norm_sq_eval_mul_weight_pos (Q : ℂ → ℝ) (n : ℕ) {P : ℂ[X]} (hP : P ≠ 0)
    (hint : Integrable (fun z => ‖P.eval z‖ ^ 2 * weight Q n z) dA) :
    0 < ∫ z, ‖P.eval z‖ ^ 2 * weight Q n z ∂dA := …

/-- `|∑ a_i z^i|² e^{-nQ}` is integrable when the moments `i, k < n` exist. -/
theorem integrable_norm_sq_rowPoly_mul_weight {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (a : Fin n → ℂ) :
    Integrable (fun z => ‖(rowPoly a).eval z‖ ^ 2 * weight Q n z) dA := …

/-- The quadratic form of the moment matrix:
`x̄ᵀ S x = ∫ |∑_i conj(x_i) z^i|² e^{-nQ(z)} dA(z)`. -/
theorem star_dotProduct_momentMatrix_mulVec {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA)
    (x : Fin n → ℂ) :
    star x ⬝ᵥ (momentMatrix Q n *ᵥ x) =
      ((∫ z, ‖(rowPoly (star x)).eval z‖ ^ 2 * weight Q n z ∂dA : ℝ) : ℂ) := …

/-- If the moments `i, k < n` exist, the moment matrix is positive definite. -/
theorem posDef_momentMatrix_of_integrable {Q : ℂ → ℝ} {n : ℕ}
    (hS : ∀ i k : Fin n,
      Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA) :
    (momentMatrix Q n).PosDef := …

/-- Under (2) and continuity, the moment matrix is positive definite (for every `n`; for
`n = 0` it is the empty matrix). -/
theorem posDef_momentMatrix {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : (momentMatrix Q n).PosDef := …

/-- Conversely, if the moment matrix is positive definite then the moments exist: a
nonexistent diagonal moment would be the junk value `0` of the Bochner integral, and the
off-diagonal integrands are dominated by the diagonal ones. -/
theorem integrable_moment_of_posDef {Q : ℂ → ℝ} {n : ℕ} (h : (momentMatrix Q n).PosDef)
    (i k : Fin n) :
    Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA := …

-- CountingStatistics/OrthoPolys/Cholesky.lean
/-- A lower triangular complex matrix with positive diagonal and `V Vᴴ = 1` is the identity. -/
theorem eq_one_of_isLowerTriangular_of_mul_conjTranspose_self_eq_one
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V.IsLowerTriangular) (hpos : ∀ i, 0 < V i i)
    (h : V * Vᴴ = 1) : V = 1 := …

/-- `A S Aᴴ = 1` forces `det A` to be a unit. -/
theorem isUnit_det_of_mul_mul_conjTranspose_eq_one {A S : Matrix (Fin n) (Fin n) ℂ}
    (h : A * S * Aᴴ = 1) : IsUnit A.det := …

/-- `A S Aᴴ = 1` gives `S = A⁻¹ (A⁻¹)ᴴ`. -/
theorem eq_inv_mul_conjTranspose_inv_of_mul_mul_conjTranspose_eq_one
    {A S : Matrix (Fin n) (Fin n) ℂ} (h : A * S * Aᴴ = 1) : S = A⁻¹ * (A⁻¹)ᴴ := …

/-- `A S Aᴴ = 1` forces `S` to be positive definite. -/
theorem posDef_of_mul_mul_conjTranspose_eq_one {A S : Matrix (Fin n) (Fin n) ℂ}
    (h : A * S * Aᴴ = 1) : S.PosDef := …

/-- **Uniqueness of the inverse Cholesky factor**: two lower triangular matrices `A`, `B` with
positive diagonals and `A S Aᴴ = 1 = B S Bᴴ` are equal. -/
theorem eq_of_isLowerTriangular_of_mul_mul_conjTranspose_eq_one
    {A B S : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular)
    (hApos : ∀ i, 0 < A i i) (hBpos : ∀ i, 0 < B i i) (hAS : A * S * Aᴴ = 1)
    (hBS : B * S * Bᴴ = 1) : A = B := …

/-- The inverse Cholesky factor `A = D^{-1/2} L⁻¹` of a positive definite `S`, where
`L⁻¹ S (L⁻¹)ᴴ = D` is Mathlib's LDL decomposition (`LDL.diag_eq_lowerInv_conj`). -/
noncomputable def ldlCoeff {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun j => (((√(LDL.diagEntries hS j).re)⁻¹ : ℝ) : ℂ)) * LDL.lowerInv hS

/-- `D^{-1/2} L⁻¹` is lower triangular. -/
theorem isLowerTriangular_ldlCoeff {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    (ldlCoeff hS).IsLowerTriangular := …

/-- The diagonal of `D^{-1/2} L⁻¹` is `D^{-1/2}` (the diagonal of `L⁻¹` is `1`). -/
theorem ldlCoeff_apply_self {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) (j : Fin n) :
    ldlCoeff hS j j = (((√(LDL.diagEntries hS j).re)⁻¹ : ℝ) : ℂ) := …

/-- The diagonal of `D^{-1/2} L⁻¹` is positive. -/
theorem ldlCoeff_apply_self_pos {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) (j : Fin n) :
    0 < ldlCoeff hS j j := …

/-- `A S Aᴴ = D^{-1/2} D D^{-1/2} = 1` for `A = D^{-1/2} L⁻¹`. -/
theorem ldlCoeff_mul_mul_conjTranspose {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    ldlCoeff hS * S * (ldlCoeff hS)ᴴ = 1 := …

/-- **Existence of the inverse Cholesky factor**: a positive definite `S` admits a lower
triangular `A` with positive diagonal and `A S Aᴴ = 1`. -/
theorem exists_isLowerTriangular_mul_mul_conjTranspose_eq_one {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsLowerTriangular ∧ (∀ j, 0 < A j j) ∧ A * S * Aᴴ = 1 := …

-- CountingStatistics/OrthoPolys.lean
/-- If `A` is lower triangular with positive diagonal and `A S Aᴴ = 1`, the polynomials with
coefficient rows `A j` form an orthonormal system.  (No integrability hypothesis: `A S Aᴴ = 1`
makes `S` positive definite, hence the moments exist, `CS.integrable_moment_of_posDef`.) -/
theorem isOrthonormalPolys_polysOfCoeff {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsLowerTriangular) (hpos : ∀ j, 0 < A j j) (h1 : A * momentMatrix Q n * Aᴴ = 1) :
    IsOrthonormalPolys Q n (polysOfCoeff A) := …

/-- The leading coefficients of an orthonormal system make its coefficient matrix invertible. -/
theorem IsOrthonormalPolys.isUnit_det_coeffMatrix {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) : IsUnit (coeffMatrix n p).det := …

/-- The monomials in terms of an orthonormal system: `z^i = ∑_j (A⁻¹)_{ij} p_j(z)` for `i < n`,
`A` the coefficient matrix. -/
theorem IsOrthonormalPolys.pow_eq_sum {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (i : Fin n) (z : ℂ) :
    z ^ (i : ℕ) = ∑ j : Fin n, (coeffMatrix n p)⁻¹ i j * (p j).eval z := …

/-- An orthonormal system forces the moments `i, k < n` to exist. -/
theorem IsOrthonormalPolys.integrable_moment {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (i k : Fin n) :
    Integrable (fun z => z ^ (i : ℕ) * conj z ^ (k : ℕ) * (weight Q n z : ℂ)) dA := …

/-- The coefficient matrix `A` of an orthonormal system satisfies `A S Aᴴ = 1`. -/
theorem IsOrthonormalPolys.coeffMatrix_mul_mul_conjTranspose {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) :
    coeffMatrix n p * momentMatrix Q n * (coeffMatrix n p)ᴴ = 1 := …

/-- If an orthonormal system exists, the moment matrix is positive definite. -/
theorem IsOrthonormalPolys.posDef_momentMatrix {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) :
    (momentMatrix Q n).PosDef := …

/-- If the moment matrix is positive definite, an orthonormal system exists (the rows of the
inverse Cholesky factor of `S`: Gram–Schmidt of the monomials). -/
theorem exists_isOrthonormalPolys_of_posDef (h : (momentMatrix Q n).PosDef) :
    ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p := …

/-- **Existence criterion**: an orthonormal system `p_0, …, p_{n-1}` for `e^{-nQ} dA` exists iff
the moment matrix is positive definite. -/
theorem exists_isOrthonormalPolys_iff :
    (∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p) ↔ (momentMatrix Q n).PosDef := …

/-- **Uniqueness** (p. 3): two orthonormal systems for `e^{-nQ} dA` (degree `j`, positive leading
coefficient) agree for `j < n`. -/
theorem eq_of_isOrthonormalPolys {p q : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (hq : IsOrthonormalPolys Q n q) {j : ℕ} (hj : j < n) : p j = q j := …

/-- The correlation kernel (5) does not depend on the choice of the orthonormal system. -/
theorem corrKernel_eq_of_isOrthonormalPolys {p q : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (hq : IsOrthonormalPolys Q n q) : corrKernel Q n p = corrKernel Q n q := …

open Classical in
/-- **The orthonormal polynomials** `p_j = p_{n,j}` of degree `j` with positive leading
coefficient for `e^{-nQ} dA` (p. 3): an orthonormal system, chosen; by
`CS.eq_of_isOrthonormalPolys` its members `j < n` do not depend on the choice.  Junk value `0`
if no orthonormal system exists (i.e. if the moment matrix is not positive definite); the members
`j ≥ n` are unspecified. -/
noncomputable def orthoPolys (Q : ℂ → ℝ) (n : ℕ) : ℕ → ℂ[X] :=
  if h : ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p then h.choose else fun _ => 0

/-- `orthoPolys Q n` is an orthonormal system as soon as one exists. -/
theorem isOrthonormalPolys_orthoPolys_of_exists (h : ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p) :
    IsOrthonormalPolys Q n (orthoPolys Q n) := …

/-- `orthoPolys Q n` is an orthonormal system if the moment matrix is positive definite. -/
theorem isOrthonormalPolys_orthoPolys_of_posDef (h : (momentMatrix Q n).PosDef) :
    IsOrthonormalPolys Q n (orthoPolys Q n) := …

/-- Every orthonormal system is the canonical one (for `j < n`). -/
theorem IsOrthonormalPolys.orthoPolys_eq {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    {j : ℕ} (hj : j < n) : orthoPolys Q n j = p j := …

/-- The correlation kernel of any orthonormal system is that of the canonical one. -/
theorem IsOrthonormalPolys.corrKernel_orthoPolys {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) : corrKernel Q n (orthoPolys Q n) = corrKernel Q n p := …

/-- **Existence** (p. 3): for continuous `Q` with the growth condition (2) there is an
orthonormal system `p_0, …, p_{n-1}` for `e^{-nQ} dA`, for every `n`. -/
theorem exists_isOrthonormalPolys (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : ∃ p : ℕ → ℂ[X], IsOrthonormalPolys Q n p := …

/-- For continuous `Q` with the growth condition (2), `orthoPolys Q n` is the orthonormal system
of p. 3, for every `n`. -/
theorem isOrthonormalPolys_orthoPolys (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsOrthonormalPolys Q n (orthoPolys Q n) := …

/-- The canonical correlation kernels form a reproducing family (p. 10). -/
theorem isReproducingFamily_corrKernel_orthoPolys (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsReproducingFamily (fun n => corrKernel Q n (orthoPolys Q n)) := …

/-- With an orthonormal system, `0 < Z_n < ∞` (`Z_n = n! |∏_j lc(p_j)|⁻²`). -/
theorem IsOrthonormalPolys.lintegral_jointDensity_pos_lt_top {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) :
    0 < ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) ∧
      ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) < ⊤ := …

/-- **`Z_n ∈ (0, ∞)`** (p. 2, after (3): "`Z_n > 0` is the normalization constant"): for
continuous `Q` with the growth condition (2), the normalisation constant of (3) is positive and
finite, for every `n`. -/
theorem lintegral_jointDensity_pos_lt_top (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) :
    0 < ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) ∧
      ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) < ⊤ := …

/-- For continuous `Q` with the growth condition (2), the eigenvalue law (3) is a probability
measure, for every `n`. -/
theorem isProbabilityMeasure_eigenvalueLaw_of_growth (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsProbabilityMeasure (eigenvalueLaw Q n) := …

/-- The potential of Theorem 1.1 has the orthonormal system `orthoPolys Q n`, for every `n`. -/
theorem BulkPotential.isOrthonormalPolys_orthoPolys {Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) (n : ℕ) : IsOrthonormalPolys Q n (orthoPolys Q n) := …

/-- The canonical correlation kernels of the potential of Theorem 1.1 form a reproducing
family. -/
theorem BulkPotential.isReproducingFamily_corrKernel_orthoPolys {Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) :
    IsReproducingFamily (fun n => corrKernel Q n (orthoPolys Q n)) := …

/-- For the potential of Theorem 1.1 the eigenvalue law (3) is a probability measure. -/
theorem BulkPotential.isProbabilityMeasure_eigenvalueLaw {Qc : ℂ → ℝ} {U : Set ℂ}
    (hQ : BulkPotential Q Qc U) (n : ℕ) : IsProbabilityMeasure (eigenvalueLaw Q n) := …

-- CountingStatistics/Canonical.lean
/-- ★ Proposition 5.1 (p. 21), corrected (NOTEBOOK N-01, N-03, N-04), for the correlation kernels
of the orthonormal polynomials of `Q`. -/
theorem prop51_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) := …

/-- ★ The printed constant `1/(2π√π)` of Proposition 5.1 is false whenever `0 < [f] < ∞`
(NOTEBOOK N-01), for the correlation kernels of the orthonormal polynomials of `Q`. -/
theorem prop51_printed_false_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f)) := …

/-- ★ Theorem 1.1 (p. 5), weighted-perimeter form, with the orthonormal polynomials of `Q`:
`Var N_A / √n → [𝟙_A]^{√ΔQ}_BV / (2π√π)` for every Borel `A` in a compact subset of the bulk. -/
theorem theorem11_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1))) := …

/-- ★ Theorem 1.1 (p. 5), `ℋ¹` form (NOTEBOOK N-20), with the orthonormal polynomials of `Q`. -/
theorem theorem11_hausdorff_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1])) := …

/-- ★ Corollary 5.8 (p. 27; NOTEBOOK N-15), with the orthonormal polynomials of `Q`. -/
theorem cor58_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1) := …

/-- The orthonormal polynomials of the Ginibre ensemble are `√(n^{j+1}/j!) z^j` (`j < n`), by
uniqueness. -/
theorem orthoPolys_ginibreQ {n j : ℕ} (hj : j < n) : orthoPolys ginibreQ n j = ginibrePoly n j := …

/-- The canonical Ginibre correlation kernel is the explicit one. -/
theorem corrKernel_orthoPolys_ginibreQ (n : ℕ) :
    corrKernel ginibreQ n (orthoPolys ginibreQ n) = corrKernel ginibreQ n (ginibrePoly n) := …

/-- The Ginibre ensemble satisfies the kernel estimates for its canonical correlation kernels
(non-vacuity of the hypothesis `hE` above). -/
theorem ginibre_kernelEstimates_orthoPolys :
    KernelEstimates ginibreQ ginibreQc (ball 0 1)
      (fun n => corrKernel ginibreQ n (orthoPolys ginibreQ n)) := …
```

## 5. NOTEBOOK candidates (pp. 2–3, checked against the PDF page image of p. 3)

1. **(C) Existence and uniqueness of `p_j` are not stated (p. 3).** The paper says "where the
   `p_j : ℂ → ℂ` are planar orthogonal polynomials, that is, complex polynomials of degree `j`
   and positive leading coefficient satisfying … `j, k = 0, 1, …`".
   - Existence holds iff the moment matrix `[∫ z^i z̄^k e^{-nQ} dA]_{i,k<n}` is positive definite.
     This is the case under (2) for continuous `Q`.
   - Uniqueness: two such systems agree for `j < n` (uniqueness of the inverse Cholesky factor).
     So "*the* orthonormal polynomials" and the "Hermitian symmetric choice" (5) are well defined.
     The non-uniqueness of the correlation kernel mentioned on p. 3 refers only to the gauge
     `𝒦(z,w) g(z)/g(w)`.
   - Formalization: `exists_isOrthonormalPolys_iff`, `eq_of_isOrthonormalPolys`,
     `corrKernel_eq_of_isOrthonormalPolys`, `orthoPolys`.
   - This complements N-24, which covers the range `j, k = 0, 1, …` vs `j < n(1+η) − 1`;
     `integrable_one_add_norm_pow_mul_weight` is the formal version of that range.
2. **(C) The normalisation `Z_n` of (3) (p. 2).** The paper says that (2) "assures us that
   `𝒵_n` exists"; this is the constant of the matrix model (1), not the `Z_n` of (3) (N-25).
   Of `Z_n` it says only "where `Z_n > 0` is the normalization constant [20]" (after (3),
   checked on the PDF page image).
   - Its finiteness and positivity hold under (2) and continuity (local boundedness below
     suffices; `C²` is more than needed): `Z_n = ∫ jointDensity dA^{⊗n} ∈ (0, ∞)` for every
     `n`, with `Z_n = n! ∏_j lc(p_j)^{-2}` (N-25).
   - Formalization: `lintegral_jointDensity_pos_lt_top`,
     `isProbabilityMeasure_eigenvalueLaw_of_growth`.
   - (2) alone (for measurable `Q`) does not suffice. `Q = 2 log|z|²` satisfies (2)
     (`Q / log|z|² ≡ 2`) but gives `e^{-nQ} = |z|^{-4n}`, which is not integrable at `0` for
     `n ≥ 1`. The paper's standing `C²` assumption excludes this.

## 6. Requests

- **R1 (coordinator: library and README).**
  - Add `import CountingStatistics.OrthoPolys` and `import CountingStatistics.Canonical` to
    `CountingStatistics.lean`, and `Canonical` to `Main.lean`.
  - README §1/§3: a row "M14 | `OrthoPolys.lean` (+ `OrthoPolys/*.lean`), `Canonical.lean` |
    existence/uniqueness of `p_j`, canonical main theorems | M00, M01, M01b, M06, M07, Tau Ceti".
  - Update the Defs docstring sentence "under `IsOrthonormalPolys Q n p`, `Z_n ∈ (0, ∞)`": it now
    also holds under (2) (`lintegral_jointDensity_pos_lt_top`).
- **R2 (coordinator: pinning and comparator; optional).** The canonical statements are the
  natural main results (★). Candidates for pinning: `isOrthonormalPolys_orthoPolys`,
  `eq_of_isOrthonormalPolys`, `corrKernel_eq_of_isOrthonormalPolys`,
  `isProbabilityMeasure_eigenvalueLaw_of_growth`, `theorem11_canonical`,
  `theorem11_hausdorff_canonical`, `cor58_canonical`, `prop51_canonical`. For comparator,
  `orthoPolys` would have to move to `Defs.lean`. That is possible as is: its definition
  mentions only `IsOrthonormalPolys`; it needs `open Classical in` (or `Classical.propDecidable`)
  and `noncomputable`. `momentMatrix` need not move: no candidate statement mentions it. Then
  `scripts/extract_statements.py` `MAIN` gains these names.
- **R3 (informational).** This module imports two Tau Ceti modules not previously used by the
  project, `TauCeti.Analysis.Matrix.LDL` and `TauCeti.LinearAlgebra.Matrix.Triangular`. They are
  now built in the shared package directory (`scripts/lbuild TauCeti.Analysis.Matrix.LDL`, about
  20 s). The Tau Ceti names used are listed under "Depends on". A future Tau Ceti bump must keep
  them.
- No change to any existing module is needed: `Bulk.lean`, `Defs.lean` and the others are
  untouched.
