# rv12 — Review of M17 `MatrixModel` (the matrix model (1) and its eigenvalue law (3))

Branch `rv/rv12-matrix-model`, from `f08b5f1`. Reviewed: `blueprint/M17_MatrixModel.md` (all
sections) and `CountingStatistics/MatrixModel.lean` together with
`CountingStatistics/MatrixModel/{Basic,Chart,Jacobian,Cover,Weyl,Normalization}.lean`.
Read for interfaces: `Defs.lean` (`dA`, `weight`, `jointDensity`, `eigenvalueLaw`,
`linearStatistic`, `numberVariance`). Read in Tau Ceti: `SpectralCoordinates`,
`Exponential/SkewAdjoint`, `AreaFormula/Integral`, `Haar/Lipschitz`, `Integral/Prod/Basic`,
`Compact/Haar` and `Riemannian/VolumeDensity/Hausdorff`. Read in Mathlib:
`Geometry/Euclidean/Volume/Measure`. Checked against the printed PDF, pp. 1–4 (page images),
and the TeX around (1)–(3).

Scratch directory: `/tmp/claude-1000/s/569030443773/scratchpad/rv12/`.

## Mechanical checks

| File / command | What it tests | Result |
|---|---|---|
| `scripts/lbuild CountingStatistics.MatrixModel` | the whole module builds | OK. 54 `declaration uses 'sorry'` warnings and nothing else. `MatrixModel.lean` has no `sorry`, so the 7 pinned theorems are assembled from the helpers. |
| `python3 scripts/check_binders.py CountingStatistics` | binder precedence | `0 binder(s) to review`. I also read every `∫⁻`/`⨆` of the pinned statements by hand: `∫⁻ z, G (…) * ∏ i, ∏ j ∈ Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(pi dA)` puts the Vandermonde factor inside the integral, and `c *` multiplies the whole integral. Correct. |
| `cmp2.py` | doc §6 against the Lean files, statement by statement (named arguments `(n := n)` and `@[simp]` handled) | 178 declarations on each side, **0 differences**. `IsGoodRadius` fields identical. |
| `cmp3.py` | bodies of the 33 `def`/`abbrev`/`structure` in §6 against Lean | **0 differences** |
| `Names.lean` | `#check @X` for the 590 identifier-like tokens in backticks of §§1–5 (imports `MatrixModel`, `Schur/Jacobian`, `Riemannian/VolumeDensity/Hausdorff`, `SpectralIntegration`) | Every real lemma name resolves. The 83 failures are maths notation (`A_a`, `N_reg`, `z_i`, …), field accesses (`e.symm`, `f.normDet`), module or scope names, the private model `lintegral_angularDet_pos_lt_top` (declared as "copy, not call"), and `mem_nhds_iff`, which is only ambiguous under `open Metric`. |
| `PF_{Chart,Jacobian,Cover,Weyl,Normalization}.lean` | **per-file availability**, as the doc claims: the names of §5.2–§5.6, each checked against an import of its own `MatrixModel/*.lean` file only | Every name used as a lemma resolves. The remaining failures are notation and file names, `ball_subset_ball` (needs the file's `open Metric`), and the declared models/source pointers `TauCeti.exists_lintegral_orderedEigenvalues_eq`, `lintegral_angularDet_pos_lt_top` and `LipschitzWith.lintegral_image_eq_lintegral_normDet_fderiv_mul`. |
| `F1.lean` | the plan steps of F1 and their fixes | The plan forms fail with `failed to synthesize Countable ↥(Matrix.unitaryGroup (Fin n) ℂ)`. The fixes (`Measurable.biSup (F : Set _) F.countable_toSet …` + `Finset.mem_coe`, and `Set.Countable.biUnion F.countable_toSet … Set.countable_range`) compile. |
| `Sig.lean`, `Sig2.lean`, `Sig3.lean` | signatures of the load-bearing lemmas (see F1 and the per-helper notes) and instances | `MeasurableMul`, `BorelSpace` and `CompactSpace` of `U(n)`; `IsProbabilityMeasure` and `IsOpenPosMeasure` of `haarProb`; `SFinite (normalMatrixVolume n)`; AddHaar `volume` on `ParamSpace n`: all found. `measure_preimage_mul_right` holds for **arbitrary** sets. Tau Ceti's area formula is stated with `(↑(fderiv ℝ f x)).normDet`, the same form as `normDet_fderiv_normalChart` (`rfl` checked). |
| `Sig2.lean` | normalisation of `μHE` | Proved in scratch: `volume = μHE[2 * n ^ 2]` on `MatrixSpace n` and `volume = μHE[n ^ 2 + n]` on `ParamSpace n`, both by `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`. |
| `Inst.lean` | which norm `relFrameDeriv` is elaborated with | None: in this Mathlib `fderiv` needs only `TopologicalSpace`/`Module`, and the matrix codomain uses `instTopologicalSpaceMatrix`. So `relFrameDeriv` and Tau Ceti's `L2Operator`-section lemmas (`spectralAngularFDeriv_apply`, `star_fderiv_relativeFrame`) are about the same term, with no instance mismatch. Also `∏ j > i, f j` is `rfl` to `∏ j ∈ Finset.Ioi i, f j`, so `Fin.prod_prod_Ioi_mul` applies directly. |
| `DefsOnly.lean` | the 8 statement-level definitions with `import Mathlib` only (a plain file, not a `module` with `@[expose] public section` like `Defs.lean`) | Compiles (see F4). |
| `jac.py` (numpy/scipy) | **Jacobian formula** `normDet DΦ_U(λ,a) = 2^{C(n,2)} ∏_{i<j} |λ_j-λ_i|² |det_ℝ A_a|` | `n = 1, 2, 3, 4`, random `U ∈ U(n)`, random `λ`, `|a|` of order `0, 0.3, 1, 2`: ratio `1.00000000` in all 16 cases. Method: `normDet` from a finite-difference Jacobian in real coordinates (`√det(JᵀJ)`). `A_a` is computed independently from Tau Ceti's *definition*: the ℝ-derivative at `b = a` of the strict upper entries of `E(a)ᴴE(b)`, with `E = exp ∘ skewAdjointOfStrictUpper`. The formula holds for all `a`, not only small `a`, and does not depend on `U`. |

## Summary verdict

**M17: minor fixes. No blocker.** All 7 pinned statements and every helper statement are
**true** as written. The definitions are **faithful** to p. 2 in the reading of NB-1. I checked
the edge cases `n = 0`, `n = 1` and the junk values by hand. The scaffold builds, and doc §6
matches the Lean files verbatim. There is one **major** finding, F1: a proof-plan step that fails
as written, with a one-line fix. The rest are minor (plan references, a dead helper, docstrings,
and a design point for the coordinator on comparator ★).

## Faithfulness of the definitions and of the pinned statements (priority 1)

| Paper (p. 2) | Lean | Verdict |
|---|---|---|
| "the standard metric in `ℂ^{n²}`" | `MatrixSpace n = EuclideanSpace ℂ (Fin n × Fin n)` | **OK.** `‖M‖² = ∑|M_ij|²` and `⟪M, M'⟫_ℝ = Re ∑ conj(M_ij) M'_ij` are proved (`norm_sq_eq_sum_toMatrix`, `real_inner_eq_sum_toMatrix`). This is the Euclidean metric of `ℝ^{2n²}`, and `volume = μHE[2n²]` on it (scratch). |
| normal matrices | `normalMatrices n = {M Mᴴ = Mᴴ M}` | **OK** (closed, `isClosed_normalMatrices`). |
| `dM`, "Riemannian volume form on the manifold of normal matrices" | `μHE[n²+n].restrict (normalMatrices n)` | **OK**, in the reading of NB-1. (a) **Normalisation.** `μHE[d]` is `μH[d]` rescaled by `addHaarScalarFactor volume μH[d]` on `EuclideanSpace ℝ (Fin d)`, so it *is* Lebesgue measure on every `d`-dimensional inner product space (Mathlib, `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`). (b) **Dimension.** `n² + n` is the real dimension of the regular part (`finrank_paramSpace`, and the chart has injective differential on the patch). (c) **Riemannian volume.** Tau Ceti's `map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_inner_mfderiv` is quoted correctly (read): the Riemannian volume pushed forward by an injective isometric immersion is `μHE[dim]` on the range. Within the project the same fact is in effect *formalized* chart by chart: `setLIntegral_patch_eq_area` says that on a chart image `dM = normDet(DΦ) dλ da`, and `normDet = √det(DΦᵀDΦ) = √det g` is the Riemannian density in coordinates. Suggest citing it in the docstring (F5). (d) **Singular set.** It is null (statement 1, `normalMatrixVolume_eq_restrict_separable`). A constant multiple of `dM` would not change `𝒫_n` anyway. |
| `Tr Q(M)` | `traceQ Q M = (charpoly.roots.map Q).sum` | **OK.** The roots are counted with multiplicity (`roots_charpoly_conj_diagonal`: for `M = W diag(λ) Wᴴ` this is `∑ Q(λ_i)`). Multiplicities only matter on a `dM`-null set. |
| `𝒵_n`, `𝒫_n` | `matrixModelZ`, `matrixModel = 𝒵⁻¹ • dM.withDensity e^{-n Tr Q}` | **OK.** Junk values: `𝒵_n = ∞ ⇒ 𝒫_n = 0`. `𝒵_n = 0` (giving `⊤ • …`) cannot happen for measurable `Q` (`matrixModelZ_pos`). Every pinned statement about the law assumes `Measurable Q`. |
| `N_A^{(n)}` | `eigenvalueCount A M = card (roots.filter (· ∈ A))` | **OK** (with multiplicity; classical decidability). The pinned proofs use the same instance; the build passes. |
| "the eigenvalues are distributed as (3)" | `lintegral_charpoly_roots_matrixModel` | **OK. This is equality of the point processes, in the strong form.** `G` ranges over *every* `G : Multiset ℂ → [0,∞]` whose pullback `z ↦ G({z_i})` is measurable. That is every function measurable for the quotient σ-algebra of `ℂⁿ → ℂⁿ/S_n`, so the statement is equality of the two push-forward laws on `ℂⁿ/S_n`. The configuration-space σ-algebra generated by the counts `N_B` is contained in that quotient σ-algebra, because `N_B({z_i}) = ∑ 𝟙_B(z_i)` is measurable for Borel `B`. Hence the statement implies equality of the laws of the eigenvalue point process, and it is implied by the permutation-invariant form (the proved corollary `lintegral_comp_enumeration_matrixModel`). No enumeration of the eigenvalues is needed. |
| `𝒵_n` exists (C² + (2)) | `matrixModelZ_pos (Measurable Q)`, `matrixModelZ_lt_top (Continuous Q) (2)`, `isProbabilityMeasure_matrixModel` | **OK.** These are weaker hypotheses than the paper's `C²`. The growth hypothesis is literally `BulkPotential.growth`, which is equivalent to `liminf Q/log|z|² > 1`. |
| `Var N_A^{(n)}` "is called the number variance" (p. 4) | `numberVariance_eq_evariance_eigenvalueCount` | **OK.** The right-hand side is the extended variance of `M ↦ #{eigenvalues of M in A}` under `𝒫_n`. For measurable `Q`, `𝒫_n` is either a probability measure or `0` (if `𝒵_n = ∞`, and then both sides are `0`). Under the paper's standing hypotheses it is a probability measure, so this is exactly the paper's number variance. `MeasurableSet A` is needed (A is Borel in Thm 1.1). |

**Hand checks, `n = 0` and `n = 1` (agree with doc §1.4).**
- `n = 0`. `MatrixSpace 0` is a point and `μHE[0] = μH[0]` is counting measure, so `dM = δ`. The
  `charpoly` of the empty matrix is `1`, with roots `0`. So `𝒵_0 = 1` and `𝒫_0 = δ`, while
  `Measure.pi` over `Fin 0` is a Dirac mass and `jointDensity = 1`. The Weyl formula holds with
  `c_0 = 1`. Along the proof route: `U(0)` is trivial, so `q = 1`; the angle space is a point with
  `A_a = id`, so `k = 1`; and `c₀ = 1`.
- `n = 1`. `MatrixSpace 1 ≅ ℂ` isometrically; `finrank = 2 = 1² + 1`, so `μHE[2]` is Lebesgue
  measure. Every matrix is normal, `traceQ Q M = Q(M₀₀)`, and
  `𝒫_1 = (∫e^{-Q}dxdy)⁻¹ e^{-Q}dxdy`. On the other side, `jointDensity Q 1 z = e^{-Q(z₀)}` and
  `eigenvalueLaw Q 1 = (π⁻¹∫e^{-Q})⁻¹ π⁻¹ e^{-Q} dxdy = 𝒫_1`. The constant is `c_1 = π`.

**Hypotheses of the pinned statements** are all used:
- `hQ` is used by the proofs for the measurability of `e^{-n∑Q}`, which the Weyl formula (and
  hence `𝒵_n = c_n Z_n`, `𝒵_n > 0`) needs.
- `Continuous Q` gives the lower bound on compact sets that `𝒵_n < ∞` needs.
- `hA` is needed (see below).

## Truth of the helper statements (priority 2)

Every helper was checked against its intended proof; the arguments below are mine. Points of
interest:

- **C1 `injOn_normalChart_one`.** Let `x, y` be in the patch with `Φ₁x = Φ₁y`, and put
  `W := E(b)ᴴE(a)`. Then `W diag(λ)Wᴴ = diag(μ)`. Entrywise, `W_ki(λ_i - μ_k) = 0`; with `λ`
  injective, `W` is row-monomial. The diagonal of `W` is nonzero (`diag_ne_zero`), so `W` is
  diagonal and `μ = λ`. Then `E(a) = E(b)W`, so the Hermitian charts at `d₀` agree, and `a = b` by
  `injOn_refDiag`. Correct, and injectivity holds for **all** distinct `λ`. The remark that it fails
  for large angles is also correct: for `n = 2`, `|a| = π/2` makes `E(a)` a signed permutation and
  `Φ₁(λ, a) = Φ₁(λ∘swap, 0)`. For `n = 2`, `(E(b)ᴴE(a))₁₁ = cos|a| cos|b| + e^{iθ} sin|a| sin|b|`,
  whose modulus is at least `cos(|a|+|b|)`. So `r = π/4` already satisfies `diag_ne_zero`.
- **Lemma B** (`exists_spectralMatrix_angularBall_le`, `nhds_one_of_mem_interior`). The
  `min r ε` variant must re-run Tau Ceti's proof, because the interior property is not monotone
  under shrinking the ball. The doc says so. The ordered-eigenvalue argument and the form of
  `selfAdjointConj_diagonal_eq_iff` give exactly `IsDiag ↑(star (E a) * U)`. Checked.
- **G1/G2** (`exists_isFramesCover`, `exists_normalChart_eq`). True: `t diag(λ) tᴴ = diag(λ)` for
  diagonal unitary `t`.
- **Step (iv).** `euclideanHausdorffMeasure_normalChart_image_eq_zero` holds for *arbitrary* `s`
  with `volume s = 0`: `Φ_U` is `C^∞` on the finite-dimensional `ParamSpace`, so it is Lipschitz on
  each `closedBall 0 R`, and `μHE[m] = volume` on `ParamSpace`. `singularNormalMatrices_subset`
  follows from G2 and A1. The remark that the naive count fails (`U(n) × {λ_i = λ_j}` has dimension
  `n² + 2n - 2`) is correct. Using the angular coordinates, which already quotient by the torus,
  avoids it.
- **σ-finiteness, a.e.-measurability.** True (but see F1 for the countability bookkeeping).
- **Jacobian.** Numerically confirmed (table above). Algebraically:
  `(KD − DK)_kl = K_kl(λ_l − λ_k)`, with `K_kl = (A_a b)_kl` for `k < l` and
  `K_kl = −conj (A_a b)_lk` for `k > l`, matching `angularMatrix`. The Gram operator is
  `id ⊕ (2|λ_j−λ_i|²)` on each real 2-dimensional coordinate, so `normDet L_λ = ∏ 2|λ_j−λ_i|²`.
  Finally `normDet(κ L S) = normDet(L)·|det S|` (`normDet_comp_of_finrank_eq`, signature checked).
- **Weyl side.**
  - `setLIntegral_patch_eq_haar` matches the signature of Tau Ceti's
    `lintegral_eq_lintegral_lintegral_of_measurePreserving` (`[SFinite μ]`, probability `ν`,
    `AEMeasurable T (μ.prod ν)`, a.e. measure preserving, `AEMeasurable f μ`).
  - `setLIntegral_patch_eq_area` matches the area formula, which needs injectivity of the
    differential (`injective_fderiv_normalChart`, using `angular_det_ne_zero`) and holds for
    non-measurable weights `g`.
  - `lintegral_patchSet_eq`, `exists_map_paramEquiv_volume` and `volume_pi_eq_smul_pi_dA`
    (`volume = π^n dA^{⊗n}`) are true.
- **Normalization.**
  - `mul_weight_le_of_growth`: for `t = |z| ≥ max R 1`,
    `(1+t²)^{n-1}e^{-nQ} ≤ 2^{n-1}t^{-2-2nη} ≤ 2^{n-1}2^s(1+t)^{-s}` with `s = 2+2nη > 0`. True,
    and `hη` is used: `s ≥ 0` is what is needed.
  - `prod_norm_sub_sq_le` is true, also for `n = 0, 1`, where `n - 1` is truncated subtraction.
  - `lintegral_jointDensity_pos` is true for measurable `Q`.
  - `exists_perm_of_map_eq` (via `Equiv.ofFiberEquiv` with `f := z'`, `g := z`) and
    `exists_eigenvalue_enumeration` are true.

**The phase-2 changes.**
- `conjMap_diagonal_mem_patch_iff` **without** `hr` is true.
  - For `r ≤ 0` the ball is empty and both sides are false.
  - (⇒) uses only A4(⇒) and `d` injective.
  - (⇐): with `W := E(a)ᴴU` row-monomial, `W diag(d)Wᴴ = diag(μ)` by A4(⇐). Here `μ` is
    injective because `ms μ = ms d` (A1 applied to `W` and `1`), and `U = E(a)W` gives
    `conjMap U (diag d) = Φ₁(mkParam μ a)` with `mkParam μ a ∈ patchSet`.
  - Neither direction uses `diag_ne_zero`, `injOn_refDiag` or `nhds_one`.
- `haarProb_setOf_conjMap_mem_patch` **without** `hr` is true. Write `M = V diag(d)Vᴴ` with `d`
  injective (separable). Then `{U | conjMap U M ∈ J} = (·*V)⁻¹' patchFrames` by `conjMap_mul` and
  C3. `measure_preimage_mul_right` needs only `MeasurableMul` and right invariance; it takes an
  arbitrary set, so no measurability of `patchFrames` is required.
- `aemeasurable_eigenvalueCount_matrixModel` **with** `hA` is true, and `hA` is necessary.
  Counterexample to the form without it: take `n = 1`, `Q = |z|²` and `A ⊂ ℂ` not Lebesgue
  measurable. `𝒫_1` is the Gaussian `∝ e^{-|z|²}dxdy`, which is equivalent to Lebesgue measure,
  and `eigenvalueCount A M = 𝟙_A(M₀₀)`. This is not a.e.-measurable. The new statement holds for
  every `Q` (`𝒫_n ≪ dM`).

## Findings

**F1 (major — incorrect plan step; one-line fix).**
Location: `aemeasurable_charpoly_roots` (Cover.lean:152; doc §5.4, l. 852; also §4.8, l. 503)
and `sigmaFinite_normalMatrixVolume` (Cover.lean:120; doc §5.4, l. 834).
The plan makes `h := ⨆ W ∈ F, (Φ_W '' patchSet).indicator (G ∘ roots)` measurable by
"`Measurable.iSup` twice; the second index is a `Prop`". But
`Measurable.iSup : [Countable ι] → …` (signature checked), and the outer index of `⨆ W ∈ F` is
all of `Matrix.unitaryGroup (Fin n) ℂ`, which is uncountable and has no `Countable` instance. The
step fails as written. The same applies to the countability of
`⋃ W ∈ F, range (fun R : ℕ => …)` in the σ-finiteness plan, where `Set.countable_iUnion` needs
`Countable ι`.
**Fix.**
- In both plans, write the supremum or union over the set `(F : Set _)`.
- For measurability, use `Measurable.biSup (F : Set _) F.countable_toSet fun W _ =>
  measurable_indicator_roots_normalChart_image hr W hG` (signature checked: `(s : Set ι) →
  s.Countable → (∀ i ∈ s, Measurable (f i)) → Measurable fun b => ⨆ i ∈ s, f i b`), with
  `Finset.mem_coe` to pass between `W ∈ F` and `W ∈ (F : Set _)`.
- For countability, use `Set.Countable.biUnion F.countable_toSet fun W _ => Set.countable_range _`,
  in the spirit of the proved `euclideanHausdorffMeasure_singularNormalMatrices`, which uses
  `measure_biUnion_null_iff F.countable_toSet`. Do not use `Set.Finite.biUnion`: the inner sets
  `range (fun R : ℕ => …)` are infinite.
- Both fixes, and the failure of the plan forms, are checked in `F1.lean`.
- Alternative for both: index by the `Fintype` subtype `{W // W ∈ F}`.

**F2 (minor — plan reference).** `sigmaFinite_normalMatrixVolume` plan (doc l. 837): "…`< ⊤` by
`Measure.restrict_le_self` and the previous lemma". In §5.4 the previous lemma is
`normalMatrices_subset_iUnion_closedBall`. The bound needed is
`euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top`. Name it.

**F3 (minor — dead helper).** `measurableSet_patchFrames` (Weyl.lean:61) is consumed by no plan.
C4 uses `measure_preimage_mul_right`, which holds for arbitrary sets; C5 uses `measure_mono` and
`IsOpen.measure_pos`; and the Haar side measures `(fun U => conjMap U M) ⁻¹' patch`, not
`patchFrames`. Delete it, which saves one `sorry`, or mark it optional in §5.7. No freeze issue
(helper).

**F4 (minor — design, for the coordinator; relates to R1).** The 8 statement-level definitions
(`MatrixSpace`, `toMatrix`, `normalMatrices`, `traceQ`, `normalMatrixVolume`, `matrixModelZ`,
`matrixModel`, `eigenvalueCount`) compile with `import Mathlib` alone (`DefsOnly.lean`). Every
pinned statement is then expressible over `Defs.lean` + Mathlib. If any of them is to become a
comparator ★, it must be built from `Defs.lean` only (`scripts/make_challenge.py`). The natural
candidates are `lintegral_charpoly_roots_matrixModel`, `numberVariance_eq_evariance_eigenvalueCount`
and `isProbabilityMeasure_matrixModel`. In that case the 8 definitions must move verbatim from
`MatrixModel/Basic.lean` to `Defs.lean`, adding `open scoped Matrix` for `ᴴ` (Defs does not open
it). `DefsOnly.lean` was a plain file; inside the `module`/`@[expose] public section` of
`Defs.lean` it should compile the same way, but that is not tested. Independently of ★: the 7
statements are not yet in README §4 (R1). `scripts/check_statements.py` compares *every*
declaration under `CountingStatistics/` at its reference tag, so the statements are frozen
automatically once the M17 files are in the tree at that tag. The README listing is
documentation, and comparator ★ would additionally need an entry in
`comparator/statements.lean`.

**F5 (minor — docstrings).**
- (a) `normalMatrixVolume` (Basic.lean:54) and the `MatrixModel.lean` module docstring (l. 34)
  and the `normalMatrixVolume_eq_restrict_separable` docstring (l. 77) send the reader to
  "`blueprint/M17_MatrixModel.md` §2". The faithfulness argument is in **§1.3** (with §4.6, §4.7);
  §2 is the plan overview. Also cite `setLIntegral_patch_eq_area` as the in-project witness that
  `dM` is `√det g dλ da` in coordinates.
- (b) `matrixModel` (Basic.lean:63): "under the growth condition (2), `0 < 𝒵_n < ∞`" should read
  "for continuous `Q` satisfying (2)". Positivity needs only measurable `Q`.
- (c) `det_angularShear` (Jacobian.lean:204): the docstring says `|det S_a| = |det A_a|`, but the
  statement (true, and stronger) has no absolute values.

**F6 (minor — plan detail).** The `hasFDerivAt_relative` plan (doc l. 712) says "compose with the
CLM `ofMatrix` (the linear map `L` in the proof of `contDiff_ofMatrix`)". `L` is a local `let`
there, not a declaration. Add a named helper in the `Smooth` section (e.g.
`ofMatrixCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] MatrixSpace n` with `⇑ofMatrixCLM = ofMatrix`) and
use it in `contDiff_ofMatrix`, `exists_ball_diag_ne_zero` and `hasFDerivAt_relative`. This proof
is also the longest (≈ 50 lines); the split the doc already allows is advisable.

**F7 (info, no action).** `measurableSet_patch` and `measurableSet_normalChart_image` take `hr`
for Lusin–Souslin. Measurability also holds without it: `patchSet` is open, hence σ-compact, and
its continuous image is σ-compact, hence Borel. `hr` is used by the proof as written, so the
linter does not fire. Keep as is.

**Priority 3 (completeness for implementers).** Apart from F1, F2 and F6, the plans are concrete,
cite real names, and stay within ≈ 60 lines. The riskiest are
- `hasFDerivAt_relative` (instance bookkeeping);
- `sum_re_star_angularMatrix_mul` (reindexing `Fin n × Fin n` into `k < l`, `l < k`, diagonal);
- `lintegral_patchSet_eq` (transport plus Tonelli plus null set).

The doc flags all three in §5.8, and each has an explicit split.

Two conventions a literal implementer might trip on are already documented:
- the inner-product instance path on `EuclideanSpace ℂ _` (§5, "Conventions");
- `fderiv` being norm-free, which I confirmed (`Inst.lean`). Implementers may rely on it: no
  `L2Operator` instance is needed to *state* `relFrameDeriv`, only to use Tau Ceti's `ContDiff`
  and `HasFDerivAt.unitary_conj_of_eq_one` lemmas.

## NOTEBOOK candidates

- **NB-1: confirmed, kind C (clarification), with reworded text.**
  - *What p. 2 says.* "where `dM` is the Riemannian volume form on the manifold of normal
    matrices, induced by the standard metric in `ℂ^{n²}`".
  - *Why "manifold" fails.* For `n ≥ 2` the set `N` of normal matrices is **not an embedded `C¹`
    submanifold** of `ℂ^{n²}`. `N` is a real cone. If it were a `C¹` submanifold near `0`, its
    tangent space at `0` would contain `N`, hence the ℝ-span of the Hermitian and anti-Hermitian
    matrices, which is all of `ℂ^{n²}` (`2n²` dimensions). But the dense regular part has
    dimension `n² + n < 2n²`.
  - *Where `N` is singular.* At exactly the matrices with a repeated eigenvalue, and for the same
    reason. At `M₀` with eigenvalue multiplicities `m_1, …, m_k`, the tangent cone of `N` spans
    the full `m_j × m_j` diagonal blocks plus the off-block orbit directions. That is
    `n² + ∑ m_j²` real dimensions, which exceeds `n² + n` iff some `m_j ≥ 2`.
  - *Precise wording.* Say "not a `C¹` submanifold", not "not a manifold": this argument does not
    decide whether `N` is a topological manifold, and that question is irrelevant here.
  - *The correct reading.* `dM` is the Riemannian volume of `N_reg` (an embedded submanifold of
    real dimension `n² + n` whose complement in `N` is null), i.e. `ℋ^{n²+n}` restricted to `N`.
    "Volume form" should be "volume measure" (no orientation is needed).
  - *Lean.* `normalMatrixVolume`, `normalMatrixVolume_eq_restrict_separable`.
- **NB-2: rejected.** The printed text is: "We shall assume that `Q` is `C²` on `ℂ`. Furthermore,
  we assume that (2), which assures us that `𝒵_n` exists." The paper never claims that (2)
  *alone* gives `𝒵_n < ∞`. Under its standing `C²` assumption (continuity suffices), (2) does give
  it, and this is exactly `matrixModelZ_lt_top`. The observation is a hypothesis-design remark for
  the M17 doc §1.3, where it already is, not an entry about the paper.
- **NB-3: confirmed, kind C (formalization note, parallel to N-25)**, to be entered when the 54
  `sorry`s are filled.
  - *What p. 2 does.* The passage (1) ⇒ (3) is quoted ("[20]", Chau–Zaboronsky, checked in the
    TeX bibliography).
  - *What is formalized.* The Weyl integration formula for normal matrices, with
    `normDet = 2^{n(n-1)/2} ∏_{i<j}|λ_i-λ_j|² |det A_a|`. From it: the eigenvalue law of (1)
    is (3), `𝒵_n = c_n Z_n` with `c_n ∈ (0,∞)`, and `numberVariance` is the variance of the
    eigenvalue count under (1).
  - *Lean.* `exists_lintegral_normalMatrixVolume_eq`, `lintegral_charpoly_roots_matrixModel`,
    `numberVariance_eq_evariance_eigenvalueCount`.
- **New candidates:** none.

## Blockers and majors (one line each)

- No blockers.
- **F1 (major):** the `aemeasurable_charpoly_roots` and `sigmaFinite_normalMatrixVolume` plans
  apply `Measurable.iSup` / `Set.countable_iUnion` to `⨆/⋃ W ∈ F` over the uncountable `U(n)`.
  Use `Measurable.biSup (F : Set _) F.countable_toSet …` and
  `Set.Countable.biUnion F.countable_toSet`.
