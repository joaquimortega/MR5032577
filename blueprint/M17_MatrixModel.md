# M17 — The random normal matrix model (1) and its eigenvalue law (3)

**Paper.** Marzo–Molag–Ortega-Cerdà, JLMS 113 (2026) e70462, **pp. 2–4**: display (1) (the
matrix model), (2) (growth), (3) (the eigenvalue law, quoted from Chau–Zaboronsky [20]), the
definition of `N_A^{(n)}` and of the number variance (pp. 3–4).

**Files.**
- `CountingStatistics/MatrixModel.lean`: the pinned statements (unchanged since phase 1), proved
  from the helpers; the variance helpers; the permutation-invariant corollary.
- `CountingStatistics/MatrixModel/Basic.lean`: the definitions (moved verbatim from
  `MatrixModel.lean`), `ofMatrix`, unitary conjugation `conjMap`.
- `CountingStatistics/MatrixModel/Chart.lean`: parameter space, normal chart, A1–A4, Lemma B,
  C1, frame cover.
- `CountingStatistics/MatrixModel/Jacobian.lean`: step (i).
- `CountingStatistics/MatrixModel/Cover.lean`: invariance, step (iv), σ-finiteness,
  measurability.
- `CountingStatistics/MatrixModel/Weyl.lean`: step (ii) (patch integral, both sides).
- `CountingStatistics/MatrixModel/Normalization.lean`: `Z_n`, counting, enumerations.

None is imported by `CountingStatistics.lean` (Request R1).

**Status (phase 2).** Scaffold complete: every helper of the plan is stated (true statements,
docstrings): 33 definitions and 145 theorems, of which **91 are proved and 54 are `sorry`**,
each `sorry` with a proof plan in §5 (≤ ~60 lines).
All seven pinned theorems and the corollaries are **proved from the helpers**
(`MatrixModel.lean` has no `sorry`). `Basic.lean` is fully proved. `scripts/lbuild
CountingStatistics.MatrixModel`: only `declaration uses 'sorry'` warnings;
`scripts/check_binders.py`: 0 binders to review.

**Depends on.**
- M00 `Defs.lean`: `dA`, `weight`, `jointDensity`, `eigenvalueLaw`, `linearStatistic`,
  `numberVariance`.
- M01b `Determinantal/Law.lean`: the instance `CS.sigmaFinite_dA`.
- Tau Ceti (built with `scripts/lbuild`, no failure under the 6 GB cap):
  `LinearAlgebra/Matrix/UnitaryGroup/Basic`, `Topology/Algebra/UnitaryGroup` (instance
  `CompactSpace (unitaryGroup n 𝕜)`), `Analysis/Matrix/Frobenius`,
  `Analysis/Matrix/Eigenvalues/SpectralCoordinates`, `Analysis/Matrix/Normal`,
  `Analysis/Calculus/FDeriv/Unitary`, `MeasureTheory/Measure/Haar/Lipschitz`,
  `MeasureTheory/Function/AreaFormula/{Lipschitz,Integral}`, `MeasureTheory/Integral/Prod/Basic`,
  `MeasureTheory/Integral/Pi`, `RepresentationTheory/Compact/Haar`; for the faithfulness
  citations only: `Analysis/Matrix/Eigenvalues/Schur/Jacobian`,
  `Geometry/Manifold/Riemannian/VolumeDensity/Hausdorff` (built, not imported).

**Verification of names.** The names of §5 were `#check`-ed in scratch files that import only
the corresponding `MatrixModel/*.lean` file (so every cited lemma is available where the `sorry`
is), and the names of §§1–4 against the built modules (Schur, Riemannian-volume and
`SpectralIntegration` modules, which are cited but not imported, included). Names written as
"model" or "source pointer" (e.g. Tau Ceti's private `lintegral_angularDet_pos_lt_top`) are proofs
to copy, not lemmas to call. Corrected names relative to phase 1: `TauCeti.Matrix.isCompact_unitaryGroup` and the instance
`TauCeti.Matrix.instCompactSpaceSubtypeMatrixMemSubmonoidUnitaryGroup_tauCeti`,
`Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal`, `Matrix.charpoly_unitary_conj`,
`Matrix.conjStarAlgAut_diagonal_eq_iff`, `TauCeti.isDiag_of_commute_diagonal`,
`selfAdjoint.orderedEigenvalues_selfAdjointConj`, `Fin.prod_prod_Ioi_mul` (namespace `Fin`).

**Provides.** `MatrixSpace`, `toMatrix`, `normalMatrices`, `traceQ`, `normalMatrixVolume`,
`matrixModelZ`, `matrixModel`, `eigenvalueCount`; the statements of §1.2;
`lintegral_comp_enumeration_matrixModel`, `integral_eigenvalueCount_matrixModel`.

---

## 1. Statement and faithfulness

### 1.1 Definitions (Lean, verbatim in §6)

| Paper (p. 2) | Lean |
|---|---|
| `ℂ^{n²}` with its standard metric | `MatrixSpace n := EuclideanSpace ℂ (Fin n × Fin n)`; real inner product `Re ∑ X_ij conj Y_ij = Re tr(X Yᴴ)`, norm = Frobenius norm. `toMatrix M = Matrix.of fun i j => M (i, j)` |
| normal matrices | `normalMatrices n = {M ∣ toMatrix M * (toMatrix M)ᴴ = (toMatrix M)ᴴ * toMatrix M}` |
| `Tr Q(M)` = sum of `Q` at the eigenvalues | `traceQ Q M = (M.charpoly.roots.map Q).sum` (roots with multiplicity; `charpoly` splits over `ℂ`, so this is `∑_i Q(λ_i)`) |
| `dM` | `normalMatrixVolume n = μHE[n ^ 2 + n].restrict (normalMatrices n)` |
| `𝒵_n` | `matrixModelZ Q n = ∫⁻ M, ofReal (exp (-(n * traceQ Q (toMatrix M)))) ∂normalMatrixVolume n` |
| `d𝒫_n = 𝒵_n⁻¹ e^{-n Tr Q} dM` | `matrixModel Q n = (matrixModelZ Q n)⁻¹ • (normalMatrixVolume n).withDensity (…)` |
| `N_A^{(n)}` | `eigenvalueCount A M = (M.charpoly.roots.filter (· ∈ A)).card` (classical decidability) |

### 1.2 Statements (proved from the helpers of §5)

1. `normalMatrixVolume_eq_restrict_separable n`: `dM` does not charge the normal matrices with a
   repeated eigenvalue (step (iv)).
2. `exists_lintegral_normalMatrixVolume_eq n` (**Weyl integration formula**, the core):
   `∃ c ∈ (0, ∞), ∀ G : Multiset ℂ → ℝ≥0∞` with `z ↦ G({z_1,…,z_n})` measurable,
   `∫⁻ G(roots(charpoly M)) dM = c * ∫⁻ G({z_i}) ∏_{i<j} ‖z_j - z_i‖ₑ² d(dA^{⊗n})`.
   The constant does not depend on `G` (nor on `Q`).
3. `lintegral_charpoly_roots_matrixModel (hQ : Measurable Q) n G hG`: the eigenvalue point
   process of `𝒫_n` is that of `eigenvalueLaw Q n`:
   `∫⁻ G(roots(charpoly M)) d𝒫_n = ∫⁻ G({z_i}) d(eigenvalueLaw Q n)`.
4. `matrixModelZ_pos (hQ : Measurable Q) n : 0 < 𝒵_n`;
   `matrixModelZ_lt_top (hQ : Continuous Q) (hgrowth : (2)) n : 𝒵_n < ⊤`;
   `isProbabilityMeasure_matrixModel` (same hypotheses).
5. `numberVariance_eq_evariance_eigenvalueCount (hQ : Measurable Q) n (hA : MeasurableSet A)`:
   `numberVariance Q n A = evariance (fun M => (eigenvalueCount A (toMatrix M) : ℝ)) (matrixModel Q n)`.
   This is the point of the module: every theorem of the project stated for `numberVariance`
   (Theorems 1.1, Corollary 5.8, …) is a theorem about the eigenvalues of random normal matrices.

### 1.3 Faithfulness

**`dM`.** The paper's `dM` is "the Riemannian volume form on the manifold of normal matrices,
induced by the standard metric in `ℂ^{n²}`". Strictly, `N = normalMatrices n` is **not** a
manifold: it is a real-algebraic cone that is singular at the matrices with a repeated eigenvalue
(at `0`: a `C¹` tangent space at `0` of a cone contains the cone, but `N` contains the Hermitian
and the anti-Hermitian matrices, which span `ℂ^{n²}`, while `dim N = n² + n < 2n²` for `n ≥ 2`;
NOTEBOOK candidate NB-1). The paper's statement is meaningful with "manifold" read as the regular
part `N_reg = {M ∈ N : charpoly M separable}`:

- *`N_reg` is an embedded `C^∞` submanifold of `ℂ^{n²}` of real dimension `n² + n`* (step (iii),
  the slice chart of §4.6, from Tau Ceti's Schur chart
  `Matrix.exists_schurMatrix_openPartialHomeomorph_of_separable`), and `N_reg` is open in `N`.
- *Its Riemannian volume for the induced metric is `μHE[n² + n]` restricted to `N_reg`*: this is
  Tau Ceti's `TauCeti.map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_inner_mfderiv`
  (pushforward of the Riemannian volume of a Lindelöf manifold under an injective map whose
  tangent maps are isometric = `μHE[dim]` on the range), applied to the inclusion `N_reg → ℂ^{n²}`;
  equivalently, by the area formula, in a local chart `Φ` the Riemannian density
  `√det(DΦᵀDΦ) = normDet DΦ` is the density of `μHE` (Federer 3.2.46).
- *`N_sing = N \ N_reg` is `μHE[n² + n]`-null* (statement 1, step (iv)).

Hence `dM = μHE[n² + n]|_{N_reg} = μHE[n² + n]|_N = normalMatrixVolume n`. The Lean definition
uses the extrinsic (Hausdorff) description; the identification with the intrinsic Riemannian
volume is not formalized (it would need a `ChartedSpace` structure on the subtype `N_reg`), and is
justified by the two Tau Ceti theorems quoted. Any other normalisation of `dM` (a constant
multiple) gives the same `𝒫_n`.

**`Tr Q(M)`.** `traceQ` sums `Q` over the roots of the characteristic polynomial with
multiplicity; for `M = U diag(λ) Uᴴ` this is `∑_i Q(λ_i)` (`Matrix.charpoly_unitary_conj`,
`Matrix.charpoly_diagonal`, `roots_multiset_prod_X_sub_C`). For normal `M` and `Q` a polynomial in `z, z̄`
this is the trace of the functional calculus `Q(M)`, the paper's notation.

**"The eigenvalues of `M` are distributed as (3)".** A point configuration of `n` eigenvalues is
a multiset; (3) is a symmetric law on `ℂⁿ`, i.e. a law of the multiset `{z_1, …, z_n}`. Statement
3 says that for every `G : Multiset ℂ → [0, ∞]` measurable for the quotient σ-algebra of
`ℂⁿ → ℂⁿ/S_n` (that is: `z ↦ G({z_i})` measurable), the two expectations agree. This is exactly
equality of the pushforwards to the symmetric quotient, without putting a σ-algebra on
`Multiset ℂ` and without choosing an enumeration of the eigenvalues. It is equivalent to the
"permutation-invariant `F`" form: a measurable `F : ℂⁿ → [0, ∞]` invariant under permutations is
`F = G ∘ (z ↦ {z_i})` with `G(s) := F(any enumeration of s)`, and then `F(λ(M)) = G(spec M)` for
any enumeration `λ(M)` of the eigenvalues. (The enumeration form would need, in Lean, a lemma
"equal multisets `map z univ = map z' univ` ⇒ `z' = z ∘ σ`", not in Mathlib; it adds nothing.)

**Hypotheses.** Statement 3 needs only `Measurable Q` (for the measurability of
`z ↦ G({z_i}) e^{-n ∑ Q(z_i)}`): by the Weyl formula `𝒵_n = c_n Z_n` with `c_n ∈ (0, ∞)`
(`Z_n` the normalisation of (3)), so if `𝒵_n = ∞` then `Z_n = ∞` and **both** `𝒫_n` and
`eigenvalueLaw Q n` are the zero measure (junk value of `Defs.lean`), and the identity holds
trivially. The growth condition (2) (paper: "which assures us that `𝒵_n` exists") is used only for
`𝒵_n < ∞`, and there it needs a lower bound of `Q` on compact sets (with `R ≤ 0` or near `0`,
(2) says nothing; `Real.log 0 = 0`): we assume `Continuous Q` (the paper assumes `C²`). `(2)` is
written as in `BulkPotential.growth`: `∃ η > 0, ∃ R, ∀ z, R ≤ ‖z‖ → (1 + η) log ‖z‖² ≤ Q z`,
equivalent to `liminf Q(z)/log|z|² > 1`. The corollary 5 needs `MeasurableSet A` and
`Measurable Q`, no growth (junk case: both sides `0`).

### 1.4 Sanity checks `n = 0`, `n = 1`

- `n = 0`. `MatrixSpace 0` is a point, `normalMatrices 0 = univ`, `μHE[0] = μH[0]` is the
  counting measure (`Measure.euclideanHausdorffMeasure_zero`), so `dM = δ_0`. `charpoly` of the
  empty matrix is `1`, its roots `0`, `traceQ = 0`, `𝒵_0 = 1`, `𝒫_0 = δ_0`. On the other side
  `Measure.pi` over `Fin 0` is a Dirac mass (`Measure.pi_of_empty`), `jointDensity = 1`,
  `eigenvalueLaw Q 0 = δ`. Statement 2 holds with `c_0 = 1`; statement 3 reads `G 0 = G 0`.
- `n = 1`. `MatrixSpace 1 ≅ ℂ` isometrically (`M ↦ M (0,0)`), every `1 × 1` matrix is normal,
  `finrank ℝ (MatrixSpace 1) = 2 = 1² + 1`, so `μHE[2] = volume`
  (`InnerProductSpace.euclideanHausdorffMeasure_eq_volume`) and `dM` is Lebesgue measure on `ℂ`.
  `charpoly = X - C M₀₀`, `traceQ Q M = Q(M₀₀)`; `𝒫_1 = (∫ e^{-Q} dx dy)⁻¹ e^{-Q} dx dy`.
  `jointDensity Q 1 z = e^{-Q(z_0)}`, `dA = π⁻¹ dx dy`, so
  `eigenvalueLaw Q 1 = (π⁻¹ ∫ e^{-Q})⁻¹ π⁻¹ e^{-Q} dx dy = 𝒫_1` ✓. Statement 2 holds with
  `c_1 = π`. No angles (`FinStrictUpper 1` is empty), `Δ ≡ 1`.

### 1.5 Deviations from the requested forms (for the coordinator)

- The main theorem is **split** into `matrixModelZ_pos` (`Measurable Q`), `matrixModelZ_lt_top`
  (`Continuous Q` + (2)), `isProbabilityMeasure_matrixModel`, and the law identity
  `lintegral_charpoly_roots_matrixModel` (`Measurable Q` only), instead of one conjunction, so
  that each statement carries only the hypotheses its proof uses.
- The law identity is stated for **functions `G` of the eigenvalue multiset** (measurable on
  `ℂⁿ/S_n`) instead of permutation-invariant `F : ℂⁿ → [0, ∞]` evaluated at an enumeration of
  the eigenvalues; the two are equivalent (§1.3). The `F`-form can be added in phase 2 as a
  corollary (≈ 40 lines: the lemma `Multiset.map z univ = Multiset.map z' univ → ∃ σ, z' = z ∘ σ`
  is not in Mathlib).
- The Weyl formula (statement 2) is pinned as the **unnormalised core**, `Q`-free, with the
  constant quantified before `G`.
- `toMatrix` is a plain function; the linear (isometric) equivalence `MatrixSpace n ≃ Matrix` is
  deferred to phase 2 (helper 1).
- Steps (iii) and (v) of the suggested plan are **not used** (R-a, R-b).
- Step (iv) is proved as "Lipschitz image of a **null set of the same dimension** `n² + n`"
  (`Φ_W(K_R ∩ ι⁻¹(Λ_rep × 𝒜))`), not as an image of a lower-dimensional space; the quotient by
  the torus is built into the angular coordinates.
- `normalMatrixVolume_eq_restrict_separable` (statement 1) is added: it is the Lean form of the
  faithfulness claim "`dM` lives on the regular part".
- Phase 2: the definitions moved verbatim to `MatrixModel/Basic.lean` (the pinned statements are
  unchanged); the permutation-invariant form was added as the corollary
  `lintegral_comp_enumeration_matrixModel` (≈ 25 lines, with the helper `exists_perm_of_map_eq`
  and, for non-vacuity, `exists_eigenvalue_enumeration`).

---

## 2. Proof plan (overview)

The plan adapts Tau Ceti's Hermitian Weyl formula
(`MeasureTheory/Measure/SelfAdjointMatrix/SpectralIntegration.lean`,
`TauCeti.exists_lintegral_orderedEigenvalues_eq`): compute the integral over **one local patch** `J` in two
ways — by the area formula in a spectral chart, and by averaging over the unitary group with Haar
measure — and divide by the Haar fraction of the patch. Differences with the Hermitian case, each
handled below:

| Hermitian (Tau Ceti) | Normal (here) |
|---|---|
| ambient = vector space `Herm`, `volume`; chart is a local diffeo (square Jacobian, `det`) | ambient `N ⊆ ℂ^{n²}` of codimension `n² - n`; measure `μHE[n²+n]`; rectangular Jacobian `normDet` and the area formula into higher dimension (Tau Ceti `AreaFormula`) |
| eigenvalues real, continuous ordered eigenvalues, chamber | complex eigenvalues, no continuous ordering. **Route change R-b:** no chamber: the patch uses all distinct `λ`, injectivity is obtained by shrinking the angular ball (§4.3); step (v) disappears |
| a.e. simple spectrum: discriminant on a vector space | `N` is not a vector space: **dimension count** through a finite cover of `U(n)` by frame patches (§4.7, step (iv)) |
| `volume` σ-finite, functionals of the ordered eigenvalues continuous | `μHE[n²+n]|_N` σ-finite and `M ↦ G(spec M)` a.e.-measurable: both from the same finite cover (§4.8) |
| `q > 0` from the interior of the patch in `Herm` | the frame set of the patch is the Hermitian one: `q > 0` from Tau Ceti's `TauCeti.exists_spectralMatrix_angularBall` directly. **Route change R-a:** relative openness of chart images in `N` (step (iii)) is **not used** in the proof; it is written out in §4.6 for the faithfulness claim only |

Order of the proof: §4.1 spectral facts → §4.2 frames near `1` → §4.3 the chart and its
injectivity → §4.4 Jacobian (i) → §4.7 cover, (iv) → §4.8 measurability, σ-finiteness → §4.5
Haar averaging (ii) and the Weyl formula → §4.9 normalisation, main theorem, variance.

---

## 3. Notation

- `n ≥ 0`, `m := n² + n`. `V := MatrixSpace n`, real dimension `2n²`. Matrices and points of `V`
  are identified through `toMatrix`. `N := normalMatrices n`, `μ := normalMatrixVolume n`.
- `U(n) := Matrix.unitaryGroup (Fin n) ℂ`; `T ⊆ U(n)` the diagonal unitaries; `Haar :=
  TauCeti.haarProb U(n)` (probability, left and right invariant: instances
  `TauCeti.isProbabilityMeasure_haarProb`, `TauCeti.isMulRightInvariant_haarProb`);
  `CompactSpace U(n)` (Tau Ceti `Topology/Algebra/UnitaryGroup.lean`).
- For `W ∈ U(n)`: `κ_W : V → V`, `κ_W M = W M Wᴴ`, a linear isometry equivalence of `V`
  (`‖W X Wᴴ‖_F = ‖X‖_F`), `κ_W(N) = N`.
- Angles `𝒜 := TauCeti.FinStrictUpper n → ℂ` (`card = n.choose 2`, `TauCeti.card_finStrictUpper`;
  real dimension `n² - n`). `E(a) := TauCeti.expStrictUpper a ∈ U(n)`: the exponential of the
  zero-diagonal skew-Hermitian matrix with strict upper entries `a`; `E(0) = 1`
  (`TauCeti.expStrictUpper_zero`), smooth (`TauCeti.contDiff_expStrictUpper`).
- Eigenvalue vectors `Λ := Fin n → ℂ`; `Λ_dist := {λ | Injective λ}` (open),
  `Λ_rep := Λ \ Λ_dist`. `ms λ := Multiset.map λ univ.val`. `Δ(λ) := ∏_{i<j} |λ_i - λ_j|²`.
- Parameter space `P := EuclideanSpace ℂ (Fin n ⊕ FinStrictUpper n)` (an inner product space, as
  the area formula requires), `ι : P ≃L[ℝ] Λ × 𝒜` the coordinate equivalence
  (`x ↦ (x ∘ inl, x ∘ inr)`). `finrank ℝ P = 2(n + n.choose 2) = n² + n` (checked in Lean:
  `Module.finrank_mul_finrank`, `Complex.finrank_real_complex`, `finrank_euclideanSpace`,
  `Fintype.card_sum`, `TauCeti.card_finStrictUpper`, `Nat.choose_two_right`, `Nat.even_mul_pred_self`).
- **The normal chart** in the frame `U ∈ U(n)`:
  `Ψ_U(λ, a) := (U E(a)) diag(λ) (U E(a))ᴴ`, `Φ_U := Ψ_U ∘ ι : P → V`. `Φ_U = κ_U ∘ Φ_1`, smooth
  (`Matrix.UnitaryGroup.contDiff_conjStarAlgAut_expStrictUpper` with `D = diagonal ∘ fst`).
- `A_a := TauCeti.spectralAngularFDeriv a : 𝒜 →L[ℝ] 𝒜` (𝕜 = ℂ), the angular differential;
  `j(a) := |det_ℝ A_a|`, continuous (`TauCeti.continuous_abs_det_spectralAngularFDeriv`),
  `j(0) = 1` (`TauCeti.spectralAngularFDeriv_zero`).

---

## 4. The crux, written out

(The mathematics of this section is the phase-1 check; the Lean names in it have been updated to
the scaffold. §5 gives the implementation plan of each `sorry`, §6 the statements.)

### 4.1 Spectral facts (A1–A4)

- **A1** (`roots_charpoly_normalChart`). `charpoly Ψ_U(λ,a) = ∏_i (X - C λ_i)` and its roots are
  `ms λ`; `Ψ_U(λ,a) ∈ N`. [`Matrix.charpoly_unitary_conj` (Tau Ceti) with the unitary `U E(a)`,
  `Matrix.charpoly_diagonal`, `Polynomial.roots_multiset_prod_X_sub_C` after
  `Finset.prod` → `(ms λ).map (X - C ·)).prod`; normality: `W D Wᴴ` with `D` diagonal commutes
  with its adjoint `W D̄ Wᴴ`.] Consequently `roots(charpoly(κ_W M)) = roots(charpoly M)`.
- **A2** (`exists_toMatrix_eq_conj_diagonal`). `M ∈ N ⇒ ∃ W ∈ U(n), ∃ λ,
  M = W diag(λ) Wᴴ`. [Tau Ceti `Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal` (file
  `Analysis/Matrix/Normal.lean`, needs the instance `IsStarNormal (toMatrix M)`, i.e.
  `Commute (star M) M`, which is our defining equation read backwards).] If moreover
  `charpoly M` is separable, `λ ∈ Λ_dist` [A1 + `Polynomial.nodup_roots` +
  `Multiset.nodup_map_iff_inj_on` with `Finset.univ.nodup`].
- **A3** (stabiliser). `λ ∈ Λ_dist`, `W ∈ U(n)`: `W diag(λ) Wᴴ = diag(λ) ⟺ W` is diagonal
  [Tau Ceti `Matrix.conjStarAlgAut_diagonal_eq_iff`, any commutative ring; and
  `TauCeti.isDiag_of_commute_diagonal`].
- **A4** (row-monomial lemma, `isDiag_conj_diagonal_of_rowMonomial`). `λ ∈ Λ_dist`, `W ∈ U(n)`. Then
  `W diag(λ) Wᴴ` is diagonal `⟺` every row of `W` has exactly one nonzero entry. *Proof.* (⇒)
  If `W diag(λ) Wᴴ = diag(μ)` then `W diag(λ) = diag(μ) W`, i.e. `W_ki (λ_i - μ_k) = 0` for all
  `k, i`; for fixed `k` at most one `i` has `λ_i = μ_k` (λ injective), and row `k` of the
  invertible `W` is not zero. (⇐) Let `π(k)` be the column of the nonzero entry of row `k`;
  `π` is injective (two equal supports would make two rows proportional, contradicting
  invertibility), so for `k ≠ l`, `(W diag(λ) Wᴴ)_kl = ∑_i W_ki λ_i conj W_li = 0`. ∎
  The condition on the right does **not depend on `λ`**.

### 4.2 Frames near `1` (step "L-O")

**Lemma B** (`nhds_one_of_mem_interior`). For every `ε > 0` there are
`r ∈ (0, ε]` and an open `O ⊆ U(n)` with `1 ∈ O` such that

  (B1) every `U ∈ O` is `U = E(a) t` with `a ∈ B := ball(0, r) ⊆ 𝒜` and `t ∈ T`;
  (B2) `a ↦ spectralMatrix 1 (d₀, a)` is injective on `B` (Hermitian chart, `d₀ i := -(i:ℝ)`).

*Proof.* `d₀` is `StrictAnti`. Re-run the proof of Tau Ceti `TauCeti.exists_spectralMatrix_angularBall`
(𝕜 = ℂ; 25 lines: the open partial homeomorphism `E` of
`TauCeti.exists_spectralMatrix_openPartialHomeomorph_at_diagonal`, a product neighbourhood
`u ×ˢ ball 0 r ⊆ E.source ∩ (chamber ×ˢ univ)`) with `r` replaced by `min r ε` (helper
`exists_spectralMatrix_angularBall_le`; the original statement does not bound `r`). It gives (B2)
and `diag(d₀) ∈ interior_Herm J_ℝ`, `J_ℝ := spectralMatrix 1 '' (chamber ×ˢ B)`. Put
`c(U) := selfAdjointConj U (selfAdjointDiagonal d₀)` (continuous, `c(1) = diag(d₀)`) and
`O := c⁻¹(interior J_ℝ)`, open, `1 ∈ O`. For `U ∈ O`: `c(U) = spectralMatrix 1 (d, a)` with
`d ∈ chamber`, `a ∈ B`. Ordered eigenvalues (`TauCeti.orderedEigenvalues_spectralMatrix`,
`selfAdjoint.orderedEigenvalues_selfAdjointConj`,
`selfAdjoint.orderedEigenvalues_selfAdjointDiagonal`) give `d = d₀`, so
`E(a)ᴴ U` commutes with `diag(d₀)` (`TauCeti.spectralMatrix_eq_selfAdjointConj`,
`Matrix.UnitaryGroup.selfAdjointConj_diagonal_eq_iff`), hence `t := E(a)ᴴ U` is diagonal and
`U = E(a) t`. (This is the first half of the proof of `TauCeti.conj_diagonal_mem_spectralPatch_iff`.) ∎

**Choice of `ε`** (`exists_ball_diag_ne_zero`). By continuity of `(a, b) ↦ E(b)ᴴ E(a)` at
`(0, 0)` (value `1`) there is `ε > 0` with `|(E(b)ᴴ E(a))_kk - 1| < 1`, hence
`(E(b)ᴴE(a))_kk ≠ 0`, for all `k` and `a, b ∈ ball(0, ε)`. Fix this `ε`, and `r, O, B` from
Lemma B. Everything below is for this fixed `B`.

### 4.3 The chart, its injectivity, the patch (step (i): parametrisation)

**C1** (`injOn_normalChart`). `Ψ_1` is injective on `Λ_dist × B`.
*Proof.* Let `Ψ_1(λ, a) = Ψ_1(μ, b)`, `λ, μ ∈ Λ_dist`, `a, b ∈ B`. Put `W := E(b)ᴴ E(a)`. Then
`W diag(λ) Wᴴ = diag(μ)`; by A4 every row of `W` has one nonzero entry; by the choice of `ε` the
diagonal entries of `W` are nonzero, so `W` is diagonal, and then `diag(μ) = W diag(λ) Wᴴ =
diag(λ)`, `μ = λ`. From `E(a) = E(b) W` with `W ∈ T`:
`E(a) diag(d₀) E(a)ᴴ = E(b) diag(d₀) E(b)ᴴ`, i.e. `spectralMatrix 1 (d₀, a) =
spectralMatrix 1 (d₀, b)` (`TauCeti.coe_spectralMatrix`), so `a = b` by (B2). ∎

(With all of `Λ_dist`, not a chamber, the parametrisation `(λ, a) ↦ E(a) diag(λ) E(a)ᴴ` is
injective only because `B` is small: for large angles `E(b)ᴴE(a)` can be a permutation matrix.
This is route change R-b; it removes the chamber and the symmetrisation (v).)

**The patch.** `s := ι⁻¹(Λ_dist × B) ⊆ P` (open), `J := Φ_1(s) ⊆ N_reg`. `J` is Borel:
`MeasurableSet.image_of_continuousOn_injOn` (Lusin–Souslin; `P` Polish). For `W ∈ U(n)`,
`κ_W(J) = Φ_W(s)` and `Φ_W` is injective on `s`.

**C3** (frame set, `conjMap_diagonal_mem_patch_iff`). For `λ ∈ Λ_dist`,
`{U ∈ U(n) : U diag(λ) Uᴴ ∈ J} = 𝒫 := {U : ∃ b ∈ B, every row of E(b)ᴴ U has exactly one
nonzero entry}`, independent of `λ`.
*Proof.* `U diag(λ) Uᴴ ∈ J ⟺ ∃ b ∈ B, ∃ μ ∈ Λ_dist, U diag(λ)Uᴴ = E(b) diag(μ) E(b)ᴴ ⟺ ∃ b ∈ B,
(E(b)ᴴ U) diag(λ) (E(b)ᴴ U)ᴴ is diagonal` — for (⇐) the diagonal is `diag(μ)` with
`ms μ = ms λ` (A1 applied to both sides, `charpoly` is a conjugation invariant), so
`μ ∈ Λ_dist`. Conclude with A4. ∎ `𝒫 = c_λ⁻¹(J)` for the continuous `c_λ(U) = U diag(λ)Uᴴ`, so
`𝒫` is measurable.

**C4** (Haar fraction, `haarProb_setOf_conjMap_mem_patch`). For `M ∈ N_reg`:
`Haar{U : κ_U M ∈ J} = q := Haar(𝒫)`. *Proof.* `M = W diag(λ) Wᴴ`, `λ ∈ Λ_dist` (A2);
`{U : κ_U M ∈ J} = {U : U W ∈ 𝒫} = (· * W)⁻¹' 𝒫` by C3; `measure_preimage_mul_right`. ∎

**C5** (`haarProb_patchFrames_pos`). `0 < q ≤ 1`: `O ⊆ 𝒫` (for `U = E(a) t ∈ O`, `E(a)ᴴ U = t`
is diagonal), `O` open nonempty, Haar is `IsOpenPosMeasure` (`IsOpen.measure_pos`).

### 4.4 Step (i): the Jacobian

**Derivative in the moving frame** (`hasFDerivAt_normalChart`). Fix `x = (λ, a)`, put
`W := U E(a)`, `D := diag(λ)`. With the relative frame `R(a') := TauCeti.relativeFrame a a' =
E(a)ᴴ E(a')` (`TauCeti.expStrictUpper_mul_relativeFrame`: `E(a) R(a') = E(a')`, `TauCeti.relativeFrame_self`:
`R(a) = 1`),
`Ψ_U(λ', a') = W [R(a') diag(λ') R(a')ᴴ] Wᴴ`.
Tau Ceti `HasFDerivAt.unitary_conj_of_eq_one` (F := `R ∘ snd`, D := `diagonal ∘ fst`, any
matrix-valued `D`) and the linear map `X ↦ W X Wᴴ` give, in the direction `v = (μ, b)`,

  `DΨ_U(x) v = W ( diag(μ) + K D - D K ) Wᴴ`, `K := fderiv ℝ (relativeFrame a) a b`.

`K` is skew-Hermitian (`TauCeti.star_fderiv_relativeFrame`) and its strict upper entries are
`ξ := A_a b` (`TauCeti.spectralAngularFDeriv_apply`). Entries of `KD - DK`: `(KD - DK)_kl = K_kl (λ_l - λ_k)`;
diagonal `0`; for `i < j`, with `w_ij := λ_j - λ_i`:
`(i, j)`: `w_ij ξ_ij`; `(j, i)`: `(λ_i - λ_j) K_ji = (λ_i - λ_j)(-conj ξ_ij) = w_ij conj ξ_ij`.
So

  `DΦ_U(ι⁻¹x) = κ_W ∘ L_λ ∘ S_a`,

- `S_a := ι⁻¹ ∘ (id_Λ × A_a) ∘ ι : P → P`, `det_ℝ S_a = det_ℝ A_a`
  (`LinearMap.det_conj`, `LinearMap.det_prodMap`, `LinearMap.det_id`);
- `L_λ : P → V`, `ι⁻¹(μ, ξ) ↦ diag(μ) + ∑_{i<j} w_ij (ξ_ij E_ij + conj(ξ_ij) E_ji)`;
- `κ_W` a linear isometry of `V`.

**`normDet L_λ`** (`normDet_gapLinear`). For `v = ι⁻¹(μ, ξ)`, `v' = ι⁻¹(μ', ξ')`, the Frobenius
inner product splits over diagonal / upper / lower entries:
`⟪L v, L v'⟫ = Re ∑_i μ_i conj μ'_i + ∑_{i<j} |w_ij|² Re(ξ_ij conj ξ'_ij + conj ξ_ij ξ'_ij)
            = ⟪μ, μ'⟫ + ∑_{i<j} 2 |w_ij|² ⟪ξ_ij, ξ'_ij⟫_ℝ`.
Hence `L_λ† ∘ L_λ = ι⁻¹ ∘ (id_Λ × Γ_λ) ∘ ι` with `Γ_λ ξ := (2|w_ij|² ξ_ij)_{i<j}` (prove
`⟪L v, L v'⟫ = ⟪(L†L) v, v'⟫` and use `LinearMap.adjoint_inner_left`, `ext_inner_right ℝ`). As in
Tau Ceti `TauCeti.det_spectralGapMap` (`ContinuousLinearMap.det_pi`, `LinearMap.det_smul`, each `ℂ`
coordinate is 2-dimensional over `ℝ`): `det(L†L) = ∏_{i<j} (2|w_ij|²)²`. `LinearMap.normDet_sq`
(`↑(f.normDet ^ 2) = (f.adjoint ∘ₗ f).det`) and `normDet ≥ 0` give

  `normDet L_λ = ∏_{i<j} 2 |λ_i - λ_j|² = 2^{n(n-1)/2} Δ(λ)`.

**`normDet DΦ_U`** (`normDet_fderiv_normalChart`). `LinearMap.normDet_comp_of_finrank_eq`
(f := `S_a`, `finrank P = finrank P`): `normDet(κ_W ∘ L_λ ∘ S_a) = normDet(κ_W ∘ L_λ) ·
normDet S_a`; `normDet S_a = |det S_a| = j(a)` (`LinearMap.normDet_eq_abs_det`);
`LinearMap.normDet_comp` (f := `L_λ`, g := `κ_W`): `normDet(κ_W ∘ L_λ) =
normDet(κ_W.domRestrict L.range) · normDet L_λ` and the first factor is `1`
(`LinearIsometry.normDet_eq_one` for the isometry `κ_W ∘ subtype`). Therefore

  **`Jac(λ, a) := normDet DΦ_U(ι⁻¹(λ, a)) = 2^{n(n-1)/2} Δ(λ) j(a)`**, independent of `U`.

*Numerical check* (scratch, `scipy.linalg.expm`, finite differences, `n = 1, …, 4`, random
points): `normDet DΦ_1 / (2^{n(n-1)/2} Δ(λ))` equals `1` at `a = 0` (to `10⁻¹⁰`) and equals
`|det A_a|` (computed independently as the derivative of the strict upper entries of
`E(a)ᴴE(b)` at `b = a`) at `a ≠ 0`, for `n = 2, 3, 4`.

Remark: Tau Ceti's Schur Jacobian (`Matrix.UnitaryGroup.det_fderiv_schurCoordinates`, Ginibre
case) is the square determinant of the full chart of `ℂ^{n²}`; it does not give the `normDet` of
the restriction to the slice of normal matrices, but its moving-frame computation
(`Matrix.UnitaryGroup.fderiv_schurMatrix_apply`) is the same pattern as above.

### 4.5 Step (ii): from the local chart to the global formula (Haar averaging)

**Patch integral by the area formula** (`setLIntegral_patch_eq_area`). Let `g : V → ℝ≥0∞` with
`g(Φ_1(ι⁻¹(λ, a))) = G(ms λ)` (here `g = G ∘ roots ∘ charpoly`, A1). Split
`s = s⁺ ∪ s⁰`, `s⁰ := s ∩ {j(a) = 0}` (both measurable, `j` continuous). On `s⁺` the derivative is
injective (`LinearMap.normDet_ne_zero_tfae`: `normDet ≠ 0 ⟺` injective, `Δ(λ) ≠ 0` on `Λ_dist`),
`Φ_1` is injective (C1) and differentiable; Tau Ceti
`TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul` (with `finrank ℝ P = m`):
`∫⁻_{Φ_1(s⁺)} g dμHE[m] = ∫⁻_{s⁺} Jac · g∘Φ_1 dvol_P`. On `s⁰`,
`μHE[m](Φ_1(s⁰)) = 0` (`TauCeti.euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero`)
and `Jac = 0`. (In the scaffold the good radius includes `IsGoodRadius.angular_det_ne_zero`
(`j ≠ 0` on the angular ball, from `exists_ball_angular_det_ne_zero`), so `s⁰ = ∅`: the split is
not needed and `CS.setLIntegral_patch_eq_area` applies the area formula directly.)
Since `J ⊆ N`, `μ.restrict J = μHE[m].restrict J`. Hence

  `∫⁻_J g dμ = ∫⁻_{s} 2^{n(n-1)/2} Δ(λ) j(a) G(ms λ) dvol_P`.

Transport to coordinates: `vol_P.map ι = c₀ • (vol_Λ.prod vol_𝒜)`, `c₀ ∈ (0, ∞)`
(`ContinuousLinearEquiv.isAddHaarMeasure_map`, `MeasureTheory.Measure.isAddLeftInvariant_eq_smul`,
`MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`, as in Tau Ceti
`TauCeti.exists_lintegral_orderedEigenvalues_eq`). `Measure.prod_restrict`, `lintegral_prod_mul`:

  `∫⁻_J g dμ = 2^{n(n-1)/2} c₀ k ∫⁻_{Λ_dist} Δ(λ) G(ms λ) dvol_Λ`,
  `k := ∫⁻_B j dvol_𝒜 ∈ (0, ∞)` (helper `lintegral_angularJacobian_mem_Ioo`: `j` continuous,
  `j(0) = 1`, `B` bounded — the private Tau Ceti lemma `lintegral_angularDet_pos_lt_top`
  reproved).

`vol_Λ(Λ_rep) = 0` (§4.7), so `∫_{Λ_dist} = ∫_Λ`; and `vol_Λ = π^n • Measure.pi (fun _ => dA)`
(`MeasureTheory.volume_pi`, `dA = π⁻¹ • volume`; helper `volume_pi_eq_smul_pi_dA` via `Measure.pi_eq`).

**Patch integral by Haar averaging** (`setLIntegral_patch_eq_haar`). Let `f := J.indicator g`,
a.e.-measurable for `μ` (§4.8). By `MeasureTheory.lintegral_eq_lintegral_lintegral_of_measurePreserving`
(Tau Ceti, file `MeasureTheory/Integral/Prod/Basic.lean`; needs `[SFinite μ]` (§4.8), `Haar`
probability, `T(M, U) = κ_U M` continuous, each `κ_U` measure preserving for `μ` (§4.8 F1)):

  `∫⁻ f dμ = ∫⁻_M ∫⁻_U f(κ_U M) dHaar dμ = ∫⁻_M g(M) Haar{U : κ_U M ∈ J} dμ = q ∫⁻ g dμ`

(`g(κ_U M) = g(M)` by A1; `lintegral_indicator_const_comp`; C4 for `M ∈ N_reg`, which is
`μ`-a.e. by (iv)).

**The Weyl formula.** Comparing, with `q ∈ (0, 1]`:

  `∫⁻ G(spec M) dμ = c_n ∫⁻ G(ms z) Δ(z) d(dA^{⊗n})`, `c_n := q⁻¹ 2^{n(n-1)/2} c₀ k π^n ∈ (0, ∞)`.

The `n!` of the textbook formula is hidden in `q` (`𝒫` is a union of `n!` translates
`E(B)·T·σ`); it is never computed.

### 4.6 Step (iii): relative openness (not used in the proof; faithfulness only)

*The inverse function theorem does not apply to `Φ_U : P → V` (dimensions `n² + n < 2n²`).*
**Slice chart.** Let `M₀ ∈ N_reg`. Tau Ceti
`Matrix.exists_schurMatrix_openPartialHomeomorph_of_separable M₀ hsep` gives `U`, `a`, an open
partial homeomorphism `e` from `SchurCoordinates (Fin n) ℂ = ({ij // i ≤ j} → ℂ) × 𝒜` (real
dimension `n² + n + n² - n = 2n²`) onto an open set `e.target ∋ M₀` of matrices, with
`e = schurMatrix U`, `e(a, 0) = M₀`, `ContDiffOn ℝ ⊤ e.symm e.target`; here
`schurMatrix U (T, b) = W T Wᴴ`, `W = U · schurFrame b`, `T` the upper triangular matrix with
entries `T` (`Matrix.UnitaryGroup.schurMatrix_apply`), and `schurFrame b = E(-conj b)`. Now `W T Wᴴ` is normal
`⟺ T` is normal `⟺ T` is diagonal (upper triangular normal ⇒ diagonal: induction on `n`,
`(TᴴT)_11 = |T_11|² = (TTᴴ)_11 = ∑_j |T_1j|²` forces `T_1j = 0` for `j > 1`, then recurse on the
lower-right block). Hence

  `N ∩ e.target = e(e.source ∩ (𝒟 × 𝒜))`, `𝒟 := {T : T_ij = 0 for i < j} ≅ ℂⁿ`,

a slice chart: `N ∩ e.target` is relatively open in `N`, homeomorphic (smoothly, both ways) to an
open subset of the `(n² + n)`-dimensional subspace `𝒟 × 𝒜`, and on the slice `e` is the normal
chart `(λ, b) ↦ Ψ_U(λ, -conj b)`. So `N_reg` is an embedded `C^∞` submanifold of dimension `n²+n`,
`N_reg` is open in `N` (separability ⟺ `discr ≠ 0`, Tau Ceti `Matrix.discr`, a polynomial in the
entries), and images of open sets under `Φ_U` on `Λ_dist × B` are relatively open in `N`.
In the Haar route this is not needed: `q > 0` comes from the frame set `O` (Lemma B), which only
involves Hermitian matrices `U diag(d₀) Uᴴ`.

### 4.7 Step (iv): the singular normal matrices are null (dimension count)

**Naive count fails.** `U(n) × {λ_i = λ_j} → N` has source dimension `n² + 2n - 2 ≥ n² + n` for
`n ≥ 2`; one must quotient by the torus. The angular coordinates do this.

**G1** (finite frame cover, `exists_isFramesCover`). `U(n)` is compact and
`{W O : W ∈ U(n)}` is an open cover; `IsCompact.elim_finite_subcover` gives a finite
`F ⊆ U(n)` with `U(n) = ⋃_{W ∈ F} W O`.

**G2** (global parametrisation, `exists_normalChart_eq`). Every `M ∈ N` is `Ψ_W(λ, a)` with
`W ∈ F`, `λ ∈ Λ`, `a ∈ B`; if `M ∈ N_reg` then `λ ∈ Λ_dist`, i.e. `M ∈ κ_W(J)`.
*Proof.* `M = V diag(λ) Vᴴ` (A2); `V ∈ W O` for some `W ∈ F`, so `Wᴴ V ∈ O`, `Wᴴ V = E(a) t`
(B1), `V = W E(a) t`, and `t diag(λ) tᴴ = diag(λ)`. ∎

**G3** (`euclideanHausdorffMeasure_normalChart_image_eq_zero`, `normalMatrixVolume_eq_restrict_separable`).
Let `K_R := ι⁻¹(closedBall(0,R) × closedBall(0,r))` (compact convex). `Φ_W` is `C¹`, so
`‖DΦ_W‖ ≤ L_R` on `K_R` and `Φ_W` is `L_R`-Lipschitz on `K_R`
(`Convex.lipschitzOnWith_of_nnnorm_fderiv_le`). For `S ⊆ K_R`, Tau Ceti
`LipschitzOnWith.euclideanHausdorffMeasure_image_le`:
`μHE[m](Φ_W(S)) ≤ L_R^m μHE[m](S) = L_R^m vol_P(S)`
(`InnerProductSpace.euclideanHausdorffMeasure_eq_volume`, `finrank P = m`).
`Λ_rep = ⋃_{i ≠ j} ker(λ ↦ λ_i - λ_j)`, proper `ℝ`-submodules, so `vol_Λ(Λ_rep) = 0`
(`Measure.addHaar_submodule`), and `vol_P(ι⁻¹(Λ_rep × 𝒜)) = c₀ · 0 · ∞ = 0`. By G2 and A1
(`M ∈ N_sing ⇒ ms λ` has a repeated element `⇒ λ ∈ Λ_rep`):
`N_sing ⊆ ⋃_{W ∈ F, R ∈ ℕ} Φ_W(K_R ∩ ι⁻¹(Λ_rep × 𝒜))`, a countable union of null sets. So
`μHE[m](N_sing) = 0`, which is statement 1. ∎

### 4.8 Measurability, σ-finiteness, invariance

- **F1** (`measurePreserving_conjMap`). `κ_U` is an isometry equivalence of `V`
  with `κ_U⁻¹(N) = N`: `IsometryEquiv.measurePreserving_euclideanHausdorffMeasure` and
  `MeasurePreserving.restrict_preimage`.
- **σ-finiteness** (`sigmaFinite_normalMatrixVolume`). `N ⊆ ⋃_{W ∈ F, R} Φ_W(K_R)` (G2), each a
  compact (hence measurable) set of finite measure `≤ L_R^m vol_P(K_R)`; add `Nᶜ` (`μ`-null, `N`
  closed). `Measure.sigmaFinite_of_countable`.
- **a.e.-measurability** (`aemeasurable_charpoly_roots`). For `G` with `z ↦ G(ms z)` measurable,
  `M ↦ G(spec M)` is `μ`-a.e.-measurable. For `W ∈ F` let `e_W := s.domRestrict Φ_W`, a
  measurable embedding (`ContinuousOn.measurableEmbedding`: `s` measurable, `Φ_W` continuous and
  injective on `s`), and `f_W(x) := G(ms (ι x).1)` (measurable). Then
  `h := ⨆_{W ∈ F} Function.extend e_W f_W 0` is measurable
  (`MeasurableEmbedding.measurable_extend`, `Measurable.iSup`), and `h = G ∘ spec` on `N_reg`
  (each active term equals `G(spec M)` by A1; at least one is active by G2). `μ(N_sing) = 0`.
  The same gives the a.e.-measurability of the density `e^{-n Tr Q}` and of `eigenvalueCount`.

### 4.9 Normalisation, main theorem, variance

- **H1** (`matrixModelZ_eq_mul`). With `G(s) := ofReal(exp(-(n (s.map Q).sum)))` in the Weyl formula
  (`hQ` gives measurability): `G(ms z) ∏_{i<j}‖z_j - z_i‖ₑ² = ofReal(jointDensity Q n z)`
  (`ENNReal.ofReal_mul`, `ENNReal.ofReal_prod_of_nonneg`, `Real.exp_sum`), so `𝒵_n = c_n Z_n`,
  `Z_n := ∫⁻ ofReal(jointDensity) d(dA^{⊗n})`.
- **H2** (statement 3). `∫⁻ G(spec) d𝒫_n = 𝒵_n⁻¹ ∫⁻ G(spec) e^{-n Tr Q} dμ`
  (`lintegral_smul_measure`, `lintegral_withDensity_eq_lintegral_mul₀` with the a.e.-measurable
  density) `= 𝒵_n⁻¹ c_n ∫⁻ G(ms z) jointDensity d(dA^{⊗n})` (Weyl with `G · e^{-n∑Q}`)
  `= Z_n⁻¹ ∫⁻ … = ∫⁻ G(ms z) d(eigenvalueLaw Q n)`
  (`lintegral_withDensity_eq_lintegral_mul`, `jointDensity` measurable). `ENNReal`:
  `(c Z)⁻¹ c = Z⁻¹` for `c ∈ (0, ∞)` (`ENNReal.mul_inv`, `ENNReal.inv_mul_cancel`, as in
  `isProbabilityMeasure_eigenvalueLaw`), including
  `Z = ⊤` (both sides `0`).
- **H3** (statement 4a). `Z_n > 0`: `jointDensity > 0` on `Λ_dist`, which has positive
  `dA^{⊗n}`-measure (full: `Λ_rep` null) — `setLIntegral_pos_iff`; then `𝒵_n = c_n Z_n > 0`.
- **H4** (statement 4b, `lintegral_jointDensity_lt_top`). `n = 0`: `Z_0 = 1`. `n ≥ 1`:
  `|z_i - z_j|² ≤ 2(1 + |z_i|²)(1 + |z_j|²)`, so `Δ(z) ≤ 2^{n(n-1)/2} ∏_i (1 + |z_i|²)^{n-1}`
  and `Z_n ≤ 2^{n(n-1)/2} (∫ (1 + |z|²)^{n-1} e^{-nQ(z)} dA)^n`
  (`TauCeti.lintegral_fintype_prod_eq_prod`, Tau Ceti `MeasureTheory/Integral/Pi.lean`). With
  `R₁ := max R 1` and `m₀ := min_{|z| ≤ R₁} Q` (`IsCompact.exists_isMinOn`, `Continuous Q`):
  for `|z| ≤ R₁` the integrand is `≤ (1 + R₁²)^{n-1} e^{-n m₀}`; for `|z| ≥ R₁`,
  `e^{-nQ(z)} ≤ |z|^{-2n(1+η)}` and `(1 + |z|²)^{n-1} ≤ 2^{n-1}|z|^{2n-2}`, so the integrand is
  `≤ 2^{n-1} |z|^{-2-2nη} ≤ 2^{3n+1+2nη} (1 + |z|)^{-(2 + 2nη)}` (`|z| ≥ (1+|z|)/2`). Hence the
  integrand is `≤ C (1 + |z|)^{-(2+2nη)}`, integrable by `integrable_one_add_norm`
  (`finrank ℝ ℂ = 2 < 2 + 2nη`). Then `𝒵_n = c_n Z_n < ∞`.
- **H5** `isProbabilityMeasure_matrixModel`: `𝒫_n(univ) = 𝒵_n⁻¹ 𝒵_n = 1`.
- **H6** (statement 5). `X(M) := eigenvalueCount A (toMatrix M) = G_A(spec M)` with
  `G_A(s) = (s.filter (· ∈ A)).card`, and `G_A(ms z) = linearStatistic (𝟙_A) z`
  (`Multiset.filter_map`, `Multiset.card_map`, `Multiset.countP_eq_card_filter`,
  `Multiset.countP_map`, then `countP` over `univ` as a sum of indicators).
  Means: `X` is `𝒫_n`-a.e.-measurable (§4.8, `𝒫_n ≪ μ`), `0 ≤ X ≤ n`, so
  `integral_eq_lintegral_of_nonneg_ae` on both sides and statement 3 with `G = ofReal ∘ G_A`
  give `𝒫_n[X] = (eigenvalueLaw Q n)[linearStatistic 𝟙_A] =: m`. Then
  `evariance X 𝒫_n = ∫⁻ ‖X - m‖ₑ² d𝒫_n = ∫⁻ ‖linearStatistic 𝟙_A - m‖ₑ² d(eigenvalueLaw Q n)`
  (statement 3 with `G(s) = ‖(G_A s : ℝ) - m‖ₑ²`, measurable pullback since `A` is measurable)
  `= numberVariance Q n A`.

### 4.10 Step (v): symmetrisation — not needed

On the route above the patch runs over all of `Λ_dist` (not a chamber), and the test functions
`G(ms λ)` are symmetric by construction, so no ordering of complex eigenvalues and no
symmetrisation are needed. *Fallback* (if C1 caused trouble): the chamber
`C := {λ : StrictAnti (re ∘ λ)}` (open), `d₀ ∈ C`; injectivity of `Ψ_1` on `C × B` reduces to (B2)
exactly as in Tau Ceti `TauCeti.injOn_spectralMatrix_one`; `N' := {M ∈ N : eigenvalues have distinct
real parts}` has null complement (§4.7 with `Λ'_rep := {∃ i ≠ j, re λ_i = re λ_j}`); and
`∫_{ℂⁿ} Δ G(ms ·) = n! ∫_C Δ G(ms ·)` because `ℂⁿ = ⋃_σ σ·C` up to a null set, disjointly, and
`z ↦ z ∘ σ` preserves `volume` (`MeasureTheory.volume_measurePreserving_piCongrLeft`). ≈ 80
more lines.

---

## 5. Phase 2: status, helper index, proof instructions

**Verdict (unchanged from phase 1).** Steps (i), (ii) and (iv) close with Mathlib and Tau Ceti.
Steps (iii) and (v) are not needed (R-a, R-b). The pinned theorems are now **proved from the
helpers** (`MatrixModel.lean` contains no `sorry`), which checks that the helper statements fit
together. Every name below was `#check`-ed against the built modules (Tau Ceti modules built
with `scripts/lbuild`, no failure under the 6 GB cap).

**Conventions for implementers.**
- `U(n)` is `Matrix.unitaryGroup (Fin n) ℂ`; for `U : U(n)`, `(U : Matrix (Fin n) (Fin n) ℂ)` is
  the coercion. Useful: `Matrix.UnitaryGroup.star_mul_self U : star ↑U * ↑U = 1`,
  `Matrix.mem_unitaryGroup_iff.1 U.2 : ↑U * star ↑U = 1`, `Unitary.conjStarAlgAut_apply`,
  `Unitary.coe_star`, `Submonoid.coe_mul`, `Matrix.star_eq_conjTranspose`.
- The real inner product on `MatrixSpace n` and on `ParamSpace n` is the `PiLp` one, coordinate by
  coordinate with `Complex.inner : inner ℝ w z = (z * conj w).re` (`CS.real_inner_eq_sum_toMatrix`,
  `CS.real_inner_paramSpace`). It is the instance found by `#synth`; do not use
  `real_inner_eq_re_inner` (another instance path).
- `Matrix` has no global norm. For derivatives of matrix-valued maps use, as Tau Ceti does,
  `open scoped Matrix.Norms.L2Operator` and `attribute [local instance]
  Matrix.l2OpNormedAlgebraReal` in a `section` (see `CS.contDiff_normalChart`); statements stay
  norm-free by composing with `CS.ofMatrix` (`CS.contDiff_ofMatrix`).
- `toMatrix_injective` + `ext i j` is the standard way to prove equalities in `MatrixSpace n`;
  `toMatrix_ofMatrix`, `toMatrix_conjMap`, `toMatrix_normalChart`, `toMatrix_add`, `toMatrix_smul`
  are the rewriting lemmas. In `ParamSpace n`: `paramEig`, `paramAngle`, `mkParam`,
  `mkParam_paramEig_paramAngle`, `paramEquiv_apply` (all `rfl`).
- Use `Set.mem_ofPred_eq` (not the deprecated `mem_setOf_eq`), `dite_eq_left` (not `dif_pos`),
  `continuous_subtypeVal`, `Set.range_domRestrict`.

### 5.1 Files

| File | Lines | Declarations | `sorry` | Content |
|---|---|---|---|---|
| `MatrixModel.lean` | 257 | 11 | 0 | pinned statements (unchanged), proofs from the helpers; variance helpers; permutation-invariant corollary |
| `MatrixModel/Basic.lean` | 233 | 35 | 0 | definitions (moved verbatim), `ofMatrix`, `conjMap`, Frobenius norm and inner product |
| `MatrixModel/Chart.lean` | 422 | 50 | 9 | parameter space, chart, A1–A4, good radius (Lemma B), C1, frame cover G1–G2 |
| `MatrixModel/Jacobian.lean` | 242 | 31 | 17 | moving-frame derivative, `normDet` of the chart (step (i)) |
| `MatrixModel/Cover.lean` | 159 | 19 | 10 | invariance F1, null images, step (iv), σ-finiteness, measurability |
| `MatrixModel/Weyl.lean` | 170 | 15 | 10 | patch, Haar side and area side of step (ii) |
| `MatrixModel/Normalization.lean` | 171 | 17 | 8 | joint density identities, `Z_n > 0`, `Z_n < ∞`, counting, enumerations |

Total 1654 lines of scaffold: 33 definitions, 145 theorems (91 proved, 54 `sorry`, each with a
plan below, ≤ ~60 lines of proof).
Expected final size ≈ 2500 lines.

### 5.2 Proof instructions, `MatrixModel/Chart.lean`

**`isDiag_conj_diagonal_of_rowMonomial`** (A4 ⇐, ≈ 30 lines). Unfold `Matrix.IsDiag`
(`∀ ⦃k l⦄, k ≠ l → A k l = 0`). The `(k, l)` entry is `∑ i, W k i * d i * star (W l i)`
(`Matrix.mul_apply`, `Matrix.mul_diagonal`, `Matrix.star_apply`). From `↑W * star ↑W = 1`
(`Matrix.mem_unitaryGroup_iff.1 W.2`) and `Matrix.one_apply_ne hkl`:
`∑ i, W k i * star (W l i) = 0`. If row `k` is zero the entry is `0`. Otherwise pick `i₀` with
`W k i₀ ≠ 0`; by `hW`, `W k i = 0` for `i ≠ i₀`, so both sums reduce to the term `i₀`
(`Finset.sum_eq_single i₀`); the orthogonality gives `W k i₀ * star (W l i₀) = 0`, hence the
entry `W k i₀ * d i₀ * star (W l i₀) = 0` (`mul_right_comm`). `d` is arbitrary.

**`rowMonomial_of_isDiag_conj_diagonal`** (A4 ⇒, ≈ 20 lines). Put `X := ↑W * diagonal d * star ↑W`,
so `X = diagonal X.diag` (`Matrix.IsDiag.diagonal_diag h`). Right-multiply by `↑W` and use
`star ↑W * ↑W = 1`: `↑W * diagonal d = X * ↑W`. Entry `(k, i)` (`Matrix.mul_diagonal`,
`Matrix.diagonal_mul`): `W k i * d i = X k k * W k i`. If `W k i ≠ 0` and `W k i' ≠ 0` then
`d i = X k k = d i'` (cancel, `mul_left_cancel₀`), so `i = i'` by `hd`.

**`exists_spectralMatrix_angularBall_le`** (≈ 35 lines). Copy the proof of
`TauCeti.exists_spectralMatrix_angularBall` (file
`TauCeti/Analysis/Matrix/Eigenvalues/SpectralCoordinates.lean`, section `DecreasingChamber`) with
`𝕜 := ℂ`, replacing the radius `r` obtained from `Metric.mem_nhds_iff.mp ht` by `min r ε`:
every `hrt : ball 0 r ⊆ t` becomes `(ball_subset_ball (min_le_left r ε)).trans hrt`; positivity
`lt_min hr hε`; the bound `min_le_right`. Names used there (all public):
`TauCeti.exists_spectralMatrix_openPartialHomeomorph_at_diagonal`, `TauCeti.isOpen_setOf_strictAnti`,
`mem_nhds_prod_iff`, `Metric.mem_nhds_iff`, `mem_nhds_iff`, `OpenPartialHomeomorph.injOn`,
`OpenPartialHomeomorph.isOpen_image_of_subset_source`, `TauCeti.spectralMatrix_zero`,
`Matrix.UnitaryGroup.selfAdjointConj_one`, `mem_interior_iff_mem_nhds`.

**`exists_ball_diag_ne_zero`** (≈ 25 lines). In a section with the `L2Operator` local instance:
`f (p : A × A) := ofMatrix (star ↑(E p.2) * ↑(E p.1))` is continuous
(`contDiff_ofMatrix`, `TauCeti.contDiff_expStrictUpper` (k := 0), `.continuous`,
`continuous_star`, `Continuous.mul`, `continuous_fst/snd`), and its `(k, k)` coordinate
(`PiLp.continuous_apply 2 _ (k, k)`) equals `1 ≠ 0` at `(0, 0)` (`TauCeti.expStrictUpper_zero`).
`Filter.eventually_all` over `k` (finite) and `Metric.eventually_nhds_iff_ball` on the product
give `ε`; `ball (0, 0) ε = ball 0 ε ×ˢ ball 0 ε` (`ball_prod_same`).

**`injOn_refDiag_of_injOn`** (≈ 10 lines). From the matrix equality get
`TauCeti.spectralMatrix 1 (refDiag n, a) = TauCeti.spectralMatrix 1 (refDiag n, b)` by
`Subtype.ext` and `TauCeti.coe_spectralMatrix` (with `one_mul`); apply `h` to
`⟨mem_singleton _, ha⟩`, `⟨mem_singleton _, hb⟩` and take `congrArg Prod.snd`.

**`nhds_one_of_mem_interior`** (Lemma B1, ≈ 25 lines). `c U := Matrix.UnitaryGroup.selfAdjointConj
U (TauCeti.selfAdjointDiagonal (refDiag n))`, continuous
(`Matrix.UnitaryGroup.continuous_selfAdjointConj.comp (continuous_const.prodMk continuous_id)`).
`O := c ⁻¹' interior J`, open (`isOpen_interior.preimage`), `1 ∈ O`
(`Matrix.UnitaryGroup.selfAdjointConj_one`). For `U ∈ O`, `c U ∈ J` (`interior_subset`), so
`c U = spectralMatrix 1 (d, a)` with `StrictAnti d`, `a ∈ ball 0 r`. Ordered eigenvalues
(`selfAdjoint.orderedEigenvalues_selfAdjointConj`,
`selfAdjoint.orderedEigenvalues_selfAdjointDiagonal (strictAnti_refDiag n).antitone`,
`TauCeti.orderedEigenvalues_spectralMatrix 1 (d, a) hd.antitone`) give `d = refDiag n`. Then
`TauCeti.spectralMatrix_eq_selfAdjointConj`, `one_mul`, and
`Matrix.UnitaryGroup.selfAdjointConj_diagonal_eq_iff (strictAnti_refDiag n).injective U (E a)`
give exactly `IsDiag ↑(star (E a) * U)`. (Same as the first half of the proof of
`TauCeti.conj_diagonal_mem_spectralPatch_iff`.)

**`injOn_normalChart_one`** (C1, ≈ 45 lines). Let `x, y ∈ patchSet n r`, `a, b` their angles,
`d, μ` their eigenvalues, and `Φ_1 x = Φ_1 y`. `toMatrix_normalChart` (with `one_mul`) gives
`E(a) D E(a)ᴴ = E(b) M E(b)ᴴ`. With `W := star (E b) * E a : U(n)` this is
`↑W * diagonal d * star ↑W = diagonal μ` (multiply by `star E(b)` on the left and `E(b)` on the
right; `Matrix.UnitaryGroup.star_mul_self`, `star_mul`, `Matrix.mul_assoc`). Hence `RowMonomial W`
(`rowMonomial_of_isDiag_conj_diagonal hx.1 (Matrix.isDiag_diagonal _)`), its diagonal entries are
nonzero (`hr.diag_ne_zero a hx.2 b hy.2`), so `IsDiag ↑W` (`isDiag_of_rowMonomial`) and
`diagonal μ = diagonal d` (`conj_diagonal_of_isDiag`), `μ = d` (`Matrix.diagonal_injective`).
Also `E a = E b * W` (group algebra in `U(n)`), so
`conjStarAlgAut (E a) (diag d₀) = conjStarAlgAut (E b) (diag d₀)` (`Unitary.conjStarAlgAut_mul_apply`
or by hand with `conj_diagonal_of_isDiag`), and `hr.injOn_refDiag` gives `a = b`. Conclude with
`← mkParam_paramEig_paramAngle x`, `← mkParam_paramEig_paramAngle y`.

**`exists_isFramesCover`** (G1, ≈ 20 lines). `obtain ⟨O, hO, h1, hOp⟩ := hr.nhds_one`. The sets
`(W * ·) '' O` are open (`isOpenMap_mul_left W O hO`) and cover (`V ∈ (V * ·) '' O` via `1 ∈ O`).
`isCompact_univ.elim_finite_subcover` (instance `CompactSpace U(n)`,
`TauCeti.Matrix.instCompactSpaceSubtypeMatrixMemSubmonoidUnitaryGroup_tauCeti`) gives `F`. For
`V = W * U` with `U ∈ O`: `star W * V = U` (`Unitary.star_eq_inv`, `inv_mul_cancel_left`), and
`hOp U` gives `a`.

**`exists_normalChart_eq`** (G2, ≈ 30 lines). `exists_toMatrix_eq_conj_diagonal hM` gives
`V, d`; `hF V` gives `W ∈ F`, `a`, and `t := star (E a) * (star W * V)` diagonal. Then
`V = W * (E a * t)` (group algebra). Take `x := mkParam d a`. `toMatrix_injective`;
`toMatrix_normalChart`; `↑V * D * star ↑V = ↑(W * E a) * (↑t * D * star ↑t) * star ↑(W * E a)` and
`conj_diagonal_of_isDiag t ht d`.

### 5.3 Proof instructions, `MatrixModel/Jacobian.lean`

**`relFrameDeriv_commutator`** (≈ 30 lines). `ext k l`; `Matrix.sub_apply`, `Matrix.mul_diagonal`,
`Matrix.diagonal_mul`: LHS entry `K k l * d l - d k * K k l`. `rcases lt_trichotomy k l`:
- `k < l`: `angularMatrix` takes the first branch (`dif_pos`-free: `simp [angularMatrix, h]`);
  `TauCeti.spectralAngularFDeriv_apply a b ⟨(k, l), h⟩` says `(A_a b) ⟨(k,l),h⟩ = K k l`
  (`K = relFrameDeriv a b` is the same `fderiv` term); `ring`.
- `k = l`: both sides `0` (`lt_irrefl`).
- `l < k`: skewness `TauCeti.star_fderiv_relativeFrame a b : star K = -K`, entry `(k, l)` via
  `Matrix.star_apply`: `star (K l k) = -K k l`, so `K k l = -star ((A_a b) ⟨(l,k),h⟩)`; then
  `(d l - d k) * K k l = (d k - d l) * star (…)`, `ring`.

**`normalChart_eq_conjMap_relative`** (≈ 15 lines). `toMatrix_injective`; `toMatrix_normalChart`,
`toMatrix_conjMap`, `toMatrix_ofMatrix`, `Unitary.conjStarAlgAut_apply`,
`TauCeti.coe_relativeFrame`; cancel `E_x E_xᴴ = 1` (`Matrix.mem_unitaryGroup_iff.1 (E _).2`) after
`Matrix.mul_assoc`, `star_mul`.

**`hasFDerivAt_relative`** (≈ 50 lines; may be split in two). In the `L2Operator` section. With
`a := paramAngle x`, `F y := (relativeFrame a (paramAngle y) : Matrix)`,
`D y := diagonal (paramEig y)`:
- `hF : HasFDerivAt F ((fderiv ℝ (fun c => ↑(relativeFrame a c)) a).comp P) x`, where `P` is the
  CLM `paramAngle` (`(ContinuousLinearMap.snd ℝ _ _).comp (paramEquiv n).toContinuousLinearMap`,
  equal to `paramAngle` by `paramEquiv_apply`), from
  `((TauCeti.contDiff_relativeFrame a (k := 1)).differentiable one_ne_zero a).hasFDerivAt.comp`;
- `hD : HasFDerivAt D ((diagonalLinearMap).toCLM.comp E) x` (linear);
- `HasFDerivAt.unitary_conj_of_eq_one hF hD (Filter.Eventually.of_forall fun y =>
  (relativeFrame _ _).property) (by simp [TauCeti.relativeFrame_self])` gives the derivative
  `v ↦ diagonal (paramEig v) + K v * D x - D x * K v`, `K v = relFrameDeriv a (paramAngle v)`;
- compose with the CLM `ofMatrix` (the linear map `L` in the proof of `contDiff_ofMatrix`);
  `Unitary.conjStarAlgAut_apply` matches `F y * D y * star (F y)`;
- identify the CLM with `gapLinear (paramEig x) ∘ angularShear a` by `ContinuousLinearMap.ext`:
  `paramEig (angularShear a v) = paramEig v`, `paramAngle (angularShear a v) = A_a (paramAngle v)`
  (`angularShear`, `paramEquiv_apply`, `ContinuousLinearEquiv.apply_symm_apply`), and
  `relFrameDeriv_commutator`.

**`hasFDerivAt_normalChart`** (≈ 15 lines). `(LinearMap.toContinuousLinearMap (conjLinear W)).hasFDerivAt.comp x
(hasFDerivAt_relative x)`, then `HasFDerivAt.congr_of_eventuallyEq` with
`Filter.Eventually.of_forall (normalChart_eq_conjMap_relative U x)` (as functions of `y`), and the
CLM identity by `ContinuousLinearMap.ext fun v => rfl`.

**`real_inner_paramSpace`** (≈ 6 lines). As `CS.real_inner_eq_sum_toMatrix`: `PiLp.inner_apply`,
`Fintype.sum_sum_type`, `Complex.inner`, `mul_comm`, `rfl`.

**`sum_re_star_angularMatrix_mul`** (≈ 50 lines). Write the double sum over `Fin n × Fin n`
(`Fintype.sum_prod_type'`) and split it with `Finset.sum_filter_add_sum_filter_not` into `k < l`,
`l < k`, `k = l`. Diagonal terms are `0`. The `k < l` part is
`∑ ij : FinStrictUpper n, ‖d j - d i‖² * (star (ξ ij) * η ij).re` (`Finset.sum_subtype` with
`p := fun p => p.1 < p.2`; entry identity
`star ((d l - d k) * ξ) * ((d l - d k) * η) = ‖d l - d k‖² * (star ξ * η)` from `star_mul'`,
`Complex.mul_conj`, `Complex.normSq_eq_norm_sq`). The `l < k` part, reindexed by
`Equiv.prodComm`, is the same sum with `(ξ * star η).re = (star ξ * η).re`
(`Complex.conj_re`, `map_mul`, `star_star`); `‖d k - d l‖ = ‖d l - d k‖` (`norm_sub_rev`). Add:
factor `2`.

**`sum_re_star_diagonal_mul_angularMatrix`, `sum_re_star_angularMatrix_mul_diagonal`**
(≈ 10 lines each). Every term is `0`: for `k = l` the angular entry is `0`
(`simp [angularMatrix]`), for `k ≠ l` the diagonal entry is `0` (`Matrix.diagonal_apply_ne`).

**`inner_gapLinear`** (≈ 45 lines). LHS by `real_inner_eq_sum_toMatrix`, `toMatrix_ofMatrix`,
`Matrix.add_apply`, `star_add`, `add_mul`, `mul_add`, `Complex.add_re`,
`Finset.sum_add_distrib`: four double sums. Diagonal-diagonal: `∑ k, (star μ_k * μ'_k).re`
(`Matrix.diagonal_apply`, `Finset.sum_ite_eq`); the two mixed sums vanish (previous two lemmas);
angular-angular by `sum_re_star_angularMatrix_mul`. RHS by `real_inner_paramSpace`, with
`paramEig (gapGram d v) = paramEig v` and
`paramAngle (gapGram d v) ij = ((2 * ‖d j - d i‖ ^ 2 : ℝ) : ℂ) * paramAngle v ij`
(unfold with `simp [gapGram, gapScale, ContinuousLinearMap.pi_apply,
ContinuousLinearMap.proj_apply]`, then `Complex.real_smul`), and `Complex.re_ofReal_mul`,
`star_mul'`, `Complex.conj_ofReal`.

**`adjoint_comp_gapLinear`** (≈ 6 lines). `LinearMap.ext fun v => ext_inner_right ℝ fun w => ?_`;
`LinearMap.comp_apply`, `LinearMap.adjoint_inner_left`, `inner_gapLinear`.

**`det_gapGram`** (≈ 25 lines). `gapGram d = e.symm ∘ (id × gapScale d) ∘ e`:
`ContinuousLinearMap.det`, `LinearMap.det_conj` (with `e := (paramEquiv n).symm.toLinearEquiv`
or rewrite the composition in the form `e ∘ f ∘ e.symm`), `LinearMap.det_prodMap`,
`LinearMap.det_id`, then `det (gapScale d)` exactly as Tau Ceti's `TauCeti.det_spectralGapMap`
(`ContinuousLinearMap.det_pi`, `ContinuousLinearMap.det_smul` (import
`TauCeti.Topology.Algebra.Module.Determinant`), `ContinuousLinearMap.det_id`,
`Complex.finrank_real_complex`).

**`normDet_gapLinear`** (≈ 20 lines). `LinearMap.normDet_sq (gapLinear d)` (over `ℝ`, the cast is
the identity) + `adjoint_comp_gapLinear` + `det_gapGram`:
`normDet² = ∏ (2‖·‖²)² = (∏ 2‖·‖²)²` (`Finset.prod_pow`); both sides `≥ 0`
(`LinearMap.normDet_nonneg`, `Finset.prod_nonneg`), so `sq_eq_sq₀`. Finally
`∏ 2 * a = 2 ^ card * ∏ a` (`Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_univ`,
`TauCeti.card_finStrictUpper`).

**`det_angularShear`** (≈ 10 lines). As `det_gapGram`: `LinearMap.det_conj`,
`LinearMap.det_prodMap`, `LinearMap.det_id`, `one_mul`.

**`normDet_conjLinear_comp`** (≈ 12 lines). Build `κ : MatrixSpace n →ₗᵢ[ℝ] MatrixSpace n :=
{ conjLinear W with norm_map' := norm_conjLinear W }`. `LinearMap.normDet_comp L (conjLinear W)`;
the first factor is `(κ.comp L.range.subtypeₗᵢ).toLinearMap.normDet = 1`
(`LinearIsometry.normDet_eq_one`) after `LinearMap.ext fun _ => rfl`.

**`prod_finStrictUpper_eq_prod_Ioi`** (≈ 15 lines). Multiplicative copy of the proof of
`TauCeti.sum_finStrictUpper_eq_sum_range_sum_Ico`: `Finset.prod_subtype` (filter
`p.1 < p.2`), `Finset.prod_filter`, `Fintype.prod_prod_type`, then for each `i`
`Finset.prod_filter` back and `Finset.filter_lt_eq_Ioi`.

**`normDet_fderiv_normalChart`** (≈ 20 lines). `(hasFDerivAt_normalChart U x).fderiv`; as a linear
map the derivative is `((conjLinear W).comp (gapLinear d)).comp ↑S`;
`LinearMap.normDet_comp_of_finrank_eq ↑S _ rfl`, `normDet_conjLinear_comp`, `normDet_gapLinear`,
`LinearMap.normDet_eq_abs_det`, `det_angularShear`, and
`prod_finStrictUpper_eq_prod_Ioi (fun i j => ‖d j - d i‖ ^ 2)`; `mul_assoc`.

**`injective_fderiv_normalChart`** (≈ 10 lines). The `normDet` of `normDet_fderiv_normalChart` is
`≠ 0` (`pow_ne_zero`, `Finset.prod_ne_zero_iff`, `norm_ne_zero_iff`, `sub_ne_zero`,
`hx.ne` with `(Finset.mem_Ioi.1 hj).ne'`, `abs_ne_zero`); then
`((fderiv ℝ (normalChart U) x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp` (source pointer: the proof of Tau Ceti's
`LipschitzWith.lintegral_image_eq_lintegral_normDet_fderiv_mul`).

### 5.4 Proof instructions, `MatrixModel/Cover.lean`

**`volume_setOf_not_injective`** (≈ 25 lines). `{z | ¬Injective z} = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
(LinearMap.ker (LinearMap.proj i - LinearMap.proj j : (Fin n → ℂ) →ₗ[ℝ] ℂ) : Set _)`;
`measure_iUnion_null`; each kernel is a proper `ℝ`-submodule (`Pi.single i 1` is not in it), so
`MeasureTheory.Measure.addHaar_submodule volume _ hne`.

**`volume_setOf_not_injective_paramEig`** (≈ 20 lines). Same, on `ParamSpace n` with the functionals
`x ↦ x (Sum.inl i) - x (Sum.inl j)` (`(LinearMap.proj (Sum.inl i) - LinearMap.proj (Sum.inl j)).comp
(WithLp.linearEquiv 2 ℝ _).toLinearMap`); witness `EuclideanSpace.single (Sum.inl i) 1`.

**`euclideanHausdorffMeasure_normalChart_image_eq_zero`** (≈ 20 lines). `s ⊆ ⋃ R : ℕ, s ∩ closedBall 0 R`,
`Set.image_iUnion`, `measure_iUnion_null`; on each piece `exists_lipschitzOnWith_normalChart`
and `LipschitzOnWith.euclideanHausdorffMeasure_image_le (hL.mono inter_subset_right) (n ^ 2 + n)`;
rewrite `n ^ 2 + n = Module.finrank ℝ (ParamSpace n)` (`finrank_paramSpace`) and
`InnerProductSpace.euclideanHausdorffMeasure_eq_volume`; `measure_mono_null inter_subset_left hs`.

**`euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top`** (≈ 10 lines). Same estimate:
`≤ L ^ m * volume (closedBall 0 R) < ⊤` (`measure_closedBall_lt_top`, `ENNReal.mul_lt_top`,
`ENNReal.pow_lt_top`, `ENNReal.coe_lt_top`).

**`singularNormalMatrices_subset`** (≈ 15 lines). `exists_normalChart_eq hF hM.1` gives `W, x`
with `Φ_W x = M`; if `Injective (paramEig x)` then `M`'s roots are `nodup`
(`roots_charpoly_normalChart`, `nodup_map_of_injective`), hence separable
(`(Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero (IsAlgClosed.splits _)).1`),
contradicting `hM.2`; `Set.mem_iUnion₂`.

**`ae_separable_normalMatrixVolume`** (≈ 8 lines). `ae_restrict_iff'
(isClosed_normalMatrices n).measurableSet`, then `ae_iff`: the exceptional set is
`singularNormalMatrices n` (`Set.ext`, `not_imp`), null by
`euclideanHausdorffMeasure_singularNormalMatrices`.

**`normalMatrices_subset_iUnion_closedBall`** (≈ 8 lines). `exists_normalChart_eq` and
`R := ⌈‖x‖⌉₊` (`Nat.le_ceil`, `mem_closedBall_zero_iff`).

**`sigmaFinite_normalMatrixVolume`** (≈ 25 lines). Good radius, frame cover `F`;
`MeasureTheory.Measure.sigmaFinite_of_countable` with
`S := insert (normalMatrices n)ᶜ (⋃ W ∈ F, range fun R : ℕ => normalChart W '' closedBall 0 R)`:
countable (`Set.Countable.insert`, `Set.Finite.countable`/`Set.countable_iUnion`,
`Set.countable_range`); finite measure (`(normalMatrices n)ᶜ` has measure `0`:
`Measure.restrict_apply`, `Set.compl_inter_self`; the others `≤ μHE[…] (…) < ⊤` by
`Measure.restrict_le_self` and the previous lemma); union `= univ` by
`normalMatrices_subset_iUnion_closedBall`.

**`measurable_indicator_roots_normalChart_image`** (≈ 25 lines). `e := (patchSet n r).domRestrict
(normalChart U)`, a measurable embedding (`ContinuousOn.measurableEmbedding
(measurableSet_patchSet n r) (contDiff_normalChart U (k := 0)).continuous.continuousOn
(injOn_normalChart hr U)`). `f x := G (Multiset.map (paramEig x.1) univ.val)` is measurable
(`hG.comp (continuous_paramEig.measurable.comp measurable_subtype_coe)`).
`he.measurable_extend hf measurable_const` gives measurability of `Function.extend e f 0`, equal
to the indicator: on `range e = normalChart U '' patchSet n r` (`Set.range_domRestrict`) by
`he.injective.extend_apply` and `roots_charpoly_normalChart`; off the range by
`Function.extend_apply'`.

**`aemeasurable_charpoly_roots`** (≈ 30 lines). Good radius `r`, frame cover `F`;
`h := ⨆ W ∈ F, (normalChart W '' patchSet n r).indicator (G ∘ roots)`, measurable
(`Measurable.iSup` twice; the second index is a `Prop`). On the separable normal matrices (a.e.:
`ae_separable_normalMatrixVolume`, `ae_restrict_mem (isClosed_normalMatrices n).measurableSet`)
`h M = G (roots M)`: `≥` by `le_iSup₂_of_le W₀ hW₀` and `Set.indicator_of_mem`, with `W₀` from
`separable_subset_iUnion_normalChart_image`; `≤` by `iSup₂_le` and `Set.indicator_le_self`.
Conclude `hmeas.aemeasurable.congr` (symm of the a.e. equality).

### 5.5 Proof instructions, `MatrixModel/Weyl.lean`

**`conjMap_diagonal_mem_patch_iff`** (C3, ≈ 40 lines; split into the two directions if needed).
(⇒) `patch = normalChart 1 '' patchSet`: get `x` with `E(a) diag(μ) E(a)ᴴ = U diag(d) Uᴴ`
(`toMatrix_normalChart`, `one_mul`, `toMatrix_conjMap`, `toMatrix_ofMatrix`). With
`W := star (E a) * U`: `↑W * diagonal d * star ↑W = diagonal μ`, so `RowMonomial ↑W` by
`rowMonomial_of_isDiag_conj_diagonal _ hd (Matrix.isDiag_diagonal _)`.
(⇐) `W := star (E a) * U` row-monomial; `X := ↑W * diagonal d * star ↑W` is diagonal
(`isDiag_conj_diagonal_of_rowMonomial`), `X = diagonal μ`, `μ := X.diag`
(`Matrix.IsDiag.diagonal_diag`). `μ` is injective: by `roots_charpoly_conj_diagonal` (with `W` and
with `1`) `Multiset.map μ univ.val = Multiset.map d univ.val`, then `nodup_map_of_injective hd`
and `injective_of_nodup_map`. Finally `U = E a * W`, so `conjMap U (ofMatrix (diagonal d)) =
normalChart 1 (mkParam μ a)` and `mkParam μ a ∈ patchSet n r`.

**`measurableSet_patchFrames`** (≈ 10 lines). `d₁ i := ((i : ℕ) : ℂ)` is injective
(`Nat.cast_injective.comp Fin.val_injective`). `patchFrames n r = (fun U => conjMap U
(ofMatrix (diagonal d₁))) ⁻¹' patch n r` (`Set.ext` + `conjMap_diagonal_mem_patch_iff`); the map
is continuous (`continuous_conjMap_prod.comp (continuous_id.prodMk continuous_const)`, check the
order of the pair); `(measurableSet_patch hr).preimage`.

**`haarProb_setOf_conjMap_mem_patch`** (C4, ≈ 20 lines). `exists_toMatrix_eq_conj_diagonal hM`:
`V, d`; `d` injective (`roots_charpoly_conj_diagonal`, `Polynomial.nodup_roots hsep`,
`injective_of_nodup_map`). `M = conjMap V (ofMatrix (diagonal d))` (`toMatrix_injective`),
`conjMap U M = conjMap (U * V) (…)` (`conjMap_mul`), so the set is `(· * V) ⁻¹' patchFrames n r`
(`conjMap_diagonal_mem_patch_iff`); `measure_preimage_mul_right (TauCeti.haarProb _) V _`
(instance `TauCeti.isMulRightInvariant_haarProb`).

**`haarProb_patchFrames_pos`** (C5, ≈ 12 lines). `hr.nhds_one`: `O ⊆ patchFrames n r` (a diagonal
matrix is row-monomial: `IsDiag` gives `W k i = 0` for `k ≠ i`, so both columns equal `k`);
`(hO.measure_pos _ ⟨1, h1⟩).trans_le (measure_mono hsub)` (Haar is `IsOpenPosMeasure`).

**`setLIntegral_patch_eq_haar`** (≈ 40 lines). `f := (patch n r).indicator (G ∘ roots)`,
`hf := (aemeasurable_charpoly_roots hG).indicator (measurableSet_patch hr)`.
`MeasureTheory.lintegral_eq_lintegral_lintegral_of_measurePreserving (μ := normalMatrixVolume n)
(ν := TauCeti.haarProb U(n)) (T := fun p => conjMap p.2 p.1) measurable_conjMap_prod.aemeasurable
(ae_of_all _ measurePreserving_conjMap) hf` (the `SFinite` instance comes from
`sigmaFinite_normalMatrixVolume`). Inner integral: `G (roots (conjMap U M)) = G (roots M)`
(`charpoly_conjMap`), so it is `G (roots M) * haarProb {U | conjMap U M ∈ patch}`
(`lintegral_indicator_const_comp` with the continuous map `U ↦ conjMap U M`, after rewriting the
indicator of a constant). A.e. (`ae_separable_normalMatrixVolume`,
`ae_restrict_mem (isClosed_normalMatrices n).measurableSet`) this is `G (roots M) * q`
(`haarProb_setOf_conjMap_mem_patch`); `lintegral_congr_ae`, `lintegral_mul_const'` (`q ≠ ⊤`,
`measure_ne_top`), `mul_comm`; the LHS is `∫⁻ f` by `lintegral_indicator`.

**`setLIntegral_patch_eq_area`** (≈ 20 lines). `(normalMatrixVolume n).restrict (patch n r) =
μHE[n^2+n].restrict (patch n r)` (`Measure.restrict_restrict (measurableSet_patch hr)`,
`Set.inter_eq_left.2 (patch_subset_normalMatrices n r)`). Rewrite `n ^ 2 + n` as
`Module.finrank ℝ (ParamSpace n)` (`← finrank_paramSpace n`) and apply
`TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul (measurableSet_patchSet n r)
(fun x _ => (contDiff_normalChart 1 (k := 1)).differentiable one_ne_zero x)
(fun x hx => injective_fderiv_normalChart 1 hx.1 (hr.angular_det_ne_zero _ hx.2))
(injOn_normalChart_one hr) g`; then `setLIntegral_congr_fun (measurableSet_patchSet n r)` with
`normDet_fderiv_normalChart 1 x`.

**`exists_map_paramEquiv_volume`** (≈ 12 lines). Model: the proof of Tau Ceti's
`TauCeti.exists_lintegral_orderedEigenvalues_eq`: `μ := volume.map (paramEquiv n)` is AddHaar
(`ContinuousLinearEquiv.isAddHaarMeasure_map`), `volume.prod volume` is AddHaar (instance),
`c₀ := addHaarScalarFactor μ (volume.prod volume)`,
`MeasureTheory.Measure.isAddLeftInvariant_eq_smul μ _`,
`MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`, `ENNReal.coe_pos`,
`ENNReal.coe_lt_top`.

**`lintegral_angularJacobian_mem_Ioo`** (≈ 22 lines). Copy the private Tau Ceti lemma
`lintegral_angularDet_pos_lt_top` (`SpectralIntegration.lean`) with `ν := volume`, `𝕜 := ℂ`,
`hr.pos`: positivity from the open set `ball 0 r ∩ {0 < j}` containing `0`
(`TauCeti.continuous_abs_det_spectralAngularFDeriv`, `IsOpen.measure_pos`,
`setLIntegral_pos_iff`); finiteness from integrability of the continuous `j` on the compact
`closedBall` (`ContinuousOn.integrableOn_compact`, `hasFiniteIntegral_iff_ofReal`).

**`lintegral_patchSet_eq`** (≈ 45 lines; split: (a) transport and Tonelli, (b) removing the null
set). (a) `e := (paramEquiv n).toHomeomorph.toMeasurableEquiv`; `patchSet n r = e ⁻¹'
(S₁ ×ˢ ball 0 r)`, `S₁ = {d | Injective d}` (measurable: open, as in `isOpen_patchSet`). Write
the LHS as `∫⁻ x, (S₁ ×ˢ ball 0 r).indicator F (e x)` with
`F (d, a) := ofReal (2 ^ c * Δ d * |det A_a|) * h d`, use `MeasureTheory.lintegral_map_equiv` and
`hc₀`, `lintegral_smul_measure`, `lintegral_indicator`, `Measure.prod_restrict`,
`ENNReal.ofReal_mul` (nonnegativity), `ENNReal.ofReal_pow`, `ENNReal.ofReal_ofNat`, and
`MeasureTheory.lintegral_prod_mul`. (b) `∫⁻ d in S₁, … = ∫⁻ d, …`
(`Measure.restrict_eq_self_of_ae_mem` from `volume_setOf_not_injective` via
`compl_mem_ae_iff`/`ae_iff`).

**`volume_pi_eq_smul_pi_dA`** (≈ 15 lines). `MeasureTheory.volume_pi`; prove
`Measure.pi (fun _ => volume) = ofReal π ^ n • Measure.pi (fun _ => dA)` by
`(MeasureTheory.Measure.pi_eq fun s hs => ?_)`: `smul_apply`, `Measure.pi_pi`, `dA`,
`Measure.smul_apply`, `Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_univ`,
`Fintype.card_fin`, `← mul_assoc`, `← mul_pow`, `ENNReal.mul_inv_cancel` (`ofReal π ≠ 0`:
`Real.pi_pos`; `≠ ⊤`). Instance `CS.sigmaFinite_dA` (from `Determinantal/Law.lean`).

### 5.6 Proof instructions, `MatrixModel/Normalization.lean`

**`lintegral_jointDensity_pos`** (≈ 25 lines). `lintegral_pos_iff_support`
(measurability: `(measurable_jointDensity hQ n).ennreal_ofReal`) reduces the claim to
`0 < (pi dA) (support)`. The support contains `S := {z | Injective z}` (`jointDensity_pos`,
`ENNReal.ofReal_pos`), so it suffices that `0 < (pi dA) S`. Now `(pi dA) Sᶜ = 0`: by
`volume_pi_eq_smul_pi_dA`, `pi dA = (ofReal π ^ n)⁻¹ • volume` (`ENNReal.inv_mul_cancel`-type
rewriting, or `smul_apply` on both sides), and `volume Sᶜ = 0` is `volume_setOf_not_injective`.
And `(pi dA) univ ≠ 0` (`Measure.pi_univ`, `Finset.prod_ne_zero_iff`, `dA univ ≠ 0` since
`dA = (ofReal π)⁻¹ • volume`, `ENNReal.inv_ne_zero`, `volume univ = ⊤` on `ℂ`). Hence
`(pi dA) univ ≤ (pi dA) S + (pi dA) Sᶜ = (pi dA) S` (`measure_union_le`, `Set.union_compl_self`).
For `n = 0`, `S = univ` and the same argument works.

**`prod_norm_sub_sq_le`** (≈ 25 lines). `Finset.prod_le_prod` with `norm_sub_sq_le (z i) (z j)`;
then `∏ i ∏ j>i (2 * (a i * a j)) = (∏ i ∏ j>i 2) * ∏ i ∏ j>i (a i * a j)`
(`Finset.prod_mul_distrib`), `∏∏ 2 = 2 ^ n.choose 2` (`prod_finStrictUpper_eq_prod_Ioi
(fun _ _ => (2 : ℝ))` backwards, `Finset.prod_const`, `TauCeti.card_finStrictUpper`), and
`∏ i ∏ j>i a i * a j = (∏ a i) ^ (n - 1)` (`Fin.prod_prod_Ioi_mul`, Tau Ceti
`Algebra/BigOperators/Fin.lean`), `Finset.prod_pow`.

**`mul_weight_le_of_growth`** (≈ 45 lines; split (a) the weight, (b) the polynomial factor).
`t := ‖z‖ ≥ 1` (`le_of_max_le_right hz`). (a) `weight Q n z = exp (-(n * Q z)) ≤
exp (-(n * ((1 + η) * log (t ^ 2))))` (`Real.exp_le_exp`, `hR z (le_of_max_le_left hz)`, `n ≥ 0`)
`= t ^ (-(2 * n * (1 + η)))` (`Real.rpow_def_of_pos`, `Real.log_pow`). (b)
`(1 + t²)^(n-1) ≤ (2 t²)^(n-1) = 2^(n-1) t^(2(n-1))` (`pow_le_pow_left₀`, `mul_pow`). Combine
exponents with `Real.rpow_natCast`, `Real.rpow_add` (`t > 0`), `Nat.cast_sub hn`:
`t ^ (2 (n - 1)) * t ^ (-(2n(1+η))) = t ^ (-(2 + 2nη))`. Finally `t ≥ (1 + t)/2` gives
`t ^ (-s) ≤ ((1 + t)/2) ^ (-s) = 2 ^ s * (1 + t) ^ (-s)`, `s = 2 + 2nη > 0`
(`Real.rpow_le_rpow_of_nonpos`, `Real.div_rpow`, `Real.rpow_neg`).

**`lintegral_mul_weight_lt_top`** (≈ 45 lines; split (a) a global bound, (b) integrability).
`f z := (1 + ‖z‖²)^(n-1) * weight Q n z` is continuous and `≥ 0`. `R₁ := max R 1`. (a) On
`closedBall 0 R₁`: `‖f z‖ ≤ C₁` (`IsCompact.exists_bound_of_continuousOn`); outside:
`mul_weight_le_of_growth` (`C₂ := 2^(n-1) * 2^s`). Hence
`f z ≤ C * (1 + ‖z‖) ^ (-s)` with `C := C₁ * (1 + R₁) ^ s + C₂` (on the ball,
`1 ≤ (1 + R₁)^s (1 + ‖z‖)^(-s)`). (b) `integrable_one_add_norm (μ := volume)` with
`(Module.finrank ℝ ℂ : ℝ) = 2 < s` (`Complex.finrank_real_complex`), `.const_mul C`,
`Integrable.mono'` (`AEStronglyMeasurable` from continuity of `f`), `Integrable.smul_measure`
(`dA = (ofReal π)⁻¹ • volume`, `ENNReal.inv_ne_top`), and `Integrable.lintegral_lt_top`.

**`lintegral_jointDensity_lt_top`** (≈ 30 lines). `n = 0`: `Measure.pi_of_empty` and
`jointDensity = 1` give `1 < ⊤`. `n ≥ 1`: `ofReal (jointDensity Q n z) ≤
2 ^ n.choose 2 * ∏ i, ofReal ((1 + ‖z i‖²)^(n-1) * weight Q n (z i))` (`prod_norm_sub_sq_le`,
`ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_prod_of_nonneg`,
`Finset.prod_mul_distrib`); `lintegral_mono`, `lintegral_const_mul`,
`TauCeti.lintegral_fintype_prod_eq_prod` (each factor measurable: continuity), and
`ENNReal.prod_lt_top` with `lintegral_mul_weight_lt_top`.

**`card_filter_map_eq_linearStatistic`** (≈ 12 lines). `Multiset.filter_map`, `Multiset.card_map`,
`Finset.filter_val`, `Finset.card_val`, `Finset.card_filter`, `Nat.cast_sum`, `Nat.cast_ite`,
`Set.indicator_apply`, `linearStatistic`. (Decidability: both sides use `Classical.propDecidable`,
the statement is under `open Classical`.)

**`exists_perm_of_map_eq`** (≈ 15 lines). For each `c`, `Fintype.card {i // z' i = c} =
Fintype.card {i // z i = c}`: both are `Multiset.count c (Multiset.map _ univ.val)`
(`Multiset.count_map`, `Fintype.card_subtype`, `Finset.filter_val`, `eq_comm`). Then
`σ := Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hcard c))` (fibres of `z'` to fibres
of `z`) satisfies `z (σ i) = z' i` (`Equiv.ofFiberEquiv_map`), i.e. `z' = z ∘ σ`.

**`exists_eigenvalue_enumeration`** (≈ 20 lines). `e M i := ((toMatrix M).charpoly.roots.toList).getD i 0`.
`card roots = n`: `Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _)`,
`Matrix.charpoly_natDegree_eq_dim`, `Fintype.card_fin`, `Multiset.length_toList`.
`Multiset.map (e M) univ.val = ↑(List.ofFn (e M))` (`Fin.univ_val_map`) and
`List.ofFn (fun i => l.getD i 0) = l` for `l.length = n` (`List.ext_get`, `List.getD_eq_getElem`,
`List.getElem_ofFn`), then `Multiset.coe_toList`.

### 5.7 Helper index (proved ✓ / `sorry` ○)

`Basic` (all ✓): `toMatrix_ofMatrix`, `ofMatrix_toMatrix`, `toMatrix_injective`, `toMatrix_add`,
`toMatrix_smul`, `ofMatrix_add`, `ofMatrix_smul`, `norm_sq_eq_sum_toMatrix`,
`real_inner_eq_sum_toMatrix`, `continuous_toMatrix`, `continuous_ofMatrix`,
`isClosed_normalMatrices`, `conjMap` (def), `toMatrix_conjMap`, `conjMap_one`, `conjMap_mul`,
`conjMap_star_conjMap`, `conjMap_conjMap_star`, `norm_conjMap`, `conjMap_sub`, `isometry_conjMap`,
`conjIsometryEquiv` (def), `conjMap_mem_normalMatrices`, `conjMap_mem_normalMatrices_iff`,
`charpoly_conjMap`, `continuous_conjMap_prod`.

`Chart`: ✓ `paramEig`, `paramAngle`, `mkParam`, `paramEquiv` (defs), `paramEquiv_apply`,
`mkParam_paramEig_paramAngle`, `continuous_paramEig`, `continuous_paramAngle`,
`finrank_paramSpace`, `normalChartMatrix`, `normalChart` (defs), `toMatrix_normalChart`,
`contDiff_ofMatrix`, `contDiff_normalChart`, `normalChart_eq_conjMap_diagonal`,
`ofMatrix_diagonal_mem_normalMatrices`, `normalChart_eq_conjMap`, `normalChart_mem_normalMatrices`,
`charpoly_conj_diagonal`, `roots_charpoly_conj_diagonal`, `roots_charpoly_normalChart`,
`exists_toMatrix_eq_conj_diagonal`, `injective_of_nodup_map`, `nodup_map_of_injective`,
`RowMonomial` (def), `isDiag_of_rowMonomial`, `conj_diagonal_of_isDiag`, `refDiag` (def),
`strictAnti_refDiag`, `IsGoodRadius` (structure), `exists_ball_angular_det_ne_zero`,
`exists_isGoodRadius`, `patchSet` (def), `isOpen_patchSet`, `measurableSet_patchSet`,
`injOn_normalChart`, `IsFramesCover` (def), `exists_normalChart_eq_of_separable`;
○ `isDiag_conj_diagonal_of_rowMonomial`, `rowMonomial_of_isDiag_conj_diagonal`,
`exists_spectralMatrix_angularBall_le`, `exists_ball_diag_ne_zero`, `injOn_refDiag_of_injOn`,
`nhds_one_of_mem_interior`, `injOn_normalChart_one`, `exists_isFramesCover`,
`exists_normalChart_eq`.

`Jacobian`: ✓ `angularMatrix` (def), `angularMatrix_add`, `angularMatrix_smul`, `paramEig_add`,
`paramAngle_add`, `paramEig_smul`, `paramAngle_smul`, `gapLinear`, `gapScale`, `gapGram`,
`angularShear`, `conjLinear`, `relFrameDeriv` (defs), `norm_conjLinear`;
○ `relFrameDeriv_commutator`, `normalChart_eq_conjMap_relative`, `hasFDerivAt_relative`,
`hasFDerivAt_normalChart`, `real_inner_paramSpace`, `sum_re_star_angularMatrix_mul`,
`sum_re_star_diagonal_mul_angularMatrix`, `sum_re_star_angularMatrix_mul_diagonal`,
`inner_gapLinear`, `adjoint_comp_gapLinear`, `det_gapGram`, `normDet_gapLinear`,
`det_angularShear`, `normDet_conjLinear_comp`, `prod_finStrictUpper_eq_prod_Ioi`,
`normDet_fderiv_normalChart`, `injective_fderiv_normalChart`.

`Cover`: ✓ `measurable_conjMap_prod`, `measurePreserving_conjMap`,
`exists_lipschitzOnWith_normalChart`, `singularNormalMatrices` (def),
`mem_singularNormalMatrices`, `euclideanHausdorffMeasure_singularNormalMatrices`,
`measurableSet_normalChart_image`, `separable_subset_iUnion_normalChart_image`;
○ `volume_setOf_not_injective`, `volume_setOf_not_injective_paramEig`,
`euclideanHausdorffMeasure_normalChart_image_eq_zero`,
`euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top`, `singularNormalMatrices_subset`,
`ae_separable_normalMatrixVolume`, `normalMatrices_subset_iUnion_closedBall`,
`sigmaFinite_normalMatrixVolume`, `measurable_indicator_roots_normalChart_image`,
`aemeasurable_charpoly_roots`.

`Weyl`: ✓ `patch` (def), `patch_subset_normalMatrices`, `measurableSet_patch`, `patchFrames` (def),
`exists_setLIntegral_patch_eq`; ○ `conjMap_diagonal_mem_patch_iff`, `measurableSet_patchFrames`,
`haarProb_setOf_conjMap_mem_patch`, `haarProb_patchFrames_pos`, `setLIntegral_patch_eq_haar`,
`setLIntegral_patch_eq_area`, `exists_map_paramEquiv_volume`,
`lintegral_angularJacobian_mem_Ioo`, `lintegral_patchSet_eq`, `volume_pi_eq_smul_pi_dA`.

`Normalization`: ✓ `sum_map_multiset`, `ofReal_jointDensity_eq`, `measurable_jointDensity`,
`measurable_exp_traceQ_multiset`, `matrixModelZ_eq_mul`, `jointDensity_pos`, `norm_sub_sq_le`,
`measurable_linearStatistic_indicator`, `linearStatistic_indicator_nonneg`;
○ `lintegral_jointDensity_pos`, `prod_norm_sub_sq_le`, `mul_weight_le_of_growth`,
`lintegral_mul_weight_lt_top`, `lintegral_jointDensity_lt_top`,
`card_filter_map_eq_linearStatistic`, `exists_perm_of_map_eq`, `exists_eigenvalue_enumeration`.

`MatrixModel.lean` (all ✓ modulo helpers): the seven pinned theorems,
`lintegral_comp_eigenvalueCount_matrixModel`, `aemeasurable_eigenvalueCount_matrixModel`,
`integral_eigenvalueCount_matrixModel`, `lintegral_comp_enumeration_matrixModel`.

### 5.8 Risks

1. *`hasFDerivAt_relative`* combines Tau Ceti's moving-frame lemma with a CLM bookkeeping that
   is sensitive to the matrix norm instance (use the `L2Operator` section, as in Tau Ceti).
2. *`sum_re_star_angularMatrix_mul`* is the most index-heavy proof (splitting `Fin n × Fin n`).
3. *`lintegral_patchSet_eq`* (measure transport through `paramEquiv`, Tonelli, null set) and
   *`lintegral_mul_weight_lt_top`* (rpow estimates) are long (≈ 45 lines); each may be split by
   the implementer into the two parts indicated in its plan.
4. Edge cases `n = 0, 1`: all statements hold; `FinStrictUpper n` is empty and `ParamSpace 0` is
   a point, which may need `Subsingleton`/`IsEmpty` instances in a few proofs.
5. The Riemannian identification of `dM` is argued, not formalized (§1.3).

---

## 6. Lean statements (verbatim, proofs elided)

Namespace `CS`, `noncomputable section`; the `variable {n : ℕ}` of each file and the
`Matrix.Norms.L2Operator` local instance of `Chart.lean` (section `Smooth`) are omitted.

### `CountingStatistics/MatrixModel/Basic.lean`

```lean
/-! ## The matrix model -/

/-- The space `ℂ^{n×n}` of complex `n × n` matrices, as the Euclidean space `ℂ^{n²}`: its norm
is the Frobenius norm `(∑ |M_ij|²)^{1/2}` and its real inner product `Re ∑ X_ij conj(Y_ij)` is
the standard metric of `ℂ^{n²}` (paper, p. 2). -/
abbrev MatrixSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n × Fin n)

/-- The matrix `[M_ij]` of a point `M` of `ℂ^{n×n}`. -/
def toMatrix {n : ℕ} (M : MatrixSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => M (i, j)

/-- The normal matrices `M Mᴴ = Mᴴ M` (paper, p. 2). -/
def normalMatrices (n : ℕ) : Set (MatrixSpace n) :=
  {M | toMatrix M * (toMatrix M)ᴴ = (toMatrix M)ᴴ * toMatrix M}

/-- `Tr Q(M)`: the sum of `Q` over the eigenvalues of `M` (the roots of its characteristic
polynomial, counted with multiplicity), paper p. 2. For a normal matrix
`M = U diag(λ) Uᴴ` this is `∑_i Q(λ_i)`. -/
def traceQ (Q : ℂ → ℝ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (M.charpoly.roots.map Q).sum

/-- The volume `dM` of (1) on the normal matrices: the `(n² + n)`-dimensional Euclidean
Hausdorff measure of `ℂ^{n²}`, restricted to the normal matrices.  On the normal matrices with
distinct eigenvalues, an embedded submanifold of real dimension `n² + n`, this is the Riemannian
volume of the metric induced by `ℂ^{n²}`; the normal matrices with a repeated eigenvalue are
null (`blueprint/M17_MatrixModel.md` §2). -/
def normalMatrixVolume (n : ℕ) : Measure (MatrixSpace n) :=
  (μHE[n ^ 2 + n] : Measure (MatrixSpace n)).restrict (normalMatrices n)

/-- The normalising constant `𝒵_n = ∫ e^{-n Tr Q(M)} dM` of (1). -/
def matrixModelZ (Q : ℂ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ M, ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M)))) ∂normalMatrixVolume n

/-- The random normal matrix model (1): `d𝒫_n(M) = 𝒵_n⁻¹ e^{-n Tr Q(M)} dM` on the normal
matrices.  (If `𝒵_n = ∞` this is the zero measure; under the growth condition (2),
`0 < 𝒵_n < ∞`, `CS.isProbabilityMeasure_matrixModel`.) -/
def matrixModel (Q : ℂ → ℝ) (n : ℕ) : Measure (MatrixSpace n) :=
  (matrixModelZ Q n)⁻¹ • (normalMatrixVolume n).withDensity fun M =>
    ENNReal.ofReal (Real.exp (-(n * traceQ Q (toMatrix M))))

open Classical in
/-- The number `N_A(M)` of eigenvalues of `M` in `A`, counted with multiplicity. -/
def eigenvalueCount (A : Set ℂ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  (M.charpoly.roots.filter (· ∈ A)).card

/-! ## Matrices and points of `ℂ^{n×n}` -/

/-- The point of `ℂ^{n×n}` with matrix `A` (inverse of `CS.toMatrix`). -/
def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : MatrixSpace n :=
  WithLp.toLp 2 fun p => A p.1 p.2

@[simp] theorem toMatrix_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    toMatrix (ofMatrix A) = A := …

@[simp] theorem ofMatrix_toMatrix {n : ℕ} (M : MatrixSpace n) : ofMatrix (toMatrix M) = M := …

theorem toMatrix_injective {n : ℕ} : Function.Injective (toMatrix (n := n)) := …

theorem toMatrix_add {n : ℕ} (M M' : MatrixSpace n) :
    toMatrix (M + M') = toMatrix M + toMatrix M' := …

theorem toMatrix_smul {n : ℕ} (c : ℝ) (M : MatrixSpace n) :
    toMatrix (c • M) = c • toMatrix M := …

theorem ofMatrix_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ofMatrix (A + B) = ofMatrix A + ofMatrix B := …

theorem ofMatrix_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ofMatrix (c • A) = c • ofMatrix A := …

/-- The Frobenius norm: `‖M‖² = ∑_{i,j} |M_ij|²`. -/
theorem norm_sq_eq_sum_toMatrix {n : ℕ} (M : MatrixSpace n) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, ‖toMatrix M i j‖ ^ 2 := …

/-- The real inner product of `ℂ^{n×n}`: `⟪M, M'⟫ = Re ∑_{i,j} conj(M_ij) M'_ij`. -/
theorem real_inner_eq_sum_toMatrix {n : ℕ} (M M' : MatrixSpace n) :
    inner ℝ M M' = ∑ i, ∑ j, (star (toMatrix M i j) * toMatrix M' i j).re := …

theorem continuous_toMatrix {n : ℕ} : Continuous (toMatrix (n := n)) := …

theorem continuous_ofMatrix {n : ℕ} : Continuous (ofMatrix (n := n)) := …

/-- The normal matrices form a closed set. -/
theorem isClosed_normalMatrices (n : ℕ) : IsClosed (normalMatrices n) := …

/-! ## Unitary conjugation -/

/-- Unitary conjugation `M ↦ U M Uᴴ` on `ℂ^{n×n}`. -/
def conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) : MatrixSpace n :=
  ofMatrix ((U : Matrix (Fin n) (Fin n) ℂ) * toMatrix M * star (U : Matrix (Fin n) (Fin n) ℂ))

@[simp] theorem toMatrix_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    toMatrix (conjMap U M) =
      (U : Matrix (Fin n) (Fin n) ℂ) * toMatrix M * star (U : Matrix (Fin n) (Fin n) ℂ) := …

theorem conjMap_one {n : ℕ} (M : MatrixSpace n) : conjMap 1 M = M := …

theorem conjMap_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    conjMap (U * V) M = conjMap U (conjMap V M) := …

theorem conjMap_star_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    conjMap (star U) (conjMap U M) = M := …

theorem conjMap_conjMap_star {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    conjMap U (conjMap (star U) M) = M := …

/-- Unitary conjugation preserves the Frobenius norm. -/
theorem norm_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    ‖conjMap U M‖ = ‖M‖ := …

theorem conjMap_sub {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M M' : MatrixSpace n) :
    conjMap U M - conjMap U M' = conjMap U (M - M') := …

/-- Unitary conjugation preserves the Frobenius norm, hence is an isometry. -/
theorem isometry_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Isometry (conjMap U) := …

/-- Unitary conjugation as an isometry equivalence of `ℂ^{n×n}`. -/
def conjIsometryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MatrixSpace n ≃ᵢ MatrixSpace n where
  toFun := conjMap U
  invFun := conjMap (star U)
  left_inv := conjMap_star_conjMap U
  right_inv := conjMap_conjMap_star U
  isometry_toFun := isometry_conjMap U

/-- Unitary conjugation maps normal matrices to normal matrices. -/
theorem conjMap_mem_normalMatrices {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) : conjMap U M ∈ normalMatrices n := …

theorem conjMap_mem_normalMatrices_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    {M : MatrixSpace n} : conjMap U M ∈ normalMatrices n ↔ M ∈ normalMatrices n := …

/-- The characteristic polynomial is invariant under unitary conjugation. -/
theorem charpoly_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    (toMatrix (conjMap U M)).charpoly = (toMatrix M).charpoly := …

theorem continuous_conjMap_prod {n : ℕ} :
    Continuous fun p : MatrixSpace n × Matrix.unitaryGroup (Fin n) ℂ => conjMap p.2 p.1 := …
```

### `CountingStatistics/MatrixModel/Chart.lean`

```lean
/-! ## The parameter space -/

/-- The parameter space `ℂⁿ × ℂ^{n(n-1)/2}` of the normal chart (eigenvalues and angles), as a
Euclidean space (the area formula needs an inner product on the source). -/
abbrev ParamSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n ⊕ TauCeti.FinStrictUpper n)

/-- The eigenvalue coordinates `λ` of a parameter. -/
def paramEig {n : ℕ} (x : ParamSpace n) : Fin n → ℂ := fun i => x (Sum.inl i)

/-- The angular coordinates `a` of a parameter. -/
def paramAngle {n : ℕ} (x : ParamSpace n) : TauCeti.FinStrictUpper n → ℂ :=
  fun ij => x (Sum.inr ij)

/-- The parameter with eigenvalues `d` and angles `a`. -/
def mkParam {n : ℕ} (d : Fin n → ℂ) (a : TauCeti.FinStrictUpper n → ℂ) : ParamSpace n :=
  WithLp.toLp 2 (Sum.elim d a)

@[simp] theorem paramEig_mkParam {n : ℕ} (d : Fin n → ℂ) (a : TauCeti.FinStrictUpper n → ℂ) :
    paramEig (mkParam d a) = d := …

@[simp] theorem paramAngle_mkParam {n : ℕ} (d : Fin n → ℂ) (a : TauCeti.FinStrictUpper n → ℂ) :
    paramAngle (mkParam d a) = a := …

@[simp] theorem mkParam_paramEig_paramAngle {n : ℕ} (x : ParamSpace n) :
    mkParam (paramEig x) (paramAngle x) = x := …

/-- The coordinate equivalence `ι : ParamSpace n ≃L[ℝ] ℂⁿ × ℂ^{n(n-1)/2}`. -/
def paramEquiv (n : ℕ) :
    ParamSpace n ≃L[ℝ] (Fin n → ℂ) × (TauCeti.FinStrictUpper n → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ⊕ TauCeti.FinStrictUpper n => ℂ)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (TauCeti.FinStrictUpper n) ℝ
      ℂ).toContinuousLinearEquiv

@[simp] theorem paramEquiv_apply {n : ℕ} (x : ParamSpace n) :
    paramEquiv n x = (paramEig x, paramAngle x) := …

theorem continuous_paramEig {n : ℕ} : Continuous (paramEig (n := n)) := …

theorem continuous_paramAngle {n : ℕ} : Continuous (paramAngle (n := n)) := …

/-- The parameter space has real dimension `n² + n`. -/
theorem finrank_paramSpace (n : ℕ) : Module.finrank ℝ (ParamSpace n) = n ^ 2 + n := …

/-! ## The chart -/

/-- The matrix `W diag(λ) Wᴴ`, `W = U E(a)`, of the normal chart in the frame `U`. -/
def normalChartMatrix {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ)
    (U * TauCeti.expStrictUpper (paramAngle x)) (Matrix.diagonal (paramEig x))

/-- **The normal chart** `Φ_U(λ, a) = U E(a) diag(λ) E(a)ᴴ Uᴴ` (blueprint §3). -/
def normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    MatrixSpace n :=
  ofMatrix (normalChartMatrix U x)

theorem toMatrix_normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    toMatrix (normalChart U x) =
      ((U * TauCeti.expStrictUpper (paramAngle x) : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (paramEig x) *
        star ((U * TauCeti.expStrictUpper (paramAngle x) : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) := …

/-- `ofMatrix` is smooth (for the `ℓ²` operator norm on matrices; any norm would do). -/
theorem contDiff_ofMatrix {n : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (ofMatrix (n := n)) := …

/-- The chart is smooth. -/
theorem contDiff_normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (normalChart U) := …

/-- `Φ_U(λ, a) = κ_{U E(a)}(diag λ)`. -/
theorem normalChart_eq_conjMap_diagonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : ParamSpace n) :
    normalChart U x = conjMap (U * TauCeti.expStrictUpper (paramAngle x))
      (ofMatrix (Matrix.diagonal (paramEig x))) := …

/-- Diagonal matrices are normal. -/
theorem ofMatrix_diagonal_mem_normalMatrices {n : ℕ} (d : Fin n → ℂ) :
    ofMatrix (Matrix.diagonal d) ∈ normalMatrices n := …

/-- `Φ_U = κ_U ∘ Φ_1`. -/
theorem normalChart_eq_conjMap {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    normalChart U x = conjMap U (normalChart 1 x) := …

/-- **A1.** The chart takes normal values. -/
theorem normalChart_mem_normalMatrices {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : ParamSpace n) : normalChart U x ∈ normalMatrices n := …

/-- **A1.** The characteristic polynomial of `W diag(d) Wᴴ` is `∏ (X - d_i)`. -/
theorem charpoly_conj_diagonal {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (W : Matrix (Fin n) (Fin n) ℂ)).charpoly = ∏ i, (X - C (d i)) := …

/-- **A1.** The roots of the characteristic polynomial of `W diag(d) Wᴴ` are the `d_i`. -/
theorem roots_charpoly_conj_diagonal {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℂ) :
    ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (W : Matrix (Fin n) (Fin n) ℂ)).charpoly.roots = Multiset.map d Finset.univ.val := …

/-- **A1.** The eigenvalues of `Φ_U(λ, a)` are the `λ_i`. -/
theorem roots_charpoly_normalChart {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : ParamSpace n) :
    (toMatrix (normalChart U x)).charpoly.roots = Multiset.map (paramEig x) Finset.univ.val := …

/-- **A2** (spectral theorem for normal matrices). -/
theorem exists_toMatrix_eq_conj_diagonal {n : ℕ} {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) :
    ∃ V : Matrix.unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℂ,
      toMatrix M = (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
        star (V : Matrix (Fin n) (Fin n) ℂ) := …

/-- A family whose multiset of values has no repetition is injective. -/
theorem injective_of_nodup_map {n : ℕ} {d : Fin n → ℂ}
    (h : (Multiset.map d Finset.univ.val).Nodup) : Function.Injective d := …

/-- An injective family has a multiset of values without repetition. -/
theorem nodup_map_of_injective {n : ℕ} {d : Fin n → ℂ} (h : Function.Injective d) :
    (Multiset.map d Finset.univ.val).Nodup := …

/-! ## Row-monomial unitaries (A4) -/

/-- Each row of `W` has at most one nonzero entry. -/
def RowMonomial {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k i i', W k i ≠ 0 → W k i' ≠ 0 → i = i'

/-- **A4 (⇐).** A row-monomial unitary conjugates diagonal matrices to diagonal matrices. -/
theorem isDiag_conj_diagonal_of_rowMonomial {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    (hW : RowMonomial (W : Matrix (Fin n) (Fin n) ℂ)) (d : Fin n → ℂ) :
    ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin n) (Fin n) ℂ)).IsDiag := …

/-- **A4 (⇒).** If `W diag(d) Wᴴ` is diagonal and `d` is injective, `W` is row-monomial. -/
theorem rowMonomial_of_isDiag_conj_diagonal {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    {d : Fin n → ℂ} (hd : Function.Injective d)
    (h : ((W : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (W : Matrix (Fin n) (Fin n) ℂ)).IsDiag) :
    RowMonomial (W : Matrix (Fin n) (Fin n) ℂ) := …

/-- A row-monomial matrix with nonzero diagonal entries is diagonal. -/
theorem isDiag_of_rowMonomial {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} (hW : RowMonomial W)
    (hdiag : ∀ k, W k k ≠ 0) : W.IsDiag := …

/-- A diagonal unitary fixes diagonal matrices under conjugation. -/
theorem conj_diagonal_of_isDiag {n : ℕ} (t : Matrix.unitaryGroup (Fin n) ℂ)
    (ht : (t : Matrix (Fin n) (Fin n) ℂ).IsDiag) (d : Fin n → ℂ) :
    (t : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * star (t : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal d := …

/-! ## The good radius (Lemma B) -/

/-- The reference real diagonal `d₀ = (0, -1, …, -(n-1))` (strictly decreasing). -/
def refDiag (n : ℕ) : Fin n → ℝ := fun i => -(i : ℝ)

theorem strictAnti_refDiag (n : ℕ) : StrictAnti (refDiag n) := …

/-- A radius `r` of the angular ball `B = ball(0, r)` with the properties used throughout:
`E(b)ᴴ E(a)` has nonzero diagonal entries, the angular Jacobian does not vanish, the chart is
injective on `{d₀} × B`, and a neighbourhood of `1` in `U(n)` lies in `E(B) · T`
(blueprint §4.2). -/
structure IsGoodRadius (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  diag_ne_zero : ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r, ∀ b ∈ ball 0 r, ∀ k,
    ((star (TauCeti.expStrictUpper b) * TauCeti.expStrictUpper a :
      Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k k ≠ 0
  angular_det_ne_zero : ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    (TauCeti.spectralAngularFDeriv a).det ≠ 0
  injOn_refDiag : ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r, ∀ b ∈ ball 0 r,
    Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper a)
        (Matrix.diagonal fun i => (refDiag n i : ℂ)) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper b)
        (Matrix.diagonal fun i => (refDiag n i : ℂ)) → a = b
  nhds_one : ∃ O : Set (Matrix.unitaryGroup (Fin n) ℂ), IsOpen O ∧ 1 ∈ O ∧
    ∀ U ∈ O, ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
      ((star (TauCeti.expStrictUpper a) * U : Matrix.unitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ).IsDiag

/-- Tau Ceti's `exists_spectralMatrix_angularBall` (𝕜 = ℂ) with a bound `r ≤ ε` on the
radius. -/
theorem exists_spectralMatrix_angularBall_le {n : ℕ} {d₀ : Fin n → ℝ} (hd₀ : StrictAnti d₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧
      InjOn (TauCeti.spectralMatrix (𝕜 := ℂ) 1) ({d₀} ×ˢ ball 0 r) ∧
      TauCeti.selfAdjointDiagonal (𝕜 := ℂ) d₀ ∈
        interior (TauCeti.spectralMatrix 1 '' {d | StrictAnti d} ×ˢ ball 0 r) := …

/-- For small angles, `E(b)ᴴ E(a)` has nonzero diagonal entries. -/
theorem exists_ball_diag_ne_zero (n : ℕ) :
    ∃ ε > 0, ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) ε, ∀ b ∈ ball 0 ε, ∀ k,
      ((star (TauCeti.expStrictUpper b) * TauCeti.expStrictUpper a :
        Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k k ≠ 0 := …

/-- For small angles, the angular differential is invertible. -/
theorem exists_ball_angular_det_ne_zero (n : ℕ) :
    ∃ ε > 0, ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) ε,
      (TauCeti.spectralAngularFDeriv a).det ≠ 0 := …

/-- **Lemma B, (B2)**: injectivity of `a ↦ E(a) diag(d₀) E(a)ᴴ` on the angular ball, in matrix
form. -/
theorem injOn_refDiag_of_injOn {n : ℕ} {r : ℝ}
    (h : InjOn (TauCeti.spectralMatrix (𝕜 := ℂ) 1) ({refDiag n} ×ˢ ball 0 r)) :
    ∀ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r, ∀ b ∈ ball 0 r,
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper a)
          (Matrix.diagonal fun i => (refDiag n i : ℂ)) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ) (TauCeti.expStrictUpper b)
          (Matrix.diagonal fun i => (refDiag n i : ℂ)) → a = b := …

/-- **Lemma B, (B1)**: if `diag(d₀)` is interior to the Hermitian patch over `ball(0, r)`, a
neighbourhood of `1` lies in `E(ball(0, r)) · T`. -/
theorem nhds_one_of_mem_interior {n : ℕ} {r : ℝ}
    (h : TauCeti.selfAdjointDiagonal (𝕜 := ℂ) (refDiag n) ∈
      interior (TauCeti.spectralMatrix 1 '' {d | StrictAnti d} ×ˢ ball 0 r)) :
    ∃ O : Set (Matrix.unitaryGroup (Fin n) ℂ), IsOpen O ∧ 1 ∈ O ∧
      ∀ U ∈ O, ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
        ((star (TauCeti.expStrictUpper a) * U : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ).IsDiag := …

/-- **Lemma B**: a good radius exists. -/
theorem exists_isGoodRadius (n : ℕ) : ∃ r, IsGoodRadius n r := …

/-! ## Injectivity of the chart (C1) -/

/-- The parameters of the patch: distinct eigenvalues and angles in `ball(0, r)`. -/
def patchSet (n : ℕ) (r : ℝ) : Set (ParamSpace n) :=
  {x | Function.Injective (paramEig x) ∧ paramAngle x ∈ ball 0 r}

theorem isOpen_patchSet (n : ℕ) (r : ℝ) : IsOpen (patchSet n r) := …

theorem measurableSet_patchSet (n : ℕ) (r : ℝ) : MeasurableSet (patchSet n r) := …

/-- **C1.** The chart `Φ_1` is injective on the patch. -/
theorem injOn_normalChart_one {n : ℕ} {r : ℝ} (hr : IsGoodRadius n r) :
    InjOn (normalChart 1) (patchSet n r) := …

/-- **C1** in any frame. -/
theorem injOn_normalChart {n : ℕ} {r : ℝ} (hr : IsGoodRadius n r)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : InjOn (normalChart U) (patchSet n r) := …

/-! ## The finite frame cover (G1, G2) -/

/-- A finite set `F` of frames such that every unitary `V` is `W E(a) t` with `W ∈ F`,
`a ∈ ball(0, r)` and `t` diagonal. -/
def IsFramesCover (n : ℕ) (r : ℝ) (F : Finset (Matrix.unitaryGroup (Fin n) ℂ)) : Prop :=
  ∀ V : Matrix.unitaryGroup (Fin n) ℂ, ∃ W ∈ F, ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    ((star (TauCeti.expStrictUpper a) * (star W * V) : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ).IsDiag

/-- **G1.** Compactness of `U(n)` gives a finite frame cover. -/
theorem exists_isFramesCover {n : ℕ} {r : ℝ} (hr : IsGoodRadius n r) :
    ∃ F, IsFramesCover n r F := …

/-- **G2.** Every normal matrix is `Φ_W(λ, a)` with `W` in the cover and `a ∈ ball(0, r)`. -/
theorem exists_normalChart_eq {n : ℕ} {r : ℝ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : IsFramesCover n r F) {M : MatrixSpace n} (hM : M ∈ normalMatrices n) :
    ∃ W ∈ F, ∃ x : ParamSpace n, paramAngle x ∈ ball 0 r ∧ normalChart W x = M := …

/-- **G2** for matrices with distinct eigenvalues: the parameter lies in the patch. -/
theorem exists_normalChart_eq_of_separable {n : ℕ} {r : ℝ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : IsFramesCover n r F) {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) (hsep : (toMatrix M).charpoly.Separable) :
    ∃ W ∈ F, ∃ x ∈ patchSet n r, normalChart W x = M := …
```

### `CountingStatistics/MatrixModel/Jacobian.lean`

```lean
/-! ## The linear maps of the factorisation -/

/-- The off-diagonal part of `L_λ`: the matrix with entries `(λ_l - λ_k) ξ_kl` above the
diagonal, `(λ_k - λ_l) conj(ξ_lk)` below it, and `0` on it. -/
def angularMatrix (d : Fin n → ℂ) (ξ : TauCeti.FinStrictUpper n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l =>
    if h : k < l then (d l - d k) * ξ ⟨(k, l), h⟩
    else if h' : l < k then (d k - d l) * star (ξ ⟨(l, k), h'⟩) else 0

theorem angularMatrix_add (d : Fin n → ℂ) (ξ η : TauCeti.FinStrictUpper n → ℂ) :
    angularMatrix d (ξ + η) = angularMatrix d ξ + angularMatrix d η := …

theorem angularMatrix_smul (d : Fin n → ℂ) (c : ℝ) (ξ : TauCeti.FinStrictUpper n → ℂ) :
    angularMatrix d (c • ξ) = c • angularMatrix d ξ := …

theorem paramEig_add (v w : ParamSpace n) : paramEig (v + w) = paramEig v + paramEig w := …

theorem paramAngle_add (v w : ParamSpace n) :
    paramAngle (v + w) = paramAngle v + paramAngle w := …

theorem paramEig_smul (c : ℝ) (v : ParamSpace n) : paramEig (c • v) = c • paramEig v := …

theorem paramAngle_smul (c : ℝ) (v : ParamSpace n) : paramAngle (c • v) = c • paramAngle v := …

/-- `L_λ : (μ, ξ) ↦ diag(μ) + angularMatrix λ ξ` (blueprint §4.4). -/
def gapLinear (d : Fin n → ℂ) : ParamSpace n →ₗ[ℝ] MatrixSpace n where
  toFun v := ofMatrix (Matrix.diagonal (paramEig v) + angularMatrix d (paramAngle v))
  map_add' v w := by
    apply toMatrix_injective
    ext i j
    simp only [toMatrix_add, toMatrix_ofMatrix, paramEig_add, paramAngle_add, angularMatrix_add,
      Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    apply toMatrix_injective
    ext i j
    simp only [toMatrix_smul, toMatrix_ofMatrix, paramEig_smul, paramAngle_smul,
      angularMatrix_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Pi.smul_apply, RingHom.id_apply, smul_add]
    split_ifs <;> simp

/-- `x ↦ (λ, (2|λ_j - λ_i|² ξ_ij)_{i<j})` on the angular factor. -/
def gapScale (d : Fin n → ℂ) :
    (TauCeti.FinStrictUpper n → ℂ) →L[ℝ] (TauCeti.FinStrictUpper n → ℂ) :=
  ContinuousLinearMap.pi fun ij : TauCeti.FinStrictUpper n =>
    (2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2) • ContinuousLinearMap.proj (R := ℝ) ij

/-- The Gram operator `L_λ† L_λ = ι⁻¹ ∘ (id × gapScale λ) ∘ ι`. -/
def gapGram (d : Fin n → ℂ) : ParamSpace n →L[ℝ] ParamSpace n :=
  (paramEquiv n).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap (gapScale d)) ∘L
      (paramEquiv n).toContinuousLinearMap

/-- `S_a = ι⁻¹ ∘ (id × A_a) ∘ ι`, the angular differential acting on the angular coordinates. -/
def angularShear (a : TauCeti.FinStrictUpper n → ℂ) : ParamSpace n →L[ℝ] ParamSpace n :=
  (paramEquiv n).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap (TauCeti.spectralAngularFDeriv a)) ∘L
      (paramEquiv n).toContinuousLinearMap

/-- Unitary conjugation `κ_W` as a real-linear map of `ℂ^{n×n}`. -/
def conjLinear (W : Matrix.unitaryGroup (Fin n) ℂ) : MatrixSpace n →ₗ[ℝ] MatrixSpace n where
  toFun := conjMap W
  map_add' M M' := by
    simp only [conjMap, toMatrix_add, Matrix.mul_add, Matrix.add_mul, ofMatrix_add]
  map_smul' c M := by
    simp only [conjMap, toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, ofMatrix_smul,
      RingHom.id_apply]

/-! ## The derivative in the moving frame -/

/-- The derivative `K(b)` of the relative frame `c ↦ E(a)ᴴ E(c)` at `c = a` in the direction
`b`; it is skew-Hermitian and its strict upper entries are `A_a b`. -/
def relFrameDeriv (a b : TauCeti.FinStrictUpper n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fderiv ℝ (fun c => (TauCeti.relativeFrame a c : Matrix (Fin n) (Fin n) ℂ)) a b

/-- The commutator `K D - D K` with `D = diag(λ)` is `angularMatrix λ (A_a b)`. -/
theorem relFrameDeriv_commutator (a b : TauCeti.FinStrictUpper n → ℂ) (d : Fin n → ℂ) :
    relFrameDeriv a b * Matrix.diagonal d - Matrix.diagonal d * relFrameDeriv a b =
      angularMatrix d (TauCeti.spectralAngularFDeriv a b) := …

/-- The algebraic identity behind the moving frame:
`Φ_U(y) = κ_{U E(a)}(R(y) diag(λ_y) R(y)ᴴ)`, `R(y) = E(a)ᴴ E(a_y)`, `a = paramAngle x`. -/
theorem normalChart_eq_conjMap_relative (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x y : ParamSpace n) :
    normalChart U y = conjMap (U * TauCeti.expStrictUpper (paramAngle x))
      (ofMatrix (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℂ)
        (TauCeti.relativeFrame (paramAngle x) (paramAngle y)) (Matrix.diagonal (paramEig y)))) := …

/-- The derivative of `y ↦ R(y) diag(λ_y) R(y)ᴴ` at `x` (where `R(x) = 1`) is `L_λ ∘ S_a`
(`HasFDerivAt.unitary_conj_of_eq_one` and `CS.relFrameDeriv_commutator`). -/
theorem hasFDerivAt_relative (x : ParamSpace n) :
    HasFDerivAt (fun y : ParamSpace n => ofMatrix (Unitary.conjStarAlgAut ℝ
        (Matrix (Fin n) (Fin n) ℂ) (TauCeti.relativeFrame (paramAngle x) (paramAngle y))
          (Matrix.diagonal (paramEig y))))
      (LinearMap.toContinuousLinearMap (gapLinear (paramEig x)) ∘L angularShear (paramAngle x))
      x := …

/-- **The differential of the normal chart**: `DΦ_U(x) = κ_W ∘ L_λ ∘ S_a`, `W = U E(a)`. -/
theorem hasFDerivAt_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    HasFDerivAt (normalChart U)
      (LinearMap.toContinuousLinearMap
          ((conjLinear (U * TauCeti.expStrictUpper (paramAngle x))).comp
            (gapLinear (paramEig x))) ∘L angularShear (paramAngle x)) x := …

/-! ## The normal Jacobian -/

/-- The real inner product of the parameter space in coordinates. -/
theorem real_inner_paramSpace (v w : ParamSpace n) :
    inner ℝ v w = ∑ i, (star (paramEig v i) * paramEig w i).re +
      ∑ ij, (star (paramAngle v ij) * paramAngle w ij).re := …

/-- The Frobenius pairing of two angular matrices:
`Re ∑_{k,l} conj(A_kl) B_kl = ∑_{i<j} 2|λ_j - λ_i|² Re(conj ξ_ij η_ij)`. -/
theorem sum_re_star_angularMatrix_mul (d : Fin n → ℂ) (ξ η : TauCeti.FinStrictUpper n → ℂ) :
    ∑ k, ∑ l, (star (angularMatrix d ξ k l) * angularMatrix d η k l).re =
      ∑ ij : TauCeti.FinStrictUpper n,
        2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2 * (star (ξ ij) * η ij).re := …

/-- The Frobenius pairing of a diagonal and an angular matrix vanishes (disjoint supports). -/
theorem sum_re_star_diagonal_mul_angularMatrix (μ : Fin n → ℂ) (d : Fin n → ℂ)
    (η : TauCeti.FinStrictUpper n → ℂ) :
    ∑ k, ∑ l, (star (Matrix.diagonal μ k l) * angularMatrix d η k l).re = 0 := …

/-- The Frobenius pairing of an angular and a diagonal matrix vanishes (disjoint supports). -/
theorem sum_re_star_angularMatrix_mul_diagonal (d : Fin n → ℂ) (ξ : TauCeti.FinStrictUpper n → ℂ)
    (μ : Fin n → ℂ) :
    ∑ k, ∑ l, (star (angularMatrix d ξ k l) * Matrix.diagonal μ k l).re = 0 := …

/-- `⟪L_λ v, L_λ w⟫ = ⟪(gapGram λ) v, w⟫`. -/
theorem inner_gapLinear (d : Fin n → ℂ) (v w : ParamSpace n) :
    inner ℝ (gapLinear d v) (gapLinear d w) = inner ℝ (gapGram d v) w := …

/-- `L_λ† L_λ = gapGram λ`. -/
theorem adjoint_comp_gapLinear (d : Fin n → ℂ) :
    (LinearMap.adjoint (gapLinear d)) ∘ₗ gapLinear d =
      (gapGram d : ParamSpace n →ₗ[ℝ] ParamSpace n) := …

/-- `det (gapGram λ) = ∏_{i<j} (2|λ_j - λ_i|²)²`. -/
theorem det_gapGram (d : Fin n → ℂ) :
    (gapGram d).det = ∏ ij : TauCeti.FinStrictUpper n, (2 * ‖d ij.val.2 - d ij.val.1‖ ^ 2) ^ 2 := …

/-- `normDet L_λ = 2^{n(n-1)/2} ∏_{i<j} |λ_j - λ_i|²`. -/
theorem normDet_gapLinear (d : Fin n → ℂ) :
    (gapLinear d).normDet =
      2 ^ n.choose 2 * ∏ ij : TauCeti.FinStrictUpper n, ‖d ij.val.2 - d ij.val.1‖ ^ 2 := …

/-- `|det S_a| = |det A_a|`. -/
theorem det_angularShear (a : TauCeti.FinStrictUpper n → ℂ) :
    (angularShear a).det = (TauCeti.spectralAngularFDeriv a).det := …

/-- Unitary conjugation preserves the norm. -/
theorem norm_conjLinear (W : Matrix.unitaryGroup (Fin n) ℂ) (M : MatrixSpace n) :
    ‖conjLinear W M‖ = ‖M‖ := …

/-- Composing with the isometry `κ_W` does not change `normDet`. -/
theorem normDet_conjLinear_comp (W : Matrix.unitaryGroup (Fin n) ℂ)
    (L : ParamSpace n →ₗ[ℝ] MatrixSpace n) :
    ((conjLinear W).comp L).normDet = L.normDet := …

/-- A product over the strictly increasing pairs is a product over `i` and `j ∈ Ioi i`. -/
theorem prod_finStrictUpper_eq_prod_Ioi {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    ∏ ij : TauCeti.FinStrictUpper n, f ij.val.1 ij.val.2 =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := …

/-- **(i) The Jacobian of the normal chart**:
`normDet DΦ_U(x) = 2^{n(n-1)/2} ∏_{i<j} |λ_j - λ_i|² |det A_a|`. -/
theorem normDet_fderiv_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (x : ParamSpace n) :
    (fderiv ℝ (normalChart U) x : ParamSpace n →ₗ[ℝ] MatrixSpace n).normDet =
      2 ^ n.choose 2 * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
        |(TauCeti.spectralAngularFDeriv (paramAngle x)).det| := …

/-- The differential of the chart is injective at a point with distinct eigenvalues and
invertible angular differential. -/
theorem injective_fderiv_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) {x : ParamSpace n}
    (hx : Function.Injective (paramEig x))
    (ha : (TauCeti.spectralAngularFDeriv (paramAngle x)).det ≠ 0) :
    Function.Injective (fderiv ℝ (normalChart U) x) := …
```

### `CountingStatistics/MatrixModel/Cover.lean`

```lean
/-! ## Invariance under unitary conjugation (F1) -/

theorem measurable_conjMap_prod :
    Measurable fun p : MatrixSpace n × Matrix.unitaryGroup (Fin n) ℂ => conjMap p.2 p.1 := …

/-- **F1.** Unitary conjugation preserves `dM`. -/
theorem measurePreserving_conjMap (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (conjMap U) (normalMatrixVolume n) (normalMatrixVolume n) := …

/-! ## Null sets of the parameter space -/

/-- The tuples with a repeated entry are Lebesgue-null in `ℂⁿ`. -/
theorem volume_setOf_not_injective :
    volume {z : Fin n → ℂ | ¬ Function.Injective z} = 0 := …

/-- The parameters with a repeated eigenvalue are null in the parameter space. -/
theorem volume_setOf_not_injective_paramEig :
    volume {x : ParamSpace n | ¬ Function.Injective (paramEig x)} = 0 := …

/-! ## Lipschitz images (iv) -/

/-- The chart is Lipschitz on every closed ball of the parameter space. -/
theorem exists_lipschitzOnWith_normalChart (U : Matrix.unitaryGroup (Fin n) ℂ) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (normalChart U) (closedBall (0 : ParamSpace n) R) := …

/-- The chart maps Lebesgue-null sets to `μHE[n² + n]`-null sets. -/
theorem euclideanHausdorffMeasure_normalChart_image_eq_zero (U : Matrix.unitaryGroup (Fin n) ℂ)
    {s : Set (ParamSpace n)} (hs : volume s = 0) :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (normalChart U '' s) = 0 := …

/-- The chart maps closed balls to sets of finite `μHE[n² + n]`-measure. -/
theorem euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top
    (U : Matrix.unitaryGroup (Fin n) ℂ) (R : ℝ) :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (normalChart U '' closedBall 0 R) < ⊤ := …

/-! ## The singular normal matrices (iv) -/

/-- The normal matrices with a repeated eigenvalue. -/
def singularNormalMatrices (n : ℕ) : Set (MatrixSpace n) :=
  {M | M ∈ normalMatrices n ∧ ¬ (toMatrix M).charpoly.Separable}

theorem mem_singularNormalMatrices {M : MatrixSpace n} :
    M ∈ singularNormalMatrices n ↔
      M ∈ normalMatrices n ∧ ¬ (toMatrix M).charpoly.Separable := …

/-- Every singular normal matrix is the image under a chart of the cover of a parameter with a
repeated eigenvalue. -/
theorem singularNormalMatrices_subset {r : ℝ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : IsFramesCover n r F) :
    singularNormalMatrices n ⊆
      ⋃ W ∈ F, normalChart W '' {x | ¬ Function.Injective (paramEig x)} := …

/-- **(iv)** The normal matrices with a repeated eigenvalue are `μHE[n² + n]`-null. -/
theorem euclideanHausdorffMeasure_singularNormalMatrices :
    (μHE[n ^ 2 + n] : Measure (MatrixSpace n)) (singularNormalMatrices n) = 0 := …

/-- `dM`-almost every matrix has distinct eigenvalues. -/
theorem ae_separable_normalMatrixVolume :
    ∀ᵐ M ∂normalMatrixVolume n, (toMatrix M).charpoly.Separable := …

/-! ## σ-finiteness -/

/-- The normal matrices are covered by countably many chart images of closed balls. -/
theorem normalMatrices_subset_iUnion_closedBall {r : ℝ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : IsFramesCover n r F) :
    normalMatrices n ⊆ ⋃ W ∈ F, ⋃ R : ℕ, normalChart W '' closedBall 0 (R : ℝ) := …

/-- `dM` is σ-finite. -/
theorem sigmaFinite_normalMatrixVolume : SigmaFinite (normalMatrixVolume n) := …

instance : SigmaFinite (normalMatrixVolume n) := …

/-! ## Measurability of functions of the eigenvalues -/

/-- The image of the patch under a chart is Borel (Lusin–Souslin). -/
theorem measurableSet_normalChart_image {r : ℝ} (hr : IsGoodRadius n r)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : MeasurableSet (normalChart U '' patchSet n r) := …

/-- On the image of the patch, `M ↦ G(spec M)` is measurable: it is
`Function.extend (patchSet.restrict Φ_U) (G ∘ ms ∘ paramEig) 0`. -/
theorem measurable_indicator_roots_normalChart_image {r : ℝ} (hr : IsGoodRadius n r)
    (U : Matrix.unitaryGroup (Fin n) ℂ) {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    Measurable ((normalChart U '' patchSet n r).indicator
      fun M => G (toMatrix M).charpoly.roots) := …

/-- The separable normal matrices are covered by the chart images of the patch. -/
theorem separable_subset_iUnion_normalChart_image {r : ℝ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : IsFramesCover n r F) :
    {M | M ∈ normalMatrices n ∧ (toMatrix M).charpoly.Separable} ⊆
      ⋃ W ∈ F, normalChart W '' patchSet n r := …

/-- **Functions of the eigenvalue multiset are `dM`-a.e.-measurable.** -/
theorem aemeasurable_charpoly_roots {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    AEMeasurable (fun M => G (toMatrix M).charpoly.roots) (normalMatrixVolume n) := …
```

### `CountingStatistics/MatrixModel/Weyl.lean`

```lean
/-! ## The patch and its frames -/

/-- The patch `J = Φ_1(patchSet n r)` of normal matrices with distinct eigenvalues. -/
def patch (n : ℕ) (r : ℝ) : Set (MatrixSpace n) := normalChart 1 '' patchSet n r

theorem patch_subset_normalMatrices (n : ℕ) (r : ℝ) : patch n r ⊆ normalMatrices n := …

theorem measurableSet_patch {r : ℝ} (hr : IsGoodRadius n r) : MeasurableSet (patch n r) := …

/-- The frames `U` such that `U diag(λ) Uᴴ ∈ J` (for any distinct `λ`, C3). -/
def patchFrames (n : ℕ) (r : ℝ) : Set (Matrix.unitaryGroup (Fin n) ℂ) :=
  {U | ∃ a ∈ ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
    RowMonomial ((star (TauCeti.expStrictUpper a) * U : Matrix.unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)}

/-- **C3.** For distinct `λ`, `U diag(λ) Uᴴ ∈ J ⟺ U ∈ patchFrames n r`. -/
theorem conjMap_diagonal_mem_patch_iff {r : ℝ} {d : Fin n → ℂ}
    (hd : Function.Injective d) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    conjMap U (ofMatrix (Matrix.diagonal d)) ∈ patch n r ↔ U ∈ patchFrames n r := …

/-- `patchFrames n r` is Borel (preimage of `J` under `U ↦ U diag(0, 1, …, n-1) Uᴴ`). -/
theorem measurableSet_patchFrames {r : ℝ} (hr : IsGoodRadius n r) :
    MeasurableSet (patchFrames n r) := …

/-- **C4.** For `M ∈ N` with distinct eigenvalues the Haar mass of the frames conjugating `M` into
`J` is `q = haarProb(patchFrames n r)`. -/
theorem haarProb_setOf_conjMap_mem_patch {r : ℝ} {M : MatrixSpace n}
    (hM : M ∈ normalMatrices n) (hsep : (toMatrix M).charpoly.Separable) :
    TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) {U | conjMap U M ∈ patch n r} =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) := …

/-- **C5.** `q > 0`: `patchFrames n r` contains the open neighbourhood `O` of `1`. -/
theorem haarProb_patchFrames_pos {r : ℝ} (hr : IsGoodRadius n r) :
    0 < TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) := …

/-! ## The patch integral by Haar averaging -/

/-- **(ii), Haar side.** `∫_J G(spec M) dM = q ∫ G(spec M) dM`. -/
theorem setLIntegral_patch_eq_haar {r : ℝ} (hr : IsGoodRadius n r) {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    ∫⁻ M in patch n r, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
      TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) (patchFrames n r) *
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n := …

/-! ## The patch integral by the area formula -/

/-- **(ii), area side.** The area formula on the patch, with the Jacobian of
`CS.normDet_fderiv_normalChart`. -/
theorem setLIntegral_patch_eq_area {r : ℝ} (hr : IsGoodRadius n r)
    (g : MatrixSpace n → ℝ≥0∞) :
    ∫⁻ M in patch n r, g M ∂normalMatrixVolume n =
      ∫⁻ x in patchSet n r,
        ENNReal.ofReal (2 ^ n.choose 2 *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
              |(TauCeti.spectralAngularFDeriv (paramAngle x)).det|) * g (normalChart 1 x) := …

/-- The coordinate equivalence maps the volume of the parameter space to a positive finite
multiple of the product of the volumes of `ℂⁿ` and of the angles. -/
theorem exists_map_paramEquiv_volume (n : ℕ) :
    ∃ c₀ : ℝ≥0∞, c₀ ∈ Ioo 0 ⊤ ∧ (volume : Measure (ParamSpace n)).map (paramEquiv n) =
      c₀ • (volume : Measure (Fin n → ℂ)).prod
        (volume : Measure (TauCeti.FinStrictUpper n → ℂ)) := …

/-- `k = ∫_B |det A_a| da ∈ (0, ∞)`. -/
theorem lintegral_angularJacobian_mem_Ioo {r : ℝ} (hr : IsGoodRadius n r) :
    ∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
      ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det| ∈ Ioo 0 ⊤ := …

/-- The integral over the patch of the parameter space factorises (Tonelli), and the
non-injective `λ` are null. -/
theorem lintegral_patchSet_eq {r : ℝ} {c₀ : ℝ≥0∞}
    (hc₀ : (volume : Measure (ParamSpace n)).map (paramEquiv n) =
      c₀ • (volume : Measure (Fin n → ℂ)).prod (volume : Measure (TauCeti.FinStrictUpper n → ℂ)))
    {h : (Fin n → ℂ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in patchSet n r,
        ENNReal.ofReal (2 ^ n.choose 2 *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖paramEig x j - paramEig x i‖ ^ 2) *
              |(TauCeti.spectralAngularFDeriv (paramAngle x)).det|) * h (paramEig x) =
      c₀ * 2 ^ n.choose 2 * (∫⁻ a in ball (0 : TauCeti.FinStrictUpper n → ℂ) r,
          ENNReal.ofReal |(TauCeti.spectralAngularFDeriv a).det|) *
        ∫⁻ z, ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2) * h z := …

/-- `volume = π^n dA^{⊗n}` on `ℂⁿ`. -/
theorem volume_pi_eq_smul_pi_dA (n : ℕ) :
    (volume : Measure (Fin n → ℂ)) = ENNReal.ofReal π ^ n • Measure.pi fun _ : Fin n => dA := …

/-- **(ii), area side, assembled.** There is `κ ∈ (0, ∞)` such that
`∫_J G(spec M) dM = κ ∫ G({z_i}) ∏_{i<j} |z_j - z_i|² dA^{⊗n}(z)` for all `G`. -/
theorem exists_setLIntegral_patch_eq {r : ℝ} (hr : IsGoodRadius n r) :
    ∃ κ : ℝ≥0∞, κ ∈ Ioo 0 ⊤ ∧ ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M in patch n r, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          κ * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA) := …
```

### `CountingStatistics/MatrixModel/Normalization.lean`

```lean
/-! ## The joint density in multiset form (H1) -/

/-- `∑_{λ ∈ {z_i}} Q(λ) = ∑_i Q(z_i)`. -/
theorem sum_map_multiset (Q : ℂ → ℝ) (z : Fin n → ℂ) :
    ((Multiset.map z Finset.univ.val).map Q).sum = ∑ i, Q (z i) := …

/-- `ofReal (jointDensity Q n z) = ofReal (e^{-n ∑_i Q(z_i)}) ∏_{i<j} ‖z_j - z_i‖ₑ²`, with the sum
written over the multiset `{z_i}`. -/
theorem ofReal_jointDensity_eq (Q : ℂ → ℝ) (n : ℕ) (z : Fin n → ℂ) :
    ENNReal.ofReal (jointDensity Q n z) =
      ENNReal.ofReal (Real.exp (-(n * ((Multiset.map z Finset.univ.val).map Q).sum))) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 := …

/-- The joint density (3) is measurable for measurable `Q`. -/
theorem measurable_jointDensity {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) :
    Measurable (jointDensity Q n) := …

/-- The weight `z ↦ e^{-n ∑ Q(z_i)}`, as a function of the multiset, has a measurable pullback. -/
theorem measurable_exp_traceQ_multiset {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) :
    Measurable fun z : Fin n → ℂ =>
      ENNReal.ofReal (Real.exp (-(n * ((Multiset.map z Finset.univ.val).map Q).sum))) := …

/-- **H1.** `𝒵_n = c Z_n` for the constant `c` of the Weyl formula. -/
theorem matrixModelZ_eq_mul {Q : ℂ → ℝ} (hQ : Measurable Q) {c : ℝ≥0∞}
    (hW : ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          c * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA)) :
    matrixModelZ Q n = c * ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) := …

/-! ## Positivity (H3) -/

/-- The joint density is positive at tuples with distinct entries. -/
theorem jointDensity_pos {Q : ℂ → ℝ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    0 < jointDensity Q n z := …

/-- **H3.** `Z_n > 0` for every measurable real `Q`. -/
theorem lintegral_jointDensity_pos {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) :
    0 < ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ : Fin n => dA) := …

/-! ## Finiteness under the growth condition (H4) -/

/-- `|w - z|² ≤ 2 (1 + |z|²)(1 + |w|²)`. -/
theorem norm_sub_sq_le (z w : ℂ) : ‖w - z‖ ^ 2 ≤ 2 * ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := …

/-- The Vandermonde bound `∏_{i<j} |z_j - z_i|² ≤ 2^{n(n-1)/2} ∏_i (1 + |z_i|²)^{n-1}`. -/
theorem prod_norm_sub_sq_le (z : Fin n → ℂ) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2 ≤
      2 ^ n.choose 2 * ∏ i, (1 + ‖z i‖ ^ 2) ^ (n - 1) := …

/-- Outside a large disc the weight decays like `(1 + |z|)^{-(2 + 2nη)}`. -/
theorem mul_weight_le_of_growth {Q : ℂ → ℝ} {η R : ℝ} (hη : 0 < η)
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) (hn : 1 ≤ n) {z : ℂ}
    (hz : max R 1 ≤ ‖z‖) :
    (1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z ≤
      2 ^ (n - 1) * 2 ^ (2 + 2 * n * η) * (1 + ‖z‖) ^ (-(2 + 2 * n * η)) := …

/-- The one-variable integral `∫ (1 + |z|²)^{n-1} e^{-nQ(z)} dA(z)` is finite. -/
theorem lintegral_mul_weight_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (hn : 1 ≤ n) :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (n - 1) * weight Q n z) ∂dA < ⊤ := …

/-- **H4.** `Z_n < ∞` under continuity and the growth condition (2). -/
theorem lintegral_jointDensity_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ : Fin n => dA) < ⊤ := …

/-! ## Counting statistics and enumerations -/

open Classical in
/-- The number of entries of `z` in `A` is the linear statistic of `𝟙_A`. -/
theorem card_filter_map_eq_linearStatistic (A : Set ℂ) (z : Fin n → ℂ) :
    ((((Multiset.map z Finset.univ.val).filter (· ∈ A)).card : ℕ) : ℝ) =
      linearStatistic (A.indicator fun _ => 1) z := …

/-- The linear statistic of an indicator is measurable. -/
theorem measurable_linearStatistic_indicator {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable (linearStatistic (n := n) (A.indicator fun _ => (1 : ℝ))) := …

/-- The linear statistic of an indicator is nonnegative. -/
theorem linearStatistic_indicator_nonneg (A : Set ℂ) (z : Fin n → ℂ) :
    0 ≤ linearStatistic (A.indicator fun _ => (1 : ℝ)) z := …

/-- Two tuples with the same multiset of entries differ by a permutation. -/
theorem exists_perm_of_map_eq {z z' : Fin n → ℂ}
    (h : Multiset.map z Finset.univ.val = Multiset.map z' Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := …

/-- The eigenvalues of a matrix can be enumerated: there is `e` with
`{e(M)_1, …, e(M)_n} = spec M` (with multiplicity) for every `M`. -/
theorem exists_eigenvalue_enumeration (n : ℕ) :
    ∃ e : MatrixSpace n → Fin n → ℂ,
      ∀ M, Multiset.map (e M) Finset.univ.val = (toMatrix M).charpoly.roots := …
```

### `CountingStatistics/MatrixModel.lean`

```lean
/-! The definitions (`CS.MatrixSpace`, …, `CS.eigenvalueCount`) are in
`CountingStatistics/MatrixModel/Basic.lean`. -/

/-! ## Main statements -/

/-- **The singular normal matrices are null.**  The normal matrices with a repeated eigenvalue
(non-separable characteristic polynomial) are `μHE[n² + n]`-null, so `dM` is the
`(n² + n)`-dimensional Hausdorff measure of the manifold of normal matrices with distinct
eigenvalues, i.e. its Riemannian volume for the metric induced by `ℂ^{n²}`
(`blueprint/M17_MatrixModel.md` §2, step (iv)). -/
theorem normalMatrixVolume_eq_restrict_separable (n : ℕ) :
    normalMatrixVolume n = (μHE[n ^ 2 + n] : Measure (MatrixSpace n)).restrict
      {M | M ∈ normalMatrices n ∧ (toMatrix M).charpoly.Separable} := …

/-- **Weyl integration formula for normal matrices.**  There is a constant `c_n ∈ (0, ∞)` such
that for every function `G` of the multiset of eigenvalues that is measurable on `ℂⁿ / S_n`
(i.e. `z ↦ G({z_1, …, z_n})` is measurable),

  `∫_N G(spec M) dM = c_n ∫_{ℂⁿ} G({z_1, …, z_n}) ∏_{i<j} |z_i - z_j|² dA(z_1) ⋯ dA(z_n)`.

This is the computation behind "the eigenvalues are distributed as (3)" (paper, p. 2, quoting
Chau–Zaboronsky [20]). -/
theorem exists_lintegral_normalMatrixVolume_eq (n : ℕ) :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          c * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA) := …

/-- **The eigenvalues of the random normal matrix model (1) are distributed as (3)** (paper,
p. 2).  For every function `G` of the multiset of eigenvalues that is measurable on `ℂⁿ / S_n`,
the expectation of `G(spec M)` under `𝒫_n` equals that of `G({z_1, …, z_n})` under
`eigenvalueLaw Q n`.  Equivalently, for every measurable `F : ℂⁿ → [0, ∞]` invariant under
permutations of the coordinates, `𝔼_{𝒫_n} F(λ(M)) = ∫ F d(eigenvalueLaw Q n)` for any
enumeration `λ(M)` of the eigenvalues (take `G({z_i}) = F(z)`).  No growth condition is needed:
if `𝒵_n = ∞` both measures are zero. -/
theorem lintegral_charpoly_roots_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    (G : Multiset ℂ → ℝ≥0∞)
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    ∫⁻ M, G (toMatrix M).charpoly.roots ∂matrixModel Q n =
      ∫⁻ z, G (Multiset.map z Finset.univ.val) ∂eigenvalueLaw Q n := …

/-- The normalising constant of (1) is positive. -/
theorem matrixModelZ_pos {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) : 0 < matrixModelZ Q n := …

/-- Under the growth condition (2), `liminf Q(z) / log |z|² > 1` (paper, p. 2), the normalising
constant of (1) is finite. -/
theorem matrixModelZ_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : matrixModelZ Q n < ⊤ := …

/-- Under the growth condition (2), (1) is a probability measure. -/
theorem isProbabilityMeasure_matrixModel {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsProbabilityMeasure (matrixModel Q n) := …

/-- Integrals of functions of the eigenvalue count under (1) are integrals of the same functions
of the linear statistic `𝔛_n(𝟙_A)` under (3). -/
theorem lintegral_comp_eigenvalueCount_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ M, φ (eigenvalueCount A (toMatrix M)) ∂matrixModel Q n =
      ∫⁻ z, φ (linearStatistic (A.indicator fun _ => 1) z) ∂eigenvalueLaw Q n := …

/-- The eigenvalue count is a.e.-measurable for (1). -/
theorem aemeasurable_eigenvalueCount_matrixModel (Q : ℂ → ℝ) (n : ℕ) {A : Set ℂ}
    (hA : MeasurableSet A) :
    AEMeasurable (fun M => (eigenvalueCount A (toMatrix M) : ℝ)) (matrixModel Q n) := …

/-- The mean eigenvalue count under (1) is the mean of `𝔛_n(𝟙_A)` under (3). -/
theorem integral_eigenvalueCount_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    ∫ M, (eigenvalueCount A (toMatrix M) : ℝ) ∂matrixModel Q n =
      ∫ z, linearStatistic (A.indicator fun _ => 1) z ∂eigenvalueLaw Q n := …

/-- **The number variance is the variance of the eigenvalue count of the matrix model.**
`numberVariance Q n A`, defined from the eigenvalue law (3), is the variance of the number
`N_A^{(n)}` of eigenvalues in `A` of a random normal matrix with law (1) (paper, p. 4: "the
variance of `N_A^{(n)}` is called the number variance"). -/
theorem numberVariance_eq_evariance_eigenvalueCount {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    numberVariance Q n A =
      ProbabilityTheory.evariance (fun M => (eigenvalueCount A (toMatrix M) : ℝ))
        (matrixModel Q n) := …

/-- **The permutation-invariant form of the main theorem.**  For every measurable
`F : ℂⁿ → [0, ∞]` invariant under permutations of the coordinates and every enumeration `e` of the
eigenvalues (with multiplicity; one exists, `CS.exists_eigenvalue_enumeration`),
`𝔼_{𝒫_n} F(e(M)) = ∫ F d(eigenvalueLaw Q n)`. -/
theorem lintegral_comp_enumeration_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {F : (Fin n → ℂ) → ℝ≥0∞} (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), F (z ∘ σ) = F z)
    {e : MatrixSpace n → Fin n → ℂ}
    (he : ∀ M, Multiset.map (e M) Finset.univ.val = (toMatrix M).charpoly.roots) :
    ∫⁻ M, F (e M) ∂matrixModel Q n = ∫⁻ z, F z ∂eigenvalueLaw Q n := …
```

---

## 7. NOTEBOOK candidates

- **NB-1 (p. 2, clarification).** "the manifold of normal matrices": the set of normal matrices
  is not a manifold; it is a real-algebraic cone, singular at the matrices with a repeated
  eigenvalue (e.g. at `0`: a tangent space at the vertex of a cone contains the cone, but the
  normal matrices contain the Hermitian and the anti-Hermitian matrices, which span `ℂ^{n²}`,
  while the regular part has dimension `n² + n < 2n²` for `n ≥ 2`). Correction: "the manifold of
  normal matrices with distinct eigenvalues (an embedded submanifold of `ℂ^{n²}` of real dimension
  `n² + n` whose complement in the normal matrices is null)", or equivalently `dM = ℋ^{n²+n}`
  restricted to the normal matrices. Justification: §4.6 (slice chart), §4.7 (nullity).
- **NB-2 (p. 2, minor).** "(2) … assures us that `𝒵_n` exists": `𝒵_n < ∞` uses, besides (2), a
  lower bound of `Q` on compact sets (here from continuity; the paper assumes `C²`). (2) alone
  allows `Q` unbounded below near a point, with `𝒵_n = ∞`. Positivity `𝒵_n > 0` holds for every
  measurable real `Q`.
- **NB-3 (p. 2, remark).** The passage (1) ⇒ (3) is quoted from [20] (Chau–Zaboronsky); the
  derivation of §4 (Weyl integration formula for normal matrices,
  `normDet = 2^{n(n-1)/2} ∏|λ_i - λ_j|² j(a)`) is formalized here.

## 8. Requests

- **R1 (coordinator).** When the `sorry`s are filled: import `CountingStatistics.MatrixModel` in
  `CountingStatistics.lean` and `Main.lean`; add the statements of §1.2 to README §4 and a row
  "Matrix model (1) ⇒ eigenvalue law (3)" to README §1.
- **R2 (done).** The Tau Ceti modules listed under *Depends on* are built.
- **R3 (settled).** `Continuous Q` + growth for `matrixModelZ_lt_top`,
  `isProbabilityMeasure_matrixModel` (as `BulkPotential` provides).

## 9. Implementation notes

All 54 `sorry`s are proved (53 plus the deleted helper). The pinned statements of `MatrixModel.lean`
are unchanged; `#print axioms CS.lintegral_charpoly_roots_matrixModel` gives
`[propext, Classical.choice, Quot.sound]`.

- **F1** (`aemeasurable_charpoly_roots`, `sigmaFinite_normalMatrixVolume`): the index set is the
  Finset of frames `F`; used `Measurable.biSup (F : Set _) F.countable_toSet` and
  `Set.Countable.biUnion F.countable_toSet`, as in rv12.
- **F2**: the σ-finiteness proof bounds `μHE` of the chart images with
  `euclideanHausdorffMeasure_normalChart_image_closedBall_lt_top`.
- **F3**: `measurableSet_patchFrames` deleted (no proof used it).
- **F4**: the 8 statement-level definitions are in `MatrixModel/Defs.lean`, importing only
  `CountingStatistics.Defs`. A scratch test pasted its body (plus `open scoped Matrix`) before
  `end CS` of `Defs.lean` and compiled.
- **F5**: docstrings corrected. **F6**: `ofMatrixCLM` (with `coe_ofMatrixCLM`) added to `Chart.lean`
  and used in `contDiff_ofMatrix` and `hasFDerivAt_relative`.
- `Chart.lean`: `exists_ball_diag_ne_zero` and `hasFDerivAt_relative` sit in a `section` with the
  `L2Operator` local instances. New helper `star_mul_conj_eq` (`(Bᴴ A) diag d (Bᴴ A)ᴴ = diag μ`),
  also used in `Weyl.lean` (C3).
- Instance trap (`injOn_refDiag_of_injOn`): applying Tau Ceti's `coe_spectralMatrix` through
  `h ⟨_, _⟩ ⟨_, _⟩ h'` with anonymous constructors and no expected type times out; state the two
  memberships first (`have h1 : (refDiag n, a) ∈ _ := ⟨mem_singleton _, ha⟩`).
- `Jacobian.lean`: `hasFDerivAt_relative` follows Tau Ceti's private
  `hasFDerivAt_spectralCoordinates_relative`. New helpers: `toMatrix_gapLinear`, `paramEig_symm`,
  `paramAngle_symm`, `paramEig_gapGram`, `paramAngle_gapGram`, `paramEig_angularShear`,
  `paramAngle_angularShear`, `re_star_mul_add_re_star_mul`, `sum_finStrictUpper_eq_sum_Ioi`
  (the additive twin of `prod_finStrictUpper_eq_prod_Ioi`, proved separately, no `to_additive`).
  `TFAE.out 1 5` is used as in Tau Ceti (1-based).
- `Cover.lean`: new helpers `volume_ker_eq_zero`, `euclideanHausdorffMeasure_paramSpace`.
- `Weyl.lean`: `lintegral_patchSet_eq` needs no null-set step: the Vandermonde weight vanishes
  where the eigenvalues repeat (`prod_norm_sub_sq_eq_zero`), so the integral over the patch equals
  that over the whole angular slab (`setLIntegral_patchSet_eq_angle`); transport by
  `setLIntegral_preimage_paramAngle`. `IsAddHaarMeasure (volume.prod volume)` is not found by
  `inferInstance` and is supplied by `Measure.prod.instIsAddHaarMeasure`.
- `Normalization.lean`: new helper `exists_bound_mul_weight` (global bound of the one-variable
  weight).
- Tooling: `scripts/lbuild` waits on slot 1 only once all slots were busy; if another process
  holds slot 1 for a long time, kill and relaunch it.
- No mistake found in the paper or the blueprint statements; NB-3 (see rv12) can be entered.
