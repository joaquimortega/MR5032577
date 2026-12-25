# Blueprint: *Universality for fluctuations of counting statistics of random normal matrices*

J. Marzo, L. Molag, J. Ortega-Cerdà, J. London Math. Soc. (2) **113** (2026), e70462, 35 pp.
(MR5032577, DOI 10.1112/jlms.70462).

This file is the design of the formalization. It is **binding** for blueprint authors, referees
and implementers: scope, conventions, module plan, pinned statements, and the proof route of
Section 5.

Sources: the printed PDF `literature/2026JLMS.pdf` (35 pages, "k of 35"; **authoritative**;
read it with the Read tool, `pages: "21-27"`, formulas must be read from the page images) and the
authors' TeX `literature/MarzoMolagOrtegaCerdaApril6.tex` (arXiv v5, close to the print; useful
for searching). Cite PDF pages as "p. k" and equations by their printed numbers (1)–(31).

## 1. What the paper claims and what is formalized

The paper studies the number variance `Var N_A^{(n)}` of the eigenvalues of random normal
matrices with potential `Q`. Its two theorems are:
- **Theorem 1.1** (bulk; for `A ⋐ S̊_Q` Borel):
  `lim Var N_A / √n = (1/(2π√π)) ∫_{∂_*A} √ΔQ dℋ¹`.
- **Theorem 1.2** (edge, microscopic dilations `A_n(δ)` of the droplet):
  `lim Var N_{A_n(δ)} / √n = f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dω`.

Theorem 1.1 is derived in Section 5 from Proposition 5.1, a norm representation result for
weighted BV functions. Its inputs are the kernel estimates (16), (17), (18), (21) of Section 2,
quoted from the literature, and the structure theorem of De Giorgi (24). Theorem 1.2 rests on
Lemmas 1.3, 1.4 (Section 4), which are derived from the Hedenmalm–Wennman expansion (25) of the
orthogonal polynomials and the estimates of Ameur–Cronvall.

| Paper | Status | Lean (namespace `CS`) |
|---|---|---|
| Correlation kernel (5), reproducing property (p. 10) | defined from an orthonormal polynomial system; reproducing property proved | `corrKernel`, `isReproducingFamily_corrKernel` |
| **Theorem 1.1, Prop 5.1, Cor 5.8 in the paper's own terms** | **proved**: orthonormal polynomials, obstacle function `Q̌` and bulk `S̊_Q` (interior of the droplet) all defined from `Q`; hypotheses: `Q` `C²` with (2), real analytic with `ΔQ > 0` on `S̊_Q`; no hypothesis on the kernels | `theorem11_droplet`, `theorem11_hausdorff_droplet`, `prop51_droplet`, `cor58_droplet`, `theorem11_droplet_ginibre` |
| Equilibrium measure `σ_Q`, droplet `S_Q = supp σ_Q` (pp. 3, 11) | **proved**: existence, uniqueness (also over the paper's compactly supported class), compact droplet; Ginibre: `σ = 𝟙_D dA`, `S_Q = D̄(0,1)`, `I_Q(σ) = 3/4`, `Q̌ + 2U_Q = 1` (N-43) | `eq_equilibriumMeasure_of_isMinOn`, `isCompact_droplet`, `droplet_ginibreQ` |
| Obstacle function `Q̌` and predroplet (p. 11) | **proved**: `Q̌` (supremum over all usc subharmonic `s ≤ Q` with `s ≤ log|z|² + O(1)`) is the greatest such function, also for the two-sided `O(1)`; `Q̌ ≤ Q`, `Q̌ ≤ log|z|² + C`, so it fills the `Qc` slot of `BulkPotential`; Ginibre: `Q̌ = ginibreQc`, predroplet `= D̄(0,1)` (N-41, N-42) | `isGreatest_obstacle`, `isGreatest_obstacle_twoSided`, `bulkPotential_obstacle`, `obstacle_ginibreQ` |
| Orthonormal polynomials `p_j` (p. 3) | existence and uniqueness **proved** (continuity + growth (2)); canonical system `orthoPolys`; `0 < Z_n < ∞`; the main theorems restated without the parameter `p` | `isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys`, `*_canonical` |
| Random normal matrix model (1) ⇒ eigenvalue law (3) (pp. 2–3) | **proved**: `dM = ℋ^{n²+n}` on the normal matrices (N-45); the eigenvalues of `𝒫_n` have the law (3); `0 < 𝒵_n < ∞`; `numberVariance` is the variance of the eigenvalue count of the matrix model | `lintegral_charpoly_roots_matrixModel`, `numberVariance_eq_evariance_eigenvalueCount` |
| Eigenvalue law (3), linear statistics (7), number variance | defined (`eigenvalueLaw`, `linearStatistic`, `numberVariance` = variance under (3)) | — |
| Variance formulas (8), (9) | proved (Vandermonde, Andreief identity) | `variance_linearStatistic`, `numberVariance_eq_kernelVariance` |
| First-order approximation (14)–(15) [Berman, AHM Thm 2.3], off-diagonal decay (17) [AHM Thm 2.12] | **proved** (`BulkKernel/`, M18) for `Qc = Q̌`, `U = S̊_Q`; hypothesis `KernelEstimates` in the versions for general `U`, `Qc` | `kernelEstimates_droplet` |
| (16) on compact sets, (21) | derived from (14)–(15); (21) as printed omits an `O(|z-w|)` relative error (N-12) | `norm_diag_sub_le`, `norm_sq_sub_modelKernel_le` |
| Weighted BV (Section 3) | defined in corrected form (N-02); approximation facts (22)–(23) proved in the form needed | `weightedVariation` |
| Structure theorem (24) (De Giorgi, Federer) | proved for `C¹` weights and sets of finite perimeter, from Tau Ceti | `weightedVariation_indicator_eq_lintegral` |
| Proposition 5.1 | proved, **corrected constant `1/(π√π)`** (N-01), for all `f ∈ L¹` with compact support in the bulk, including `[f]_BV = ∞` (N-04) | `prop51`; printed constant false: `prop51_printed_false`, `prop51_printed_false_ginibre` |
| Lemmas 5.2, 5.3 | proved (reduction to a Gaussian model energy) | `exists_pairEnergy_gaussEnergy` |
| Lemmas 5.4, 5.6, Corollary 5.5 | proved for the model energy, corrected constant | `tendsto_gaussEnergy_smooth`, `gaussEnergy_smooth_le` |
| Lemmas 5.7, 5.9 | proved (route of §5 below) | internal to `Bulk.lean` |
| Theorem 1.1 | proved from the kernel estimates, which are proved for `S̊_Q` (M18); weighted-perimeter form for every Borel `A ⋐ S̊_Q`, and the printed `ℋ¹(∂_*A)` form, both for every Borel `A ⋐ S̊_Q` (N-20; both sides `∞` for infinite perimeter) | `theorem11`, `theorem11_hausdorff` |
| Corollary 5.8 | proved, with the `O(1)` made explicit as `C([𝟙_A] + 1)` and `A ⊂ K ⋐ S̊_Q` (N-15) | `cor58` |
| Ginibre ensemble `Q = |z|²` | the hypotheses (14), (15), (17) are **proved** (non-vacuity); Theorem 1.1 unconditional for Ginibre | `ginibre_kernelEstimates`, `theorem11_ginibre` |
| The closed form of the Gaussian integral (unnumbered display, p. 17) | corrected form proved; printed form false | `integral_exp_quadratic_eq_erfc`, `integral_exp_quadratic_eq_erfc_printed_false` |
| Lemma 4.2 | corrected (endpoint term, one-sided uniformity) proved; as printed (no endpoint term) false at `ξ = η = 0`; the uniformity "for ξ, η ∈ ℂ" false (N-09) | `lemma42`, `lemma42_printed_endpoint_false`, `lemma42_printed_false` |
| Lemma 1.3 | **false as printed** (sign; also additive error, N-05, N-17) — Ginibre counterexample | `lemma13_printed_false` |
| Lemma 1.4 | **false as printed** for `Re ξ ≪ 0` (N-07) — Ginibre counterexample; the integral of its proof computed, not `O(e^{-2x²})` | `lemma14_printed_false`, `lemma14_integral`, `lemma14_integral_not_isBigO` |
| Lemma 6.2 and (31) | proved (Plancherel from Tau Ceti) | `integral_exp_mul_norm_erfc_sq`, `lemma62` |
| `f(δ)`: `f(0) = 1/2`, `f(-∞) = 1`, `f(∞) = 0` (p. 7) | proved | `edgeProfile_zero`, `tendsto_edgeProfile_atBot`, `tendsto_edgeProfile_atTop` |
| Constant of the proof of Theorem 1.2 | proved | `edge_constant` |
| Integral in the proof of Lemma 6.3 | proved (exact value `2π cot(r/2)`) | `lemma63_integral` |
| Theorem 1.2 as printed | **false** (N-08): the scaling counterexample `Q_R = |z|²/R²` | `theorem12_printed_false` |
| Theorem 1.2 (corrected, arc length) for the dilated Ginibre ensembles `Q_R = |z|²/R²`, also uniformly for `δ` in compacts | scaffold (M13): proved from helpers (exact Poisson variance formula + normal approximation, not the paper's route) | `theorem12_ginibre`, `theorem12_ginibre_uniform` |
| **Theorem 1.2 (corrected) for general `Q`, with the hypotheses of the paper** | **proved** (`Edge/`, M19, M20): no hypothesis on the kernel; `C²` boundary; uniformly for `δ` in compacts; the route does not use Lemmas 1.3, 1.4 (N-46) | `theorem12`, `theorem12_uniform`, `theorem12_tendstoUniformlyOn` |
| Theorem 1.2 (corrected) from the corrected Lemmas 1.3, 1.4, as in the paper; Lemma 4.1, Lemmas 1.3/1.4 (correct forms), Lemma 6.1, 6.3 | **proved** (`EdgeTheorem.lean`, M12e), conditional on the corrected Lemmas 1.3, 1.4, the near-edge localization and the droplet geometry (hypotheses in `Defs.lean`, satisfiable for Ginibre: rv9); Lemmas 6.1, 6.3, the tubular coordinates and the uniformity in `δ` proved; not formalized (hypotheses): they rest on the Hedenmalm–Wennman expansion, conformal maps and tubular coordinates; Theorem 1.2 is moreover misprinted (harmonic measure in place of arc length, N-08, numerical evidence) | — |

## 2. Conventions (binding)

1. **Namespace** `CS`; library `CountingStatistics`; files as in §3. Auxiliary files
   `CountingStatistics/<Module>/*.lean` when a file would exceed ~1000 lines.
2. **Measures.** `dA = π⁻¹ • volume` (`CS.dA`) for the kernel integrals, as in the paper; the
   `L¹` norm and `[f]_BV` use `volume` (`dx dy`), as in Section 5 (p. 21). Integrals of
   nonnegative quantities are `ℝ≥0∞` lintegrals (`∫⁻`, `‖·‖ₑ`, `ENNReal.ofReal`).
3. **Laplacian.** `CS.qLap Q = Δ Q / 4` is the paper's quarter Laplacian; Mathlib's `Δ` is the
   standard one. `qLap ginibreQ = 1`.
4. **Gradient, divergence.** `|∇g(z)| = ‖fderiv ℝ g z‖` for `g : ℂ → ℝ`; vector fields are
   `ψ : ℂ → ℂ`, `CS.divergence ψ`.
5. **Weighted variation** `CS.weightedVariation ω f` (corrected definition, N-02): sup over
   `ψ ∈ C_c^∞`, `‖ψ‖ ≤ ω`, of `ofReal (∫ f div ψ)`. The weight of the paper is
   `ω = fun z => √(qLap Q z)` (only its values near the support of `f` matter).
6. **Kernels.** An abstract kernel family is `K : ℕ → ℂ → ℂ → ℂ`, with
   `IsReproducingFamily K` (measurable, `|K(z,w)| = |K(w,z)|`, `∫|K(z,w)|² dA(z) = |K(w,w)|`)
   and `KernelEstimates Q Qc U K` ((14)–(15) with a polarization `Q₂` of `Q`, and (17)). `U` stands for `S̊_Q`, `Qc` for the
   obstacle function `Q̌`; `BulkPotential Q Qc U` collects the hypotheses of Theorem 1.1 on `Q`.
   The theorems hold for every `U` and `Qc` satisfying the hypotheses (a generalisation).
7. **`A ⋐ S̊_Q`** is expressed by a compact `L` with `L ⊆ U` and `A ⊆ L` (resp.
   `Function.support f ⊆ L`).
8. **Limits** are `Tendsto … atTop (𝓝 …)` in `ℝ≥0∞`, with the normalisation
   `(ENNReal.ofReal √n)⁻¹ * …`.
9. **Toolchain and libraries.** Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, and Tau Ceti
   (`github.com/TauCetiProject/TauCeti`, commit `b1f62893`, Apache-2.0) as a Lake dependency:
   the toolchain of Tau Ceti's `main` (Tau Ceti does not yet build on `v4.37.0`). Tau Ceti may be
   used anywhere (search it like Mathlib: `.lake/packages/TauCeti/TauCeti`); `Perimeter.lean` uses
   its bounded variation library.
10. **Files.** `Defs.lean` is a `module` importing only Mathlib (it is copied into
   `CSChallenge.lean`). All other files are plain files with the copyright header of `Defs.lean`
   and a module docstring. Lines ≤ 100 characters. No `sorry`, `axiom`, `admit`,
   `native_decide`, `set_option` in finished files; linter warnings are fixed in the code, never
   suppressed. Build with `scripts/lbuild <target>` (memory cap, at most 4 builds at once).
11. **Statements are pinned** in §4. Only the coordinator changes a pinned statement, when it
    is found false or has an unused hypothesis (NOTEBOOK, implementation log). After the review
    the statements are tagged `scaffold-reviewed`; `scripts/check_statements.py` compares a tree
    with that tag.
12. `GaussEnergy.lean` (written by the coordinator) defines the model kernel
    `modelKernel a n w z = n² a(w)² e^{-n a(w)|z-w|²}` and the energies `gaussEnergy`,
    `gaussEnergy3`, the interface between M04, M05 and M06.

## 3. Modules

| Module | File(s) | Content | Depends on | Blueprint group |
|---|---|---|---|---|
| M00 | `Defs.lean`, `GaussEnergy.lean` | definitions (coordinator) | Mathlib | — |
| M00a | `Asymptotics.lean` | `log^k n / √n → 0` (shared by M04a, M10, M12e; quality pass) | Mathlib | — |
| M01 | `Kernel.lean` | `corrKernel` is a reproducing family; `kernelVariance ≤ ∫_A K(z,z) dA`; `pairEnergy (𝟙_A) = 2 kernelVariance` | M00 | G1 |
| M01b | `Determinantal.lean` (+ `Determinantal/*.lean`) | (8), (9): Vandermonde, Andreief, law (3) as a determinantal process | M01 | G8 |
| M02 | `BV.lean` (+ `BV/*.lean`) | weighted variation toolbox (§5.2) | M00 | G2 |
| M02b | `Perimeter.lean` | (24) from Tau Ceti (De Giorgi, Federer, weighted variation measure) | M00, Tau Ceti | G9 |
| M03 | `Gaussian.lean` | Gaussian moments `∫ |e·h| e^{-b|h|²} dA(h)`, truncated versions | M00 | G3 |
| M04a | `Polarization.lean` | (16), (21) derived from (14)–(15): Taylor expansion of the polarization | M00 | G7 |
| M04 | `Reduction.lean` | Lemmas 5.2, 5.3: pair energy ≈ Gaussian energy | M00, M01, M03, M04a | G4 |
| M05 | `Smooth.lean` | Lemmas 5.4, 5.6, Cor. 5.5 for the Gaussian energy | M00, M03 | G3 |
| M06 | `Bulk.lean` | mollification comparison (Lemma 5.9), lower/upper bounds (Lemma 5.7), Prop. 5.1, Thm 1.1, Cor. 5.8 | M01–M05, M01b, M04a | G2 |
| M07 | `Ginibre.lean` (+ `Ginibre/*.lean`) | Ginibre orthonormal system, kernel formula, kernel estimates, `BulkPotential` | M00, M01 | G1 |
| M07b | `GinibreBulk.lean` | `theorem11_ginibre`, `prop51_printed_false_ginibre` | M06, M07 | G2 |
| M08 | `Erfc.lean` | `erfc` toolbox, the closed form of p. 17, the integral of Lemma 1.4 | M00 | G5 |
| M09 | `EdgeIntegrals.lean` | (31), Lemma 6.2, `f(δ)`, the constant of Theorem 1.2 | M08 | G5 |
| M10 | `RiemannSum.lean` | trapezoid rule, Lemma 4.2 (corrected and printed) | M00 | G6 |
| M11 | `Printed.lean` | Lemmas 1.3, 1.4, Theorem 1.2 as printed are false (Ginibre, dilation), Lemma 6.3's integral | M07, M08, M09, M10 | G6 |
| M12 | `Main.lean` | imports every module with a main result | all | coordinator |
| M14 | `OrthoPolys.lean`, `Canonical.lean` | existence and uniqueness of the orthonormal polynomials, `0 < Z_n < ∞`, the main theorems without `p` | M01, M01b, M06, M07 | G12 |
| M12e | `EdgeTheorem.lean` (+ `EdgeTheorem/*.lean`) | corrected Theorem 1.2 for general `Q` (conditional), Lemmas 6.1, 6.3, tubular coordinates, uniformity in `δ` | M01, M01b, M08, M09, Tau Ceti | G10 |
| M15 | `Obstacle.lean` (+ `Obstacle/*.lean`) | subharmonic functions, the obstacle function `Q̌`, predroplet; Ginibre `Q̌ = ginibreQc` | M07, Tau Ceti | G13 |
| M16 | `Equilibrium.lean` (+ `Equilibrium/*.lean`) | weighted energy, equilibrium measure `σ_Q`, droplet `S_Q = supp σ_Q`; Ginibre | M07, Tau Ceti | G14 |
| Final | `Final.lean` | the main theorems with `orthoPolys`, `obstacle`, `interior (droplet Q)`; Ginibre instance | M14, M15, M16 | coordinator |
| M17 | `MatrixModel.lean` (+ `MatrixModel/*.lean`) | the matrix model (1) ⇒ the law (3): chart, Jacobian, area formula, Haar averaging | M01b, M14 (`Z_n < ∞`), Tau Ceti | G15 |
| M18 | `BulkKernel/*.lean` (+ `Foundations/*.lean`) | the kernel estimates (14)–(15), (17) in the bulk, `kernelEstimates_droplet`: Hörmander with polynomial solutions, local reproducing kernel, `L²` decay, subharmonic minorant of the obstacle problem | M04a, M14, M15, M16, Tau Ceti | rv18 |
| M19 | `Edge/*.lean` | Theorem 1.2 for general `Q`: microscopic limit of the kernel at `∂S_Q`, `L²` decay inside the droplet, Scheffé and dominated convergence | M12e, M14, M15, M16, M18, Tau Ceti | rv20, rv21, rv23 |
| M20 | `Edge/Chart/*.lean` | the exterior conformal map extends across a `C²` boundary; `theorem12` | M16, M19, Tau Ceti | rv22, rv23 |
| M13 | `GinibreEdge.lean` | corrected Theorem 1.2 for `Q_R = |z|²/R²` (exact Poisson variance + normal approximation) | M01, M01b, M07, M08, M11, Tau Ceti | G11 |

## 4. Pinned statements

All in `namespace CS`, with
`open MeasureTheory Metric Set Filter Polynomial Complex` and
`open scoped ENNReal NNReal Topology Real ComplexConjugate`. Every statement below has been
checked to elaborate against `Defs.lean` and `GaussEnergy.lean`. Each must appear **verbatim**
(name, binders, statement) in the file of its module, with a docstring citing the paper
(page, equation/lemma number) and, where relevant, the NOTEBOOK entry. Main results (for
comparator) are marked ★; the others are interfaces between modules.

```lean
/-! M01 `Kernel.lean` (and `Kernel/*.lean`) -/
-- ★
theorem isReproducingFamily_corrKernel {Q : ℂ → ℝ} (hQ : Continuous Q) {p : ℕ → ℕ → ℂ[X]}
    (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    IsReproducingFamily (fun n => corrKernel Q n (p n)) where
  measurable n

theorem pairEnergy_indicator_eq {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    pairEnergy (K n) (A.indicator fun _ => 1) = 2 * kernelVariance (K n) A

theorem kernelVariance_le_lintegral_diag {K : ℕ → ℂ → ℂ → ℂ} (hK : IsReproducingFamily K)
    (n : ℕ) (A : Set ℂ) :
    kernelVariance (K n) A ≤ ∫⁻ z in A, ‖K n z z‖ₑ ∂dA

/-! M01b `Determinantal.lean` (and `Determinantal/*.lean`) -/
-- ★
theorem variance_linearStatistic {Q : ℂ → ℝ} {n : ℕ} {p : ℕ → ℂ[X]}
    (hp : IsOrthonormalPolys Q n p) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) :
    ProbabilityTheory.variance (linearStatistic f) (eigenvalueLaw Q n) =
      1 / 2 * ∫ z, ∫ w, (f z - f w) ^ 2 * ‖corrKernel Q n p z w‖ ^ 2 ∂dA ∂dA

-- ★
theorem numberVariance_eq_kernelVariance {Q : ℂ → ℝ} {n : ℕ}
    {p : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p) {A : Set ℂ} (hA : MeasurableSet A) :
    numberVariance Q n A = kernelVariance (corrKernel Q n p) A

/-! M02 `BV.lean` (and `BV/*.lean`) -/
theorem weightedVariation_le_lintegral (ω : ℂ → ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    weightedVariation ω g ≤ ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z)

theorem lintegral_le_weightedVariation {ω : ℂ → ℝ} (hω : Continuous ω) (hω0 : ∀ z, 0 ≤ ω z)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal (ω z) ≤ weightedVariation ω g

/-! M02b `Perimeter.lean` (and `Perimeter/*.lean`) -/
-- ★
theorem weightedVariation_indicator_eq_lintegral {ω : ℂ → ℝ} (hω0 : ∀ z, 0 ≤ ω z) {V : Set ℂ}
    (hV : IsOpen V) (hω : ContDiffOn ℝ 1 ω V) (hωpos : ∀ z ∈ V, 0 < ω z) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L) :
    weightedVariation ω (A.indicator fun _ => 1) =
      ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal (ω z) ∂μH[1]

/-! M03 `Gaussian.lean` (and `Gaussian/*.lean`) -/
theorem gaussEnergy3_le (a : ℂ → ℝ) (n : ℕ) (r : ℝ) (f : ℂ → ℝ) :
    gaussEnergy3 a n r f ≤ ENNReal.ofReal (r + n * r ^ 3 + 1 / n) * gaussEnergy a n r f

theorem lintegral_norm_rpow_mul_exp_dA {k : ℝ} (hk : 0 ≤ k) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (‖h‖ ^ k * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (Real.Gamma (k / 2 + 1) / b ^ (k / 2 + 1))

theorem lintegral_abs_clm_mul_exp_dA (ℓ : ℂ →L[ℝ] ℝ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ h : ℂ, ENNReal.ofReal (|ℓ h| * Real.exp (-(b * ‖h‖ ^ 2))) ∂dA =
      ENNReal.ofReal (‖ℓ‖ / (√π * b ^ (3 / 2 : ℝ)))

/-! M05 `Smooth.lean` (and `Smooth/*.lean`) -/
theorem tendsto_gaussEnergy_smooth {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (ha : ContinuousOn a V) (hapos : ∀ z ∈ V, 0 < a z) {M : ℝ} (hM : 0 < M) {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g)
      atTop (𝓝 (ENNReal.ofReal (1 / (π * √π)) *
        ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)))

theorem gaussEnergy_smooth_le {a : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hal : LocallyLipschitzOn V a) (hapos : ∀ z ∈ V, 0 < a z) {L : Set ℂ} (hL : IsCompact L)
    (hLV : L ⊆ V) (M : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ L →
        (ENNReal.ofReal √n)⁻¹ * gaussEnergy a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (1 / (π * √π) + C / √n) *
              ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z) ∧
          (ENNReal.ofReal √n)⁻¹ * gaussEnergy3 a n (M * Real.log n / √n) g ≤
            ENNReal.ofReal (C / √n) * ∫⁻ z, ‖fderiv ℝ g z‖ₑ * ENNReal.ofReal √(a z)

/-! M04a `Polarization.lean` (and `Polarization/*.lean`) -/
theorem norm_diag_sub_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, |‖K n w w‖ - n * qLap Q w| ≤ C

theorem norm_sq_sub_modelKernel_le {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hE : KernelEstimates Q Qc U K) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ U) (M : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ L, ∀ z : ℂ, ‖z - w‖ ≤ M * Real.log n / √n →
      |‖K n z w‖ ^ 2 - modelKernel (qLap Q) n w z| ≤
        C * (‖z - w‖ + n * ‖z - w‖ ^ 3 + 1 / n) * modelKernel (qLap Q) n w z
          + C * Real.exp (-(c * n * ‖z - w‖ ^ 2)) + C / n ^ 2

/-! M04 `Reduction.lean` (and `Reduction/*.lean`) -/
theorem exists_pairEnergy_gaussEnergy {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℂ → ℝ, Integrable f →
      Function.support f ⊆ L →
        pairEnergy (K n) f ≤ gaussEnergy (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ ∧
        gaussEnergy (qLap Q) n (M * Real.log n / √n) f ≤ pairEnergy (K n) f
            + ENNReal.ofReal C * gaussEnergy3 (qLap Q) n (M * Real.log n / √n) f
            + ENNReal.ofReal (C / n) * ∫⁻ z, ‖f z‖ₑ

/-! M06 `Bulk.lean` (and `Bulk/*.lean`) -/
-- ★
theorem prop51 {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f))

-- ★
theorem prop51_printed_false {Q Qc : ℂ → ℝ} {U : Set ℂ} {K : ℕ → ℂ → ℂ → ℂ}
    (hQ : BulkPotential Q Qc U) (hK : IsReproducingFamily K) (hE : KernelEstimates Q Qc U K)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * pairEnergy (K n) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f))

-- ★
theorem theorem11 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)))

-- ★
theorem theorem11_hausdorff {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★
theorem cor58 {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (p n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1)

/-! M07 `Ginibre.lean` (and `Ginibre/*.lean`) -/
-- ★
theorem ginibre_isOrthonormalPolys (n : ℕ) : IsOrthonormalPolys ginibreQ n (ginibrePoly n) where
  natDegree_eq j hj

theorem corrKernel_ginibre (n : ℕ) (z w : ℂ) :
    corrKernel ginibreQ n (ginibrePoly n) z w =
      (n : ℂ) * (Real.exp (-(n * (‖z‖ ^ 2 + ‖w‖ ^ 2)) / 2) : ℂ) *
        ∑ j ∈ Finset.range n, ((n : ℂ) * z * conj w) ^ j / (j.factorial : ℂ)

theorem norm_corrKernel_ginibre_le (n : ℕ) (z w : ℂ) :
    ‖corrKernel ginibreQ n (ginibrePoly n) z w‖ ≤ n

theorem qLap_ginibreQ (z : ℂ) : qLap ginibreQ z = 1

-- ★
theorem ginibre_bulkPotential : BulkPotential ginibreQ ginibreQc (ball 0 1) where
  contDiff

-- ★
theorem ginibre_kernelEstimates :
    KernelEstimates ginibreQ ginibreQc (ball 0 1)
      (fun n => corrKernel ginibreQ n (ginibrePoly n)) where
  firstOrder _ hL hLU

/-! M07b `GinibreBulk.lean` (and `GinibreBulk/*.lean`) -/
-- ★
theorem theorem11_ginibre {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ ball 0 1) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance ginibreQ n A)
      atTop (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun _ => 1) (A.indicator fun _ => 1)))

-- ★
theorem prop51_printed_false_ginibre :
    ∃ f : ℂ → ℝ, Integrable f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball 0 1 ∧
      ¬ Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
          pairEnergy (corrKernel ginibreQ n (ginibrePoly n)) f) atTop
        (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun _ => 1) f))

/-! M08 `Erfc.lean` (and `Erfc/*.lean`) -/
theorem erfc_ofReal (x : ℝ) :
    erfc x = (((2 / √π) * ∫ t in Ioi x, Real.exp (-t ^ 2) : ℝ) : ℂ)

theorem re_erfc_mul_I (y : ℝ) : (erfc (y * I)).re = 1

-- ★
theorem integral_exp_quadratic_eq_erfc (a b β : ℝ) :
    ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-(a - b) ^ 2 / 2 - β * (a + b) / 2 * I - β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I)

-- ★
theorem integral_exp_quadratic_eq_erfc_printed_false :
    ¬ ∀ a b β : ℝ, ((2 * √2 / √π : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I) =
      cexp (-a ^ 2 / 2 - b ^ 2 / 2 - (a + b) * β / 2 * I + β ^ 2 / 8) *
        erfc ((a + b) / √2 - β / (2 * √2) * I)

-- ★
theorem lemma14_integral (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2) =
      Real.exp (-2 * x ^ 2) / 4 - √π / (2 * √2) * x * (erfc (√2 * x)).re

-- ★
theorem lemma14_integral_not_isBigO :
    ¬ (fun x : ℝ => ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * (x + t) ^ 2)) =O[atBot]
      (fun x => Real.exp (-2 * x ^ 2))

/-! M09 `EdgeIntegrals.lean` (and `EdgeIntegrals/*.lean`) -/
-- ★
theorem integral_exp_mul_norm_erfc_sq (s : ℝ) :
    ∫ θ : ℝ, Real.exp (-θ ^ 2) * ‖erfc ((s + θ * I) / √2)‖ ^ 2 = 2 * √π * (erfc s).re

-- ★
theorem lemma62 (δ c : ℝ) (hc : 0 < c) (ε : ℕ → ℝ) (hε : Tendsto ε atTop atTop) :
    Tendsto (fun n : ℕ => ∫ η in -ε n..δ, ∫ ξ in δ..ε n,
        ∫ θ in -(c * √(Real.log n))..(c * √(Real.log n)),
          Real.exp (-(ξ - η) ^ 2 - θ ^ 2) * ‖erfc ((ξ + η + θ * I) / √2)‖ ^ 2) atTop
      (𝓝 (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re))

-- ★
theorem edgeProfile_zero : edgeProfile 0 = 1 / 2

-- ★
theorem tendsto_edgeProfile_atBot : Tendsto edgeProfile atBot (𝓝 1)

-- ★
theorem tendsto_edgeProfile_atTop : Tendsto edgeProfile atTop (𝓝 0)

-- ★
theorem edge_constant (δ : ℝ) :
    1 / π ^ 2 * (1 / 4) * (π / √2 * ∫ t in Ioi (√2 * δ), (erfc t * erfc (-t)).re) =
      edgeProfile (√2 * δ) / (2 * π * √π)

/-! M10 `RiemannSum.lean` (and `RiemannSum/*.lean`) -/
-- ★
theorem lemma42 {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ, -(γ / 2 * Real.log n) ≤ a →
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n

-- ★
theorem lemma42_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ,
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ((∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I))
              - ((γ / (2 * √n) * Real.exp (-a ^ 2 - b ^ 2) : ℝ) : ℂ))‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n

-- ★
theorem lemma42_printed_endpoint_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b β : ℝ, -(γ / 2 * Real.log n) ≤ a →
      -(γ / 2 * Real.log n) ≤ b →
        ‖∑ j ∈ Finset.Icc 1 ⌊√n * Real.log n⌋₊, ((γ / √n : ℝ) : ℂ) *
              cexp (-(a + j * γ / √n) ^ 2 - (b + j * γ / √n) ^ 2 + β * (j * γ / √n) * I)
            - ∫ t in Ioi (0 : ℝ), cexp (-(a + t) ^ 2 - (b + t) ^ 2 + β * t * I)‖ ≤
          C * (|a| + |b| + |β| + Real.log n) ^ 2 * Real.log n / n

/-! M11 `Printed.lean` (and `Printed/*.lean`) -/
-- ★
theorem lemma13_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ‖z₀ - w₀‖ ≤ √(Real.log n / n) → ∀ ξ η : ℂ, ‖ξ‖ ≤ √(Real.log n) → ‖η‖ ≤ √(Real.log n) →
        |‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / n
            - 1 / 2 * (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖)| ≤
          C * Real.log n ^ 3 / √n *
            (‖cexp (-‖ξ - η‖ ^ 2 / 2 - n * Complex.log (z₀ * conj w₀) ^ 2 / 2)‖ *
              ‖erfc ((ξ + conj η) / √2 + √n * Complex.log (z₀ * conj w₀) / √2)‖)

-- ★
theorem lemma14_printed_false :
    ¬ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z₀ w₀ : ℂ, ‖z₀‖ = 1 → ‖w₀‖ = 1 →
      ∀ ξ η : ℂ, ‖ξ‖ ≤ 2 * √(Real.log n) → ‖η‖ ≤ 2 * √(Real.log n) →
        (z₀ + z₀ * ξ / √n) * conj (w₀ + w₀ * η / √n) ≠ 1 →
        ‖corrKernel ginibreQ n (ginibrePoly n) (z₀ + z₀ * ξ / √n) (w₀ + w₀ * η / √n)‖ / √n ≤
          C * ‖(1 / (2 * π) : ℂ) /
              ((z₀ + z₀ * ξ / √n) * conj (w₀ + w₀ * η / √n) - 1)‖ *
            Real.exp (-ξ.re ^ 2 - η.re ^ 2)

-- ★
theorem lemma63_integral {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    ∫ θ₁ in -π..π, ∫ θ₂ in -π..π,
        {u : ℝ × ℝ | r ≤ |Complex.arg (cexp ((u.1 - u.2) * I))|}.indicator
          (fun u => 1 / ‖cexp ((u.1 - u.2) * I) - 1‖ ^ 2) (θ₁, θ₂) =
      2 * π * Real.cot (r / 2)

-- ★
theorem theorem12_printed_false :
    ¬ ∀ R : ℝ, 0 < R →
      Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
          numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n (closedBall 0 R)) atTop
        (𝓝 (ENNReal.ofReal (edgeProfile 0 / (R * √π))))

/-! M12e `EdgeTheorem.lean` (and `EdgeTheorem/*.lean`) -/
-- ★
theorem theorem12_corrected {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n (edgeDilation Q S ν n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★
theorem theorem12_corrected_uniform {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n)))
    {δ : ℕ → ℝ} {δ₀ : ℝ} (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q S ν n (δ n)))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★
theorem theorem12_corrected_tendstoUniformlyOn {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ}
    {ν : ℂ → ℂ} {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeOffDiagonalBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) =>
        (numberVariance Q n (edgeDilation Q S ν n δ)).toReal / √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]).toReal) atTop K

-- ★
theorem theorem12_corrected_szego {Q : ℂ → ℝ} (hQ : Measurable Q) {S : Set ℂ} {ν : ℂ → ℂ}
    {γ : ℝ → ℂ} {L : ℝ} (hS : EdgeGeometry Q S ν γ L) {φ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hφ : IsBoundaryAngle φ γ L τ) {V : Set ℂ} (hV : IsOpen V) (hSV : frontier S ⊆ V)
    (hφV : DifferentiableOn ℂ φ V) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    (h13 : EdgeKernelAsymptotics Q S ν φ (fun n => corrKernel Q n (p n)))
    (h14 : EdgeSzegoBound Q S ν φ (fun n => corrKernel Q n (p n)))
    (hloc : EdgeLocalization Q S ν (fun n => corrKernel Q n (p n))) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n (edgeDilation Q S ν n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier S, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

/-! M13 `GinibreEdge.lean` (and `GinibreEdge/*.lean`) -/
-- ★
theorem theorem12_ginibre {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
          (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ))
      atTop (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1]))

-- ★
theorem theorem12_ginibre_uniform {R : ℝ} (hR : 0 < R) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => (numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
        (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ)).toReal /
          √n)
      (fun δ => edgeProfile δ / √π) atTop K

-- ★
theorem theorem12_ginibre_uniform_arcLength {R : ℝ} (hR : 0 < R) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) => (numberVariance (fun z => ‖z‖ ^ 2 / R ^ 2) n
        (edgeDilation (fun z => ‖z‖ ^ 2 / R ^ 2) (closedBall 0 R) (fun z => z / R) n δ)).toReal /
          √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z)
          ∂μH[1]).toReal) atTop K

theorem lintegral_sphere_sqrt_qLap_dilatedGinibre {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in sphere (0 : ℂ) R, ENNReal.ofReal √(qLap (fun z => ‖z‖ ^ 2 / R ^ 2) z) ∂μH[1] =
      ENNReal.ofReal (2 * π)

/-! M14 `OrthoPolys.lean` (and `OrthoPolys/*.lean`) -/
-- ★
theorem isOrthonormalPolys_orthoPolys (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsOrthonormalPolys Q n (orthoPolys Q n)

-- ★
theorem eq_of_isOrthonormalPolys {p q : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (hq : IsOrthonormalPolys Q n q) {j : ℕ} (hj : j < n) : p j = q j

theorem corrKernel_eq_of_isOrthonormalPolys {p q : ℕ → ℂ[X]} (hp : IsOrthonormalPolys Q n p)
    (hq : IsOrthonormalPolys Q n q) : corrKernel Q n p = corrKernel Q n q

theorem lintegral_jointDensity_pos_lt_top (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) :
    0 < ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) ∧
      ∫⁻ z, ENNReal.ofReal (jointDensity Q n z) ∂(Measure.pi fun _ => dA) < ⊤

-- ★
theorem isProbabilityMeasure_eigenvalueLaw_of_growth (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsProbabilityMeasure (eigenvalueLaw Q n)

-- ★
theorem prop51_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {f : ℂ → ℝ} (hf : Integrable f)
    (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f))

-- ★
theorem theorem11_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)))

-- ★
theorem theorem11_hausdorff_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) {A : Set ℂ} (hA : MeasurableSet A)
    (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★
theorem cor58_canonical {Q Qc : ℂ → ℝ} {U : Set ℂ} (hQ : BulkPotential Q Qc U)
    (hE : KernelEstimates Q Qc U (fun n => corrKernel Q n (orthoPolys Q n)))
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1)

/-! M15 `Obstacle.lean` (and `Obstacle/*.lean`) -/
theorem obstacle_le {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacle Q z ≤ Q z

theorem obstacle_growth {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → obstacle Q z ≤ Real.log (‖z‖ ^ 2) + C

-- ★
theorem isGreatest_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s | IsObstacleAdmissible Q s} (fun z => ((obstacle Q z : ℝ) : EReal))

-- ★
theorem isGreatest_obstacle_twoSided {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s : ℂ → EReal | IsSubharmonicOn s univ ∧ (∀ z, s z ≤ ((Q z : ℝ) : EReal)) ∧
        ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ((Real.log (‖z‖ ^ 2) - C : ℝ) : EReal) ≤ s z ∧
          s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)}
      (fun z => ((obstacle Q z : ℝ) : EReal))

-- ★
theorem bulkPotential_obstacle {Q : ℂ → ℝ} {U : Set ℂ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (hU : IsOpen U) (han : AnalyticOnNhd ℝ Q U) (hpos : ∀ z ∈ U, 0 < qLap Q z) :
    BulkPotential Q (obstacle Q) U where
  contDiff

-- ★
theorem obstacle_ginibreQ : obstacle ginibreQ = ginibreQc

theorem predroplet_ginibreQ : predroplet ginibreQ = closedBall 0 1

/-! M16 `Equilibrium.lean` (and `Equilibrium/*.lean`) -/
theorem isMinOn_equilibriumMeasure {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsMinOn (weightedEnergy Q) univ (equilibriumMeasure Q)

-- ★
theorem eq_equilibriumMeasure_of_isMinOn {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    μ = equilibriumMeasure Q

-- ★
theorem eq_equilibriumMeasure_of_isMinOn_compactSupport {Q : ℂ → ℝ}
    (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) {ν : ProbabilityMeasure ℂ | IsCompact (ν : Measure ℂ).support}
      μ) :
    μ = equilibriumMeasure Q

theorem eq_equilibriumMeasure_of_isMinOn_logarithmicEnergy_add {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμc : IsCompact (μ : Measure ℂ).support)
    (hμ : IsMinOn (fun ν : ProbabilityMeasure ℂ =>
        ν.logarithmicEnergy + ((∫ z, Q z ∂(ν : Measure ℂ) : ℝ) : EReal))
      {ν : ProbabilityMeasure ℂ | IsCompact (ν : Measure ℂ).support} μ) :
    μ = equilibriumMeasure Q

-- ★
theorem isCompact_droplet {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsCompact (droplet Q)

theorem droplet_nonempty (Q : ℂ → ℝ) : (droplet Q).Nonempty

theorem equilibriumMeasure_ginibreQ :
    (equilibriumMeasure ginibreQ : Measure ℂ) = dA.restrict (closedBall (0 : ℂ) 1)

-- ★
theorem droplet_ginibreQ : droplet ginibreQ = closedBall 0 1

/-! M17 `MatrixModel.lean` (and `MatrixModel/*.lean`) -/
-- ★
theorem normalMatrixVolume_eq_restrict_separable (n : ℕ) :
    normalMatrixVolume n = (μHE[n ^ 2 + n] : Measure (MatrixSpace n)).restrict
      {M | M ∈ normalMatrices n ∧ (toMatrix M).charpoly.Separable}

theorem exists_lintegral_normalMatrixVolume_eq (n : ℕ) :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) →
        ∫⁻ M, G (toMatrix M).charpoly.roots ∂normalMatrixVolume n =
          c * ∫⁻ z, G (Multiset.map z Finset.univ.val) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ₑ ^ 2 ∂(Measure.pi fun _ => dA)

-- ★
theorem lintegral_charpoly_roots_matrixModel {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    (G : Multiset ℂ → ℝ≥0∞)
    (hG : Measurable fun z : Fin n → ℂ => G (Multiset.map z Finset.univ.val)) :
    ∫⁻ M, G (toMatrix M).charpoly.roots ∂matrixModel Q n =
      ∫⁻ z, G (Multiset.map z Finset.univ.val) ∂eigenvalueLaw Q n

theorem matrixModelZ_pos {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ) : 0 < matrixModelZ Q n

theorem matrixModelZ_lt_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : matrixModelZ Q n < ⊤

-- ★
theorem isProbabilityMeasure_matrixModel {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (n : ℕ) : IsProbabilityMeasure (matrixModel Q n)

-- ★
theorem numberVariance_eq_evariance_eigenvalueCount {Q : ℂ → ℝ} (hQ : Measurable Q) (n : ℕ)
    {A : Set ℂ} (hA : MeasurableSet A) :
    numberVariance Q n A =
      ProbabilityTheory.evariance (fun M => (eigenvalueCount A (toMatrix M) : ℝ))
        (matrixModel Q n)

/-! M18 `BulkKernel/Main.lean` (and `BulkKernel/Main/*.lean`) -/
-- ★
theorem kernelEstimates_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z) :
    KernelEstimates Q (obstacle Q) (interior (droplet Q))
      (fun n => corrKernel Q n (orthoPolys Q n))

theorem kernelEstimates_of_subset_predroplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {U : Set ℂ} (hU : IsOpen U) (hUQ : U ⊆ predroplet Q) (han : AnalyticOnNhd ℝ Q U)
    (hpos : ∀ z ∈ U, 0 < qLap Q z) :
    KernelEstimates Q (obstacle Q) U (fun n => corrKernel Q n (orthoPolys Q n))

-- ★
theorem droplet_subset_predroplet (hQ : Continuous Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    droplet Q ⊆ predroplet Q

/-! Final `Final.lean` (and `Final/*.lean`) -/
-- ★
theorem prop51_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {f : ℂ → ℝ}
    (hf : Integrable f) (hfL : Function.support f ⊆ L) :
    Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (π * √π)) * weightedVariation (fun z => √(qLap Q z)) f))

-- ★
theorem prop51_printed_false_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {f : ℂ → ℝ}
    (hf : Integrable f) (hfL : Function.support f ⊆ L)
    (h0 : weightedVariation (fun z => √(qLap Q z)) f ≠ 0)
    (htop : weightedVariation (fun z => √(qLap Q z)) f ≠ ⊤) :
    ¬ Tendsto (fun n : ℕ =>
        (ENNReal.ofReal √n)⁻¹ * pairEnergy (corrKernel Q n (orthoPolys Q n)) f) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) * weightedVariation (fun z => √(qLap Q z)) f))

-- ★
theorem theorem11_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)))

-- ★
theorem theorem11_hausdorff_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) {A : Set ℂ}
    (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance Q n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        ∫⁻ z in measureTheoreticBoundary A, ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★
theorem cor58_droplet {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (han : AnalyticOnNhd ℝ Q (interior (droplet Q)))
    (hpos : ∀ z ∈ interior (droplet Q), 0 < qLap Q z)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Set ℂ, MeasurableSet A → A ⊆ L →
      numberVariance Q n A ≤
        ENNReal.ofReal (√n / (2 * π * √π)) *
            weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1)
          + ENNReal.ofReal C *
            (weightedVariation (fun z => √(qLap Q z)) (A.indicator fun _ => 1) + 1)

-- ★
theorem ginibre_kernelEstimates_droplet :
    KernelEstimates ginibreQ (obstacle ginibreQ) (interior (droplet ginibreQ))
      (fun n => corrKernel ginibreQ n (orthoPolys ginibreQ n))

-- ★
theorem theorem11_droplet_ginibre {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ interior (droplet ginibreQ)) {A : Set ℂ} (hA : MeasurableSet A) (hAL : A ⊆ L) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ * numberVariance ginibreQ n A) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π * √π)) *
        weightedVariation (fun z => √(qLap ginibreQ z)) (A.indicator fun _ => 1)))

/-! M19, M20 `Edge/Chart/Theorem12.lean`, `Edge/Decay.lean`; here `{Q : ℂ → ℝ} {ν : ℂ → ℂ}` -/
-- ★
theorem theorem12 (h : SmoothEdgePotential Q ν) (δ : ℝ) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q (droplet Q) ν n δ)) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ / (2 * π * √π)) *
        ∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★
theorem theorem12_uniform (h : SmoothEdgePotential Q ν) {δ : ℕ → ℝ} {δ₀ : ℝ}
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √n)⁻¹ *
        numberVariance Q n (edgeDilation Q (droplet Q) ν n (δ n))) atTop
      (𝓝 (ENNReal.ofReal (edgeProfile δ₀ / (2 * π * √π)) *
        ∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1]))

-- ★
theorem theorem12_tendstoUniformlyOn (h : SmoothEdgePotential Q ν) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (δ : ℝ) =>
        (numberVariance Q n (edgeDilation Q (droplet Q) ν n δ)).toReal / √n)
      (fun δ => edgeProfile δ / (2 * π * √π) *
        (∫⁻ z in frontier (droplet Q), ENNReal.ofReal √(qLap Q z) ∂μH[1]).toReal) atTop K

-- ★
theorem smoothEdgePotential_iff {Q : ℂ → ℝ} {ν : ℂ → ℂ} :
    SmoothEdgePotential Q ν ↔ ∃ (ψ : ℂ → ℂ) (ρ₀ : ℝ), EdgePotential Q ν ψ ρ₀

-- ★
theorem smoothEdgePotential_ginibre : SmoothEdgePotential ginibreQ id

-- ★
theorem SmoothEdgePotential.tendsto_norm_corrKernel_edge {Q : ℂ → ℝ} {ν : ℂ → ℂ}
    (h : SmoothEdgePotential Q ν) {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n))
    {z₀ : ℂ} (hz₀ : z₀ ∈ frontier (droplet Q)) (ξ η : ℂ) :
    Tendsto (fun n : ℕ => ‖corrKernel Q n (p n) (edgePointC Q ν n z₀ ξ)
      (edgePointC Q ν n z₀ η)‖ / (n * qLap Q z₀)) atTop
      (𝓝 (1 / 2 * Real.exp (-‖ξ - η‖ ^ 2 / 2) * ‖erfc ((ξ + conj η) / (√2 : ℂ))‖))

-- ★
theorem exists_setIntegral_norm_sq_corrKernel_le {Q : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q)
    (hg : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {S : Set ℂ} (hS : IsCompact S) (hSQ : S ⊆ predroplet Q) (hpos : ∀ z ∈ S, 0 < qLap Q z)
    {p : ℕ → ℕ → ℂ[X]} (hp : ∀ n, IsOrthonormalPolys Q n (p n)) :
    ∃ C c C₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ d : ℝ, C₀ / √n ≤ d →
      ∀ w : ℂ, closedBall w (2 * d) ⊆ S →
        ∫ ζ in (ball w d)ᶜ, ‖corrKernel Q n (p n) ζ w‖ ^ 2 ∂dA ≤
          C * n * Real.exp (-(c * √n * d))
```

## 5. Proof route for Section 5 (binding outline; the module documents give the details)

Notation: `a = qLap Q`, `ω = √a`, `r_n = M log n / √n`, `F_n(f) = pairEnergy (K n) f`,
`G_n(f) = gaussEnergy a n r_n f`, `G³_n(f) = gaussEnergy3 a n r_n f`,
`c = 1/(π√π)`, `‖f‖₁ = ∫⁻ ‖f‖ₑ`. Fix compacts `L ⊆ L₁ ⊆ L₂ ⊆ U`, `L₁` a closed
neighbourhood of `L`, `L₂` of `L₁`, on which `a` is uniformly continuous, Lipschitz at small
scales and `a₀ ≤ a ≤ a₁`, `a₀ > 0`.

### 5.1 Reduction (M04, Lemmas 5.2, 5.3)
1. *Off-diagonal* (Lemma 5.2). For `w ∈ L` (the points of `support f`), (17) and `Q - Qc ≥ η' log |z|² - C'` (from
   `growth`, `obstacle_growth`, `obstacle_le`) give
   `∫_{|z-w| ≥ r_n} |K_n(z,w)|² dA(z) ≤ C n^{2 - 2εM}` for `n ≥ n₀`. With
   `|f(z) - f(w)| ≤ |f(z)| + |f(w)|`, symmetry (`norm_symm`) and `support f ⊆ L`, the part of
   `F_n(f)` with `|z - w| ≥ r_n` is `≤ C n^{2-2εM} ‖f‖₁`; choose `M` with `2εM ≥ 3`.
2. *Near-diagonal* (Lemma 5.3). For `w ∈ L₁`, `|z - w| ≤ r_n`, `norm_sq_sub_modelKernel_le`
   (M04a, from (14)–(15)) gives `||K_n(z,w)|² - modelKernel a n w z| ≤
   C (|z-w| + n|z-w|³ + 1/n) modelKernel a n w z + C e^{-cn|z-w|²} + C/n²`; the additive terms
   integrate to `O(‖f‖₁/n)`.
   For `w ∉ L₁` and `|z-w| < r_n < dist(L, L₁ᶜ)` the integrand `|f(z) - f(w)|` vanishes.
   This gives the pinned two-sided bound.

### 5.2 Weighted BV toolbox (M02)
(B1) `weightedVariation_le_lintegral` (integration by parts, `C¹_c`).
(B2) `lintegral_le_weightedVariation` (test fields `ψ_k = (ω ∇g / √(|∇g|² + 1/k))`, mollified;
   `|ψ_k| ≤ (1 - c_k) ω` before mollification, `ω ≥ ω₀ > 0` near `tsupport g`).
(B3) mollification: for a mollifier `ρ` supported in `B(0, ε)`,
   `[f * ρ]^ω ≤ [f]^{ω_ε}`, `ω_ε(z) = sup_{|u| ≤ ε} ω(z + u)`; with localisation (B6),
   `[f * ρ]^ω ≤ (1 + η(ε)) [f]^ω` for `f` supported in `L`, `η(ε) → 0`.
(B4) lower semicontinuity under `L¹` convergence.
(B5) `‖f * ρ_k - f‖₁ → 0` for `f ∈ L¹`.
(B6) localisation and monotonicity in the weight: if `ω₁ ≤ ω₂` on a neighbourhood of a compact
   containing `support f`, then `[f]^{ω₁} ≤ [f]^{ω₂}`; homogeneity `[f]^{tω} = t [f]^ω`.
(B7) translation: `∫ |f(z + h) - f(z)| dz ≤ |h| [f]^1` for `f ∈ L¹` with compact support.
The author of M02/M06 chooses the exact (non-pinned) statements.

### 5.3 Smooth case (M05, Lemmas 5.4, 5.6; corrected constant)
For `g ∈ C¹_c`: `|g(w+h) - g(w)| ≤ ∫_0^1 |∇g(w + th)·h| dt`; substitute `v = w + th`;
`modelKernel a n (v - th) (v - th + h) ≤ (1 + C|h|) e^{C n |h|³} modelKernel a n v (v + h)` on
`|h| ≤ r_n` (Lipschitz `a`); the exact moment
`∫ |e·h| n² a² e^{-n a |h|²} dA(h) = √n √a / √π` (`|e| = 1`, M03) gives
`n^{-1/2} G_n(g) ≤ (c + C/√n) ∫ |∇g| ω dx dy`, uniformly in `g` (Lemma 5.6), and similarly
`n^{-1/2} G³_n(g) ≤ (C/√n) ∫ |∇g| ω`. The limit (Lemma 5.4) for `g ∈ C²_c`: lower bound from
`|g(w+h) - g(w)| ≥ |∇g(w)·h| - ½‖D²g‖ |h|²`, the truncation tail `|h| ≥ r_n` being
`O(n^{-κ})`. No dominated convergence is needed (cf. N-13).

### 5.4 Lower bound (M06; Lemma 5.9 and N-04)
- *Infinite variation.* `G_n(f) ≥ a₀² H_n(f)` with the frozen-exponent energy
  `H_n(f) = ∫∫_{|h|<r_n} |f(w+h) - f(w)| n² e^{-n a₁ |h|²} dA dA`. For a mollifier `ρ`,
  `H_n(f * ρ) ≤ H_n(f)` (Minkowski + translation invariance), and
  `n^{-1/2} H_n(g) → c' ∫ |∇g|` for `g ∈ C²_c` (M05 with `a ≡ a₁`, weight changed). Hence
  `liminf n^{-1/2} G_n(f) ≥ a₀² c' [f]^1` by (B1), (B4), (B5); `[f]^1 = ∞ ⟺ [f]^ω = ∞` for `f`
  supported in `L` (B6). So if `[f]^ω = ∞` the limit is `∞`.
- *Finite variation* (Lemma 5.9). With `f_ε = f * ρ_ε` and `m(ε)` the modulus of continuity of
  `a` on `L₂`: `modelKernel a n (v+u) (v+u+h) ≤ (1 + C m(ε)) e^{n m(ε)|h|²} modelKernel a n v (v+h)`
  for `|u| ≤ ε`, so `G_n(f_ε) ≤ (1 + C m(ε)) (G_n(f) + E_n)`, where by (B7)
  `E_n ≤ C m(ε) √n [f]^1` (so `n^{-1/2} E_n ≤ C m(ε) [f]^1` uniformly in `n`; rv3 F7). Then
  `liminf n^{-1/2} G_n(f) ≥ (1 + Cm(ε))⁻¹ c ∫ |∇f_ε| ω - C m(ε)[f]^1 ≥ (1+Cm(ε))⁻¹ c [f_ε]^ω - …`
  by M05 and (B1); let `ε → 0` with (B4), (B5).
- Combine with M04 (`G_n ≤ F_n + C G³_n + C n⁻¹ ‖f‖₁` and `G³_n ≤ (r_n + n r_n³ + 1/n) G_n`; the
  absorption needs `G_n(f) < ⊤`, e.g. `G_n(f) ≤ 2n²A²r_n²‖f‖_{dA}`, rv1 F1):
  `liminf n^{-1/2} F_n(f) ≥ c [f]^ω`.

### 5.5 Upper bound (M06; Lemma 5.7)
For fixed `n`: `|F_n(f) - F_n(g)| ≤ F_n(f - g) ≤ 2 C n ‖f - g‖_{L¹(dA)}` (reproducing property
and `norm_diag_sub_le` on `L₁`, since `f - g` is supported in `L₁`). With `g = f_ε` (supported in `L₁` for small `ε`) and M04, M05:
`n^{-1/2} F_n(f) ≤ (c + C/√n)(1 + C n r_n³ …) ∫ |∇f_ε| ω + C n^{-3/2} ‖f‖₁ + 2Cn^{1/2}‖f - f_ε‖`.
Let `ε → 0` first (n fixed): `∫ |∇f_ε| ω ≤ [f_ε]^ω ≤ (1 + η(ε)) [f]^ω` by (B2), (B3). Then
`limsup n^{-1/2} F_n(f) ≤ c [f]^ω`. The same chain with the sharper M05 bound for `G³_n` gives
Corollary 5.8: `Var_n(A) = ½ F_n(𝟙_A) ≤ (√n c/2)[𝟙_A]^ω + C([𝟙_A]^ω + 1)` for `n ≥ n₀`, and
for `n < n₀` use `Var_n(A) ≤ ∫_A |K_n(z,z)| dA` (continuity of `corrKernel` on `L`).

### 5.6 Theorem 1.1
`numberVariance Q n A = kernelVariance (corrKernel Q n (p n)) A` (M01b, (9)) and
`pairEnergy (K n) (𝟙_A) = 2 kernelVariance (K n) A` (M01, symmetry + Tonelli); apply `prop51`
with `isReproducingFamily_corrKernel`. The factor `½` gives `1/(2π√π)` (N-01).

## 6. NOTEBOOK
`NOTEBOOK.md` records every error, gap, clarification and simplification found in the paper,
numbered N-xx (the draft numbering 1–17 is being consolidated). Agents propose entries
("NOTEBOOK candidates") in their module documents; the coordinator verifies them against the
PDF and records them.
