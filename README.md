# Formalization of Marzo–Molag–Ortega-Cerdà, *Universality for fluctuations of counting statistics of random normal matrices* (2026)

A Lean 4 / Mathlib formalization of

> J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
> random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462. MR5032577.

Page references ("p. 21") are to the 35-page journal version. The formalization was directed by one
of the authors (J. Ortega-Cerdà). It found several errors in the paper, among them a wrong constant
in Proposition 5.1, a wrong measure in Theorem 1.2, and false statements of Lemmas 1.3 and 1.4. Each
of these is proved false in Lean and proved in corrected form. All errors, gaps and clarifications
are recorded in [`NOTEBOOK.md`](NOTEBOOK.md), 45 entries. A corrected version of the paper is
[`fixed/counting_statistics_fixed.pdf`](fixed/counting_statistics_fixed.pdf).

## What the paper proves

Let `Q : ℂ → ℝ` be a potential and consider the random normal matrix model (1). Its `n`
eigenvalues form a determinantal point process with kernel `𝒦_n` built from the planar orthonormal
polynomials of `e^{-nQ} dA`, and they accumulate on the droplet `S_Q`, the support of the
equilibrium measure. Let `N_A` be the number of eigenvalues in `A`.

**Theorem 1.1 (bulk).** For `Q` of class `C²`, real analytic on `S̊_Q` with `ΔQ > 0`, and every
Borel set `A ⋐ S̊_Q`,
`Var N_A / √n → (2π√π)⁻¹ ∫_{∂_* A} √ΔQ dℋ¹`.
The proof goes through Proposition 5.1, the limit of
`n^{-1/2} ∬ |f(z) − f(w)| |𝒦_n(z,w)|²` for `f ∈ L¹` with compact support in the bulk, and the
weighted variation `[f]^{√ΔQ}_BV`.

**Theorem 1.2 (edge).** For the microscopic dilations `A_n(δ)` of a smooth simply connected
droplet, `Var N_{A_n(δ)} / √n` converges to `f(δ)` times an integral over `∂S_Q`.

## What the formalization found

The main items below are quoted from `NOTEBOOK.md`.

- **Proposition 5.1 has the wrong constant** (N-01). The limit is `[f]_BV / (π√π)`, not
  `/(2π√π)`. Theorem 1.1 is right, because of the factor ½ in (9). The printed constant is proved
  false (`prop51_printed_false`).
- **Theorem 1.2 must use arc length, not harmonic measure** (N-08). The printed limit is not
  invariant under the dilation `Q_R(z) = |z|²/R²`, and this is proved in `theorem12_printed_false`.
  Exact numerics for the elliptic Ginibre ensemble confirm the arc-length form.
- **Lemma 1.3 is false as printed**: a sign error, and the error term must be additive because
  `erfc` has zeros (N-05, N-17).
- **Lemma 1.4 is false inside the droplet** (N-07).
- **Other false statements:** the closed form of p. 17 (N-06) and Lemma 4.2 without its endpoint
  term (N-09). Each comes with a Ginibre counterexample in Lean.
- **Definitions and estimates:**
  - the definition of the weighted BV seminorm (N-02);
  - (21) drops a relative error (N-12);
  - the law of large numbers on p. 4 (N-27).
- **Gaps:**
  - the case `[f]_BV = ∞` of Proposition 5.1 (N-04);
  - the near-edge localization in the proof of Theorem 1.2: [AHM2, Prop. 3.6] gives only the
    exterior half (N-23);
  - uniformity in `δ` (N-35).
- **Hypotheses left unstated:**
  - existence of the orthonormal polynomials and `0 < Z_n < ∞` (N-31);
  - the meaning of "maximal" for the obstacle function (N-41);
  - `S_Q := supp σ_Q` (N-43);
  - the "manifold" of normal matrices, which is singular at repeated eigenvalues (N-45).

## Status

**No `sorry`.** All main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The
64 main theorems of [`comparator/statements.lean`](comparator/statements.lean) are checked by
[comparator](https://github.com/leanprover/comparator) against the self-contained statement file
[`CSChallenge.lean`](CSChallenge.lean): see [`comparator/README.md`](comparator/README.md).

| Paper | Lean (namespace `CS`) | Assumptions beyond the axioms |
|---|---|---|
| Matrix model (1) ⇒ eigenvalue law (3); number variance | `lintegral_charpoly_roots_matrixModel`, `numberVariance_eq_evariance_eigenvalueCount` | none |
| Orthonormal polynomials, `0 < Z_n < ∞` (p. 3) | `isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys` | none |
| Variance formulas (8), (9) | `variance_linearStatistic`, `numberVariance_eq_kernelVariance` | none |
| Obstacle function `Q̌` (p. 11) | `isGreatest_obstacle_twoSided` | none |
| Equilibrium measure `σ_Q`, droplet `S_Q = supp σ_Q` | `eq_equilibriumMeasure_of_isMinOn`, `isCompact_droplet` | none |
| Weighted perimeter (24) (De Giorgi, Federer) | `weightedVariation_indicator_eq_lintegral` | none (Tau Ceti) |
| **Theorem 1.1**, both forms; Proposition 5.1 (corrected); Corollary 5.8 | `theorem11_droplet`, `theorem11_hausdorff_droplet`, `prop51_droplet`, `cor58_droplet` | the kernel estimates (14)–(15) [Berman; AHM, Thm 2.3] and (17) [AHM, Thm 2.12] on `S̊_Q` (`KernelEstimates`) |
| Theorem 1.1 for Ginibre `Q = |z|²` | `theorem11_droplet_ginibre`, `theorem11_ginibre` | none: (14), (15), (17) proved |
| Section 4: closed form of p. 17, Lemma 4.2 (corrected) | `integral_exp_quadratic_eq_erfc`, `lemma42` | none |
| Section 6: (31), Lemma 6.2, `f(δ)`, the constant | `integral_exp_mul_norm_erfc_sq`, `lemma62`, `edge_constant` | none |
| Lemmas 1.3, 1.4, Theorem 1.2, Prop 5.1, the closed form, Lemma 4.2 *as printed* | `lemma13_printed_false`, `lemma14_printed_false`, `theorem12_printed_false`, … | none: they are **false** |
| **Theorem 1.2 (corrected, arc length)** for `Q_R = |z|²/R²`, uniformly for `δ` in compacts | `theorem12_ginibre`, `theorem12_ginibre_uniform` | none |
| **Theorem 1.2 (corrected)** for general `Q`, uniformly for `δ` in compacts | `theorem12_corrected`, `theorem12_corrected_tendstoUniformlyOn` | the corrected Lemmas 1.3, 1.4 (Hedenmalm–Wennman, Ameur–Cronvall), the near-edge localization, the smooth droplet geometry (`EdgeKernelAsymptotics`, `EdgeOffDiagonalBound`, `EdgeLocalization`, `EdgeGeometry`; satisfiable for Ginibre, checked numerically) |

All hypotheses on kernels are stated in [`CountingStatistics/Defs.lean`](CountingStatistics/Defs.lean).
It is copied verbatim into `CSChallenge.lean`, so the comparator checks the statements against
exactly these definitions.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, and [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
`b1f62893` as a Lake dependency (`lakefile.toml`). Tau Ceti supplies De Giorgi's and Federer's
theorems, the area formula, logarithmic potentials, superharmonic functions, Plancherel, the
Binet–Stirling remainder, the Andreief identity, and the Hermitian Weyl formula, which served as a
template.

```sh
lake exe cache get            # prebuilt Mathlib
lake build CountingStatistics
```

The build has no warnings with the Mathlib standard linter set (`weak.linter.mathlibStandardSet`), and
`#lint` finds 0 errors in the 1463 declarations of the project. About 26,000 lines in 76 files.

## Repository

| Path | Content |
|---|---|
| `CountingStatistics/` | the formalization (`Defs.lean`: all statement-level definitions; `Final.lean`: the main theorems in the paper's terms; one file or folder per module, see `blueprint/README.md` §3) |
| `CSChallenge.lean`, `CSSolution.lean`, `comparator/` | the self-contained statements and the comparator check |
| `blueprint/` | the design (`README.md`: scope, conventions, pinned statements, proof route) and one detailed proof document per module (`Mxx_*.md`) |
| `reviews/` | the independent reviews: the paper audit (rv0), the blueprints (rv1–rv6, rv8–rv12) and the corrected paper (rv7) |
| `blueprint/QUALITY_PASS.md` | the final quality pass (Tau Ceti filters: library and project duplicates, minimal hypotheses, proof length, `#lint`) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/counting_statistics_fixed.pdf` | the corrected paper (162 changes; the TeX sources and the red-marked version are kept locally) |

## How it was made

This formalization was produced by a multi-agent run in Claude Code, from 16 to 17 December 2026:
- a coordinator (Claude Opus 5.5);
- blueprint authors and independent reviewers (Claude Opus 5.5);
- implementers (Claude Sonnet 5.5).

J. Ortega-Cerdà, an author of the paper, directed it, made the design decisions, and contributed
one of the NOTEBOOK entries (N-17). See [`formalization.yaml`](formalization.yaml).

License: Apache-2.0.
