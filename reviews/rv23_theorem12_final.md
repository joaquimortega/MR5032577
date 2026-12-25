ACCEPTED WITH REMARKS

# rv23. Final review of the corrected Theorem 1.2 for general potentials

Reviewed on 25 Dec 2026, 19:13–19:20: `Edge/Chart/Theorem12.lean`, `Edge/Main.lean`, `Edge/Decay.lean`, the definitions in
`Defs.lean`, `comparator/statements.lean`, `CSChallenge.lean`. Compared with p. 6–7 of the printed PDF and the TeX.
`Theorem12.lean` changed during the review (19:19:06: the duplicate `edgePointC_ofReal` was removed). I read the new text; the
statements are the same, and the line numbers below refer to it.

**Verdict.** No mathematical problem found. The statements say the printed Theorem 1.2 with `dω` replaced by `dℋ¹`
(N-08). No hypothesis on the kernel is left, and the numerics agree, also for a potential with non-constant `ΔQ`.
The remarks concern documentation, and the checks that are still open (R1).

**What I did not check.** I ran no Lean. "It compiles" and "the axioms are standard" are the author's reports
(STATE.md; `scratch/w2/th12.log` ends with "Build completed successfully"), and they refer to the version *before* the
restructuring of 19:12. I read the chain at the level of statements and assembly (Theorem12, Main, Kernel, KernelApprox,
Decay, the final part of Limit, Chart/Main, `exists_isEdgeModel`), not every line of the other proofs in `Edge/`.

## Findings

### Major
None.

### To do before publishing
* **R1. The final sources are not yet confirmed.** `Defs.lean` was changed at 19:12:39 and `Theorem12.lean` at 19:19:06, during the rebuild. The `.olean` of
  `Chart/Theorem12.lean` is of 19:10:28, and the full rebuild was at 21946/22125 at 19:18. `comparator/last_run.log` is of
  17:15 and contains none of the new theorems. After the rebuild: `#print axioms` of the 7 new theorems, then the
  comparator on all 74. Until then these sentences are not true or not up to date:
  - `README.md:75` ("74 main theorems … are checked by" the comparator);
  - `comparator/README.md:48` ("all 67 theorems accepted");
  - `formalization.yaml:143` ("67 main theorems").

### Minor (documentation)
* **R2. `Defs.lean:239-241`** (same text in `CSChallenge.lean`). The title "Theorem 1.2 (corrected, general `Q`): the
  hypotheses" and "The hypotheses of the corrected Theorem 1.2" are out of date: (i)–(iv) are now hypotheses only of the
  conditional versions. Correction: "## Theorem 1.2 deduced from Lemmas 1.3 and 1.4: the hypotheses" and "The hypotheses of the
  conditional versions `theorem12_corrected*`; `CS.theorem12` needs none of (i)–(iii), see `SmoothEdgePotential` below."
* **R3. `Defs.lean:290`**, docstring of `EdgeGeometry`: "The geometric hypotheses of the corrected Theorem 1.2" → "… of
  `theorem12_corrected*`".
* **R4. `NOTEBOOK.md`, N-42**: "The inclusion is not formalized for general `Q`" is false now: it is
  `CS.droplet_subset_predroplet`. Correction: "The inclusion is `droplet_subset_predroplet`." The table row of N-42 (line 64)
  should have this name instead of "—".
* **R5. `Theorem12.lean:73`, `Main.lean:60`** and the copies `statements.lean:695`, `CSChallenge.lean:1276`: "`Var N(S_n(δ))`" is not the notation of the paper.
  Correction: "`Var N_{A_n(δ)}`".
* **R6. `Theorem12.lean:47-48`**: the limit is the leading term of Lemma 1.3 *for `z₀ = w₀`* only. Add "for `z₀ = w₀`".
* **R7. `Decay.lean:19-22`**: "used for the part of the droplet far from the boundary" is incomplete: (D) also gives the
  dominating function in the tube (`Limit.lean:374-382`, `exists_edgePsi_le`). Correction: "used for the deep part of the droplet
  and for the domination near the boundary".
* **R8. "with the hypotheses of the paper"** (docstrings of `theorem12*`): correct with the two readings of (2) below, which
  `Defs.lean:466-472` and `formalization.yaml` declare. I would add to the docstring of `theorem12`: "(`strictly
  subharmonic` is read as `ΔQ > 0`, `smooth` as `C²`)".
* **R9. Style.** `Defs.lean:500` has 124 characters (the current rebuild warns), `Main.lean:22` has 138: shorten both lines.

## 1. The statements

| Item | Paper | Lean | Result |
|---|---|---|---|
| area | `dA = dxdy/π` | `dA = (ofReal π)⁻¹ • volume` | same |
| Laplacian | `¼(∂ₓ²+∂ᵧ²)` | `qLap = Δ/4`, Mathlib's `Δ` on `ℂ` = `D²f(1,1)+D²f(i,i)` | same |
| law (3) | `∏_{i<j}|z_i-z_j|² ∏e^{-nQ}/Z_n` | `eigenvalueLaw` (product over `j ∈ Ioi i`) | same |
| variance | `Var N_A` | `evariance` of `∑ 𝟙_A(z_j)` under the law | same; not defined through the kernel |
| `h_n` (11) | `z + n⃗ t/√(2nΔQ(z))` | `edgeTube`, `|t| < |δ|`, cast in `ℝ` | same; no natural-number division |
| `A_n(δ)` (12) | `S∪S^δ` (`δ ≥ 0`), `S∖S^δ` (`δ < 0`) | `edgeDilation`, `if 0 ≤ δ` | same sign |
| normal | outward | `ν(γ s) = -iγ'(s)`, and `γ s + ρν ∈ S ↔ ρ ≤ 0` | outward, `γ` counterclockwise |
| `f(δ)` | `√(2π)∫_δ^∞ erfc(t)erfc(-t)/4` | `edgeProfile`; `.re` of a real number | same; `f(-∞)=1`, `f(0)=½`, `f(∞)=0` are proved |
| constant | `f(δ)/(2π√π)` | `edgeProfile δ / (2 * π * √π)` | same |
| measure | `dω` (wrong) | `μH[1]` on `frontier (droplet Q)` | arc length, as in N-08 |
| uniformity | `δ` in compacts | `TendstoUniformlyOn … atTop K` | same |

* **Finite values.** The growth (2) and continuity give an orthonormal system, so the law is a probability measure
  and the variance is finite (`N_A ≤ n`). The right side is finite (`lintegral_frontier_lt_top`), and `ofReal` cuts nothing
  because `edgeProfile_nonneg`. So the `toReal` form loses nothing and has the same content.
* **`n = 0`.** The variance is `0`; the `ℝ≥0∞` form is `⊤ * 0 = 0`, the real form `0/0 = 0`. It does not matter for the limit.
* **Binders.** In all statements `∂dA`, `∂μH[1]` close the integral before `≤`, `*` or `/`. In `Decay.lean` the Bochner integral
  is not a junk `0`: the integrand is integrable by `IsOrthonormalPolys.integrable`.
* **`edgePointC`**: `√(n * qLap Q z₀)` is the real root, cast to `ℂ`; `ξ` complex, as in Lemma 1.3.
* **`droplet`** is the support of the minimiser of `I_Q`; existence and uniqueness are proved. **`predroplet`** is `{Q̌ = Q}`, with `Q̌` the
  greatest element of the paper's class (`isGreatest_obstacle_twoSided`).
* **Comparator files.** By script: the body of `Defs.lean` is verbatim in `CSChallenge.lean`; the 74 statements with docstrings
  are verbatim in the project and in `CSChallenge.lean`; `config.json` lists 74 names.

## 2. The hypotheses, field by field

| Field | Paper (p. 2, 7) | Difference |
|---|---|---|
| `contDiff` | "`C²` on `ℂ`" | none |
| `growth` | `liminf Q/log|z|² > 1` | equivalent |
| `analytic` | real analytic near `S_Q` | **weaker** in Lean: only near `∂S_Q` |
| `qLap_pos` | "strictly subharmonic on a neighborhood of `S_Q`" | read as `ΔQ > 0`, and only on `S_Q`. See (a) |
| `predroplet_eq` | "equals the predroplet" | none |
| `boundary` | "simply connected, has a smooth boundary" | `C²` closed simple curve, `S_Q` on the inner side. See (b) |

(a) If "strictly subharmonic" allows isolated zeros of `ΔQ` (as `|z|⁴` at `0`), the Lean hypothesis is stronger. On `∂S_Q`
the paper itself divides by `√ΔQ` in (11), and in Theorem 1.1 it writes `ΔQ > 0`; so the reading is the natural one. It is
declared.
(b) A compact simply connected set with smooth (`C^∞`, or `C²`) boundary is a closed Jordan domain; the arc length
parametrisation with the counterclockwise orientation gives all fields of `IsEdgeParam`, and `side` holds by the tubular neighbourhood.
Conversely these fields and compactness exclude holes and several components. Only if "smooth" meant `C¹` would Lean ask more.

Nothing is hidden: `ν` is determined on `∂S_Q` and irrelevant elsewhere. Not vacuous: `smoothEdgePotential_ginibre`
has no hypotheses. `smoothEdgePotential_iff` has the same `ν` on both sides, and its forward direction is a real theorem (Riemann map,
Schwarz function, reflection), not a restatement.

## 3. Circularity

None found.
* `theorem12` → `theorem12_uniform` → `smoothEdgePotential_iff` → `theorem12_droplet_uniform` →
  `tendsto_numberVariance_edgeDilation`. Its hypotheses are all discharged in `Main.lean:51-56`: `hS` by `exists_edgeGeometry`, `hp` by
  `isOrthonormalPolys_orthoPolys`, `hL` by `tendsto_norm_corrKernel_edge`, `hD` by `exists_setIntegral_norm_sq_corrKernel_le`.
* The kernel is that of the orthonormal polynomials: the variance of the law becomes `kernelVariance (corrKernel …)` by
  `numberVariance_eq_kernelVariance`; the limit (L) uses the degree `< n` of `kernelPoly`, its reproducing property, and `hp`.
* The structures `IsEdgeModel`, `IsStripData`, `IsStripCutoff`, `IsSmoothMinorant`, `IsDecayExponent` contain auxiliary functions and
  estimates, none on the kernel, and each has an existence theorem.
* `EdgeKernelAsymptotics`, `EdgeOffDiagonalBound`, `EdgeLocalization`, `KernelEstimates` do not occur in `Edge/`.
* Text search in `CountingStatistics/`: no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `set_option`, `nolint`. The only
  `local instance`s are in `MatrixModel/`, outside this chain. Two unused hypotheses have a `_` name (`StripAux.lean:220`,
  `ChartBasic.lean:29`); harmless. No `sorry` or `axiom` declaration found in Tau Ceti by the same search.

## 4. Docstrings
True, except for R2–R7.

## 5. Numerics
`Var N_A = Tr(G - G²)`, `G` the Gram matrix of the orthonormal polynomials on `A_n(δ)`, exact up to quadrature. The error is of order
`n^{-1/2}`, so the last value is extrapolated with it. Scripts in `/tmp/claude-1000/s/421015493231/scratchpad/rv23`.

`Q = (|z|²-τ Re z²)/(1-τ²)`, droplet the ellipse with semiaxes `1±τ`; `Var/√n`:

| τ | δ | n=50 | 100 | 200 | extrapolated | arc length | harmonic |
|---|---|---|---|---|---|---|---|
| 0 | -0.7 | 0.45167 | 0.46205 | 0.46933 | 0.48691 | 0.48676 | 0.48676 |
| 0 | 0 | 0.27799 | 0.27926 | 0.28013 | 0.28222 | 0.28209 | 0.28209 |
| 0 | 0.6 | 0.10259 | 0.10139 | 0.10050 | 0.09835 | 0.09821 | 0.09821 |
| 0.5 | -0.7 | 0.56132 | 0.57248 | 0.58008 | 0.59845 | **0.59778** | 0.56206 |
| 0.5 | 0 | 0.34176 | 0.34333 | 0.34434 | 0.34676 | **0.34643** | 0.32574 |
| 0.5 | 0.6 | 0.12480 | 0.12369 | 0.12284 | 0.12081 | **0.12061** | 0.11341 |

The opposite sign of `δ` would give 0.095 and 0.572 in the rows `τ = 0.5`, `δ = ∓0.7, 0.6`: excluded.

In the elliptic case `ΔQ` is constant. For a test with `ΔQ` not constant on the boundary: `Q = |z²-c|²`, `c = 0.45`, droplet
`{|z²-c| ≤ 1/√2}`, `ΔQ = 4|z|²` (zero at the interior point `0`, so just outside `SmoothEdgePotential`); polynomials by a
numerical Gram–Schmidt process:

| δ | n and `Var/√n` | extrapolated | arc length | harmonic |
|---|---|---|---|---|
| -0.7 | 40, 80, 160: 0.59580, 0.62258, 0.64181 | 0.6882 | **0.68838** | 0.84073 |
| 0.6 | 30, 60, 120: 0.13037, 0.13307, 0.13489 | 0.1393 | **0.13890** | 0.16964 |

The limit (L) at the boundary point with parameter 1, `n = 100, 400`, extrapolated against the formula: `τ = 0.5`: 0.31759 / 0.31764
(`ξ = 0.4+0.3i`, `η = -0.2-0.5i`) and 0.32557 / 0.32562 (`ξ = -1`, `η = 0.3`); for `τ = 0`: 0.31768 / 0.31764 and 0.32549 / 0.32562.
