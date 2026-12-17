# rv9 — Referee report on M12e `EdgeTheorem` (corrected Theorem 1.2, conditional)

Reviewed: `blueprint/M12_EdgeTheorem.md` in full (§0 design proposal, §1–§13 including the proofs of
§2–§10), `blueprint/README.md` §2 (conventions), `CountingStatistics/Defs.lean`,
`CountingStatistics/EdgeTheorem.lean`,
`CountingStatistics/EdgeTheorem/{Defs,Curve,Tube,Profile,Near,Lemma61,Lemma63,Conformal,Disc}.lean`, at
commit `73572cd` (branch `rv/rv9-edge-theorem`). References: printed PDF `literature/2026JLMS.pdf`
(p. 30 of 35 checked), TeX `literature/MarzoMolagOrtegaCerdaApril6.tex` (Section 6, Lemmas 1.3/1.4),
the corrected paper (Section 6, Lemmas 1.3/1.4; read-only, not copied), [AmHeMa2] = Ameur–Hedenmalm–
Makarov, *Berezin transform in polynomial Bergman spaces*, arXiv:0807.0369v4 (§3.5, Prop. 3.6 read);
[Ameur 2013] *Near-boundary asymptotics for correlation kernels* **not consulted** (no arXiv version
found). NOTEBOOK N-05, N-07, N-08, N-10, N-15, N-17, N-18, N-21, N-23, N-29, N-30.

## Summary verdict

* **Design §0 (hypothesis bundle and pins): APPROVE WITH CHANGES.** No blocker. One major, documentation
  only (F1: the justification of (iii) cited in the design is wrong — [AHM2, Prop. 3.6] gives only the
  exterior half of the localization); no Lean statement needs to change.
  The bundle (i) `EdgeKernelAsymptotics`, (ii) `EdgeOffDiagonalBound` (and `EdgeSzegoBound`),
  (iii) `EdgeLocalization`, (iv) `EdgeGeometry` + `IsBoundaryAngle` is **satisfiable**: for
  `Q = |z|²` (hence every `Q_R = |z|²/R²` by the exact dilation invariance), with the Lean quantifier
  orders, (iv) holds (by hand) and (i)–(iii) and the literal `EdgeSzegoBound` are confirmed with the
  exact kernel (§A below: errors/ratios decay or stay bounded as `n` grows, and the dominant error
  terms match the analytic arguments of doc §0.6; a numerical check is evidence, not a proof). (i) also holds numerically for
  the elliptic Ginibre ensemble `τ = 0.5`, where `|φ'| ≠ 1`, and the check discriminates the
  normalisation `L/|φ'|` from `L·|φ'|`.
* **Main statements: OK.** True given the hypotheses (the proof route of §1/§10 is sound, all helper
  statements I checked are true); for `Q_R` the conclusion of `theorem12_corrected` is literally
  `theorem12_ginibre` after `frontier_closedBall (0 : ℂ) hR.ne'`.
* **Faithfulness: OK** for the statements; the status of (iii) is misdescribed (F1).
* **Binders:** `scripts/check_binders.py CountingStatistics`: 0 binders to review. Every integral of
  the hypothesis structures and main statements read by eye: `edgeDecay` (`exp(...) + ∫ t in Ioi 0,
  t * exp(...)`, the `+` is before the binder), `edgeFarPart` (parenthesised `if`), `edgeLimit`,
  `edgeTriple_eq_ofReal` (parenthesised), the `∫⁻ … ∂μH[1]` of the conclusions: all correct.
  `#print CS.EdgeKernelAsymptotics` with `pp.parens` (scratch `Parse.lean`) confirms
  `Real.exp ((-(‖…‖ ^ 2)) / 2)` (negative exponent) and `((C * √n) / ‖φ z₀ conj φ w₀ - 1‖) * edgeDecay …`.
* **Module (helpers, proofs in the doc): minor fixes** (F2–F6, F9; no false helper found). The
  proofs of §2–§10 were read: complete and correct as far as checked (constants of §2.9, §3.6, §4.4,
  §6.4, §8.4 re-derived); 26 Mathlib names cited in §2–§9 spot-checked by `grep` (all exist, e.g.
  `IsCompact.exists_cthickening_subset_open`, `lintegral_image_eq_lintegral_abs_det_fderiv_mul`,
  `Real.mul_le_sin`, `Complex.norm_exp_I_mul_ofReal_sub_one`, `AddCircle.lintegral_preimage`,
  `HasDerivAt.complexToReal_fderiv`, `Complex.coe_basisOneI_repr`, `IsCompact.exists_infDist_eq_dist`,
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`,
  `Measurable.lintegral_prod_right'`, `integral_Ioi_rpow_of_lt`, `IsCompact.exists_forall_le'`).
  README §2: Lean lines ≤ 100 characters, headers and docstrings present, `ℝ≥0∞` limits with the
  normalisation of §2.8, `dA`/`qLap` conventions respected.

## A. Consistency / non-vacuity of the hypothesis bundle (priority 1)

Scripts and raw outputs: `/tmp/claude-1000/s/569030443773/scratchpad/rv9/` (`lemma13_ginibre.py`,
`lemma14_ginibre.py`, `loc_ginibre.py`, `szego_ginibre.py`, `ell.py`, `lemma13_ell.py`,
`ell_disc.py`, outputs `l14.out`, `l13ell_B2.out`). Kernel for `Q = |z|²`, `dA = dx dy/π`:
`|𝒦_n(z,w)|/n = e^{-n|z-w|²/2} |Q(n, n z w̄)|` (`Q` the regularised upper incomplete Gamma,
`mpmath.gammainc`, cross-checked against the direct sum `e^{-x} Σ_{j<n} x^j/j!`).

### A.1 (iv) and `φ` for `Q_R` (by hand) — TRUE

`γ(s) = R e^{is/R}`: `‖γ'‖ = 1`; `-iγ'(s) = e^{is/R} = γ(s)/R = ν(γ s)` (outward, `γ` counterclockwise);
`γ s + ρ ν(γ s) = (R+ρ)e^{is/R} ∈ D̄(0,R) ⟺ ρ ≤ 0` for `|ρ| < R`; `range γ = sphere 0 R = frontier
(closedBall 0 R)`; `qLap(|z|²/R²) = (Δ|z|²/4)/R² = 1/R²` (Mathlib `Δ|z|² = 4`); `τ(s) = s/R`,
`φ(γ s) = e^{i s/R}`, `τ' = 1/R = |φ'|`, `τ(s + 2πR) = τ(s) + 2π`. Jacobian check: `Im(conj γ' γ'') = 1/R`,
`det DΨ = -(1 + ρ/R)`, area element `(1 + ρ/R) ds dρ` (outward `ρ > 0`) — correct sign
(NOTEBOOK candidate 1 confirmed). Dilation invariance of (i)–(iii): `|𝒦^R_n(Rz,Rw)| = R^{-2}|𝒦_n(z,w)|`,
`√(nΔQ_R) L/|φ'| = √n L`, `|z₀ - w₀| ≤ B r_n` becomes `B/R`, `infDist` scales by `R`; since (i)–(iii)
quantify over all `B`, `A`, and `∃ M`, `R = 1` suffices.

### A.2 (i) `EdgeKernelAsymptotics`, Ginibre — TRUE (error `O(√(log n)/√n)`, far inside `C log³n/√n`)

Exact Lean region: `z₀ = e^{iθ}`, `w₀ = 1`, `|e^{iθ} - 1| ≤ B√(log n/n)`, `|ξ|, |η| ≤ B√(log n)`
(17³ grid), main term with `L = iθ`, `|φ'| = 1`, `ΔQ = 1`.

| B | n | sup err | err·√n | err·√n/log n | err·√n/log³n | argmax `(√n θ, ξ, η)` |
|---|---|---|---|---|---|---|
| 1 | 100 | 0.177 | 1.77 | 0.38 | 0.018 | (1.61, −2.15, −2.15) |
| 1 | 400 | 0.0959 | 1.92 | 0.32 | 0.0089 | (1.53, −2.45, −2.45) |
| 1 | 1600 | 0.0516 | 2.06 | 0.28 | 0.0051 | (1.53, −2.72, −2.72) |
| 1 | 6400 | 0.0277 | 2.22 | 0.25 | 0.0033 | (1.48, −2.96, −2.96) |
| 2 | 100 | 0.392 | 3.92 | 0.85 | 0.040 | (1.89, −4.29, −4.29) |
| 2 | 400 | 0.203 | 4.06 | 0.68 | 0.019 | (1.53, −4.90, −4.90) |
| 2 | 1600 | 0.105 | 4.19 | 0.57 | 0.010 | (1.36, −5.43, −5.43) |
| 2 | 6400 | 0.0565 | 4.52 | 0.52 | 0.0067 | (1.48, −5.92, −5.92) |

The worst point is deep inside (`ξ = η = -B√log n`) at `√n θ ≈ 1.5`; the error is the term
`½ nθ²(ξ+η)/√n` of `n|z - w|²/2` that the main term omits, i.e. `≈ (√nθ)² e^{-(√nθ)²/2} B√(log n)/√n`
(value `0.054` predicted vs `0.0565` observed at `B = 2`, `n = 6400`). Signs, `√(nΔQ)` (not `√(2nΔQ)`),
`qLap = Δ/4`, `dA = vol/π`, the principal `log` and the outward `ν` are all consistent with the exact
kernel (a wrong sign of `ν` or of the `L²` term would give an `O(1)` or growing error).

### A.3 (i) for elliptic Ginibre (`Q = (|z|² - τ Re z²)/(1-τ²)`, `τ = 0.5`) — TRUE numerically

Kernel by the scaled-Hermite recurrence `ψ_{j+1} = √(n/(j+1)) z ψ_j - τ√(j/(j+1)) ψ_{j-1}`,
`ψ_0 = √(n/√(1-τ²))` (orthonormal for `e^{-nQ} dA`; checks: `𝒦_n(0,0)/n = 1/(1-τ²) = ΔQ` to 15 digits,
edge density `/(nΔQ) → ½`, float64 vs 50-digit `mpmath` agree). Boundary `z(t) = e^{it} + τe^{-it}`,
`φ(z(t)) = e^{it}`, `|φ'| = 1/|1 - τe^{-2it}|` (2 at the vertex `t = 0`, 2/3 at `t = π/2`), outward
`ν ∝ e^{it} - τe^{-it}`, `L = i(t₀ - t₁)`.

| B | n | sup err (t₀ ∈ {0, π/4, π/2}) | err·√n/log³n |
|---|---|---|---|
| 1 | 100 / 200 / 400 / 800 / 1600 | 0.744 / 0.671 / 0.537 / 0.411 / 0.292 | 0.076 / 0.064 / 0.050 / 0.039 / 0.029 |
| 2 | 100 / 400 (saturated: `lhs ≈ 0.99`, `main ≈ 0.01`) | 0.979 / 0.973 | — |
| 2 | 1600 / 3200 / 6400 / 12800 (vertex `t₀ = 0`, worst case) | 0.669 / 0.487 / 0.324 / 0.206 | 0.067 / 0.052 / 0.039 / 0.028 |

For `B = 2` the two smallest `n` are saturated at the trivial size `≈ 1` and carry no information; the
four informative points decay (ratio `≈ 1.4–1.6` per doubling of `n`). So (i) is *consistent with*
the data for `B = 2` and clearly true for `B = 1`; a numerical check cannot do more.

Discrimination test (`ell_disc.py`, `B = 1`): sup error of the Lean main term vs. the same with
`|φ'(z₀)|` inverted (`L·|φ'|` instead of `L/|φ'|`):

| base point | n = 200 | 800 | 3200 |
|---|---|---|---|
| `t₀ = π/2` (κ ≈ 0.22), Lean form | 0.0234 | 0.0117 | 0.0055 |
| `t₀ = π/2`, `|φ'|` inverted | 0.484 | 0.526 | 0.539 |
| `t₀ = 0` (vertex, κ = 6), Lean form | 0.657 | 0.411 | 0.200 |
| `t₀ = 0`, `|φ'|` inverted | 0.975 | 0.894 | 0.857 |

So the normalisation of (i) is the right one (arc length, N-08) and the error decays like `1/√n`
(times `κ B√log n`): the main term ignores the curvature factor `1 - κρ` between the two normal
segments, which is a lower-order term, large at the vertex for moderate `n`. Consistent with N-08's
variance table.

### A.4 (ii) `EdgeOffDiagonalBound`, Ginibre — TRUE numerically (constant bounded as `n → ∞`, `n₀` grows with `B`)

Ratio `|𝒦_n(z,w)| / (√n |e^{iθ}-1|⁻¹ edgeDecay(½,½,ξ,η))` (closed form for `g₁ = g₂`), region
`|e^{iθ}-1| ≥ A√(log n/n)` (geometric `θ` grid up to `π`), `|ξ|,|η| ≤ B√(log n)`:

| A | B | n = 100 | 400 | 1600 | 6400 |
|---|---|---|---|---|---|
| 0.3, 2/π, 2 | 1 | 0.544 | 0.533 | 0.497 | 0.462 |
| 0.3, 2/π, 2 | 3 | 38178 | 8948 | 818 | 78.1 |

(the sup is the same for all three `A`: attained at `θ = π`, `ξ = η = B√log n`). The large `B = 3`
values are explained exactly by the cubic Taylor term of `n log|z|²` outside the droplet: the true
Szegő-regime decay is `e^{-2b² + n(2log(1+x) - 2x - x²) + …}`, `x = b/√n`, vs `e^{-q(0)} = e^{-2b²}` in
`edgeDecay`; the factor `e^{n(2log(1+x)-2x-x²)+2b²}` is `1.8·10⁵, 3.2·10⁴, 2520, 220, 8.8` at
`n = 10², 4·10², 1.6·10³, 6.4·10³, 10⁵` (ratio/factor ≈ 0.2–0.36, stable). It is
`e^{O(B³ log^{3/2} n/√n)} → 1`, so for each `B` there are `C, n₀` (the Lean quantifier order) — but
`n₀` must grow with `B`. The threshold regime `|e^{iθ}-1| ≈ A r_n` with `ξ` inside, `η` outside
(the regime of N-18) is covered by the grid and is harmless (analytically: both sides
`≍ n e^{-2b²}/θ√n`).

### A.5 `EdgeSzegoBound` (literal corrected Lemma 1.4), Ginibre — TRUE numerically

Ratio `(|𝒦_n|/√n) / (szegoNorm(z,w) · edgeDecay)`, `szegoNorm = 1/(2π|z w̄ - 1|)`, over
`θ ∈ {0} ∪ [10⁻³, π]`, `|ξ|,|η| ≤ B√log n` (including the diagonal `z₀ = w₀`, the guard excluding
only `z w̄ = 1`): sup `4.26, 3.80, 3.36, 3.03` (`B = 1`) and `136, 68, 28, 12.8` (`B = 2`) at
`n = 100, 400, 1600, 6400`; decreasing (same cubic effect). So the bridge
`edgeOffDiagonalBound_of_szego` has a satisfiable premise.

### A.6 (iii) `EdgeLocalization`, Ginibre — TRUE (for `M ≳ 1.5`)

Exact radial formula (angular orthogonality, as in N-29): with `P_j(X) = ℙ(Γ(j+1)/n ∈ {r² : r ∈ X})`,
`A = A_n(δ)` (disc of radius `1 + δ/√(2n)`), `N = {||z| - 1| < M√(log n/n)}`,
`edgeFarPart = Σ_{j<n} [P_j(A)P_j(Aᶜ) - P_j(A∩N)P_j(Aᶜ∩N)]`. Values of `n^{-1/2} edgeFarPart`
for `n = 10², …, 10⁷`:

| M | δ = −3 | δ = 0 | δ = 3 |
|---|---|---|---|
| 0.5 | 0.44 … 0.564 (≈ the whole variance up to 10⁷) | 3.9e-2 → 9.4e-4 | 4.9e-6 → 2.4e-6 |
| 1 | 0.42 → 1.6e-3 | 4.2e-4 → 1.6e-9 | → 6e-17 |
| 1.5 | 2.7e-2 → 4.2e-9 | → 0 | → 0 |
| 2 | 2.8e-4 → 0 | → 0 | → 0 |

(sanity: the total `Var/√n` at `n = 10⁶` is `0.56299, 0.28207, 2.39e-6` vs `f(δ)/√π = 0.56419,
0.28209, 2.37e-6`). For fixed `M` and `δ` the limit is `0` as soon as `M√(log n) ≫ |δ|`, so `∃ M, ∀ δ`
holds (any `M ≥ 1.5` already decays at practical `n`; `M = 0.5` only for `n ≳ 10⁸` at `δ = -3`).

**Conclusion of §A:** the hypothesis set is consistent (non-vacuous) for the dilated Ginibre
ensembles, with the exact quantifier orders of the Lean statements; the main theorems then reduce to
the proved `theorem12_ginibre`. Formal non-vacuity of (i)–(iii) remains open (doc §13.2), see F7.

## B. Truth of the main statements and junk values (priority 2)

* Proof route (§1, §10): `Var = kernelVariance` (M01b, `A_n(δ)` measurable by `isClosed` + tube
  measurability); `edgeNear ≤ Var ≤ edgeNear + edgeFarPart(M, δ_n)` — checked: `z ∉ N` ⇒
  `infDist z ∂S ≥ ε_n/√(na₁) = M√(log n/n)` (nearest point, `a(s) ≤ a₁`); `edgeFarPart(δ) ≤
  edgeFarPart(-D) + edgeFarPart(D)` — checked case by case (far point outside the `D`-tube since
  `infDist < D/√(2na₀) ≤ M r_n`, and `A_n(-D) ⊆ A_n(δ) ⊆ A_n(D)`); near part in coordinates with
  Jacobian `(1 ± K|ρ|)/√(na)` and `π²` (from `dA = vol/π`); Lemma 6.1 from (i) with `B ≥ max(E, 1/m)`;
  Lemma 6.3 from (ii) with `A = 2/π` (`|e^{iα}-1| ≥ (2/π)max(r_n, m|s-s'|)` on the window,
  `∫ max(r, m|x|)^{-2} = 4/(mr)`, `∫∫_{ξ<δ<η} edgeDecay² < ∞` uniformly); Lemma 6.2 sequential;
  constant `π⁻²·¼·edgeLimit(δ/√2) = f(δ)/(2π√π)` (proved). All consistent; no gap found.
* For `Q_R`: hypotheses `S = closedBall 0 R`, `ν = (· / R)` are exactly those of `theorem12_ginibre`;
  the conclusions agree after `frontier_closedBall`.
* Junk values: `x/0` cannot occur in (i) (`qLap > 0` on `∂S`) nor in (ii) for `n ≥ n₀ ≥ 2` (the
  threshold `A r_n > 0` excludes `φ(z₀) conj φ(w₀) = 1`; at `n = 1`, `r_n = 0` and the bound would force
  `𝒦_1 = 0` on the diagonal, but `n₀` is existential); `szegoNorm` guarded; `edgeDecay`'s Bochner
  integral is of an integrable Gaussian when `g₁ + g₂ > 0`, which `IsBoundaryAngle` guarantees
  (`|φ'| = τ' > 0`); with junk `g = 0` the integral would be `0` and the hypothesis *stronger*, so not
  exploitable; `(ofReal √0)⁻¹ = ⊤` irrelevant for limits; `log 1 = 0` makes `N = ∅` and the far part
  everything at `n = 1`, harmless. No `toReal`, no `sqrt` of negatives reachable.

## C. Findings

**F1 (major, documentation of the design; no Lean change) — the justification of (iii).**
`EdgeTheorem/Defs.lean:30–31` and `:124` (docstrings), `EdgeTheorem.lean:21`, doc §0.1 table (l. 59),
§0.4 (iii) and §11 (l. 1187) attribute the localization to "[AHM, Prop. 3.6] and [Ameur]". I read
[AmHeMa2, §3.5, Prop. 3.6] (arXiv:0807.0369v4): it is the one-point bound
`K_{m,n}(z,z) e^{-mQ(z)} ≤ C m e^{-m(Q(z) - Q̌_τ(z))}` (3.2) and its Cauchy–Schwarz consequence (3.3)
for `|K_{m,n}(z,w)|²`; since `Q = Q̌` on the droplet, it says nothing for points inside `S`. It gives
only the **exterior half** of (iii): with `Q - Q̌ ≥ c d(w,S)²` near a smooth boundary,
`𝒦_n(w,w) ≤ Cn e^{-cn d(w,S)²}`, which controls the pairs with `w` outside at distance `≥ M√(log n/n)`.
The **interior half** — `z ∈ A_n(δ)` at depth `d(z) ≥ M√(log n/n)` paired with `w ∈ A_n(δ)ᶜ` near the
edge — needs a near-edge off-diagonal estimate that Prop. 3.6 does not contain. ([Ameur 2013] was not
consulted, so I cannot say whether it contains one.) The corrected paper itself says the step "relies
on the near-edge estimates of [AHM2] and [Ameur], which we use without proof", and the printed text
calls Prop. 3.6 "a version of (17)", which it is not. What suffices (my estimates, with
`∫_z |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)` and the exterior bound to restrict `w` to a layer of width
`o(√(log n)/√n)`): either decay in `|z - w|` itself near `∂S`, `|𝒦_n(z,w)| ≤ Cn e^{-c√n|z-w|}` (even
exponential works: the far part is `O(√n · polylog n · e^{-2cM√log n}) = o(√n)`), or Gaussian decay in
the depth, `|𝒦_n(z,w)| ≤ Cn e^{-cn d(z)²}` (far part `O(n^{1-cM²})`, which is why `M` must be large).
A bound of the form of (17), `e^{-c√n min(d(z), |z-w|)}`, is **not** enough even if uniform down to
`d(z) ≍ √(log n/n)`: it does not decay along `∂S`, and integrating `z` over the whole layer of depth
`≥ M√(log n/n)` gives `n^{3/2} e^{-2cM√log n}` per `w`, i.e. a far part `O(√n)`, not `o(√n)`.
(iii) is true for Ginibre (A.6) and is the right external input; the problem is only the citation.
**Fix:** in all the places listed, replace the attribution by "(iii): the localization claim of
p. 32–33, which the paper uses without proof (attributed there to [AHM2, Prop. 3.6] and [Ameur]; Prop.
3.6 gives only the exterior decay `𝒦_n(w,w) ≤ Cn e^{-n(Q - Q̌)(w)}`)"; in §0.4 add the two sufficient
routes above; record as NOTEBOOK candidate 9 (below) and correct N-23's "near-edge Gaussian decay of
[9, Prop. 3.6]".

**F2 (minor, optional — weaker hypothesis) — quantifier order of (iii)** (`EdgeTheorem/Defs.lean:127–129`).
`EdgeLocalization` is
`∃ M > 0, ∀ δ, …`; the proof uses it only at `δ = ±D` and `edgeFarPart` is antitone in `M`. The
weaker `∀ δ, ∃ M > 0, …` suffices (take `max(M(-D), M(D))`; one extra helper
`edgeFarPart_antitone : M ≤ M' → edgeFarPart … M' n δ ≤ edgeFarPart … M n δ`). Both forms are
faithful (the paper picks `M` once); adopt only if the coordinator prefers the weaker hypothesis.

**F3 (minor, documentation) — `φ` is not tied to the conformal map** (`EdgeTheorem/Defs.lean:78–83`).
`IsBoundaryAngle` constrains `φ` only on `∂S` (values `e^{iτ}` and `|φ'| = τ'`). (i) sees `φ` only
through `(τ(s) - τ(s'))/τ'(s)`; if `τ'` is Lipschitz this is `(s - s')(1 + O(|s - s'|))`, so any such
`τ` gives the same main term up to `O(log^{3/2} n/√n)` (the main term is Lipschitz in `θ` with a uniform
constant); with only the `C¹` of `IsBoundaryAngle` the difference is `√(log n)·ω_{τ'}(B r_n)` for the
modulus of continuity `ω_{τ'}`, not necessarily `O(log³n/√n)`. For the true (analytic) `φ` all this is
moot. (ii) sees it through
`g = τ'/(2√ΔQ)` and `|e^{iΔτ} - 1| ≍ |z₀ - w₀|`. The theorems are therefore "for some `φ` with (i), (ii)"
— a stronger statement, and sound. State this in §0.4 so that later readers do not look for an
identification of `φ` with the exterior map (and do not add one).

**F4 (minor, optional) — `hQ : Continuous Q`** (`EdgeTheorem.lean:113, 132, 146`) is used only for the measurability of `𝒦_n`
(`continuous_corrKernel`); `Measurable Q` would do. Harmless for the paper's `C²` potentials; keep
if a `measurable_corrKernel` helper is not wanted.

**F5 (minor, optional) — uniform corollary in the pinned Ginibre shape** (`EdgeTheorem.lean:113`). Add
`theorem12_corrected_tendstoUniformlyOn` (`TendstoUniformlyOn (fun n δ => (numberVariance …).toReal /
√n) (fun δ => edgeProfile δ / (2π√π) * ∫ √ΔQ dℋ¹) atTop K` for compact `K`), derived from the sequential
form (continuity of `edgeProfile`, finiteness of the limit), so that the general theorem visibly
specialises to both pinned `theorem12_ginibre` and `theorem12_ginibre_uniform`.

**F6 (info) — `EdgeGeometry` admits unbounded `S`** (`EdgeTheorem/Defs.lean:68`). E.g. `S = {|z| ≥ 1}`, `ν(z) = -z`,
`γ(s) = e^{-is}` satisfies (iv). Not a soundness issue: `Var N_{Aᶜ} = Var N_A`, so the conclusion would
read `f(δ)` where the truth is `f(-δ)`, and indeed (i) fails for such `S` (its main term is not invariant
under `(ξ,η) ↦ (-ξ,-η)`). The orientation is carried by (i); no change needed ("compactness is not
needed" is correct). Optionally say so in §0.4 (iv).

**F7 (info) — Requests §13.2 (doc l. 1951; formal non-vacuity), cost of (iii) for Ginibre.** (iii) for `Q_R` is
cheaper than "~800 lines": the far part has the same radial structure as M13's exact variance formula
(`edgeFarPart = Σ_j [P_j(A)P_j(Aᶜ) − P_j(A∩N)P_j(Aᶜ∩N)]`), and each summand is
`≤ P_j(A∖N)P_j(Aᶜ) + P_j(A∩N)P_j(Aᶜ∖N) ≤ e^{-cM² log n}` by the Gamma/Poisson Chernoff tails already used
in M13 (the two thresholds are `≥ M√(n log n)` apart), so `edgeFarPart ≤ n^{1-cM²}`. Needs a radial
generalisation of M13's diagonal Gram-matrix lemma (indicator of `|z|`, `|w|`); I would estimate
300–500 lines. (ii) and especially (i) remain hard (uniform incomplete-Gamma asymptotics for complex
argument), as the doc says.

**F8 (info) — sizes of the constants** (doc §0.6, l. 281–312). (ii)/(ii-literal) for Ginibre need `n₀` growing with `B`
(cubic term, A.4); (i) for elliptic Ginibre has a large curvature constant at high-curvature points
(error `0.2` at `n = 3200` at the vertex for `τ = 0.5`). Both are compatible with the `∀ B ∃ C n₀` form;
worth one sentence in §0.6 so that nobody tries to make (i) or (ii) uniform in `B`.

**F9 (minor, interface) — the "verbatim move" into `Defs.lean`** (doc §0.3, Requests 1;
`EdgeTheorem/Defs.lean:35, 82`). `EdgeTheorem/Defs.lean` opens `Complex`; `Defs.lean` does not (it
opens `MeasureTheory Metric Set Filter Polynomial`). `IsBoundaryAngle.map_eq` uses `cexp`, which is a
`scoped notation` of the `Complex` namespace (`Mathlib/Analysis/Complex/Exponential.lean:70`), and the
bare `I`. Moved verbatim, it does not elaborate. **Fix:** write
`map_eq : ∀ s, φ (γ s) = Complex.exp (τ s * Complex.I)` (and keep `Complex.log` qualified, as it
already is) rather than opening `Complex` in `Defs.lean` (which is copied into `CSChallenge.lean`).

No false helper found. Spot checks (all true): `norm_exp_sub_one_ge` (for `|α| > π` use
`2π - |α| ≥ m(L - |s - s'|) ≥ mL/2`), `norm_mul_ofReal_sub_one_ge` (`|ut-1|² - t|u-1|² = (t-1)²`),
`norm_tube_sub_ge`, `det_tubeDeriv` (`det = Im(conj a · b) = -(1 + ρ Im(conj γ' γ''))`),
`exists_coord` (global nearest point), `mem_edgeTube_iff`, `edgePoint_mem_edgeDilation` (all sign cases
of `δ`, `ξ`), `edgeFarPart_le`, `kernelVariance_le_edgeNear_add`, `edgeIntegrand_mem_of_abs_sub_le`,
`edgeKernelProfile_le_one`, `edgeTriple_le_add` (one strip of width `|δ-δ'|` suffices; `8π` is safe),
`edgeDecay_sq_le` (Gaussian decay in `ξ` when `η ≥ -D`), `lintegral_inv_max_sq_le` (`= 4/(mr)`),
`lemma13_coord` (`|τ s - τ s'| ≤ r_n ⇒ |γ s - γ s'| ≤ r_n/m`, principal `log`), `deriv_comp_eq`,
`deriv_mul_normal`, `isBoundaryAngle_disc`, `edgeGeometry_disc`, `qLap_ginibre_dilate` (also `R = 0`).

## D. Faithfulness (priority 3)

* (i) is the corrected Lemma 1.3 literally (`HeWeGen`, real `ξ, η`, principal `log`, additive
  `O(log³n/√n)`, "uniformly for `O(·)`" read as `∀ B ∃ C n₀`) — not stronger.
* (ii) base-point form is implied by the literal corrected Lemma 1.4 (`edgeOffDiagonalBound_of_szego`,
  proof in §8 correct; needs `φ` holomorphic near `∂S`, which holds for the conformal map of a real
  analytic boundary). `∀ A > 0` is the natural reading; only `A = 2/π` is used.
* (iii): see F1/F2. "For every `δ`" is the paper's own claim (even uniform in `δ`); only `±D` used.
* (iv): weaker than the paper (C² instead of smooth; compactness not used).
* Nothing that the paper proves is assumed: Lemma 6.1, 6.2, 6.3, the second fact of p. 33, the
  Jacobian, the injectivity of `h_n` and the uniformity in `δ` are all proved in the module.

## E. NOTEBOOK candidates (doc §12)

1. (T) Jacobian sign, p. 30 — **confirmed against the printed PDF** (p. 30 of 35, display after
   "the Jacobian of the transformation `z = h_n(z₀, ξ)`": `(|φ'(z₀)|/√(2nΔQ(z₀)))(1 - κ(z₀)ξ/√(2nΔQ(z₀)))`,
   "`κ(z₀)` is the curvature at `z₀`"); with `κ > 0` for convex `S` the factor is `1 + κρ` (disc:
   `1 + ρ/R`). The printed text does not fix the sign convention of `κ`; record "with `κ > 0` where
   `S_Q` is convex".
2. (C) inverse function theorem ⇒ only local injectivity — **confirmed**.
3. (S) additive error handled pointwise (`P ≤ 1`) — **confirmed** (`|erfc(x+iy)| ≤ 2e^{y²}`).
4. (C/G) uniformity in `δ` — **confirmed** (one strip already suffices for the Lipschitz bound).
5. (S) Lemma 6.3 without `2π cot(r/2)` — **confirmed**.
6. (C) normalised vs Euclidean "near the edge" — **confirmed**.
7. (C) base-point form of Lemma 1.4 — **confirmed** (formalisation note).
8. (C) angular substitution `θ = √(nΔQ)(τ(s)-τ(s'))/τ'(s)` — **confirmed**.

New:

9. **(G) p. 32–33, the localization (refines N-23; F1).** "There is a version of (17) (Proposition
   3.6 in [AmHeMa2]) that essentially tells us that points at distance `M√(log n/n)` from the boundary
   are negligible": [AmHeMa2, Prop. 3.6] (arXiv:0807.0369v4, §3.5) is the one-point bound
   `K(z,z)e^{-mQ} ≤ Cm e^{-m(Q - Q̌)}` and its Cauchy–Schwarz consequence, not a version of (17); it
   controls only points *outside* the droplet. The interior half (a point at depth `≥ M√(log n/n)`
   paired with a point near the edge) needs decay in `|z - w|` near `∂S` (exponential suffices) or
   Gaussian decay in the depth; a bound of the form `e^{-c√n min(d(z),|z-w|)}` gives only `O(√n)`.
   For Ginibre the localization holds with any `M ≳ 1.5` (exact radial formula, rv9 §A.6).
10. **(S) numerical support for the corrected Lemmas 1.3/1.4 (N-05, N-07, N-17):** Ginibre, exact
   kernel, Lean region: Lemma 1.3 error `≈ 0.25–0.5 · log n/√n` (`B = 1, 2`, `n ≤ 6400`); elliptic
   Ginibre `τ = 0.5`: error `→ 0` like `1/√n` (large constant at the vertex, curvature term), while
   the variant with `|φ'|` inverted has `O(1)` error; Lemma 1.4 (base-point and literal Szegő form)
   bounded, with `n₀` growing with the `O(√log n)` constant `B` because of the cubic term
   `e^{O(B³ log^{3/2}n/√n)}`.

## F. Process notes

* Statements read from the built `.olean`s (`#print`, `pp.parens`): identical to the doc's §0.3.
* Mathlib names: 26 spot-checked (all exist); Tau Ceti names only through the proved parts (the
  scaffold builds).
* Elliptic vertex run at `n = 6400, 12800`: `ell_vertex.py`, output `ell_vertex.out`.
