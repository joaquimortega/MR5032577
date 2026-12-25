# Notebook

Mistakes, gaps, clarifications and possible simplifications found in

> J. Marzo, L. Molag, J. Ortega-Cerdà, *Universality for fluctuations of counting statistics of
> random normal matrices*, J. London Math. Soc. (2) **113** (2026), e70462 (MR5032577)

while formalizing it. Page numbers are those of the printed PDF ("p. k" = page k of 35);
equations are numbered as printed, (1)–(31) (the closed form of p. 17 is unnumbered). Entries are numbered N-xx (source) and I-xx
(implementation log: approved changes of frozen statements). Classification: **E** error,
**G** gap, **T** typo or slip, **C** clarification, **S** simplification.

Every entry was checked against the printed PDF. Sources: the coordinator's reading; the
independent referee audit `reviews/rv0_paper_audit.md` (cited as rv0 §X, with the full
computations and the numerical scripts); the report of J. Ortega-Cerdà (N-17); the blueprint
authors (module documents `blueprint/Mxx_*.md`, section "NOTEBOOK candidates"). The column
"Lean" names the formal statement that settles the entry, when there is one.

## Summary

| Entry | Page | Kind | Subject | Lean |
|---|---|---|---|---|
| N-01 | 21–29 | **E** | Constant `1/(2π√π)` in Prop. 5.1, Lemmas 5.4–5.7 should be `1/(π√π)`; Thm 1.1 is right by a compensating omission of the `½` of (9) | `prop51`, `prop51_printed_false`, `prop51_printed_false_ginibre` |
| N-02 | 12–13 | **E** | The definition of `[f]^ω_BV` computes the variation of `fω`; the `dA` normalisation; the justification of (23) | `weightedVariation` (Defs) |
| N-03 | 21 | **E** | Prop. 5.1 needs `supp f ⊂ K ⋐ S̊_Q` | `prop51` |
| N-04 | 21, 29 | **G** | Lower bound: `limsup` written where `liminf` is needed; the case `[f]_BV = ∞` is not covered | `prop51` |
| N-05 | 8 | **E** | Lemma 1.3: wrong sign of the `L²` term (and a missing cross term) | `lemma13_printed_false` |
| N-06 | 17–18 | **E** | The closed form of `∫_0^∞ e^{-(a+t)²-(b+t)²+iβt} dt` and (27) | `integral_exp_quadratic_eq_erfc`, `integral_exp_quadratic_eq_erfc_printed_false` |
| N-07 | 9, 20–21 | **E** | Lemma 1.4 is false inside the droplet (`Re ξ ≪ 0`); `∫ t e^{-2(x+t)²} dt ≠ O(e^{-2x²})` | `lemma14_printed_false`, `lemma14_integral`, `lemma14_integral_not_isBigO` |
| N-08 | 1, 7, 29–31 | **E** | **Theorem 1.2: the harmonic measure must be arc length** | `theorem12_printed_false` |
| N-09 | 16–17 | **E** | Lemma 4.2: the endpoint term is missing (false at `ξ = η = 0`); uniformity "for `ξ, η ∈ ℂ`" | `lemma42`, `lemma42_printed_endpoint_false`, `lemma42_printed_false` |
| N-10 | 30, 32–33 | **G** | Thresholds on `d(z₀,w₀)` leave a band uncovered; linear vs circular distance | `lemma63_integral` |
| N-11 | 21–22 | C | Lemma 5.2: "uniformly for `n = 1, 2, …`" and the exponent `n^{2-εδ}` | `exists_pairEnergy_gaussEnergy` |
| N-12 | 12 | **E** | (21) drops a relative error `O(|z-w|)`; it is not in [9] as printed | `norm_sq_sub_modelKernel_le` |
| N-13 | 24 | G/S | Lemma 5.4: the dominating function depends on `n`; `c_Q` undefined | `tendsto_gaussEnergy_smooth` |
| N-14 | 32 | S | Lemma 6.2: the limit follows by monotone convergence | `lemma62` |
| N-15 | 27 | G | Corollary 5.8: `A ⊂ K ⋐ S̊_Q` needed; the `O(1)` depends on the perimeter; "(10) holds uniformly" | `cor58` |
| N-16 | passim | T | Slips and typos | — |
| N-17 | 16–18, 8 | **G** | Lemma 4.2's additive error is dropped afterwards; Lemma 1.3 needs an additive error (zeros of `erfc`) | — |
| N-18 | 32–33 | **G** | Lemma 6.3 uses Lemma 1.4 where it is false | — |
| N-19 | 12 | G | (18) is not an immediate consequence of (17) | `norm_diag_sub_le` |
| N-20 | 5, 13 | G/C | (24) for sets of infinite perimeter needs Federer's theorem; "the limit exists iff" | `theorem11_hausdorff` |
| N-21 | 14–18 | G | Bookkeeping of `𝒦̂_n` and `A₀` in Section 4 | — |
| N-22 | 22–23 | G | Lemma 5.3: the uniform factor `1 + O(1/√n)` is not proved (not needed) | `exists_pairEnergy_gaussEnergy` |
| N-23 | 31–33 | G | (30) not uniform for `ξ + η ≪ 0`; the localization is external, and [AHM2, Prop. 3.6] gives only its exterior half (rv9) | `EdgeLocalization` (hypothesis); not needed in N-46 |
| N-24 | 3 | C | Orthonormality "for `j, k = 0, 1, …`": `p_j` need not exist for large `j`; only `j, k < n` is needed | `IsOrthonormalPolys` |
| N-25 | 2–4 | C | (8), (9) are proved here from (3) (Andreief) | `variance_linearStatistic`, `numberVariance_eq_kernelVariance` |
| N-26 | 10–11 | C | (14) needs "`w ∈ K`"; the `min(d_K, |z-w|)` in (17) is essential | `KernelEstimates` |
| N-27 | 4 | **E** | `lim N_A/n = ∫_A ΔQ dA` needs `A ∩ S_Q` | — |
| N-28 | 31 | G | The derivation of (31): a sign error and a conditionally convergent step | `integral_exp_mul_norm_erfc_sq` |
| N-29 | 6–7 | S | Theorem 1.2 for `Q_R` from an exact Poisson formula; uniform in `δ` | `theorem12_ginibre_uniform` |
| N-30 | 6 | C | `A_n(δ)`: open vs closed disc; `|δ| > √(2n)` | `edgeDilation_dilatedGinibre` |
| N-31 | 2–3 | C | Existence/uniqueness of `p_j` and `0 < Z_n < ∞` not stated; they follow from the standing assumptions (`C²`, (2)) | `isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys`, `lintegral_jointDensity_pos_lt_top` |
| N-32 | 30 | T | Jacobian of tubular coordinates: `1 + κρ`, not `1 − κξ/…` | `det_tubeDeriv` |
| N-33 | 6 | C | Global injectivity of `h_n` needs a chord-arc bound | `exists_isTubeRadius` |
| N-34 | 31 | S | Lemma 6.1: additive error absorbed pointwise | `edgeKernelProfile_le_one` |
| N-35 | 7, 32 | C/G | Uniformity in `δ` asserted without argument; proved | `theorem12_corrected_uniform` |
| N-36 | 33 | S | Lemma 6.3 without the cot formula | `lemma63` |
| N-37 | 29, 32 | C | Normalised vs Euclidean "near the edge" | `mem_edgeTube_of_infDist_lt` |
| N-38 | 33 | C | Lemma 1.4 in base-point form; constants grow with `B` | `edgeOffDiagonalBound_of_szego` |
| N-39 | 30–31 | C | Angular substitution in Lemma 6.1 | `lemma61` |
| N-40 | — | S | Numerical support for the corrected Lemmas 1.3, 1.4 | — |
| N-41 | 11 | C | Q̌: "maximal" = greatest; existence is a theorem; nonempty class | `isGreatest_obstacle` |
| N-42 | 11 | C | "predroplet = S_Q ∪ 𝒩, σ_Q(𝒩) = 0" only says S_Q ⊆ {Q̌ = Q} | `droplet_subset_predroplet` |
| N-43 | 3, 11 | C | S_Q := supp σ_Q not stated; minimisation class; normalisation | `droplet`, `equilibriumMeasure` |
| N-44 | 14 | T | "convex body" → "convex set" | — |
| N-45 | 2 | C | "Manifold of normal matrices" is singular at repeated eigenvalues; dM = ℋ^{n²+n} | `normalMatrixVolume` |
| N-46 | 6–7, 29–33 | S | Theorem 1.2 without Lemmas 1.3 and 1.4; the exterior conformal map extends across the boundary | `theorem12`, `exists_isExteriorChart` |

## N-01 (E). The constant of Section 5 is off by a factor 2 (pp. 21–29)

**Printed.** Prop. 5.1: `lim n^{-1/2} ∫∫ |f(z)-f(w)||𝒦_n(z,w)|² dA dA = (1/(2π√π)) [f]^{√ΔQ}_BV`;
the same constant in Lemma 5.4, Cor. 5.5, Lemma 5.6, Lemma 5.7. The proof of Theorem 1.1 (p. 29)
says that Theorem 1.1 "follows directly from Proposition 5.1 and (24)".

**Correction.** The constant is `1/(π√π)`. With (9), `Var N_A = ½ ∫∫ |𝟙_A(z)-𝟙_A(w)| |𝒦_n|²`,
so Theorem 1.1 (constant `1/(2π√π)`) is correct: the proof of Theorem 1.1 forgets the `½` of (9),
which compensates the error of Proposition 5.1.

**Justification.** (a) Lemma 5.4, last display (p. 24):
`(1/π)∫_0^{2π}|∇f·(cos θ, sin θ)| dθ ∫_0^∞ r² e^{-r²} dr = (4/π)(√π/4)‖∇f‖ = ‖∇f‖/√π`, and the outer
`dA(w) = dx dy/π` gives `(1/(π√π))‖∇f √ΔQ‖_{L¹}`. Lemma 5.6 (p. 26) writes `2/π` for
`(1/π)·4 = 4/π`. (b) Ginibre: per unit length of a straight boundary,
`∫∫ |K|² = n² √(π/n) (1/(2n))/π² = √n/(2π√π)`, so `2 Var/√n → L/(π√π)`. Exact numerics for the disc
`D(0, 0.6)`: `Var/√n = 0.33851` (`n = 25600`) against `0.6/√π = 0.33851` (Theorem 1.1); the printed
Prop. 5.1 would give `2Var/√n → 0.1693`. (rv0 §E1.)

**Formalization.** `prop51` is proved with `1/(π√π)`; `prop51_printed_false` shows the printed
constant fails whenever `0 < [f] < ∞`, and `prop51_printed_false_ginibre` exhibits such `f` for the
Ginibre ensemble, where all hypotheses are proved.

## N-02 (E). The weighted total variation (pp. 12–13)

**Printed.** `[f]^ω_BV := sup{∫ f (div φ) ω dA : φ ∈ C_c^∞(ℂ, ℝ²), ‖φ‖_∞ ≤ 1}`, and (23) is
justified by "write `(∇f)ω = ∇(fω) - f∇ω` and use the earlier sequence for the BV function `fω`".

**Correction.** `[f]^ω_BV := sup{∫ f div ψ dx dy : ψ ∈ C_c^∞(ℂ, ℝ²), |ψ| ≤ ω}` (Baldi), i.e.
`∫ ω d|Df|`; with Lebesgue measure `dx dy`, not `dA`.

**Justification.** For smooth `f`, `∫ f ω div φ = -∫ ∇(fω)·φ`, so the printed supremum is
`∫ |ω∇f + f∇ω| = [fω]_BV`, not `∫ |∇f| ω`; for `f = 𝟙_A` it is
`∫_{∂_*A} ω dℋ¹ + ∫_A |∇ω|`, contradicting (24). The `dA = dx dy/π` normalisation would put a
factor `1/π` in (24) and in Lemma 5.7 (which uses `‖∇f_j √ΔQ‖_{L¹}` with `dx dy`). The `fω` route
for (23) gives smooth `g_j → fω` with `∫|∇g_j| → [fω]_BV`, which says nothing about `∫|∇f_j| ω`.
The correct approximation is by mollification (as in Lemma 5.9). (rv0 §C1, C2.)

**Formalization.** `CS.weightedVariation` is the corrected definition; the approximation facts are
proved in `BV.lean` (or taken from Tau Ceti).

Further (M02, M02b authors): the paper's pointer "[4, Thm 3.84] for `∇(ω𝟙_A)`" belongs to the
printed definition; with the corrected one the route is `[𝟙_A]^ω = ∫ ω d|D𝟙_A|`, De Giorgi, Federer.
The weight `√ΔQ` is only continuous and may vanish off `S_Q`, while [13] assumes a positive `C¹`
weight; only the weight near the support matters (Section 5 works on `K ⋐ S̊_Q`). (22)–(23) give no
control of the supports of the approximants, which Section 5 needs (the lemmas fix `K`);
mollification gives it.

## N-03 (E). Proposition 5.1 needs the support in the bulk (p. 21)

**Printed.** "Let `f : ℂ → ℝ` be a compactly supported function in `L¹(ℂ)`."

**Correction.** `supp f ⊂ K` for a compact `K ⊂ S̊_Q` (the standing assumption "throughout this
section, we fix a compact set `K ⊂ S̊_Q`" of p. 21 is not part of the statement, and the lemmas
use it).

**Justification.** `f = 𝟙_{B(5,1)}` with `S_Q = D̄`: the eigenvalues are in `B(5,1)` with
probability `→ 0` exponentially, so the left side tends to `0`, while `[f]^{√ΔQ}` can be positive
(and `√ΔQ` is not even defined where `ΔQ < 0`). `f = 𝟙_{S_Q}`: the left side is the edge case of
Theorem 1.2, not the bulk formula. (rv0 §E2.)

## N-04 (G). Existence of the limit and the case `[f] = ∞` (pp. 21, 29)

**Printed.** Proof of Theorem 1.1 and Proposition 5.1 (p. 29):
`(1/(2π√π))[f_j]^{√ΔQ} = lim … ≤ limsup_n ∫∫|f(z)-f(w)||𝒦_n|² + O(j⁻¹)`.

**Problems.** (a) With Lemma 5.7 (`limsup ≤`) a lower bound for the `limsup` does not show that
the limit exists; the lower bound is needed for the `liminf`. It holds, because Lemma 5.9 is valid
for every `n` (with an `o(√n)` independent of `j`). The factor `n^{-1/2}` is missing on the right.
(b) The error term of Lemma 5.9 is `≲ [f]^{√ΔQ}_BV √n j⁻¹`, which is useless when
`[f]^{√ΔQ}_BV = ∞`, so the proof covers only `f ∈ BV`; but Proposition 5.1 and Theorem 1.1 are
stated for all compactly supported `f ∈ L¹` and all Borel `A ⋐ S̊_Q` (infinite perimeter
included).

**Fix (formalized).** For `[f] = ∞`: freeze the exponent, `n² ΔQ(w)² e^{-nΔQ(w)|h|²} ≥
a₀² n² e^{-n a₁ |h|²}` on a compact neighbourhood of `K`, where `a₀ ≤ ΔQ ≤ a₁`; for this
translation-invariant kernel, mollification decreases the energy (Minkowski), and the smooth case
gives `liminf ≥ c [f]^1 = ∞`. (Blueprint README §5.4.) (rv0 §E3, E4.)

Also (M06 author): passing to the limit in `j` (p. 29) needs the lower semicontinuity
`[f] ≤ liminf_j [f_j]` under `L¹` convergence, which is not stated.

Nuance (rv5): the step `j → ∞` on p. 29 is fine if the `f_j` are approximants as in (23) with
`∫|∇f_j|√ΔQ → [f]`, but (23) is asserted for unspecified approximants while Lemma 5.9 needs
mollifications; lower semicontinuity closes the gap.

## N-05 (E). Lemma 1.3, equation (13): the sign of the `L²` term (p. 8)

**Printed.** The exponent `-½|ξ-η|² - nΔQ(z₀) (log(φ(z₀)φ̄(w₀)))² / (2|φ′(z₀)|²)`.

**Correction.** With `L = log(φ(z₀) φ̄(w₀))` (purely imaginary for `z₀, w₀ ∈ ∂S_Q`):
`exp(-½ |ξ - η + √(nΔQ(z₀)) L/|φ′(z₀)||²)`. For real `ξ, η` this is
`exp(-½(ξ-η)² + nΔQ(z₀) L²/(2|φ′(z₀)|²))`: the sign of the `L²` term is reversed, and for complex
`ξ, η` a cross term is missing. Lemma 6.1 (p. 30) uses the correct sign.

**Justification.** Since `L² = -|L|²`, the printed right side grows like `e^{nΔQ|L|²/(2|φ′|²)}·|erfc(…)|`
with `|erfc(iy)| ≥ Re erfc(iy) = 1`; for `|z₀ - w₀| ≍ √(log n/n)` it is `≥ n^{c}`, while the left
side is `≤ 1` by `|𝒦_n(z,w)| ≤ √(𝒦_n(z,z)𝒦_n(w,w))` and `𝒦_n(z,z) ≤ n ΔQ(1+o(1))`. The correct
exponent follows from the case `z₀ = w₀` (Hedenmalm–Wennman) by the substitution `η ↦ η̃` of the
proof (p. 18–19). Exact Ginibre check: printed `516.5`, true `0.157` (rv0 §A3).

**Formalization.** `lemma13_printed_false`: for Ginibre (`S_Q = D̄`, `φ = id`, `n⃗(z₀) = z₀`,
`ΔQ = 1`), `z₀ = 1`, `w₀ = e^{-iτ}`, `τ = √(log n/n)`, `ξ = η = 0`, no constant `C` works.

## N-06 (E). The Gaussian closed form (p. 17) and (27) (p. 18)

**Printed.** `(2√2/√π)∫_0^∞ e^{-(Re ξ+t)²-(Re η+t)²+i√nαt} dt =
e^{-½(Re ξ)²-½(Re η)²-½(Re ξ+Re η)i√nα+nα²/8} erfc((Re ξ+Re η)/√2 - i√n α/(2√2))`, and in (27)
`(1 + O(…)) e^{-½|ξ-η|² + nα²/8} |erfc(…)|`.

**Correction.** With `a = Re ξ`, `b = Re η`, `β = √n α`:
`(2√2/√π)∫_0^∞ e^{-(a+t)²-(b+t)²+iβt} dt = e^{-(a-b)²/2 - iβ(a+b)/2 - β²/8} erfc((a+b)/√2 - iβ/(2√2))`
(complete the square: `-(a+t)²-(b+t)²+iβt = -2(t+c)² - (a-b)²/2 - iβ(a+b)/2 - β²/8`,
`c = (a+b)/2 - iβ/4`). Two errors: `-½a² - ½b²` for `-(a-b)²/2`, and `+β²/8` for `-β²/8`. The
inferred `|e^{n(A₀(z)+Ā₀(w))}|` (p. 18) is an artefact of this error (rv0 §D2). (27) should read
`(½ + O(…)) e^{-½(Re ξ - Re η)² - nα²/8}|erfc(…)|` (factor `½` missing), and
"`ξ, η = O(√n)`" should be `O(√(log n))`. Numerics: rv0 §D1, D3.

**Formalization.** `integral_exp_quadratic_eq_erfc` (corrected identity), `integral_exp_quadratic_eq_erfc_printed_false`.

## N-07 (E). Lemma 1.4 is false inside the droplet (p. 9; proof p. 20–21)

**Printed.** `n^{-1/2}|𝒦_n(z,w)| ≤ C_Q |𝒮(z,w)| e^{-(Re ξ)²} e^{-(Re η)²}` uniformly for
`z₀, w₀ ∈ ∂S_Q` and `ξ, η = O(√(log n))`; in the proof,
`∫_0^∞ t e^{-2(Re ξ+t)²} dt = ¼ e^{-2(Re ξ)²} - (√π/(2√2)) Re ξ erfc(√2 Re ξ) = O(e^{-2(Re ξ)²})`.

**Problem.** The last equality fails for `Re ξ → -∞` (points inside the droplet), where the integral
is `~ √(π/2)|Re ξ|` while `e^{-2(Re ξ)²} → 0`. The lemma itself fails there: for Ginibre, `z₀ = w₀ = 1`,
`ξ = η = -2√(log n)`, `z = w = 1 - 2√(log n)/√n`, one has `𝒦_n(z,z) ≥ n/2` (Poisson tail), while
the right side is `≤ C √n n^{-8}/√(log n)`. The bound is plausible for `Re ξ, Re η ≥ 0` (outside). Note also
that for points inside the droplet `𝒮` requires `φ` continued analytically across `∂S_Q`.
(rv0 §A5: the required constant grows to `1.5·10⁹` at `n = 6400`.)

**Consequence.** N-18 (Lemma 6.3).

**Formalization.** `lemma14_integral`, `lemma14_integral_not_isBigO`, `lemma14_printed_false`.

Precisely (M08 author): for `x ≤ 0`, `∫_0^∞ t e^{-2(x+t)²} dt ≥ (√π/(2√2))|x|`.

Correct form (corrected-paper author): writing `q(t) = (Re ξ + γ(z₀)t)² + (Re η + γ(w₀)t)²` with
`γ(z₀) = |φ′(z₀)|/(2√ΔQ(z₀))`, the summation by parts without Cauchy–Schwarz gives
`n^{-1/2}|𝒦_n| ≤ C_Q |𝒮| (e^{-q(0)} + ∫_0^∞ t e^{-q(t)} dt)`, which is the printed bound when
`γ(z₀) Re ξ + γ(w₀) Re η ≥ 0`. The coupled form `e^{-½(Re ξ - Re η)²}` holds only when
`γ(z₀) = γ(w₀)`; in general the decay is in `γ(w₀) Re ξ - γ(z₀) Re η`. For Ginibre the constant in the
corrected bound stays near `5.5` for `n = 200, 800, 3200`, also deep inside the droplet.

## N-08 (E). Theorem 1.2: arc length, not the harmonic measure (pp. 1, 7, 29–31)

**Printed.** `lim n^{-1/2} Var N_{A_n(δ)} = f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dω^∞_{S_Q^c}`,
`dω = |φ′| dℋ¹` (also in the abstract, and in the remarks on p. 7–8).

**Correction.** `lim n^{-1/2} Var N_{A_n(δ)} = f(δ)/(2π√π) ∫_{∂S_Q} √ΔQ dℋ¹`. Then `δ → -∞`
(`f(-∞) = 1`) recovers Theorem 1.1 for `A = S_Q`, and the remark of p. 7 ("cannot directly be
considered an interpolation … due to the different measures") becomes moot: the two theorems do
interpolate.

**Where the proof goes wrong.** p. 29–30: the Jacobian of `(z₀, ξ) ↦ z₀ + n⃗(z₀)ξ/√(nΔQ(z₀))` with
respect to `dℋ¹(z₀) dξ` is `(nΔQ(z₀))^{-1/2}(1 + O(ξ/√n))`; no `|φ′(z₀)|` appears (with `φ(z₀) = e^{it}`
one gets `1/|φ′|`, not `|φ′|`). So `I_n` must carry `1/(n√(ΔQ(z₀)ΔQ(w₀)))` without the factor
`|φ′(z₀)||φ′(w₀)|`. Lemma 6.1 (p. 30–31) is not even consistent with the printed `I_n`: carried out,
the substitution gives `|φ′|²` (the factor `nΔQ(z₀)` is dropped after the substitution, and `dt` is
treated as `dℋ¹`). With the corrected `I_n`, `θ = √(nΔQ(z₀))(t-s)/|φ′(z₀)|` is `√(nΔQ(z₀))` times the
arc length from `z₀` to `w₀`, and `(1/√n) I_n → ¼ J(δ) ∫ √ΔQ dℋ¹`.

**Justification.** (a) Scaling (exact): for `Q_R(z) = |z|²/R²` the law (3) is the dilation of the
Ginibre law, so `Var N_{A_n(δ)}` does not depend on `R`; the printed right side is
`f(δ)/(R√π)` (`√ΔQ = 1/R`, `|φ′| = 1/R`, length `2πR`), the corrected one `f(δ)/√π`. (b) Elliptic
Ginibre (`ΔQ` constant, `∫|φ′| dℋ¹ = 2π` for every `τ`, arc length = perimeter of the ellipse),
`δ = 0`, exact finite-`n` variance `Tr(G - G²)` from the Gram matrix on the droplet:

| τ | n = 50 | 100 | 200 | 400 | arc length | printed |
|---|---|---|---|---|---|---|
| 0 | 0.27799 | 0.27926 | 0.28013 | 0.28072 | 0.28209 | 0.28209 |
| 0.5 | 0.34176 | 0.34333 | 0.34434 | 0.34500 | 0.34643 | 0.32574 |
| 0.7 | 0.43889 | 0.44128 | 0.44267 | — | 0.44511 | 0.39501 |

(the `τ = 0` row matches the exact formula `Σ p_j(1-p_j)` to six digits; the deficit pattern is the
same for all `τ`). (rv0 §A1, F1, F2; scripts in the coordinator's scratch directory.)

**Formalization.** `theorem12_printed_false` (the scaling argument, with `f(0) = ½`), with the paper's
definition `dω = |φ′| dℋ¹` (p. 6); with the normalised harmonic measure `(2π)⁻¹|φ′| dℋ¹` the printed
value `f(0)/(2πR√π)` depends on `R` as well, and the same argument applies. The corrected
Theorem 1.2 (arc length) is formalized for the dilated Ginibre ensembles `Q_R = |z|²/R²`, also
uniformly for `δ` in compact sets (`theorem12_ginibre`, `theorem12_ginibre_uniform`, M13, by the
route of N-29); for general `Q` it is conditional on the edge expansion (`EdgeTheorem.lean`).

## N-09 (E). Lemma 4.2 (pp. 16–17)

**Printed (PDF).** The statement of Lemma 4.2 has no endpoint term (checked on the page image; the
TeX, line 544, has `-|φ′(z₀)|/(4√(nQ(z₀))) e^{-(Re ξ)²-(Re η)²}`, with `Q` for `ΔQ`), the
Euler–Maclaurin estimate of the proof has none either, and the lemma is stated "uniformly for
`ξ, η ∈ ℂ` and `α ∈ ℝ`".

**Correction.** The composite trapezoid rule:
`|h Σ_{j=1}^m g(jh) - ∫_0^{mh} g + (h/2)(g(0) - g(mh))| ≤ (mh) h² sup|g″|/12` (the printed
inequality fails for `g(t) = t`). Hence the endpoint term `-(γ₀/(2√n)) e^{-(Re ξ)²-(Re η)²}`, of order
`n^{-1/2}`, must be added to the statement: without it the printed lemma is false already at
`ξ = η = 0`, `α = 0`. The uniformity holds for `Re ξ ≥ -(γ₀/2) log n` (one lower bound suffices,
since `|e^{-(a+t)²-(b+t)²}| ≤ e^{-(a+t)²}`); for `Re ξ = Re η = -2γ₀ log n` the tail `∫_{log n}^∞` is
not small. In the application `ξ, η = O(√(log n))`. Also, in the proof the nodes `g_n(j/m_n)`
equal `f_n(j/√n)` only if `m_n = √n log n` exactly; a trapezoid rule with step `1/√n` avoids this.
See N-17 for the consequences of the endpoint term downstream. (rv0 §D4, whose `√(π/8)` should be
`√(π/2)` for this choice; M10 author.)

**Formalization.** `lemma42` (corrected, one-sided lower bound), `lemma42_printed_endpoint_false`
(the statement as printed is false at `a = b = β = 0`), `lemma42_printed_false` (with the endpoint
term, the uniformity in `ξ, η ∈ ℂ` is false: `a = b = -2γ log n`).
(C, rv6) The application (Lemma 1.3 for all `z₀ ∈ ∂S_Q`) needs the estimate uniformly for
`γ₀ = |φ′(z₀)|/(2√ΔQ(z₀))` in a compact subinterval of `(0, ∞)`, which the statement does not say
(the proof gives it).

## N-10 (G). Thresholds in Section 6 (pp. 30, 32, 33)

`I_n` uses `d(z₀,w₀) ≤ √(log n/n)`, `Ĩ_n` and the proof of Theorem 1.2 use `d ≥ log n/√n`, the
proof of Lemma 6.3 uses `d ≥ √(log n/n)`. Since `log n/√n > √(log n/n)`, the band between is in
neither integral. Fix: `Ĩ_n` with `d ≥ √(log n/n)` (Lemma 6.3's bound `O(√(n/log n))` is for this
threshold). In the proof of Lemma 6.3, `|θ₁ - θ₂| ≥ …` with the linear difference of
`θ₁, θ₂ ∈ [-π, π]` makes the integral diverge (pairs near `(-π, π)`); the circular distance
`|arg e^{i(θ₁-θ₂)}| = d(z₀,w₀)` is meant, and then the integral is exactly `2π cot(r/2)`.
**Formalization:** `lemma63_integral`.

## N-11 (C). Lemma 5.2 (pp. 21–22)

"Uniformly for `n = 1, 2, …`" holds for `n ≥ n₀` (the integral `∫ e^{-n(Q-Q̌)/2}` is finite only
when `n η > 2`, `η` from (2)); the error is `O(n^{2-εδ})‖f‖_{L¹}` before dividing by `√n`, and the
`B_n^{(w)}` bound in the proof uses `𝒦_n(w,w) ≥ c n` on `K` (from (16)). Harmless.
Simplification (M04 author): squaring (17) directly bounds `∫_{|z-w|≥δ_n} |𝒦_n(z,w)|² dA(z)` by
`C n^{2-2εδ}` without the Berezin kernel, (16) or (18), and gives `O(n⁻¹)‖f‖₁` for `εδ ≥ 3/2`.
The shift by `w` in "`Q(z+w) - Q̌(z+w) ≥ C_Q log|z|`" is unnecessary, and the additive constant
of `Q̌ = log|z|² + O(1)` requires `R ≥ e^{C/η}`.
**Formalization:** `exists_pairEnergy_gaussEnergy` (with explicit constants).

The exponents in the bound for `B_n^{(w)}` obtained from (17) are halved in the printed computation
(`e^{-ε√nδ_n}` for `|𝒦_n|²`); still sufficient (M06 author).

## N-12 (E). (21) omits a relative error of order `|z - w|` (p. 12)

**Printed.** `B_n^{(w)}(z) = (n²|B₀(w, z̄)|² + O(n))/(nΔQ(w) + O(1)) e^{-nΔQ(w)|z-w|² + O(n|z-w|³)} + O(n⁻²)
= (1 + O(n|z-w|³) + O(n⁻¹)) nΔQ(w) e^{-nΔQ(w)|z-w|²} + O(n⁻²)`, "a slightly more refined version of
(7.5) in [9]".

**Correction.** `|B₀(w, z̄)|² = ΔQ(w)²(1 + 2 Re(∂ΔQ(w)(z-w))/ΔQ(w) + O(|z-w|²))`, so the second line
needs `1 + O(|z-w|) + O(n|z-w|³) + O(n⁻¹)`; the term `O(|z-w|)` dominates for `|z-w| ≪ n^{-1/2}`.
Harmless in Section 5 (it integrates to a relative `O(n^{-1/2})`). Found independently by the
blueprint author of M04 (numerics for `Q = |z|⁴`: ratio `18.3, 37.6, 56.1` for `n = 100, 1000,
4000`, growing like `n^{1/4}`) and by rv0 §B2. (7.5) of [9] has the first line, not the second.
**Formalization.** The corrected form is derived from (14)–(15) (`norm_sq_sub_modelKernel_le`), and
(14)–(15), which the paper quotes from [14], [9], are proved (`kernelEstimates_droplet`).

Further (M04a author): (21) uses `B₀(w, z̄)` while (15) has `B₀(z, w̄)`, so (14) is applied with `z`
and `w` exchanged, using `|𝒦_n(z,w)| = |𝒦_n(w,z)|`; the exponent in the first line of (21) rests on
the Hermitian symmetry `Q(z, w̄) = conj Q(w, z̄)` of the polarization (an identity theorem across
`ℝ² ⊂ ℂ²`) and on the exact identity `Re(Q(z,w̄) - Q(z)/2 - Q(w)/2) = -½·(mixed second difference)`,
neither stated; the additive `O(n⁻²)` absorbs the cross term `2 Re 𝒦¹ Ē` only through
`e^{-s/2}/n ≤ (e^{-s} + n⁻²)/2`. Example: `Q = |z|² + |z|⁴` has `B₀(z,w) = 1 + 4zw`, relative
deviation `8|w|n^{-3/4}/(1+4|w|²)` at `|z-w| = n^{-3/4}`, printed allowance `n^{-5/4} + n^{-1}`.

## N-13 (G/S). Lemma 5.4 (p. 24)

The dominating function `C√ΔQ(w)∫_0^{√c_Q}‖∇f(w + zt/√n)‖ dt |z| e^{-|z|²}` depends on `n` (and
carries a stray `dA(z)`), so dominated convergence does not apply as written; `c_Q` is undefined.
Simpler: `|f(w + z/√(nΔQ)) - f(w)| ≤ ‖∇f‖_∞ |z|/√(nΔQ)`, a fixed integrable majorant on `Ω × ℂ`.
(The formalization avoids dominated convergence: Taylor bounds and the exact Gaussian moment.)
(rv0 §E6.)

Simplification (M05 author): Lemma 5.4 needs neither dominated convergence nor the pointwise
limit: the upper bound follows by transporting along segments (`|g(w+h) - g(w)| ≤ ∫_0^1 |∇g(w+th)·h| dt`,
`v = w + th`) with the modulus of continuity of `ΔQ`, the lower bound from a Taylor bound and the
Gaussian tail; only continuity of `ΔQ` is needed. The directional moment
`∫ |ℓ(h)| e^{-b|h|²} dA(h) = ‖ℓ‖/(√π b^{3/2})` follows from a rotation and Fubini (no `∫|cos θ| = 4`).
In Lemma 5.6 the factor `e^{CnK|h|³}` is handled pointwise (`e^X ≤ 1 + X e^X`), with no `log n` loss.

Refinement (rv3): `c_Q` is not undefined but overloaded: p. 11 defines `c_Q` as the Robin-type
constant of `Q̌ + 2U_Q = c_Q`, whereas the majorant of Lemma 5.4 needs a constant with
`c_Q ≥ sup_Ω 1/ΔQ`.

## N-14 (S). Lemma 6.2 (p. 32)

The integrand is nonnegative and the domains increase, so the limit is the integral over
`η < δ < ξ`, `θ ∈ ℝ` by monotone convergence; the estimate (30) is needed only for a rate. (rv0 §F9.)
**Formalization:** `lemma62`.

Qualification (M09 author): monotone convergence needs `ε_n` increasing (true for the paper's
`ε_n = M√(log n)`); for a general `ε_n → ∞` dominated convergence is used. The `t`-derivative
identity of p. 32 can be replaced by the Tonelli identity
`e^{-(ξ-η)²}·2√π erfc(ξ+η) = 8 ∫_{t>δ} e^{-2(ξ-δ+t)²} e^{-2(δ-η-t)²} dt` (no differentiation under
the integral, no limit `t → ∞`). Closed form of `f` (p. 7): with `E(t) = erfc(t) erfc(-t)`,
`f(δ) = (√(2π)/4)[-δE(δ) + e^{-δ²}(erfc(-δ) - erfc(δ))/√π + √(2/π) erfc(√2δ)]`, which gives
`f(0) = ½`, `f(∓∞) = 1, 0` and `∫_ℝ E = 2√2/√π` directly.

## N-15 (G). Corollary 5.8 (p. 27)

(a) `A ⊂ K` for a compact `K ⊂ S̊_Q` is needed (the proof uses Lemmas 5.2–5.6; for `A` crossing
`∂S_Q` the edge regime applies, and `√ΔQ` may be undefined outside `S_Q`). (b) The `O(1)` is
`O(1 + [𝟙_A]^{√ΔQ}_BV)`: the error of Lemma 5.6 is relative. (c) "(10) holds uniformly for `n` and
all `A ⊂ K`" is false (a union of `m²` discs of radius `m⁻²` has perimeter `2π` and
`Var ≤ Cn|A| → 0` as `m → ∞`, `n` fixed); the uniform statement is (29). (d) The hypotheses on `Q`
("real analytic on an open neighbourhood of `S_Q`") differ from Theorem 1.1's ("on `S̊_Q`").
**Formalization:** `cor58`.

(e) (corrected-paper author) The `O(1)` of (29) needs `δ ≥ 2/ε` in Lemma 5.2: with the paper's
`δ > 3/(2ε)` the remaining `|A|·O(n^{2-εδ})` is only `o(√n)` (δ may be chosen freely, so this is a
matter of choosing it).

(f) (rv5) "(29) is an immediate corollary of Lemma 5.7" overstates it: Lemma 5.7 is a `limsup`
statement. The bound uniform in `n` comes from the fixed-`n` last display of its proof (valid for
`n ≥ n₀`, since Lemma 5.2 needs `n ≥ n₀`, N-11), from `Var N_A ≤ ∫_A 𝒦_n(z,z) dA` for the finitely
many `n < n₀`, and from the `½` of (9) (with the printed constant of Lemma 5.7, `½` of it would give
`√n/(4π√π)`, not `√n/(2π√π)`; N-01).

## N-16 (T). Slips and typos

- p. 6–7: the harmonic measure at `∞` is `(2π)⁻¹|φ′| dℋ¹` (a probability measure); with the printed
  normalisation the Dirichlet-problem remark (p. 7) is off by `2π` (moot after N-08). (rv0 §A2.)
- p. 5: "the limit exists if and only if `A` is a Caccioppoli set" should be "is finite". (rv0 §A6.)
- p. 8–9: the `B_k` in the expansion of `1/log(1+u)` are Cauchy numbers of the first kind (Gregory
  coefficients) with the printed factorial. (rv0 §A7.)
- p. 14–15: Lemma 4.1's Herglotz formula needs `1/(2π)` and `dℋ¹(ζ)`; "`sup{Q(z) : q ∈ Subh_τ}`"
  should be `sup{q(z) : …}`; "Suhb". (rv0 §D6.)
- p. 19: `O(√(log n/n))` should be `O(log n/n)` in the expansion of `w₀ - z₀`; summation by parts and
  the indices of `a_j` (p. 19–20). (rv0 §D5, D7.)
- p. 25: `ΔQ(w - 1/√n)` should be `ΔQ(w - zt/√n)`. p. 26: `2/π` should be `4/π` (N-01). (rv0 §E7.)
- p. 26: Lemma 5.7: `f_j` must be supported in a fixed compact of `S̊_Q` (mollification enlarges the
  support); "`f_j → f` in `L¹` pointwise" needs a subsequence; `BV(ℂ, √ΔQ)` is not defined.
  (rv0 §E8.)
- p. 27–28: Lemma 5.9: "`o(n)`" should be `o(√n)`; `Δ(w)` for `ΔQ(w)`; Lemma 5.3 is applied to a
  non-smooth `f`. (rv0 §E10.)
- p. 29: the missing `n^{-1/2}` (N-04).
- p. 29–30: the Jacobian display uses `√(2nΔQ)` (from (11)) while `I_n` uses `√(nΔQ)`;
  "`dℋ¹(w₀) dℋ¹(w₀)`" in `I_n`, `Ĩ_n` and Lemma 6.1's proof. (rv0 §F1.)
- p. 31–32: integration limits in the first line of (31); a missing factor in the "Hence" display.
  (rv0 §F6, F7.)
- TeX only (not in print): "equilibirum".

- p. 5: the open-ball and closed-ball definitions of `∂_*A` agree (circles are Lebesgue null).
- p. 8: the path of `∫_ζ^∞` in the definition of `erfc` for complex `ζ` is not specified (any path
  to `+∞` inside `|arg| < π/4` eventually; the formalization uses the horizontal ray).
- p. 25: `(1/n)𝒦_n(w - zt/√n, ·) = ΔQ(w) + O(|z|/√n + 1/n)` (the `1/n` is missing; harmless); the
  compact `K′` must contain `Ω + B(0, δ log n/√n)`, not just `Ω`, and the last step needs
  `inf_{K′} ΔQ > 0`.
- p. 28 (Lemma 5.9): "`𝒦_n(u+v,u+v) = 𝒦_n(v,v) + O(1/j)`" should be `𝒦_n(v,v)(1 + O(1/j)) + O(1)`
  (by (16) the difference is `O(n/j) + O(1)`); harmless. The translation estimate
  `‖f(·+h) - f‖_{L¹} ≲ |h| [f]^{√ΔQ}_BV` holds with the unweighted `[f]_BV` (the weighted form needs
  a constant depending on `K`, hidden in "≲"). (rv4.)
- p. 13 vs p. 26: (23) is stated with weighted `L¹` convergence, Lemma 5.7 uses plain `L¹`
  convergence (harmless for `f` supported in `K`). (rv4.)

- p. 26–27, proof of Lemma 5.7: the error term `‖f_j‖_{L¹} O(n^{2-εδ})` (and `‖f‖_{L¹} O(n^{2-εδ})`) is on
  the right of an inequality whose left side is divided by `√n`; it should be `O(n^{3/2-εδ})`. As
  printed, "taking the limsup" needs `εδ > 2`, while p. 21 fixes only `δ > 3/(2ε)`. (rv5.)
- (C) p. 27, the regularisation before Lemma 5.9: `f_j(z) = ∫ f(z-u) φ_j(u) dA(u)` requires
  `∫ φ_j dA = 1`, i.e. `∫ φ_j dx dy = π`; with a standard mollifier `f_j → f/π`. Harmless. (rv5.)

## N-17 (G). Lemma 4.2's additive error and the zeros of `erfc` (author's report)

Reported by J. Ortega-Cerdà (2026-12-16): Lemma 4.2's additive error (and its endpoint term) is
dropped in the computations that follow (Section 4, the closed form of p. 17 and (27), proof of
Lemma 1.3). This does not
change the statement of Theorem 1.2 beyond N-08, only its proof. Lemma 1.3 as printed misses an
additive error term, and a relative error `(½ + O(log³n/√n))|erfc(…)|` cannot hold because `erfc`
has complex zeros. Check: the first zero of `erfc` is `ζ ≈ -1.3548101 + 1.9914668 i`; in Lemma 6.1's
variables `erfc((ξ+η+iθ)/√2) = 0` at `ξ + η ≈ -1.91599`, `θ ≈ 2.81636`, inside the integration
region (e.g. `δ = 0`, `ξ = 0.1`, `η ≈ -2.016`). For Ginibre at that point `|𝒦_n|/n ≈ 30/√n` times
the envelope (rv0 §A4). Correct form: `n^{-1}(ΔQΔQ)^{-1/2}|𝒦_n| = ½ E |erfc(…)| + O(log³n/√n)`,
`E` the corrected Gaussian of N-05.

## N-18 (G). Lemma 6.3 uses Lemma 1.4 where it is false (pp. 32–33)

The domain of `Ĩ_n` contains `ξ ∈ (-ε_n, δ)` (inside the droplet), where Lemma 1.4 fails (N-07);
correcting the Cauchy–Schwarz step only gives `Ĩ_n = O(√(n log n))`, which is not `o(√n)`. The
conclusion holds for Ginibre (there the kernel has the coupled decay `e^{-½(Re ξ - Re η)²}`, which the
Cauchy–Schwarz step discards). So the proof of Theorem 1.2 has a gap even after N-08. (rv0 §F4.)
The gap interacts with N-10 (rv2, Ginibre numerics): with the printed threshold `d ≥ log n/√n` the
Lemma 1.4 ratio stays `O(1)` on the domain of `Ĩ_n` (for `M = 2`, `n ≥ 1600`), but the band of N-10 is
uncovered; with the corrected threshold `√(log n/n)` the ratio is `10⁵`–`10¹⁷` and growing. So the proof
of Lemma 6.3 has a gap either way. (The formal counterexample `lemma14_printed_false` is at
`z₀ = w₀`, outside the domain of `Ĩ_n`; it refutes Lemma 1.4 as stated.)

## N-19 (G). (18) (p. 12)

"One immediate consequence of (17) is `𝒦_n(z,z) ≤ Cn` uniformly for `z ∈ ℂ`": (17) is stated for
`w ∈ K` only. (18) holds (by [9]), and Section 5 only uses it on `K`, where it follows from (16). For Ginibre (18)
holds on all of `ℂ` with `C = 1`.
**Formalization:** not assumed; `norm_diag_sub_le` gives it on compacts from (14)–(15).

Simplification (M04a author): (16) on `K` follows from (14)–(15) at `z = w`
(`𝒦¹_n(w,w) = n B₀(w,w̄) + B₁(w,w̄)`, `B₀(w,w̄) = ΔQ(w)`), and so does (18) on `K`.

## N-20 (G/C). (24) for infinite perimeter (pp. 5, 13)

Theorem 1.1 is stated for every Borel `A ⋐ S̊_Q`. For `A` of infinite perimeter the left side is
`∞` (N-04), and the right side `∫_{∂_*A}√ΔQ dℋ¹` is `∞` only by Federer's criterion
(`ℋ¹(∂_*A) < ∞ ⟹` finite perimeter), which is not cited. **Formalization:** `theorem11` (weighted
perimeter form) and `theorem11_hausdorff` (the printed `ℋ¹(∂_*A)` form), both for every Borel
`A ⋐ S̊_Q` (De Giorgi's and Federer's theorems and Federer's criterion, from Tau Ceti; see the
update below).

Update (M02b author): Federer's criterion (`ℋ¹(∂_*A) < ∞ ⟹` finite perimeter) is available in Tau
Ceti, so the infinite-perimeter case is settled: Theorem 1.1 in its printed `ℋ¹` form holds for
every Borel `A ⋐ S̊_Q` (both sides `∞` when `A` has infinite perimeter); the limit is finite iff `A`
has finite perimeter (the corrected reading of the "Caccioppoli" remark, N-16).

## N-21 (G). Section 4 bookkeeping (pp. 14–18)

`𝒦̂_n` is defined with the weight `e^{-½n𝒬(z)}` (`𝒬` holomorphic with `Re 𝒬 = Q` on `∂S_Q`), so
`|𝒦̂_n| ≠ |𝒦_n|` away from `∂S_Q`; `A₀′(z₀) ≠ 0` in general; the displayed formula for `n Re A₀(z)`
has a spurious `1/n`. (rv0 §D2.)

## N-22 (G). Lemma 5.3 (pp. 22–23)

The claimed factor `1 + O(1/√n)` uniform in `f` is not proved: the error `O(|z|³/√n)` is integrated
against `|f(w + …) - f(w)|`, which gives `O(‖∇f‖_{L¹})`, enough for the corollaries; "the second
estimate was proved in the previous lemma" refers to a lemma that was commented out in the TeX.
(rv0 §E5.) Simplification (M04 author): the `O(n⁻³)` term of Lemma 5.3 needs no `∇f`; it contributes
`O(n⁻² log² n)‖f‖₁` for every `f ∈ L¹`.

## N-23 (G). Section 6: uniformity and external input (pp. 31, 33)

(30) is not uniform when `ξ + η ≪ 0` (harmless once the factor `e^{-(ξ-η)²}` is kept); the reduction
of the variance to `I_n` and `Ĩ_n` needs a near-edge localization; (17) alone does not give it.
(rv0 §F5, F8.) **Refinement (rv9 F1).** The paper's "There is a version of (17) (Proposition 3.6 in
[AmHeMa2]) that essentially tells us that points at distance `M√(log n/n)` from the boundary are
negligible" (p. 32) is not accurate: [AmHeMa2, Prop. 3.6] (arXiv:0807.0369v4, §3.5) is the one-point
bound `𝒦_n(w,w) ≤ Cn e^{-n(Q - Q̌)(w)}` (and its Cauchy–Schwarz consequence), which controls only the
points *outside* the droplet. The interior half (a point at depth `≥ M√(log n/n)` paired with a point
near the edge) needs either decay in `|z − w|` near `∂S_Q` (`|𝒦_n(z,w)| ≤ Cn e^{-c√n|z-w|}` suffices)
or Gaussian decay in the depth (`|𝒦_n(z,w)| ≤ Cn e^{-cn d(z)²}`); a bound of the form of (17),
`e^{-c√n min(d(z),|z-w|)}`, gives only `O(√n)` even if uniform. For Ginibre the localization holds
(exact radial formula, any `M ≳ 1.5`). [Ameur 2013] was not checked. The formalization assumes the
localization as a hypothesis (`EdgeLocalization`) in `theorem12_corrected*`; the proof of `theorem12`
(N-46) does not need it.

Refinement of (30) (M09 author): `∫_T^∞ e^{-θ²}|erfc((s+iθ)/√2)|² dθ ≤ (8/(πT)) m(s)` with
`m(s) = e^{-s²}` for `s ≥ 0` and `m(s) = 1` for `s < 0` (one integration by parts of the Fourier
representation); with both tails the error in the "Hence" display is `≤ 8/(πT)`.

## N-24 (C). Orthonormality (p. 3)

"`∫ p_j p̄_k e^{-nQ} dA = δ_{jk}`, `j, k = 0, 1, …`": (2) guarantees finite moments
`∫|z|^{2j} e^{-nQ} dA` only for `j < n(1+η) − 1`, and no more in general: `Q = 2 log(1+|z|²)`
(real analytic, `ΔQ > 0`, (2) with `liminf = 2`) has finite moments only for `j < 2n − 1`, so
`p_j` does not exist for `j ≥ 2n − 1`. Only `j, k < n` are needed for (5); the `p_j = p_{n,j}`
depend on `n` (N-25). (rv13.) **Formalization:** `IsOrthonormalPolys` (Defs).

## N-25 (C). (8) and (9) (pp. 2–4)

The paper quotes (4), (8), (9) as standard. Here the law of the eigenvalues is (3), and (8), (9) are
proved from it (Vandermonde, Andreief's identity, and the `t`, `t²` coefficients of
`det(I + tG_f) = E ∏ (1 + t f(z_i))`, where `G_f = [∫ f p_j p̄_k e^{-nQ} dA]`); this route needs neither
Gaudin's integration lemma nor the reproducing property: `Var 𝔛(f) = tr G_{f²} - tr(G_f²)` and
`∫_A ∫_{Aᶜ} |𝒦_n|² = tr(G_A(I - G_A))`. The normalisation is `Z_n = n! ∏ κ_j^{-2}` (`κ_j` the leading
coefficients; `𝒵_n` of (1) is a different constant). The `p_j = p_{n,j}` depend on `n`. (8) states
no hypothesis on `f` (here: bounded measurable); the first line of (9) drops the square, harmless
for `0/1` values; continuity of `Q` is not needed. (M01b author.) The reproducing
property in the form `∫ |𝒦_n(z,w)|² dA(z) = 𝒦_n(w,w)`, used on p. 12 ("by the reproducing property
of the kernel, it defines a probability measure"), is not stated; p. 10 gives the polynomial
reproducing formula, from which it follows by orthonormality (`isReproducingFamily_corrKernel`).
**Formalization:** `variance_linearStatistic`, `numberVariance_eq_kernelVariance`.

## N-26 (C). The hypotheses (14) and (17) (pp. 10–11)

(14) holds "uniformly for `|z - w| < ε`" with `w ∈ K` (or `z, w` in a neighbourhood of `K`), which is
not said. In (17) the `min(d_K, |z - w|)` is essential: for Ginibre at fixed `n`,
`|𝒦_n(z,w)| e^{n(Q-Q̌)(z)/2}/n` decays only polynomially as `|z| → ∞`, so `e^{-ε√n|z-w|}` alone would be
false. (M07 author.)

`B₁ = ½∂_z∂_w log B₀` needs a branch of `log B₀`; the principal branch works near the diagonal
since `B₀(z, w̄) ≈ ΔQ(w) > 0` (M04a author).

**Formalization.** Both estimates are proved, with the true obstacle function `Q̌`, on every compact
subset of the interior of the droplet (`kernelEstimates_droplet`, blueprint M18), for `Q` of class
`C²` with (2), real analytic with `ΔQ > 0` on `S̊_Q`. Two remarks on the proof. (a) No regularity of
`Q̌` beyond upper semicontinuity and local boundedness is needed: a smooth subharmonic function between `Q̌` and `Q`, up to an error `O(1/n)`, with
`ΔΦ ≥ c` on the compact set, replaces it as a weight. (b) (17) is obtained directly with `Q̌`, by
comparison with the subharmonic function `(1/2n) log(|k_w|² + η) + …`.

## N-27 (E). The law of large numbers (p. 4)

**Printed.** "one infers that `lim_{n→∞} (1/n) N_A^{(n)} = ∫_A ΔQ(z) dA(z)` for any measurable set `A`".

**Correction.** `∫_{A ∩ S_Q} ΔQ dA = σ_Q(A)` (the equilibrium measure `dσ_Q = ΔQ 𝟙_{S_Q} dA`, p. 11);
the mode of convergence (in expectation, in probability, almost surely) is not said. Counterexample
to the printed form: Ginibre, `A = B(0, 2)`: `N_A/n ≤ 1` but `∫_A ΔQ dA = 4`. (M01b author.)

Refinement (corrected-paper author): the weak convergence of `ρ_{n,1}/n` quoted ([14]) gives the limit
for sets with `σ_Q(∂A) = 0`, not for "any measurable set".

## N-28 (G). The derivation of (31) (p. 31)

(31) is correct, but its derivation is not: with `x, y > 0` and `(x - ζ)²`, the third line is the
expansion of `|erfc(-ζ)|²` and evaluates to `2√π erfc(-(ξ+η))` (numerically `5.938` at `ξ+η = 0.7`
against `2√π erfc(-0.7) = 5.948` and `2√π erfc(0.7) = 1.142`); the step from the third to the fourth
line replaces the even continuous function `erfc(|x₋| + ξ + η)` by `2H(x₋) erfc(x₋ + ξ + η)`, which
makes the `θ`-integral only conditionally convergent, and "Fourier inversion" is then applied at a
jump. Fix: keep `|x₋|` (inversion at a continuity point), or use Plancherel for
`h_s(t) = 𝟙_{t>0} e^{-√2 s t - t²}`: `e^{-θ²}|erfc((s+iθ)/√2)|² = (4/π) e^{-s²}|ĥ_s(√2θ)|²`
(the formalization). (M09 author; this corrects rv0 §F6, which found lines 3–4 correct.)

## N-29 (S). Theorem 1.2 for radially symmetric Ginibre-type ensembles (pp. 6–7)

For `Q_R = |z|²/R²` the corrected Theorem 1.2 follows from an exact formula, without Lemmas 1.3,
1.4: for a set `D` between the open and the closed centred disc of radius `r`, the Gram matrix of
the orthonormal system on `D` is diagonal, and `Var N_D = Σ_{j<n} P(N ≤ j) P(N > j)` with `N`
Poisson of mean `n r²/R²`; a normal approximation of the Poisson law in the window
`|j − x| ≤ √(4x log x)` (Chernoff tails, Robbins' Stirling bound) gives
`n^{-1/2} Var N_{A_n(δ)} → f(δ)/√π` with error `O(log n/√n)`, uniformly for `δ` in compact sets
(the uniformity claimed on p. 7). The limit does not depend on `R`, in agreement with the dilation
invariance (N-08) and with [41]. (M13 author.)

**Formalization.** `theorem12_ginibre`, `theorem12_ginibre_uniform` (M13).

## N-30 (C). The sets `A_n(δ)` (p. 6, (12))

With the strict inequality `|t| < |δ|` of (12), `A_n(δ)` is the open disc of radius
`R(1 + δ/√(2n))` for `δ > 0` (closed for `δ ≤ 0`) in the radial case, whereas the description of
[41] on p. 6 uses the closed disc for every `δ`: harmless (the circle is a null set for the law
(3)). For `|δ| > √(2n)` the tube of (12) contains `0` and `A_n(δ)` is no longer a dilation of the
droplet; only `n → ∞` with `δ` fixed matters. (M13 author.)

## N-31 (C). Existence and uniqueness of the orthonormal polynomials; `Z_n` (pp. 2–3)

The paper does not state that the planar orthonormal polynomials `p_j` (`j < n`) exist or are
unique, nor that `Z_n < ∞`; all three follow from its standing assumptions (p. 2: "`Q` is `C²`
on `ℂ`" and (2)). Existence holds exactly when the moment matrix
`(∫ z^i z̄^k e^{-nQ} dA)_{i,k<n}` is positive definite. For continuous `Q` with (2) the moments
`∫|z|^{2k} e^{-nQ} dA` are finite for `k + 1 < n(1+η)` (sharp for `Q = (1+η) log(1+|z|²)`),
which covers `k ≤ n − 1`, and the moment matrix is positive definite because a nonzero polynomial
vanishes only on a null set. Uniqueness for `j < n` (inverse Cholesky factors are unique) makes
the kernel (5) well defined. For the normalisations, the paper says that (2) "assures us that
`𝒵_n` exists" (the constant of (1)) and that `Z_n > 0` (the constant of (3)); `0 < Z_n < ∞`
follows from the same assumptions (`Z_n = n! ∏_j κ_j^{-2}`, N-25). The formalization uses only
continuity and (2), less than the paper's `C²`. Some regularity is needed: for a merely
measurable `Q`, (2) alone would not suffice (`Q = 2 log|z|²` off `0` gives `e^{-nQ} = |z|^{-4n}`,
not integrable at `0`), but the paper's `C²` assumption excludes this. (M14 author; rv13.)

**Formalization.** `isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys`,
`corrKernel_eq_of_isOrthonormalPolys`, `lintegral_jointDensity_pos_lt_top`,
`isProbabilityMeasure_eigenvalueLaw_of_growth` (M14); the main theorems without `p`:
`theorem11_canonical`, `theorem11_hausdorff_canonical`, `prop51_canonical`, `cor58_canonical`;
in the paper's own terms (`orthoPolys`, `Q̌`, `S̊_Q`): `theorem11_droplet`,
`theorem11_hausdorff_droplet`, `prop51_droplet`, `cor58_droplet`.

## N-32 (T). The Jacobian of the tubular coordinates (p. 30)

Printed `|∂(Re z, Im z)/∂(z₀, ξ)| = (|φ'(z₀)|/√(2nΔQ(z₀)))(1 − κ(z₀)ξ/√(2nΔQ(z₀)))`: besides `|φ'|`
(N-08) and the `√2` (N-16), the curvature factor has the wrong sign. With the outward normal and
`κ > 0` where `S_Q` is convex the area element is `(1 + κρ) ds dρ` (for `D̄(0,R)`,
`(R+ρ)e^{is/R}` has Jacobian `1 + ρ/R`). Harmless for the limit. (EdgeTheorem author; rv9.)
**Formalization.** `det_tubeDeriv`.

## N-33 (C). Global injectivity of `h_n` (p. 6)

"By an application of the inverse function theorem, `h_n` is a diffeomorphism": the inverse function
theorem gives local injectivity only; global injectivity on `∂S_Q × (−|δ|, |δ|)` for large `n` is the
tubular-neighbourhood theorem and needs in addition a chord-arc bound `|γ(s) − γ(s')| ≥ c|s − s'|`.
(EdgeTheorem author; rv9.) **Formalization.** `exists_chord_ge`, `exists_isTubeRadius`.

## N-34 (S). Lemma 6.1: the additive error (p. 31)

Since `|erfc(x+iy)| ≤ 2e^{y²}` the profile is `≤ 1`, so `|(b+e)² − b²| ≤ 2|e| + e²` pointwise and the
error of Lemma 1.3 contributes `O(log³n/√n · log^{3/2} n)` directly: the Cauchy–Schwarz step is not
needed. (EdgeTheorem author; rv9.) **Formalization.** `edgeKernelProfile_le_one`.

## N-35 (C/G). Uniformity in `δ` in Theorem 1.2 (p. 7, 32)

"Uniformly for `δ` in compact sets" is asserted without argument. It holds: the triple integral of
Lemma 6.2 is Lipschitz in `δ` uniformly in `n` (`|T_n(δ) − T_n(δ')| ≤ 8π|δ − δ'|`), and the
localization is needed only for `A_n(±D)`, by monotonicity of the tube in `|δ|`. (EdgeTheorem author;
rv9.) **Formalization.** `theorem12_corrected_uniform` (general `Q`, conditional),
`theorem12_ginibre_uniform` (`Q_R`, N-29).

## N-36 (S). Lemma 6.3 does not need the value `2π cot(r/2)` (p. 33)

`|e^{iα} − 1| ≥ (2/π) min(|α|, 2π − |α|)` and `|τ(s) − τ(s')| ≥ m|s − s'|` give
`|φ(z₀) conj φ(w₀) − 1| ≥ (2/π) max(r, m|s − s'|)`, and `∫_ℝ max(r, m|x|)^{-2} dx = 4/(mr)`.
(EdgeTheorem author.) **Formalization.** `norm_exp_sub_one_ge`, `lemma63`.

## N-37 (C). Two notions of "near the edge" (pp. 29, 32)

`I_n`, `Ĩ_n` use the normalised coordinate `|ξ|, |η| < ε_n = M√(log n)`; the localization uses the
Euclidean distance `M√(log n/n)`. They are compatible after enlarging `ε_n` to
`M√(max_{∂S} ΔQ · log n)` (nearest-point projection). (EdgeTheorem author.)

## N-38 (C). The form of Lemma 1.4 used in Section 6 (p. 33)

Section 6 uses the corrected Lemma 1.4 only for `d(z₀, w₀) ≥ √(log n/n)` and only through
`|𝒮(z,w)| ≲ |φ(z₀) conj φ(w₀) − 1|⁻¹` (the "second fact"); on `|φ(z₀) conj φ(w₀) − 1| ≥ A√(log n/n)`
the two are equivalent up to constants. The constants, and `n₀`, grow with the `O(√log n)` constant
`B` (a cubic term `e^{O(B³ log^{3/2} n/√n)}`, rv9 numerics). (EdgeTheorem author; rv9.)
**Formalization.** `EdgeOffDiagonalBound`, `edgeOffDiagonalBound_of_szego`.

## N-39 (C). The angular substitution in Lemma 6.1 (pp. 30–31)

With `φ(γ(s)) = e^{iτ(s)}`, `τ' = |φ'∘γ|`, the region `d(z₀, w₀) ≤ √(log n/n)` is
`|τ(s) − τ(s')| ≤ √(log n/n)`, and `θ = √(nΔQ(z₀))(τ(s) − τ(s'))/τ'(s)` maps it onto Lemma 6.2's range
`|θ| ≤ c√(log n)`, `c = √ΔQ(z₀)/|φ'(z₀)|`, with Jacobian `√(nΔQ(z₀))(1 + o(1))`; the arc-length
reading holds only up to `1 + o(1)`. (EdgeTheorem author.) **Formalization.** `lemma61`.

## N-40 (S). Numerical support for the corrected Lemmas 1.3 and 1.4

Ginibre (exact kernel, on the Lean regions): the corrected Lemma 1.3 has error `≈ 0.25–0.5·log n/√n`
(`B = 1, 2`, `n ≤ 6400`); elliptic Ginibre (`τ = 0.5`, `|φ'| ≠ 1`): error `→ 0` like `1/√n` with the
normalisation `L/|φ'|`, while `|φ'|` inverted leaves an `O(1)` error; the corrected Lemma 1.4 (both
forms) stays bounded. (rv9 §A.)

## N-41 (C). The obstacle function (p. 11)

"`Q̌` … the maximal subharmonic function that satisfies both `Q̌ ≤ Q` and `Q̌(z) = log|z|² + O(1)`":
"maximal" must mean *greatest*, and its existence is a theorem (the upper envelope of the class is
subharmonic after usc regularisation, and the regularisation is still `≤ Q` because `Q` is
continuous). The class is nonempty under continuity and (2) (sufficient, not necessary: for `Q ≡ 0`
it is nonempty, for `Q = −|z|²` empty). The two-sided condition `= log|z|² + O(1)` and the one-sided
`≤ log|z|² + O(1)` (p. 14) give the same function. (M15 author; rv10.) **Formalization.**
`obstacle`, `isGreatest_obstacle`, `isGreatest_obstacle_twoSided`, `obstacle_ginibreQ`.

## N-42 (C). Predroplet and droplet (p. 11)

"Under the assumption that `Q` is `C²` (or even `C^{1,1}`) the predroplet equals `S_Q ∪ 𝒩` where
`𝒩` is a set of measure 0 with respect to `σ_Q`": since `σ_Q(S_Q^c) = 0`, this only says
`S_Q ⊆ {Q̌ = Q}`, which holds for every continuous `Q` with (2); the `C^{1,1}` content is presumably
`σ_Q = ΔQ 𝟙_{{Q̌ = Q}} dA`, i.e. `∫_𝒩 ΔQ dA = 0`. (M15, M16 authors; rv10, rv11.) The inclusion is
`droplet_subset_predroplet`; for Ginibre `droplet = predroplet = D̄(0,1)`.

## N-43 (C). The equilibrium problem (pp. 3, 11)

The paper never states `S_Q := supp σ_Q` (p. 11 uses `S_Q` to write `σ_Q`); it minimises `I_Q` over
compactly supported probability measures and leaves `I_Q` unspecified elsewhere. The formalization
minimises over all probability measures (with `∞ − ∞ = +∞`) and proves that the minimiser is the
same, and unique; in Saff–Totik's normalisation `Q_ST = Q/2`, `c_Q = 2F_w`, and (2) implies their
admissibility. The constants in `dσ_Q = ΔQ 𝟙_{S_Q} dA` (`Δ = ∂∂̄`, `dA = dxdy/π`) are right; for
Ginibre `σ = 𝟙_D dA`, `I_Q(σ) = 3/4`, `Q̌ + 2U_Q = 1`. (M16 author; rv11.) **Formalization.**
`weightedEnergy`, `equilibriumMeasure`, `droplet`, `eq_equilibriumMeasure_of_isMinOn_compactSupport`,
`droplet_ginibreQ`.

## N-44 (T). "Convex body" (p. 14)

Should be "convex set". (M15 author; rv10.)

## N-45 (C). "The manifold of normal matrices" (p. 2, (1))

"`dM` is the Riemannian volume form on the manifold of normal matrices, induced by the standard
metric in `ℂ^{n²}`": for `n ≥ 2` the set of normal matrices is not an embedded `C¹` submanifold of
`ℂ^{n²}` (it is a cone, and at a matrix with repeated eigenvalues the tangent cone spans
`n² + Σ m_j² > n² + n` real dimensions). The normal matrices with distinct eigenvalues form an
embedded submanifold of real dimension `n² + n` whose complement in the normal matrices is null for
the `(n² + n)`-dimensional Hausdorff measure, so `dM` is that Hausdorff measure restricted to the
normal matrices; "volume form" should read "volume measure". (M17 author; rv12.)
**Formalization.** `normalMatrixVolume`, `normalMatrixVolume_eq_restrict_separable` (M17). The law
(3), which the paper quotes from [20], is derived from (1): the eigenvalue multiset of the matrix
model has the law (3) (`lintegral_charpoly_roots_matrixModel`), `0 < 𝒵_n < ∞` for continuous `Q`
with (2) (`matrixModelZ_pos`, `matrixModelZ_lt_top`), and `numberVariance` is the variance of the
number of eigenvalues of `M` in `A` (`numberVariance_eq_evariance_eigenvalueCount`).

## N-46 (S). Theorem 1.2 without Lemmas 1.3 and 1.4 (pp. 6–7, 29–33)

The paper deduces Theorem 1.2 from Lemmas 1.3 and 1.4 (Hedenmalm–Wennman, Ameur–Cronvall), which are
quoted, and are false as printed (N-05, N-07, N-17). The corrected theorem (arc length, N-08) does not
need them: for `Q` as in the paper it follows from two weaker facts on the kernel, which have an
elementary proof.
* **(L)** For `z₀ ∈ ∂S_Q`, `ξ, η ∈ ℂ` and `z = z₀ + ν(z₀) ξ/√(nΔQ(z₀))`,
  `w = z₀ + ν(z₀) η/√(nΔQ(z₀))`: `|𝒦_n(z,w)| / (nΔQ(z₀)) → ½ e^{-|ξ-η|²/2} |erfc((ξ+η̄)/√2)|`.
  Only the pointwise limit is needed, with no rate and no uniformity.
* **(D)** `∫_{|ζ-w| ≥ d} |𝒦_n(ζ,w)|² dA(ζ) ≤ C n e^{-c√n d}` if `B(w,2d) ⊆ S_Q` and `d ≥ C₀/√n`.
By (D) the part of the droplet at distance `≫ n^{-1/2}` of `∂S_Q` does not count; near `∂S_Q` the
reproducing property gives the convergence of the `L²` norms, so (L) and Scheffé's lemma give the limit
of the inner integral, and dominated convergence that of the variance. Neither the near-edge localization
of p. 33 (N-23), nor Lemma 6.3, nor the harmonic measure are used.

*Proof of (L).* `φ` maps the exterior of `S_Q` onto the exterior of the disc. The functions
`F_k = (n/2π)^{1/4} φ^{n-k} exp(n𝒬/2 + E + (k²/n)G₁)`, `1 ≤ k ≤ M√n`, with `𝒬, E, G₁` holomorphic off
the droplet and across its boundary, are almost orthonormal for `e^{-nQ} dA`: this is Cauchy's theorem
on the curves where the weight of `F_k` is constant to first order. Every polynomial of degree
`< n` is a combination of them plus a function with a zero of higher order at `∞`, which is of size
`e^{-cM²}` near `∂S_Q`. The sum `∑ F_k(z) conj F_k(w)` is a Riemann sum of the integral of the `erfc`.
Blueprint: `blueprint/M19_EdgeKernel.md`.

**Hypotheses** (`CS.SmoothEdgePotential`): `Q` is `C²` with (2), real analytic near `∂S_Q` (the paper:
near `S_Q`), `ΔQ > 0` on `S_Q` (so "strictly subharmonic" is read), `S_Q` equals the predroplet, and
`∂S_Q` is a closed simple `C²` curve with `S_Q` on its inner side ("simply connected with smooth
boundary").

*The conformal map.* The proof of (L) uses that the exterior conformal map extends beyond the unit
circle (`CS.IsExteriorChart`). The paper takes this for granted; here it is proved
(`exists_isExteriorChart`). Outside `S_Q` the gradient of `Q - Q̂` is `O(dist)`, `Q̂` being the
obstacle function, which is harmonic there; inverting `w ↦ ∂Q(z,w)` in the polarization gives a
holomorphic `Σ` off `S_Q` with `Σ(z) - z̄ → 0` at `∂S_Q`, and Cauchy's formula with the pair `ψ, Σ∘ψ`
extends `ψ`. Neither Carathéodory's theorem nor the Jordan curve theorem is used. Conversely the
chart gives a `C²` boundary, so the two hypotheses are equivalent (`smoothEdgePotential_iff`); in
particular a `C²` boundary is real analytic. Blueprint: `blueprint/M20_ExteriorChart.md`.
**Formalization.** `theorem12`, `theorem12_uniform` (for `δ_n → δ₀`), `theorem12_tendstoUniformlyOn`
(uniformly for `δ` in compact sets), and the same with the chart as hypothesis (`theorem12_droplet*`,
`CS.EdgePotential`). `EdgePotential.tendsto_norm_corrKernel_edge` is (L),
`exists_setIntegral_norm_sq_corrKernel_le` is (D). The conditional theorems `theorem12_corrected*`
stay. Not proved: Lemmas 1.3 and 1.4 themselves (the uniform asymptotics with a rate).

## Implementation log

Statement changes made after the statements were frozen (each authorised by the coordinator after a
review; `scripts/check_statements.py` lists them against the freeze tag):

* I-01 (rv4 F3, F4; M02): `divergence_const_smul` without `hψ`; `norm_mollify_le` without `hf` and
  `[CompleteSpace E]`; `weightedVariation_mollify_le_mul` without `hω` (unused hypotheses).
* I-02 (rv5 F1, F2, F11; M06): `exists_pairEnergy_le_of_contDiff` without `HasCompactSupport g`,
  `modelKernel_shift_le` without `hm`, `exists_eventually_gaussEnergy_le_pairEnergy` without
  `Measurable f` (implied or unused).
* I-03 (coordinator, M06): `exists_pairEnergy_le_of_contDiff`: the integral `∫⁻ z, ‖Dg‖√ΔQ` is
  parenthesised; as frozen, the binder extended over the `+` term and the right side was `⊤`
  (true but vacuous). Since then `scripts/check_binders.py` runs at every merge.
* I-04 (rv8 F1, F2, F3, F9; M13): constant `220 → 1000` in `edgeBound_edgeWidth_le`; new helpers
  `abs_poissonWeight_sub_gaussCell_le`, `edgeScaling_bounds`; `log_factorial_eq_stirling` from Tau
  Ceti's Binet remainder, `log_stirlingSeq_le` removed.
* I-05 (rv9 F2, F4; M12e, before the freeze): `EdgeLocalization` weakened to `∀ δ, ∃ M`;
  `Measurable Q` instead of `Continuous Q` in the main theorems of Theorem 1.2.
* I-06 (rv10 F2, rv11 F6, rv12 F3; M15, M16, M17): `setAverage_ball_test_eq` with a continuous test
  function; `weightedEnergy_eq_top_of_logarithmicEnergy_eq_top` for lower semicontinuous `Q`;
  `measurableSet_patchFrames` removed (unused).
* I-07 (quality pass, both parts): helpers removed in favour of Mathlib/Tau Ceti lemmas or a single
  project copy (30 declarations; reasons in `blueprint/QUALITY_PASS.md`). No pinned statement
  changed.
* I-08 (M19, M20): no pinned statement changed. Statements added: the theorems of N-46 and the
  definitions `SmoothEdgePotential`, `EdgePotential`, `IsExteriorChart`, `edgePointC`.
