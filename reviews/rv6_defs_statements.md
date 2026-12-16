# rv6 — Fidelity review of `Defs.lean`, `GaussEnergy.lean` and the main (★) statements

Branch `rv/rv6-defs-statements`, from `main` `e588e45`. Subject: **fidelity**. Do the
definitions and the 31 ★ statements say what the printed paper says, or what a documented
correction (NOTEBOOK) says? Proofs are out of scope, apart from truth sanity checks on the
★ statements that are still `sorry`.

I read:
- `blueprint/GUIDE_review.md`, README §1–§5 and `NOTEBOOK.md`;
- `reviews/rv0_paper_audit.md` §G, plus the items cited below;
- every declaration of `Defs.lean` and `GaussEnergy.lean`;
- the docstring and statement of every ★ (the list `MAIN` of `scripts/extract_statements.py`);
- `scripts/extract_statements.py` and `scripts/make_challenge.py`.

The formulas were checked against the page images of the printed PDF, pp. 1–13, 16–18, 20–22, 27
and 29–33. `literature/SOURCES.md` lists only the paper itself. The cited sources [9] (AHM) and
[14] (Berman) are therefore **not** available here, so "literally the cited result" below means
"literally (14), (15), (17) as the paper quotes them, read with N-26".

## Mechanical checks

Scratch directory: `/tmp/claude-1000/s/569030443773/scratchpad/rv6/`.

| File | What it tests | Result |
|---|---|---|
| `Probe1.lean` | `qLap Q z = (D²Q z (1,1) + D²Q z (i,i))/4`, via `laplacian_eq_iteratedFDeriv_complexPlane` | OK: quarter Laplacian, standard normalisation |
| `Probe1.lean` | `((⊤ : ℕ∞) : WithTop ℕ∞) ≠ ⊤`: the test fields of `weightedVariation` are `C^∞`, not analytic | OK |
| `Probe1.lean` | `ω z₀ < 0` for a single `z₀` ⟹ `weightedVariation ω f = 0` | OK (junk value, see F6) |
| `Probe1.lean` | `eigenvalueLaw (fun _ => 0) 1 = 0` and `numberVariance (fun _ => 0) 1 A = 0` (`Z₁ = ∞`) | OK (junk value, see F6) |
| `Challenge_noopen.lean` | Defs + the 31 ★, cut exactly as `extract_statements.py` cuts them | **fails** (F1) |
| `Challenge_noopen_check.lean` | same, `#check` of two ★ | `I` auto-bound: `∀ {I : ℂ} (s : ℝ), …` (F1) |
| `Challenge_fixed.lean` | Defs + `open Complex` + the 31 ★, `where`-forms cut before `where`, `-DautoImplicit=false` | OK: every ★ elaborates against Defs alone |
| `ChalTypes.lean` vs `ProjTypes.lean` | `#check @CS.<★>` with `pp.explicit`, `pp.notation false`, `pp.fullNames`: challenge vs project | **identical** (1919 lines) |
| (python, in the scratch dir) | each ★ in the code, whitespace-normalised, against its README §4 pin | 31 compared, **0 mismatches** |
| `Axioms.lean`, `Ax2.lean` | `#print axioms` of the 31 ★ | 19 without `sorryAx`, 12 with (list below) |

`qLap_ginibreQ` (proved) closes the normalisation check: `qLap |z|² = 1`, so the factor ¼ is
right. Its statement does not mention `Δ` directly. `Defs.lean` uses Mathlib's
`InnerProductSpace.instLaplacian` (confirmed by `#synth`), which is the trace of the Hessian.

## Summary verdict

**No blocker.** Every definition and every ★ statement says what the print says, or what the
documented correction says. Three qualifications apply:

1. The bulk ★ (`prop51`, `theorem11`, `theorem11_hausdorff`, `cor58`) are **conditional** on the
   quoted estimates (14)–(15), (17). These enter as the hypothesis `hE : KernelEstimates …`.
   Here `U` stands in for `S̊_Q` and `Qc` for `Q̌`. Neither `S_Q` nor `Q̌` is defined, and `U` is
   tied to the bulk only through `hE`. This is a documented design limitation (README §1, §2.6),
   not a fidelity defect. I checked that `KernelEstimates` is neither stronger than (14)/(17),
   which would risk vacuity, nor degenerate (D16 below), and the Ginibre ★ show that it is
   satisfiable.
2. One **major** finding concerns tooling, not mathematics (F1): the comparator extraction, as
   scripted, breaks 4 ★ and fails on 7. When `autoImplicit` is on (e.g. `lake env lean`), it also
   silently changes 2.
3. The rest are minor documentation findings.

## Definitions

| # | Definition | Paper | Verdict |
|---|---|---|---|
| D1 | `dA = (ofReal π)⁻¹ • volume` | p. 2, `dA = dx dy/π` | faithful |
| D2 | `qLap Q z = Δ Q z / 4` | (6), `Δ = ∂∂̄ = ¼(∂²ₓ+∂²ᵧ)` | faithful (Probe1, `qLap_ginibreQ`) |
| D3 | `divergence ψ z = Re(Dψ(z)1) + Im(Dψ(z)i)` | `∂ₓψ₁ + ∂ᵧψ₂` | faithful |
| D4 | `weightedVariation` | p. 13, corrected (N-02) | faithful with documented correction |
| D5 | `measureTheoreticBoundary` | p. 5 | faithful |
| D6 | `weight` | (3) | faithful |
| D7 | `IsOrthonormalPolys` | p. 3 | faithful with documented correction (N-24) |
| D8 | `corrKernel` | (5) | faithful |
| D9 | `jointDensity`, `eigenvalueLaw` | (3) | faithful; junk only off-model (F6) |
| D10 | `linearStatistic`, `numberVariance` | (7), `Var N_A` | faithful |
| D11 | `kernelVariance` | (9), 2nd line | faithful |
| D12 | `pairEnergy` | Prop. 5.1 | faithful |
| D13 | `BulkPotential` | Thm 1.1 hypotheses, (2), p. 11 | faithful; generalisation (weaker hypotheses) |
| D14 | `IsReproducingFamily` | pp. 10, 12 | faithful |
| D15 | `polB0`, `polB1`, `firstOrderKernel` | (15), p. 11 | faithful (with N-26 branch note) |
| D16 | `KernelEstimates` | (14), (17) | faithful to (14), (17) as quoted; (17) weakened (∃ `d`, `n ≥ n₀`) |
| D17 | `erfc` | p. 8 | faithful (path made explicit, N-16) |
| D18 | `edgeProfile` | p. 6–7, `f(δ)` | faithful |
| D19 | `ginibreQ`, `ginibreQc`, `ginibrePoly` | p. 4; p. 11 | faithful |
| D20 | `modelKernel`, `gaussEnergy`, `gaussEnergy3` (GaussEnergy) | §5 interface | consistent (not in ★) |

Details, by definition (only the points that needed checking).

**D1–D3.** `volume` on `ℂ` is Lebesgue measure on `ℝ²`, and `volume (ball z r) = π r²`. The
divergence is linear in `ψ` and the supremum in D4 is invariant under `ψ ↦ -ψ`, so the sign
convention is immaterial.

**D4 `weightedVariation`.**
- *Supremum.* It is taken over `ψ ∈ C_c^∞(ℂ, ℝ²)` with `‖ψ(z)‖ ≤ ω(z)` everywhere, of
  `ofReal (∫ f div ψ dx dy)`. This is Baldi's `∫ ω d|Df|` for continuous `ω ≥ 0`, which is the
  correction N-02. The printed definition (p. 13, `∫ f (div φ) ω dA`, `‖φ‖ ≤ 1`) computes
  `[fω]/π`.
- *Lebesgue measure.* With `dx dy`, the constants check out. Ginibre `A = D(0,a)` gives
  `(1/(2π√π))·2πa = a/√π`, the known value (p. 4, [1]; rv0 §G.5).
- *ℝ≥0∞.* The supremum is `≥ 0` (take `ψ = 0`), and `ofReal` loses nothing, since `ψ ↦ -ψ`
  is admissible.
- *Weight negative at some point.* If `ω < 0` at a single point, no `ψ` is admissible and the
  value is `0` (Probe1). No ★ is affected:
  - `prop51`, `theorem11`, `theorem11_hausdorff` and `cor58` use `ω = √(qLap Q ·) ≥ 0`;
  - `theorem11_ginibre` and `prop51_printed_false_ginibre` use `ω = 1`;
  - `weightedVariation_indicator_eq_lintegral` assumes `hω0 : ∀ z, 0 ≤ ω z`.

  Where `qLap Q < 0`, `√` truncates to `0` and forces `ψ = 0` there. This is harmless, because
  `support f ⊆ L ⊆ U` and a cutoff `χ ≡ 1` near `L` gives `∫ f div(χψ) = ∫ f div ψ`. Only
  `ω` near `supp f` matters, as README §2.5 says.
- *Integrability.* For non-integrable `f`, `∫ f div ψ` would be the junk `0`. All ★ assume
  `Integrable f` or use indicators of subsets of a compact set.

**D5 `measureTheoreticBoundary`.** It is the complement of `{density → 1} ∪ {density → 0}`,
written as an intersection of the complements. "`lim = 1`" is read as "the limit exists and
equals 1", which is the standard reading. It uses `volume (ball z r) = πr²` and open balls
(N-16). Together with `μH[1]` it gives the paper's `ℋ¹`: Mathlib's `hausdorffMeasure_segment`
gives `μH[1] (segment x y) = edist x y`, with Euclidean `edist` on `ℂ`, so `μH[1]` is
arc length.

**D7 `IsOrthonormalPolys`.** It requires, for `j, k < n` only:
- `natDegree = j`;
- leading coefficient `> 0` in `ComplexOrder`, i.e. real positive;
- integrability, and `∫ p_j p̄_k e^{-nQ} dA = δ_jk`.

Restricting to `j, k < n` is N-24, and it is right: under (2), moments of order `≥ n(1+η) - 1`
can diverge. `p : ℕ → ℕ → ℂ[X]` in the ★ records the dependence `p_j = p_{n,j}`.

**D8 `corrKernel`.** It is (5) symbol by symbol: `e^{-n(Q(z)+Q(w))/2} Σ_{j<n} p_j(z) \overline{p_j(w)}`.

**D9 `jointDensity`, `eigenvalueLaw`.** `∏_i ∏_{j>i} |z_j - z_i|² ∏_j e^{-nQ(z_j)}` against
`dA^{⊗n}` is (3). The normaliser is the `ℝ≥0∞` inverse of `Z_n = ∫⁻ jointDensity`.
- *Probability law.* It is a probability measure iff `0 < Z_n < ∞`.
  - Under `IsOrthonormalPolys Q n p` it is one: `isProbabilityMeasure_eigenvalueLaw`, with
    `Z_n = n!/|∏κ_j|²` (`lintegral_jointDensity`), both in `Determinantal/Law.lean:192–201`,
    proved.
  - For measurable `Q`, `Z_n > 0` always, since the density is positive off a null set.
- *Junk cases.*
  - `Z_n = ∞`, e.g. no growth: the law is the zero measure and `numberVariance = 0` (Probe1).
  - `n = 0`: the law is a Dirac mass and `Var = 0`, which is correct.
  - `Measure.pi fun _ => dA` elaborates without a `SigmaFinite dA` instance in `Defs.lean`.
    `Measure.pi` is defined by the outer-measure construction, which is the genuine product for
    the σ-finite `dA`. The instance is supplied in `Determinantal/Law.lean:36`.

  F6 checks that no ★ uses `numberVariance` in a junk case.

**D13 `BulkPotential`.**
- `ContDiff ℝ 2 Q`: Q is C² on ℂ (p. 2).
- `growth`: `∃ η > 0, ∃ R, ∀ |z| ≥ R, (1+η) log|z|² ≤ Q(z)` is equivalent to (2)'s
  `liminf Q/log|z|² > 1`. Take `1+η` strictly between 1 and the liminf; conversely, the liminf
  is `≥ 1+η`.
- `AnalyticOnNhd ℝ Q U`: real analytic on `U`.
- `qLap_pos`: `ΔQ > 0` **on `U`**. The print (p. 5) says "ΔQ > 0 on `S_Q`", which is stronger.
  Lean is weaker, so the theorem is stronger, and it is still true: only compacts of `U` are used.
- `obstacle_le` and `obstacle_growth` are one-sided surrogates for `Q̌ ≤ Q` and
  `Q̌ = log|z|² + O(1)` (p. 11). Only the upper bound on `Qc` is used (Lemma 5.2:
  `Q - Qc ≥ η log|z|² - C`). The true `Q̌` satisfies both, so any `(Q, Q̌)` of the paper is an
  instance. `Qc = Q` is excluded, since `growth` and `obstacle_growth` contradict each other as
  `|z| → ∞`.
- `ginibreQc` is the true Ginibre obstacle function: `|z|²` on `D̄`, `1 + log|z|²` outside,
  continuous at `|z| = 1`.

**D15 `polB0`, `polB1`, `firstOrderKernel`.**
- `polB0 Q₂ z w = ∂_w ∂_z Q₂(z,w)` and `polB1 = ½ ∂_w ∂_z log B₀`, as on p. 11.
- `firstOrderKernel = (nB₀(z,w̄) + B₁(z,w̄)) e^{n(Q₂(z,w̄) - Q(z)/2 - Q(w)/2)}`, which is (15).
- `deriv` here is the complex derivative (`ℂ → ℂ`).
- `Complex.log` is the principal branch (N-26). This is harmless:
  - the bundle with `ε` implies the bundle with any `ε' < ε` (same `V`, `Q₂`);
  - `B₀(w,w̄) = ΔQ(w) > 0` on `L` (`polB0_antiDiag_eq_qLap`, `Polarization/Partial.lean:147`,
    proved; this is also a second machine check of the ¼ in `qLap`);
  - so for small `ε`, `B₀(z,w̄)` stays in the slit plane and `polB1` is the analytic `B₁`.
- Ginibre witness: `Q₂ = z·w`, `V = ℂ²`, `ε = 1 - r`, so `B₀ = 1` and `B₁ = 0`
  (`Ginibre/Estimates.lean:38, 303`).

**D16 `KernelEstimates`: is it literally (14), (17)? Can it trivialise the theorems?**

- *(14)–(15).* `∀ L ⋐ U, ∃ ε > 0, V open, Q₂ ℂ-analytic on V` with:
  - `(z, w̄) ∈ V`, `(z, z̄) ∈ V` and `Q₂(z, z̄) = Q(z)` for `w ∈ L`, `|z-w| < ε`;
  - `∃ C n₀, ∀ n ≥ n₀, ∀ w ∈ L, |z-w| < ε → |K_n - 𝒦¹_n| ≤ C/n`.

  This is (14) (p. 10, "fix any compact `K ⊂ S̊_Q` … uniformly for `|z - w| < ε` … for `n` big
  enough"), with `w ∈ K` made explicit (N-26). The existence clause for `Q₂` is the polarization
  of p. 11 ("guaranteed to exist on any compact set for `|z - w̄| < ε` if we pick `ε` small").
  Real analyticity of `Q` on `U ⊇ L` gives it by gluing local polarizations: bidisc overlaps
  `D×D̄` meet the anti-diagonal.

- *`Q₂` is not free.* A loose `∃ Q₂` would let `𝒦¹_n` be chosen to fit an arbitrary `K`,
  which would make `prop51` false; a fully free `𝒦¹_n` would also make the hypothesis vacuous
  for the true kernel. Neither happens:
  - For `w ∈ L`, `|z - w| < ε`, the segment `t ↦ (w + t(z-w), w̄)` lies in the required set and
    hence in `V`.
  - It joins `(z, w̄)` to `(w, w̄)` on the anti-diagonal disc `{(z', z̄') : |z'-w| < ε}`, where
    `Q₂ = Q`.
  - That disc is a maximal totally real submanifold of `ℂ²`.
  - Hence two admissible `(V, Q₂)`, `(V', Q₂')` agree on the component of `V ∩ V'` containing
    disc and segment (identity theorem).
  - Hence `polB0`, `polB1` and `Q₂(z, w̄)` at the evaluation points are determined by `Q`
    (analytic continuation along the segment).

  So `firstOrder` pins `K_n` near the diagonal to the paper's `𝒦¹_n`. In particular it pins
  `K_n(w,w) = nΔQ(w) + B₁ + O(1/n)`, which is why `K ≡ 0` cannot satisfy it on a nonempty `L`.

- *(17).* `∀ L ⋐ U, ∃ C ε d > 0, n₀, ∀ n ≥ n₀, w ∈ L, z ∈ ℂ:
  |K_n(z,w)| ≤ Cn e^{-ε√n min(d,|z-w|)} e^{-n(Q(z)-Qc(z))/2}`. Against p. 11:
  - "for some constants `C, ε > 0` … `d_K` the distance between `K` and `S_Q^c`" ✓;
  - `∃ d` in place of `d_K` is weaker, since `d ≤ d_K` loosens the bound, and the paper's
    instance `d = d_K` is admissible;
  - `n ≥ n₀` is weaker as well.
  The hypothesis is therefore implied by the quoted (17).

- *Strength and satisfiability.* `KernelEstimates` is implied by the quoted results (stronger
  would risk vacuity), and it is satisfiable for a non-degenerate kernel:
  `ginibre_kernelEstimates`, `ginibre_bulkPotential` and `ginibre_isOrthonormalPolys` are all
  proved, with no `sorryAx`.
- *Strong enough for the proofs.* (16), (18) on compacts and the corrected (21) are derived from
  it in `Polarization.lean`, which is fully proved. The off-diagonal Lemma 5.2 needs (17) only
  for `w ∈ L`, using `norm_symm`.

The bundle therefore neither trivialises the ★ nor is it stronger than what the paper quotes.

**D17, D18.**
- `erfc ζ = (2/√π) ∫_0^∞ e^{-(ζ+t)²} dt`, along the horizontal ray. The integrand is absolutely
  integrable and the ray eventually lies in the decay sector, so this is the entire `erfc`.
  `erfc_ofReal` and `re_erfc_mul_I` are proved.
- `edgeProfile δ = √(2π) ∫_{(δ,∞)} Re(erfc t · erfc(-t))/4`, which is `f(δ)` of pp. 6–7. The
  product is real for real `t`.
- The closed form of p. 17 needs **no** contour shift with this definition: `√2c + s`,
  `s ≥ 0`, is exactly the horizontal ray.

**D19 `ginibrePoly`.** `√(n^{j+1}/j!) z^j` is right: `∫|z|^{2j} e^{-n|z|²} dA = j!/n^{j+1}`.
This agrees with rv0 §G.9 and is proved (`ginibre_isOrthonormalPolys`).

**D20 `GaussEnergy`.**
- `modelKernel a n w z = n²a(w)² e^{-na(w)|z-w|²}` is consistent with `|K_n|² ≈ n²ΔQ² e^{-nΔQ|z-w|²}`.
  Its `dA`-mass is `n a(w)`, matching the reproducing property and `K_n(w,w) ≈ nΔQ(w)`.
- `gaussEnergy` and `gaussEnergy3` are as documented.
- None of these occurs in a ★, so the challenge does not depend on them (verified: the challenge
  compiles with `Defs.lean` only).

## ★ statements

Proof status from `#print axioms` (`Ax2.lean`):
- **Proved:** `isReproducingFamily_corrKernel`, `variance_linearStatistic`,
  `numberVariance_eq_kernelVariance`, `weightedVariation_indicator_eq_lintegral`, the three Ginibre
  hypothesis results, `integral_exp_quadratic_eq_erfc` (and `_printed_false`), `lemma13_printed_false`,
  `lemma14_integral`, `lemma14_integral_not_isBigO`, `integral_exp_mul_norm_erfc_sq`, `lemma62`,
  `edgeProfile_zero`, `tendsto_edgeProfile_atBot`, `tendsto_edgeProfile_atTop`, `edge_constant`,
  `theorem12_printed_false`.
- **`sorry`:** `prop51`, `prop51_printed_false`, `theorem11`, `theorem11_hausdorff`, `cor58`,
  `theorem11_ginibre`, `prop51_printed_false_ginibre`, `lemma42`, `lemma42_printed_endpoint_false`,
  `lemma42_printed_false`, `lemma14_printed_false`, `lemma63_integral`.

| ★ | Paper | Verdict | Direction of any deviation from print |
|---|---|---|---|
| `isReproducingFamily_corrKernel` | pp. 10, 12 | faithful | adds `Continuous Q` (standing C²) |
| `variance_linearStatistic` | (8) | faithful, documented (N-25) | `f` bounded measurable (print: no hypothesis) |
| `numberVariance_eq_kernelVariance` | (9) | faithful | — |
| `weightedVariation_indicator_eq_lintegral` | (24) | faithful, corrected definition (N-02, N-20) | infinite perimeter included (both sides `∞`) |
| `prop51` | Prop. 5.1 | faithful, documented correction | constant `1/(π√π)` (N-01); support in `L ⋐ U` (N-03); abstract `K` (generalisation); conditional on `hE` |
| `prop51_printed_false` | Prop. 5.1 | faithful refutation | under `0 < [f] < ∞`; genuine (follows from `prop51` + uniqueness of limits) |
| `theorem11` | Thm 1.1 | faithful, conditional on `hE` | weighted-perimeter form; `U`, `Qc` surrogates; `ΔQ > 0` only on `U` (weaker hypothesis) |
| `theorem11_hausdorff` | Thm 1.1, (10) | **the printed formula** for every Borel `A ⋐ U`, conditional on `hE` | as `theorem11`; infinite perimeter covered (N-20) |
| `cor58` | Cor. 5.8, (29) | faithful with documented correction (N-15) | **weaker** than print: `A ⊆ L ⋐ U` (print: any Borel `A` of finite perimeter); `O(1)` replaced by `C([𝟙_A]+1)`, `C` uniform in `n` and `A ⊆ L`; the print's "(10) uniformly for all `A ⊂ K`" is neither formalized nor refuted |
| `ginibre_isOrthonormalPolys`, `ginibre_bulkPotential`, `ginibre_kernelEstimates` | p. 4, p. 11, (14)–(17) | faithful (non-vacuity witnesses) | `U = ball 0 1 = S̊_Q`, `Qc = Q̌` exactly |
| `theorem11_ginibre` | Thm 1.1 for `Q = |z|²` ([45, 46], p. 4) | faithful | weight `1 = √(qLap ginibreQ)` (F5) |
| `prop51_printed_false_ginibre` | Prop. 5.1 | faithful refutation | witness `f` must have `0 < [f] < ∞` (else both limits agree), so no junk route |
| `integral_exp_quadratic_eq_erfc` | p. 17 display | faithful, corrected (N-06) | — |
| `integral_exp_quadratic_eq_erfc_printed_false` | p. 17 last line | faithful refutation | genuine at `a = b = 0`, `β = 2` |
| `lemma42` | Lemma 4.2 | faithful, corrected (N-09) | endpoint term added; uniformity only for `a ≥ -(γ/2) log n`; fixed `γ` (F7) |
| `lemma42_printed_endpoint_false` | Lemma 4.2 as printed | faithful refutation of the **literal** print | refutes even the restricted range `a, b ≥ -(γ/2)log n`, so stronger than needed |
| `lemma42_printed_false` | Lemma 4.2 | refutes a **hybrid** (corrected endpoint + printed uniformity) | see F4 |
| `lemma13_printed_false` | Lemma 1.3, (13) | faithful refutation (N-05) | special case `M = 1` of the `O(·)` ranges; robust for every `M > 0` |
| `lemma14_printed_false` | Lemma 1.4 | faithful refutation (N-07) | special case `M = 2`; robust for every `M > 0`; singular points excluded (no junk) |
| `lemma14_integral` | p. 21 | faithful | — |
| `lemma14_integral_not_isBigO` | p. 21 | faithful refutation | `IsBigO atBot` is weaker than the uniform claim, so its negation is stronger |
| `integral_exp_mul_norm_erfc_sq` | (31) | faithful | `s = ξ + η` |
| `lemma62` | Lemma 6.2 | faithful, generalised | any `ε_n → ∞`, any `c > 0` (print: `ε_n = M√log n`, `c = √ΔQ/|φ′|`) |
| `edgeProfile_zero`, `tendsto_edgeProfile_atBot/atTop` | p. 7 | faithful | — |
| `edge_constant` | p. 33, last display | faithful | arithmetic identity `(1/4π²)(π/√2)∫ = f(√2δ)/(2π√π)` |
| `lemma63_integral` | p. 33 | faithful, corrected (N-10) | circular distance; exact value `2π cot(r/2)` |
| `theorem12_printed_false` | Thm 1.2 | faithful refutation (N-08) | refutes "∀ admissible `Q`" through the family `Q_R` |

### Printed-false instantiations, symbol by symbol

**`lemma13_printed_false`** (p. 8, (13)). Ginibre: `S_Q = D̄`, `φ = id`, `|φ′| = 1`,
`n⃗(z₀) = z₀`, `ΔQ = 1`.

| Print | Lean |
|---|---|
| `(n√(ΔQ(z₀)ΔQ(w₀)))⁻¹ |𝒦_n(z₀ + n⃗ξ/√(nΔQ), w₀ + n⃗η/√(nΔQ))|` | `‖corrKernel … (z₀ + z₀ξ/√n) (w₀ + w₀η/√n)‖ / n` |
| `exp(-½|ξ-η|² - nΔQ L²/(2|φ′|²))`, `L = log(φ(z₀)\overline{φ(w₀)})` | `‖cexp(-‖ξ-η‖²/2 - n L²/2)‖`, `L = Complex.log (z₀ * conj w₀)`; `L ∈ iℝ`, so the exponent is real and `‖·‖` is the identity |
| `|erfc((ξ+η̄)/√2 + √(nΔQ) L/(√2|φ′|))|` | `‖erfc((ξ + conj η)/√2 + √n L/√2)‖` |
| `(½ + O(log³n/√n)) E` | `|LHS - ½E| ≤ C log³n/√n · E`, `n ≥ n₀` |
| `|z₀ - w₀| = O(√(log n/n))`, `ξ, η = O(√log n)` | `≤ √(log n/n)`, `≤ √log n` (the `M = 1` instance) |

The counterexample `z₀ = 1`, `w₀ = e^{-iτ}`, `ξ = η = 0` works for every range constant `M > 0`:
`E ≥ e^{nτ²/2} = n^{M²/2} → ∞` with `τ = M√(log n/n)`, while `|𝒦_n|/n ≤ 1`. The principal
branch is fine, since `z₀w̄₀ = e^{iτ}` is near 1. There is no junk value: the proof is checked,
and it uses `norm_corrKernel_ginibre_le` and `Re erfc(iy) = 1`.

**`lemma14_printed_false`** (p. 9). `𝒮(z,w) = (1/2π)√φ′(z)\overline{√φ′(w)}/(φ(z)\overline{φ(w)} - 1)
= (1/2π)/(z w̄ - 1)` for `φ = id`. Lean has `C * ‖(1/(2π) : ℂ) / (z * conj w - 1)‖ * exp(-ξ.re² - η.re²)`.
- The guard `z conj w ≠ 1` removes the junk `x/0 = 0` (the rv2 fix). The counterexample point
  `z = w = 1 - 2√(log n/n)` has `z w̄ = (1 - 2√(log n/n))² ≠ 1` for `n ≥ 2`, so it passes the guard.
- The refutation works for every range constant `M > 0`. With `ξ = η = -M√log n`, the left
  side is `≥ √n/2`, since `𝒦_n(z,z) = n·P(Poisson(n|z|²) < n) → n`. The right side is
  `≲ C√n n^{-2M²}/(M√log n)`.
- `𝒮` is evaluated inside the droplet with `φ = id` continued. N-07 records this, and the paper
  applies Lemma 1.4 there (N-18), so the encoding is faithful.

**`theorem12_printed_false`** (p. 7). For `Q_R = |z|²/R²`:
- `ΔQ_R = 1/R²`. The droplet has `ΔQ_R · (area/π) = 1`, so `S_Q = D̄(0,R)`.
- `φ(z) = z/R` (`φ(∞) = ∞`, `φ′(∞) = 1/R > 0`), so `dω = |φ′| dℋ¹ = R⁻¹ dℋ¹` (p. 6).
- `∫_{∂S_Q} √ΔQ dω = (1/R)(1/R)(2πR) = 2π/R`, so the printed limit is
  `f(0)/(2π√π) · 2π/R = f(0)/(R√π)`, which is the Lean target `edgeProfile 0 / (R * √π)`.
- `A_n(0) = S_Q ∪ S^0_{Q,n}` with `S^0_{Q,n} = {h_n(z,t) : |t| < 0} = ∅`, so
  `A_n(0) = closedBall 0 R`.
- `Q_R` satisfies all hypotheses of Theorem 1.2 (real analytic, strictly subharmonic, smooth
  simply connected droplet = predroplet).
- The proof (checked, no `sorry`) uses the exact dilation identity `numberVariance_dilate`. The
  law for `Q_R` is non-junk (`Z_n < ∞`; it reduces to Ginibre, which has
  `ginibre_isOrthonormalPolys`), so the statement is a genuine refutation, not a junk one. The
  `R = 1` instance is in fact the correct Ginibre value: only the `R`-dependence is wrong, as N-08
  says.

**`integral_exp_quadratic_eq_erfc_printed_false`.** This is the last line of the p. 17 display,
character for character, with `a = Re ξ`, `b = Re η`, `β = √nα`:
`e^{-½a²-½b²-½(a+b)iβ+β²/8} erfc((a+b)/√2 - iβ/(2√2))`. It is refuted at `a = b = 0`, `β = 2`
(ratio `e`, and `erfc(-i/√2) ≠ 0`). At `a = b = β = 0` the two forms agree, so a refutation
needs `β ≠ 0` or `a = b ≠ 0`, which the proof uses.

**`lemma42_printed_endpoint_false`.**
- *Print.* `Σ_{j=1}^{m_n} h e^{-(a+jh)²-(b+jh)²+iβjh} = ∫_0^∞ e^{-(a+t)²-(b+t)²+iβt}dt +
  O((|a|+|b|+|β|+log n)² log n/n)`.
- *Lean.* `h = γ/√n`, `γ = γ₀ = |φ′|/(2√ΔQ)`, `m_n = ⌊√n log n⌋₊` (forced by the proof's
  `g_n(t) = f_n(t log n)`, N-09), `β = √nα`.
- *Failure point.* At `a = b = β = 0` the defect is `γ/(2√n) + O(log³n/n)`.

**`prop51_printed_false`, `prop51_printed_false_ginibre`.** The printed constant `1/(2π√π)`.
The hypotheses `h0`, `htop` and, for the Ginibre form, `prop51` for Ginibre force
`0 < [f] < ∞`, so neither can hold through `0 = 0` or `∞ = ∞`.

### Truth sanity checks of the `sorry` ★ (edge cases)

- **`prop51`, `theorem11`, `theorem11_hausdorff`.**
  - `n = 0`: the term is `⊤·x`, which is irrelevant to the limit.
  - `[f] = ∞`: the limit `∞` is right (N-04 route, README §5.4).
  - `A = ∅` or `U = ∅`: both sides are `0`.
- **`cor58`.**
  - `n = 0`: `Var = 0`.
  - `[𝟙_A] = ∞`: the right side is `⊤` once the prover picks `C > 0`. For `n ≥ 1` it is `⊤`
    already from the first term; for `n = 0` it needs `C > 0`, which is available because `C`
    is existential.
  - Finite perimeter: the `O(1)` must be `C([𝟙_A]+1)`, not `C`. The sharper `G³` bound of M05
    (no `log` loss) is what avoids an error of `C log³n·[𝟙_A]`. README §5.5 says this. Plausible.
- **`lemma42`.**
  - Unbounded `b`, `β`: the trapezoid error is `(mh)h² sup|g″|/12`, with
    `sup|g″| ≲ (|a|+|b|+|β|+log n)²`, because `|b+t|^k e^{-(b+t)²}` is bounded. This is
    `≲ (…)² log n/n`.
  - The tail and the far endpoint term are `≤ e^{-(γ log n/2 - γ/√n)²}`, using
    `a ≥ -(γ/2) log n`.
  - Unrestricted `b` is fine, since `|e^{-(b+t)²}| ≤ 1`. True.
- **`lemma42_printed_false`.** At `a = b = -2γ log n`, `β = 0`: the sum and the endpoint term
  are `≤ e^{-2γ² log²n}`, and `∫_0^∞ ≈ √(π/2)`. True.
- **`lemma63_integral`.**
  - `r = π`: `{|arg| ≥ π} = {e^{iu} = -1}` is null, so the integral is `0 = 2π cot(π/2)`.
  - `r → 0` is excluded (`0 < r`).
  - The integrand is bounded on `{|arg| ≥ r}`. True.
- **`lemma14_printed_false`.** Computed above. True.

## Findings

**F1 (major; tooling, not fidelity). The comparator challenge, as scripted, does not compile and
silently changes two ★.** `scripts/extract_statements.py:45` cuts every ★ at the first ` :=`
(`.*?(?= :=)`) and appends ` := by sorry`. `scripts/make_challenge.py` then inserts the result
inside `Defs.lean`'s section, whose opens lack `Complex`. Reproduced in
`Challenge_noopen.lean`, with the extraction regex copied from the script:

- (a) **`where`-form ★.** Four ★ are declared in `where` form, and so is their README §4 pin
  (`… where\n  measurable n`):
  - `isReproducingFamily_corrKernel`, `ginibre_isOrthonormalPolys`, `ginibre_bulkPotential`,
    `ginibre_kernelEstimates`.

  For these the cut lands inside the `where` block. The challenge then contains, e.g.,
  `IsReproducingFamily … where measurable n := by sorry`, and fails with
  `Fields missing: norm_symm, reproducing` (and similarly for the other three).
  `check_statements.py` does cut at `where`, so the two scripts disagree.
- (b) **Missing `open Complex`.** Seven ★ fail with `cexp` unknown:
  - `integral_exp_quadratic_eq_erfc` and `_printed_false`;
  - the three `lemma42` statements;
  - `lemma13_printed_false`;
  - `lemma63_integral`.
- (c) **Silent change.** `integral_exp_mul_norm_erfc_sq` and `lemma62` use `I` but not `cexp`.
  Compiled with `lake env lean` (no package `leanOptions`, so `autoImplicit` is on), they
  elaborate **without error** as
  `@integral_exp_mul_norm_erfc_sq : ∀ {I : ℂ} (s : ℝ), …` and `@lemma62 : ∀ {I : ℂ} (δ c : ℝ), …`.
  These are different and false statements: `I = 0` breaks (31).

  Comparator would flag the type mismatch with the solution, so this is not a soundness hole.
  But the generated challenge would be wrong. `CSChallenge.lean` is in no `lean_lib` of
  `lakefile.toml`, so the package's `autoImplicit = false` reaches it only if comparator builds
  it as a module of the package; with `lake env lean`, as in my reproduction, it does not.

**Fix:**
1. `extract_statements.py`: cut at the first top-level ` :=` **or** ` where\n` (the rule of
   `check_statements.py`), then append ` := by sorry`. Mirror this in the verbatim check of
   `make_challenge.py`, which today requires `(?= :=(?: by sorry|\n  by sorry)\n)` (`make_challenge.py:25`).
2. Emit `open Complex` as the first line after the header of `comparator/statements.lean`. The
   other opens of the ★ files (`MeasureTheory Metric Set Filter Polynomial`, scoped
   `ENNReal NNReal Topology Real ComplexConjugate`) are already open in `Defs.lean`.
3. Compile the challenge with `autoImplicit = false`: either declare `CSChallenge` and
   `CSSolution` as `lean_lib`s (they inherit the package `[leanOptions]`), or have
   `make_challenge.py` write `set_option autoImplicit false in` before each theorem.

**Evidence that the fix suffices:** with (1)–(3) applied by hand (`Challenge_fixed.lean`), all 31
★ elaborate against `Defs.lean` alone. Their fully explicit elaborated types are **identical**
to the project's (`pp.explicit true`, `pp.notation false`, `pp.fullNames true`; 1919 lines,
`diff` empty). So "every notion in the ★ is in `Defs.lean`" holds, and the extra scoped opens
of `Defs.lean` (`ComplexOrder`, `Laplacian`) change nothing.

**F2 (minor; doc). The conditional nature of the bulk ★ is not in their docstrings.** The
docstrings of `prop51`, `prop51_printed_false`, `theorem11`, `theorem11_hausdorff` and `cor58`
say "in a compact subset of the bulk" and "Theorem 1.1 (p. 5)". They do not say:
- that the quoted estimates (14)–(15), (17) are the hypothesis `hE`;
- that `U` and `Qc` stand for `S̊_Q` and `Q̌`;
- that `U` is tied to the droplet only through `hE`.

The challenge reader sees only these docstrings and `Defs.lean`. `Defs.lean`'s `KernelEstimates`
docstring does explain it. **Fix:** append to each docstring "assuming the kernel estimates
(14)–(15), (17) quoted from [14], [9] (hypothesis `hE`); `U` stands for `S̊_Q` and `Qc` for
`Q̌`". Docstring changes are not statement changes. `check_statements.py` strips comments,
but `make_challenge.py` matches docstrings verbatim, so regenerate `statements.lean`.

**F3 (minor; doc drift). The README and the NOTEBOOK still describe the old `theorem11_hausdorff`.**
- README §1, row "Theorem 1.1", says the `ℋ¹` form is "for `A` of finite perimeter (N-20)".
- The first "Formalization:" sentence of N-20 says the same.

The pinned `theorem11_hausdorff` has no perimeter hypothesis. It is derived from `theorem11` and
the fully proved (24), which covers infinite perimeter by Federer. **Fix:** "and the printed
`∫_{∂_*A} √ΔQ dℋ¹` form, for every Borel `A ⋐ S̊_Q` (both sides `∞` when `A` has infinite
perimeter; N-20)". Also, README §1's column "Status" says "proved" for rows whose ★ are still `sorry`
(`prop51`, `theorem11`, `cor58`, `lemma42`, `lemma63_integral`, …; the 12 listed above). Write "pinned; to be proved" until they are.

**F4 (minor; naming and doc).**
- `lemma42_printed_false` refutes a **hybrid**: the corrected endpoint term with the printed
  uniformity "for `ξ, η ∈ ℂ`". The literal print (no endpoint term) is refuted by
  `lemma42_printed_endpoint_false`. The docstrings say this correctly, but README §1 and a
  reader of the name may not see it. **Fix (optional):** in README §1 write "the uniformity 'for
  `ξ, η ∈ ℂ`' is false even with the endpoint term (`lemma42_printed_false`)". Renaming a
  pinned statement (e.g. `lemma42_uniform_false`) would be clearer but is not necessary.
- The docstring of `integral_exp_quadratic_eq_erfc` (`Erfc.lean:451–454`) is garbled: "… (with
  `a = Re ξ`, `b = Re η`, `β = √n α`), called The printed exponent …". **Fix:** "…, `β = √n α`).
  The printed exponent … must be …".

**F5 (minor; MAIN list). Add `qLap_ginibreQ` to `MAIN`.**
- `theorem11_ginibre` and `prop51_printed_false_ginibre` are stated with the weight `fun _ => 1`.
  `qLap_ginibreQ : qLap ginibreQ z = 1` (proved) is what makes them instances of `theorem11` and
  `prop51` with the weight `√(qLap ginibreQ ·)`.
- It is also the only machine-checked witness, visible in the challenge, that `qLap` carries the
  right factor ¼ against Mathlib's `Δ`.
- **Fix:** add `qLap_ginibreQ` (and, optionally, `corrKernel_ginibre`) to `MAIN` in
  `extract_statements.py` and to the README "main results" marking.

**F6 (minor; doc of junk values; no ★ affected).** Two junk values are undocumented (Probe1):
- (a) `weightedVariation ω f = 0` as soon as `ω z₀ < 0` for one `z₀`.
- (b) `eigenvalueLaw Q n = 0`, hence `numberVariance Q n A = 0`, when `Z_n = ∞` (e.g. `Q = 0`,
  `n = 1`).

No ★ reaches either:
- (a) Every ★ weight is `√(·) ≥ 0` or `1`, or comes with `hω0`.
- (b) Every ★ use of `numberVariance` satisfies `Z_n < ∞`:
  - `theorem11`, `theorem11_hausdorff`, `cor58` and `numberVariance_eq_kernelVariance` have `hp`,
    which gives `isProbabilityMeasure_eigenvalueLaw` (`Determinantal/Law.lean:201`);
  - `theorem11_ginibre` is Ginibre (`ginibre_isOrthonormalPolys`);
  - `theorem12_printed_false` uses `Q_R`, which reduces to Ginibre by `numberVariance_dilate`.

**Fix:** one sentence in each docstring, e.g. "If `ω` is negative somewhere, no field is
admissible and the value is `0`; the statements use `ω ≥ 0`" and "If `Z_n = ∞` (no growth
condition) this is the zero measure; under `IsOrthonormalPolys` it is a probability measure
(`isProbabilityMeasure_eigenvalueLaw`)".

**F7 (minor; optional strengthening).** `lemma42` is stated for a fixed `γ > 0`. Its use in
Section 4 (the sum with `γ₀ = |φ′(z₀)|/(2√ΔQ(z₀))`, then (27) and Lemma 1.3, "uniformly for
`z₀, w₀ ∈ ∂S_Q`") needs uniformity for `γ` in a compact subset of `(0, ∞)`. The print does not
state it either, so `lemma42` is faithful as printed. **Optional:** state it for
`γ ∈ [γ₁, γ₂] ⊂ (0,∞)`, uniformly. The proof is the same, since `γ` enters only through `h`
and `mh = γ log n`. Since Lemma 1.3 and Theorem 1.2 are not formalized, this is not needed now.

## Observations (no action)

- **O1.** `theorem11` and `theorem11_hausdorff` are stated for every open `U` and every `Qc`
  satisfying the hypotheses, a generalisation. `KernelEstimates` for `corrKernel` forces
  `K_n(w,w)/n → ΔQ(w) > 0` on `U` (proved: `norm_diag_sub_le`). With the density limit of p. 3
  (`K_n(z,z)/n → 0` off `S_Q`; quoted from [33], **not formalised**), this gives `U ⊆ S_Q`,
  i.e. `U ⊆ S̊_Q`. Inside the formalization nothing ties `U` to the droplet. The paper's Theorem 1.1 is
  the instance `U = S̊_Q`, `Qc = Q̌` together with the quoted (14), (17).
- **O2.** `BulkPotential.analyticOnNhd` is not needed by `theorem11` once `hE` is assumed (the
  polarization is inside `hE`). It is used by `theorem11_hausdorff`, for `√(qLap Q) ∈ C¹(U)`.
  Keeping it matches the print.
- **O3.** `prop51` is stated for every kernel family satisfying `IsReproducingFamily` and
  `KernelEstimates`, not only `corrKernel`. The route of README §5 uses only the reproducing
  identity, `norm_symm`, (14) and (17) for `w ∈ L`, all of which the abstract hypotheses provide.
- **O4.** The refutation `theorem12_printed_false` is by inconsistency across `R`. A refutation
  at a single `R ≠ 1` would need the Ginibre edge asymptotics, which are not formalized.
- **O5.** `theorem11`, `theorem11_hausdorff` and `cor58` assume `hp : ∀ n, IsOrthonormalPolys Q n (p n)`;
  the print does not. This is not over-demanding:
  - by `growth`, `∫|z|^{2j} e^{-nQ} dA < ∞` for `j ≤ n - 1 < n(1+η) - 1`, and `e^{-nQ}` is
    continuous, so Gram–Schmidt on `1, z, …, z^{n-1}` gives such a system for every `n ≥ 1`
    (`n = 0` is vacuous);
  - degree `j` and a positive leading coefficient make it unique, and in any case
    `Σ_{j<n} p_j(z)\overline{p_j(w)}` is the reproducing kernel of the polynomials of degree `< n`,
    so `corrKernel` does not depend on the choice;
  - the only formal witness is Ginibre (`ginibre_isOrthonormalPolys`).

## NOTEBOOK candidates

Checked against the PDF:
- N-01 (pp. 21, 24, 26, 29);
- N-02 (pp. 12–13);
- N-03 (p. 21);
- N-05 ((13), p. 8);
- N-06 (p. 17);
- N-07 (pp. 9, 21);
- N-08 (pp. 6–7, 33);
- N-09 (p. 17);
- N-10 (p. 33);
- N-14 (p. 32);
- N-15 (p. 27);
- N-24 (p. 3);
- N-26 (pp. 10–11).

All are **confirmed** as recorded.

The new candidate, classed C:
- **Lemma 4.2 (p. 17) needs uniformity in `z₀ ∈ ∂S_Q`**, i.e. in `γ₀`, for its use in
  Section 4 and Lemma 1.3. The proof gives it, since `γ₀` ranges over a compact subset of
  `(0, ∞)`, but it is not stated (F7).

Corrections to the NOTEBOOK and README text: F3 (N-20, README §1).
