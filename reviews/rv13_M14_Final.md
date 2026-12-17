# rv13 — Fidelity review of M14 (`OrthoPolys`, `Canonical`), `Final.lean`, NOTEBOOK N-24/N-31, `README.md`, `formalization.yaml`

Branch `rv/rv13-final`, from `ee5dd4e`. Subject: **fidelity only**. The project has no `sorry` and
`lake comparator` accepts the 64 main theorems (`comparator/last_run.log`), so proofs are out of
scope. The questions are whether the statements say what the printed paper says, and whether they
can hold vacuously or through junk values. I did not write any of the reviewed files.

Read: `blueprint/GUIDE_review.md`; `blueprint/README.md` §1–§3 (for §4, the pins of M14 and Final
located by search); `CountingStatistics/Defs.lean` (all of it); `OrthoPolys.lean`,
`OrthoPolys/{Basic,Moments}.lean` (statements); `Canonical.lean`; `Final.lean`; and the interface
theorems these use in `Obstacle/Basic.lean`, `Obstacle/Ginibre.lean`, `Equilibrium/Basic.lean`,
`Equilibrium/Ginibre.lean`, `EdgeTheorem/{Disc,Conformal}.lean`. Also read
`comparator/statements.lean` (all 64 statements, including the binders of `theorem12_corrected*`);
`blueprint/M14_OrthoPolys.md` §5; `NOTEBOOK.md` (summary, N-01, N-08, N-15, N-24, N-25, N-26,
N-31, N-41–N-45); the root `README.md`; `formalization.yaml`; and the scope paragraphs of
`reviews/rv0`–`rv12`.
Checked against the page images of the printed PDF: pp. 2, 3, 4, 5, 7, 10, 11, 12, 21, 27. The text
of the corrected paper `fixed/counting_statistics_fixed.pdf`, pp. 2–3, was extracted with `pdftotext`.
Every occurrence of `EdgeKernelAsymptotics`, `EdgeOffDiagonalBound`, `EdgeSzegoBound` and
`EdgeLocalization` outside `Defs.lean` was listed and classified. All are binders or docstrings,
except one conclusion: `edgeOffDiagonalBound_of_szego` (`EdgeTheorem/Conformal.lean:339`), which
derives `EdgeOffDiagonalBound` from `EdgeSzegoBound`.

Not checkable from the worktree, so not reviewed: the model attribution and dates in README "How it
was made" and yaml `automation`, the "162 changes" of the corrected paper, the Tau Ceti contents
listed in yaml `related_formalizations`, and the cited literature itself (Berman, AHM, HW,
Ameur–Cronvall: `literature/` holds only the paper). Checked mechanically: the toolchain, Mathlib
and Tau Ceti revisions (`lean-toolchain`, `lake-manifest.json`); 76 files and 26,051 lines in
`CountingStatistics/`; the 64 yaml `main_results`, which coincide with the 64 theorems of
`comparator/statements.lean` and each exist in the stated file; and the comparator log, which
accepts all 64 with the axioms `propext`, `Classical.choice`, `Quot.sound`.

Severity for documentation claims. **Major** means a false statement about what is proved, or about
the paper. **Minor** means imprecise wording. No finding is a blocker: no Lean statement is false or
unfaithful.

## Summary verdict

| Item | Verdict |
|---|---|
| M14 `OrthoPolys.lean` (+ `OrthoPolys/*`), `orthoPolys` (Defs) | **OK**: faithful to p. 3 (with N-24); the junk value cannot reach a main statement |
| M14 `Canonical.lean` | **OK** |
| `Final.lean` | **OK, minor doc fixes** (F1–F4). The `_droplet` theorems are Theorem 1.1, Prop. 5.1 (corrected) and Cor. 5.8 (corrected) with every object defined from `Q`. Their hypotheses on `Q` are equal to or weaker than the paper's, `hE` is implied by the paper's (14)–(15), (17), and the Ginibre instance is genuine |
| NOTEBOOK N-31 | **major doc fix** (F5): it presents as a defect of the paper something the paper's `C²` assumption excludes |
| NOTEBOOK N-24 | **correct**, minor rewording (F6) |
| `README.md` | **major fixes** (F7–F9), minor (F10–F14, F20) |
| `formalization.yaml` | **major fixes** (F15–F18), minor (F19, F20) |

Blockers: none. Majors: F5, F7, F8, F9, F15, F16, F17, F18.

---

## 1. M14: the orthonormal polynomials

### 1.1 `IsOrthonormalPolys` against p. 3

The paper (p. 3, after (5)): "`p_j` … complex polynomials of degree `j` and positive leading
coefficient satisfying `∫ p_j(z) conj(p_k(z)) e^{-nQ(z)} dA(z) = δ_{j,k}`, `j, k = 0, 1, …`".

| Paper | `IsOrthonormalPolys Q n p` (Defs.lean:87) |
|---|---|
| degree `j` | `natDegree_eq : ∀ j < n, (p j).natDegree = j` |
| positive leading coefficient | `leadingCoeff_pos : ∀ j < n, 0 < (p j).leadingCoeff` (`ComplexOrder`: real and `> 0`) |
| orthonormality w.r.t. `e^{-nQ} dA` | `orthonormal`, plus `integrable`, which stops the junk `0` of the Bochner integral from faking `δ_{jk} = 0` for `j ≠ k` |
| `j, k = 0, 1, …` | `j, k < n`. This is what (5) uses, and the paper's range can be empty of meaning (N-24, confirmed in §4) |

The weight is `weight Q n = e^{-nQ}` and the measure is `dA = π⁻¹ dx dy`, so the system depends on
`n` (`p_j = p_{n,j}`, N-25). Faithful.

### 1.2 Theorems

* `exists_isOrthonormalPolys_iff`: a system exists iff the moment matrix is positive definite. The
  Bochner junk is handled: `integrable_moment_of_posDef` shows that positive definiteness forces the
  moments to exist.
* `isOrthonormalPolys_orthoPolys` (continuous `Q` and (2)). This needs less than the paper, which
  assumes `C²` and (2) (p. 2). The Lean growth hypothesis `∃ η > 0, ∃ R, ∀ |z| ≥ R,
  (1+η) log|z|² ≤ Q z` is equivalent to (2): `R` is existential and can be enlarged past `1`, so
  `Real.log 0 = 0` is harmless.
* `eq_of_isOrthonormalPolys`: two systems agree for `j < n`. `corrKernel_eq_of_isOrthonormalPolys`:
  the kernel (5) does not depend on the system. Together these make the paper's "the" `p_j` and its
  "Hermitian symmetric choice" well defined.
* `lintegral_jointDensity_pos_lt_top`: `0 < Z_n < ∞` for the `Z_n` of (3), where the integral is
  against `dA^{⊗n}` as in (3). `isProbabilityMeasure_eigenvalueLaw_of_growth`: (3) is a probability
  measure. Both match p. 2 ("`Z_n > 0` is the normalization constant").
* `*_canonical`: Theorem 1.1, Prop. 5.1 and Cor. 5.8 for `corrKernel Q n (orthoPolys Q n)`, for
  arbitrary `(Qc, U)` satisfying `BulkPotential`. This generalises the paper. The `(Qc, U)` slot is
  harmless for fidelity: the theorems are proved, so every instance is true, and fidelity to the
  paper is settled by the specialisation `Qc := Q̌`, `U := S̊_Q` in `Final.lean` (§2).
  Heuristically, and not checked here, an instance with `U ⊄ S̊_Q` is vacuous, because the true
  kernel does not have the bulk behaviour (14) outside the droplet.
* `orthoPolys_ginibreQ`: `orthoPolys ginibreQ n j = √(n^{j+1}/j!) z^j` for `j < n`, the classical
  Ginibre system (p. 4), by uniqueness.

### 1.3 Junk value of `orthoPolys`

`orthoPolys Q n` is `fun _ => 0` when no system exists, and its members `j ≥ n` are unspecified.
The second point is harmless: `corrKernel` sums over `range n` only, and `orthoPolys_ginibreQ`
assumes `j < n`. I searched `comparator/statements.lean` exhaustively (`grep orthoPolys`). Every one
of the 64 main statements that mentions `orthoPolys` carries hypotheses that make a system exist:

| Statements | Hypotheses implying existence |
|---|---|
| `prop51_droplet`, `theorem11_droplet`, `theorem11_hausdorff_droplet`, `cor58_droplet` | `hQ : ContDiff ℝ 2 Q`, `hgrowth` |
| `prop51_canonical`, `theorem11_canonical`, `theorem11_hausdorff_canonical`, `cor58_canonical` | `BulkPotential` (`contDiff`, `growth`) |
| `isOrthonormalPolys_orthoPolys` | `Continuous Q`, `hgrowth` |
| `ginibre_kernelEstimates_droplet`, `theorem11_droplet_ginibre` | `ginibre_isOrthonormalPolys` |

For `n = 0` every family is a system (the conditions are vacuous), `corrKernel Q 0 _ = 0`, and
`Z_0 = 1` (empty products, Dirac measure on `Fin 0 → ℂ`), so `numberVariance Q 0 A = 0`. Nothing
degenerate. Even if the junk were reachable, `orthoPolys = 0` gives `corrKernel = 0`, which
violates (14) because `𝒦¹_n ~ n`. It would therefore make `hE` false, not make a conclusion true.

`obstacle`, `droplet` and `equilibriumMeasure` (Defs.lean:402–460) postdate rv6. Under the
hypotheses of every main statement that mentions them (continuity or lower semicontinuity, plus
(2)), they take their genuine values: `coe_obstacle`, `isMinOn_equilibriumMeasure`,
`eq_equilibriumMeasure_of_isMinOn`. The sentence "none reaches a main statement, see rv6" in
`Defs.lean:36` is therefore true, but rv6 does not cover these objects (F4).

---

## 2. `Final.lean`

### 2.1 The objects are the paper's

| Paper | Lean | Why it is the paper's object |
|---|---|---|
| kernel (5) | `corrKernel Q n (orthoPolys Q n)` | §1; `e^{-n(Q(z)+Q(w))/2} ∑_{j<n} p_j(z) conj p_j(w)` literally |
| `σ_Q`, `S_Q`, `S̊_Q` (pp. 3, 11) | `equilibriumMeasure Q`, `droplet Q = supp σ_Q`, `interior (droplet Q)` | For lsc `Q` with (2), `σ_Q` is the unique minimiser of `I_Q` over all probability measures (`eq_equilibriumMeasure_of_isMinOn`). It is also the unique minimiser over the paper's class of compactly supported measures (`eq_equilibriumMeasure_of_isMinOn_compactSupport`, `…_logarithmicEnergy_add`). `I_Q` is the paper's `∬ log 1/|z−w| + ∫ Q` (kernel `(Q z + Q w)/2 − log|z−w|`). The normalisation is consistent with `dσ_Q = ΔQ 𝟙_{S_Q} dA` (N-43) |
| `Q̌` (p. 11) | `obstacle Q` | `isGreatest_obstacle_twoSided`: the greatest subharmonic `s ≤ Q` with `s = log|z|² + O(1)`, the paper's literal definition (N-41) |
| `A ⋐ S̊_Q` | `A ⊆ L`, `L` compact, `L ⊆ interior (droplet Q)` | equivalent |
| `[f]^{√ΔQ}_BV`, `∂_*A`, `ℋ¹` | `weightedVariation (fun z => √(qLap Q z))`, `measureTheoreticBoundary`, `μH[1]` | corrected definition N-02 (rv6). `√` of negatives is `0`, but only the weight near `L ⊆ S̊_Q` matters |

`droplet_ginibreQ_eq_predroplet` and `obstacle_ginibreQ_sub_two_mul_logarithmicPotential` check
out. I verified the sign of the latter: `p_σ(z) = ∫ log|z−w| dσ(w)` (Tau Ceti), and
`logarithmicPotential_ginibreDisc` gives `p_σ(0) = −1/2`, which matches
`∫_D log|w| dA(w) = 2∫_0^1 r log r dr = −1/2`. So `Q̌ − 2p_σ = Q̌ + 2U_Q = 1` both inside the disc
(`|z|² − (|z|² − 1)`) and outside (`1 + log|z|² − 2 log|z|`). This is the paper's `Q̌ + 2U_Q = c_Q`
with `c_Q = 1`.

### 2.2 `KernelEstimates Q (obstacle Q) (interior (droplet Q)) (canonical kernels)` against (14)–(15), (17)

| Paper (pp. 10–11) | `KernelEstimates` (Defs.lean:186) | Lean hypothesis vs paper |
|---|---|---|
| (14): fix `K ⊂ S̊_Q` compact with `ΔQ > 0` on `K`; `|𝒦_n − 𝒦¹_n| ≤ C/n` for `|z − w| < ε`, `n` large | for all compact `L ⊆ U`: `∃ ε, …, C, n₀`, `∀ n ≥ n₀`, `w ∈ L`, `|z − w| < ε` | **equal**. With `z, w ∈ K` read literally, apply the paper to the closed `ε₀`-neighbourhood of `L` (compact in `S̊_Q`) and shrink `ε`. N-26 |
| (15): `𝒦¹_n = (nB₀(z,w̄) + B₁(z,w̄)) e^{n(Q(z,w̄) − Q(z)/2 − Q(w)/2)}`, with `Q(z,w)` the polarization | `firstOrderKernel Q Q₂ n`, for some `Q₂` analytic on an open `V ∋ (z, w̄), (z, z̄)`, with `Q₂(z, z̄) = Q(z)` | **equal**. An analytic `Q₂` with `Q₂(z, z̄) = Q(z)` on the discs `{|z − w| < ε}` is the polarization on the connected pieces used (each disc `{(z, w̄)}` meets the totally real set at `(w, w̄)`). `B₁` uses the principal `log`, which is fine near the diagonal since `B₀ ≈ ΔQ > 0` (N-26) |
| (17): `|𝒦_n(z,w)| ≤ C n e^{-ε√n min(d_K,|z−w|)} e^{-n(Q(z) − Q̌(z))/2}`, `w ∈ K`, `z ∈ ℂ` | the same with **some** `d > 0` and `n ≥ n₀`, `Qc = obstacle Q` | **weaker**. `d = d_K = dist(K, S_Q^c) > 0` works |

So `hE` follows from the estimates exactly as the paper quotes them. Lean asks for nothing beyond
the paper's input. (I cannot check [Berman, Thm 3.8] and [AHM, Thms 2.3, 2.12] themselves:
`literature/` contains only the paper, as rv6 noted.)

### 2.3 Hypotheses on `Q`: Lean against the paper

| Statement | Paper | Lean (`_droplet`) | Comparison |
|---|---|---|---|
| Theorem 1.1 (p. 5) | `C²`, real analytic on `S̊_Q`, `ΔQ > 0` on `S_Q`; (2) standing (p. 2) | `ContDiff ℝ 2`, (2), `AnalyticOnNhd ℝ Q S̊_Q`, `ΔQ > 0` on `S̊_Q`, `hE` | weaker on `ΔQ` (`S̊_Q` instead of `S_Q`); `hE` is the quoted input. Only the paper's input is added |
| Prop. 5.1 (p. 21) | standing assumptions of §5 (those of Thm 1.1); "`f` compactly supported in `L¹`" | as Thm 1.1; `Integrable f` (w.r.t. `dx dy`, as on p. 21), `support f ⊆ L ⋐ S̊_Q`; constant `1/(π√π)` | corrected per N-01 and N-03 (the printed statement is false). `[f] = ∞` is included (N-04) |
| Cor. 5.8 (p. 27) | `C²`, real analytic on a **neighbourhood of `S_Q`**, `ΔQ > 0` on `S_Q`; `A` Borel of finite perimeter; `O(1)` | Thm 1.1's hypotheses; `A ⊆ L ⋐ S̊_Q` measurable; `O(1) = C([𝟙_A] + 1)`, `C` uniform in `n` and `A` | hypotheses on `Q` **weaker** than printed. The restriction on `A` and the explicit `O(1)` are the corrections N-15(a),(b). Only the weighted-variation form of (29) is stated, not the `ℋ¹` form (F3) |

The `_droplet` theorems are therefore never weaker than the paper without reason. Where they are
weaker than the printed text (Prop. 5.1, Cor. 5.8), the printed text is false or unsupported, as
recorded in N-01, N-03 and N-15.

### 2.4 Vacuity

* `interior (droplet Q) = ∅` makes `L = ∅`, so `A = ∅` and `f = 0`. The conclusions are then
  trivially true (`0 → 0`), not contradictory. This matches the paper, whose Theorem 1.1 is empty
  when `S̊_Q = ∅`. From the literature, and not checked here (the identity
  `dσ_Q = ΔQ 𝟙_{S_Q} dA` is not formalized for general `Q`), `S_Q` has positive area for `C²` `Q`.
  For `Q` real analytic with `ΔQ > 0` on a *neighbourhood* of `S_Q`, Sakai's regularity theory
  gives `S_Q = closure(S̊_Q)`. The hypotheses of the `_droplet` theorems, like those of the
  paper's Theorem 1.1, give analyticity only on `S̊_Q`, so a nonempty bulk does not follow from
  them. **Lean proves a nonempty bulk only for Ginibre** (`interior_droplet_ginibreQ`), which is
  all that non-vacuity of the statement shape requires.
* `hE` for a non-Ginibre `Q` rests on Berman and AHM, which I cannot check here (§2.2). Its shape
  is consistent: Ginibre satisfies it.
* The hypotheses `hQ, hgrowth, han, hpos` refer to `droplet Q`, which is defined by choice. Under
  `hQ, hgrowth` it is the genuine droplet (§2.1), so they are not circular.

### 2.5 The Ginibre instance is genuine

`ginibre_kernelEstimates_droplet` has literally the type of `hE` at `Q = ginibreQ`. Its proof
rewrites `interior_droplet_ginibreQ : interior (droplet ginibreQ) = ball 0 1` and
`obstacle_ginibreQ : obstacle ginibreQ = ginibreQc` into `ginibre_kernelEstimates_orthoPolys`, so
the hypothesis is proved for the true `Q̌` and the true `S̊_Q`, not for stand-ins.
`theorem11_droplet_ginibre` is the term `theorem11_droplet …` with all five hypotheses discharged
(`ginibre_bulkPotential_droplet.{contDiff, growth, analyticOnNhd, qLap_pos}`,
`ginibre_kernelEstimates_droplet`). Its conclusion is exactly that of `theorem11_droplet` at
`ginibreQ`. With `qLap ginibreQ = 1` it is `Var N_A/√n → Per(A)/(2π√π)`, the result of [45, 46]
quoted on p. 4. `prop51_droplet`, `theorem11_hausdorff_droplet` and `cor58_droplet` have the same
hypothesis block, so they are non-vacuous too, but they have no named Ginibre instance (F3, info).

---

## 3. Findings

### Lean files and docstrings

**F1 (minor) — `Final.lean:24–25`, module docstring: "The hypotheses on `Q` are those of
Theorem 1.1 (p. 5): … real analytic on `S̊_Q` and `ΔQ > 0` there".** Page 5 says "`ΔQ > 0` on
`S_Q`". Lean assumes positivity only on `S̊_Q`, which is weaker and therefore a generalisation, but
the docstring presents it as the paper's hypothesis. The same holds for `bulkPotential_droplet`'s
docstring ("The hypotheses of Theorem 1.1 on `Q` (p. 5)"). Replacement:

> The hypotheses on `Q` are those of Theorem 1.1 (p. 5) and of p. 2, with `ΔQ > 0` required only
> on the bulk: `Q` of class `C²` with the growth (2), real analytic on `S̊_Q`, and `ΔQ > 0` on `S̊_Q`
> (the paper assumes it on `S_Q`, a stronger hypothesis); the only hypothesis on the kernels is …

**F2 (minor) — `Final.lean:94`, `cor58_droplet` docstring: "★ Corollary 5.8 (p. 27; NOTEBOOK
N-15), in the paper's terms."** It does not say that the hypotheses are Theorem 1.1's, which are
weaker than the printed ones, or that the statement is the corrected form. Replacement:

> ★ Corollary 5.8 (p. 27), corrected (NOTEBOOK N-15), in the paper's terms: for a compact
> `L ⊂ S̊_Q` there is `C` with `Var N_A ≤ √n [𝟙_A]^{√ΔQ}_BV/(2π√π) + C([𝟙_A]^{√ΔQ}_BV + 1)` for
> every `n` and every Borel `A ⊆ L`. The hypotheses on `Q` are those of Theorem 1.1, weaker than
> the printed ones (real analytic on a neighbourhood of `S_Q`, `ΔQ > 0` on `S_Q`).

**F3 (minor, info) — `Final.lean`, Ginibre section.** Only `theorem11_droplet` is instantiated.
Optionally add a one-line lemma `ginibre_hypotheses_droplet` that bundles `hQ ∧ hgrowth ∧ han ∧ hpos
∧ hE` at `ginibreQ`, so that the non-vacuity of all four `_droplet` theorems is a single citation.
Also optional: `cor58_hausdorff_droplet`, the `ℋ¹` form of (29). It is a one-line consequence of
`weightedVariation_indicator_eq_lintegral`, since `√ΔQ` is `C¹` and positive on `S̊_Q`, exactly as
`theorem11_hausdorff_droplet` follows from `theorem11_droplet`. No change is required.

**F4 (minor) — `Defs.lean:36`: "Junk values (none reaches a main statement, see
`reviews/rv6_defs_statements.md`)".** `orthoPolys`, `obstacle`, `equilibriumMeasure` and `droplet`
postdate rv6; their junk analysis is §1.3 above. Replacement:

> * Junk values (none reaches a main statement; see `reviews/rv6_defs_statements.md`, and for
>   `orthoPolys`, `obstacle`, `equilibriumMeasure`, `droplet` `reviews/rv13_M14_Final.md` §1.3):
>   …

(`Defs.lean` is copied into `CSChallenge.lean`. A docstring-only change keeps the comparator
statements identical, but the copy must be regenerated.)

### NOTEBOOK

**F5 (major) — NOTEBOOK N-31 and its summary row.** Page 2, right before (2): "To ensure
integrability, one has to impose certain growth and regularity conditions on `Q`. We shall assume
that `Q` is `C²` on `ℂ`. Furthermore, we assume that (2) …, which assures us that `𝒵_n` exists."
The paper does impose regularity. N-31's closing sentence "Formally `0 < Z_n < ∞` under continuity
and (2); (2) alone is not enough for measurable `Q` (`Q = 2 log|z|²` …)" and the summary row
"`0 < Z_n < ∞` needs continuity + (2)" present as a gap of the paper something that its stated `C²`
assumption excludes. The example `Q = 2 log|z|²` is not even finite at `0`. The M14 blueprint (§5,
item 2) ended this point with "The paper's standing `C²` assumption excludes this", and that
sentence was dropped when the entry was written. The corrected paper handles it correctly (p. 3:
"Since `Q` is continuous and satisfies (2), the moments … are finite, so that these polynomials
exist and are unique …, and `0 < Z_n < ∞`"). What remains of N-31 is a clarification: existence,
uniqueness and finiteness are consequences of the stated assumptions that the paper does not spell
out. Exact replacement of the entry:

> ## N-31 (C). Existence and uniqueness of the orthonormal polynomials; `Z_n` (pp. 2–3)
>
> The paper does not state that the planar orthonormal polynomials `p_j` (`j < n`) exist or are
> unique, nor that `Z_n < ∞`; all three follow from its standing assumptions (p. 2: "`Q` is `C²`
> on `ℂ`" and (2)). Existence holds exactly when the moment matrix
> `(∫ z^i z̄^k e^{-nQ} dA)_{i,k<n}` is positive definite. For continuous `Q` with (2) the moments
> `∫|z|^{2k} e^{-nQ} dA` are finite for `k + 1 < n(1+η)` (sharp for `Q = (1+η) log(1+|z|²)`),
> which covers `k ≤ n − 1`, and the moment matrix is positive definite because a nonzero polynomial
> vanishes only on a null set. Uniqueness for `j < n` (inverse Cholesky factors are unique) makes
> the kernel (5) well defined. For the normalisations, the paper says that (2) "assures us that
> `𝒵_n` exists" (the constant of (1)) and that `Z_n > 0` (the constant of (3)); `0 < Z_n < ∞`
> follows from the same assumptions (`Z_n = n! ∏_j κ_j^{-2}`, N-25). The formalization uses only
> continuity and (2), less than the paper's `C²`. Some regularity is needed: for a merely
> measurable `Q`, (2) alone would not suffice (`Q = 2 log|z|²` off `0` gives `e^{-nQ} = |z|^{-4n}`,
> not integrable at `0`), but the paper's `C²` assumption excludes this. (M14 author; rv13.)
>
> **Formalization.** `isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys`,
> `corrKernel_eq_of_isOrthonormalPolys`, `lintegral_jointDensity_pos_lt_top`,
> `isProbabilityMeasure_eigenvalueLaw_of_growth` (M14); the main theorems without `p`:
> `theorem11_canonical`, `theorem11_hausdorff_canonical`, `prop51_canonical`, `cor58_canonical`;
> in the paper's own terms (`orthoPolys`, `Q̌`, `S̊_Q`): `theorem11_droplet`,
> `theorem11_hausdorff_droplet`, `prop51_droplet`, `cor58_droplet`.

Summary-table row (replaces `NOTEBOOK.md:53`):

> `| N-31 | 2–3 | C | Existence/uniqueness of `p_j` and `0 < Z_n < ∞` not stated; they follow from the standing assumptions (`C²`, (2)) | `isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys`, `lintegral_jointDensity_pos_lt_top` |`

**F6 (minor) — NOTEBOOK N-24 and its summary row.** The substance is right, and it is a genuine
remark on the paper, not an artefact. `Q = 2 log(1+|z|²)` is real analytic, has
`ΔQ = 2/(1+|z|²)² > 0`, and satisfies (2) with `liminf = 2`, so it meets every hypothesis of
Theorem 1.1. Its moments `∫|z|^{2j}(1+|z|²)^{-2n} dA` are finite iff `j < 2n − 1`, so `p_j` does
not exist for `j ≥ 2n − 1`, and the printed "`j, k = 0, 1, …`" asks for too much. Two wordings
mislead. "by (2) the moments … are finite only for `j < n(1+η) − 1`" reads as if (2) made the
higher moments infinite; and the row's "(and finite)" is cryptic. Replacement body:

> "`∫ p_j p̄_k e^{-nQ} dA = δ_{jk}`, `j, k = 0, 1, …`": (2) guarantees finite moments
> `∫|z|^{2j} e^{-nQ} dA` only for `j < n(1+η) − 1`, and no more in general: `Q = 2 log(1+|z|²)`
> (real analytic, `ΔQ > 0`, (2) with `liminf = 2`) has finite moments only for `j < 2n − 1`, so
> `p_j` does not exist for `j ≥ 2n − 1`. Only `j, k < n` are needed for (5); the `p_j = p_{n,j}`
> depend on `n` (N-25). **Formalization:** `IsOrthonormalPolys` (Defs).

Row (replaces `NOTEBOOK.md:46`):

> `| N-24 | 3 | C | Orthonormality "for `j, k = 0, 1, …`": `p_j` need not exist for large `j`; only `j, k < n` is needed | `IsOrthonormalPolys` |`

### `README.md`

**F7 (major) — `README.md:9–11`: "… and false statements of Lemmas 1.3 and 1.4. Each of these is
proved false in Lean and proved in corrected form."** The corrected Lemmas 1.3 and 1.4 are **not**
proved. They are the hypotheses `EdgeKernelAsymptotics`, `EdgeOffDiagonalBound` and
`EdgeSzegoBound` of the general Theorem 1.2. I checked every occurrence: no declaration concludes
any of them except `edgeOffDiagonalBound_of_szego`, which derives one hypothesis from another. The corrected Prop. 5.1
is proved under `KernelEstimates`. The corrected Theorem 1.2 is unconditional only for `Q_R`.
Replacement:

> … and false statements of Lemmas 1.3 and 1.4. Each of these is proved false in Lean. The corrected
> Proposition 5.1 is proved under the kernel estimates (14)–(15), (17), which are proved for the
> Ginibre ensemble; the corrected Theorem 1.2 is proved unconditionally for the dilated Ginibre
> ensembles and, for general `Q`, under the corrected Lemmas 1.3 and 1.4, which are hypotheses
> (checked for Ginibre in rv9 §A, not proved in Lean).

**F8 (major) — `README.md:45–46`: "the closed form of p. 17 (N-06) and Lemma 4.2 without its
endpoint term (N-09). Each comes with a Ginibre counterexample in Lean."** False. Both
counterexamples are plain parameter choices in calculus identities, with no random matrix model
involved: `integral_exp_quadratic_eq_erfc_printed_false` (`a = b = 0`, `β = 2`),
`lemma42_printed_endpoint_false` (`a = b = β = 0`) and `lemma42_printed_false`
(`a = b = −2γ log n`, `β = 0`). The Ginibre counterexamples are those for Lemmas 1.3 and 1.4
(`corrKernel ginibreQ n (ginibrePoly n)`), for Prop. 5.1 (`prop51_printed_false_ginibre`) and, via
the dilations `Q_R`, for Theorem 1.2. Replacement:

> - **Other false statements:** the closed form of p. 17 (N-06) and Lemma 4.2 without its endpoint
>   term (N-09), each refuted in Lean by explicit parameter values
>   (`integral_exp_quadratic_eq_erfc_printed_false`, `lemma42_printed_endpoint_false`,
>   `lemma42_printed_false`). The Ginibre ensemble supplies the counterexamples to Lemmas 1.3,
>   1.4 and Proposition 5.1, and its dilations `|z|²/R²` the one to Theorem 1.2.

**F9 (major) — `README.md:56–60`: heading "Hypotheses left unstated", whose first item is
"existence of the orthonormal polynomials and `0 < Z_n < ∞` (N-31)".** None of the four items is an
unstated hypothesis. N-31 consists of consequences of the stated `C²` + (2) (F5); N-41 is the
meaning of a definition; N-43 is a definition the paper does not write out; N-45 is a misnomer for
the measure `dM`. Read together with the old N-31, the heading suggests the paper forgot a
hypothesis. Replacement:

> - **Definitions and facts left implicit** (now made explicit and proved):
>   - existence and uniqueness of the orthonormal polynomials and `0 < Z_n < ∞`, consequences of
>     the standing assumptions (`Q` of class `C²` with (2)) (N-31);
>   - the meaning of "maximal" for the obstacle function (N-41);
>   - `S_Q := supp σ_Q` (N-43);
>   - the "manifold" of normal matrices, which is singular at repeated eigenvalues (N-45).

**F10 (minor) — `README.md:83`, last column: "… (`EdgeKernelAsymptotics`,
`EdgeOffDiagonalBound`, `EdgeLocalization`, `EdgeGeometry`; satisfiable for Ginibre, checked
numerically)".** The README does say "numerically", so this is a precision fix. Still, a check
with exact formulas and numerics (rv9 §A; N-40) does not establish satisfiability in Lean, and the
conditional general Theorem 1.2 has no proved instance. Only the geometry (iv) is proved for the
disc (`edgeGeometry_disc`, `isBoundaryAngle_disc`). The row also omits two hypotheses of
`theorem12_corrected*`, `IsBoundaryAngle` and an orthonormal system `hp` (see F20). Replacement for
the parenthesis:

> (`EdgeKernelAsymptotics`, `EdgeOffDiagonalBound`, `EdgeLocalization`, `EdgeGeometry`,
> `IsBoundaryAngle`; the geometry is proved for the disc (`edgeGeometry_disc`,
> `isBoundaryAngle_disc`); the kernel hypotheses are checked for Ginibre in rv9 §A (exact formulas
> and numerics) but not proved in Lean)

**F11 (minor) — `README.md:22–24`, under "What the paper proves": "For `Q` of class `C²`, real
analytic on `S̊_Q` with `ΔQ > 0`, and every Borel set `A ⋐ S̊_Q`".** This omits (2) and does not
say where `ΔQ > 0`; the paper has `S_Q`. Replacement:

> **Theorem 1.1 (bulk).** For `Q` of class `C²` with the growth (2), real analytic on `S̊_Q`, with
> `ΔQ > 0` on `S_Q`, and every Borel set `A ⋐ S̊_Q`,

**F12 (minor) — `README.md:36–37`: "The limit is `[f]_BV / (π√π)`".** The seminorm is the weighted
one. Replacement: "The limit is `[f]^{√ΔQ}_BV / (π√π)`, not `/(2π√π)`."

**F13 (minor) — `README.md:69–81`, the status table.**
* The column header "Assumptions beyond the axioms" does not fit: every row has hypotheses on `Q`
  (measurability, continuity and (2), `C²`, …). "none" means "no literature input". Rename the
  column to "Literature inputs assumed (besides conditions on `Q`)".
* Row 72: `Z_n` is on p. 2, and neither cited theorem states `0 < Z_n < ∞`. Replacement row:
  `| Orthonormal polynomials (p. 3), `0 < Z_n < ∞` (p. 2) | `isOrthonormalPolys_orthoPolys`, `eq_of_isOrthonormalPolys`, `isProbabilityMeasure_eigenvalueLaw_of_growth` | none (continuity and (2)) |`
  (`lintegral_jointDensity_pos_lt_top` is the `Z_n` statement but is not among the 64.)
* Row 81: the "…" hides that `prop51_printed_false` is conditional on `KernelEstimates`. List the
  names: `lemma13_printed_false`, `lemma14_printed_false`, `theorem12_printed_false`,
  `prop51_printed_false_ginibre`, `integral_exp_quadratic_eq_erfc_printed_false`,
  `lemma42_printed_endpoint_false`, `lemma42_printed_false`.

**F14 (minor) — `README.md:112`: "`reviews/` | the independent reviews: the paper audit (rv0), the
blueprints (rv1–rv6, rv8–rv12) and the corrected paper (rv7)".** rv6 is the fidelity review of
`Defs.lean` and of the 31 ★ statements pinned at `e588e45`, not a blueprint review. Of the
blueprints, M01, M01b, M02b, M04a, M07, M08 and M09 have no dedicated review: the scope paragraphs
of rv1–rv5 and rv8 read them only as interfaces or dependencies, and their ★ statements were
checked in rv6. M14 and `Final.lean` had
none until rv13. Replacement:

> | `reviews/` | the independent reviews: the paper audit (rv0); the blueprints of M04 (rv1),
> M10–M11 (rv2), M03, M05 (rv3), M02 (rv4), M06, M07b (rv5), M13 (rv8), M12e (rv9), M15 (rv10),
> M16 (rv11), M17 (rv12); the definitions and the main statements pinned at `e588e45` (rv6); the
> corrected paper (rv7); M14 and `Final.lean`, after implementation (rv13). M01, M01b, M02b, M04a,
> M07, M08, M09 have no dedicated review (their main statements are covered by rv6) |

### `formalization.yaml`

**F15 (major) — `sources[0].note` (yaml:58–63): "… Lemmas 1.3, 1.4, 4.2 and the closed form of
p. 17 are false as printed; all are proved false and proved in corrected form."** False for Lemmas
1.3 and 1.4 (F7). Replacement for that sentence:

> … are false as printed; all are proved false in Lean. In corrected form, Lemma 4.2 and the closed
> form of p. 17 are proved; Proposition 5.1 is proved under the kernel estimates (14)–(15), (17)
> (proved for Ginibre); Theorem 1.2 is proved for the dilated Ginibre ensembles and, for general Q,
> under the corrected Lemmas 1.3 and 1.4, which are hypotheses (checked for Ginibre in rv9 §A, not
> proved in Lean).

**F16 (major) — `status.scope` (yaml:116–131).** There are three inaccuracies.
1. "Everything stated in the paper except the inputs it quotes from the literature" is false.
   Lemmas 1.3 and 1.4 are the paper's own results: p. 10, "To prove Theorem 1.2, we need Lemma 1.3
   and Lemma 1.4. We prove these in Section 4", derived from the expansion (25). Here they are
   hypotheses in corrected form, and Lemma 4.1 is not formalized either. The near-edge localization
   is used by the paper without proof (N-23). The law of large numbers of p. 4 is not formalized,
   as the same paragraph admits later.
2. "checked satisfiable for the Ginibre ensemble: … numerically for Theorem 1.2" is imprecise
   rather than false (F10, minor).
3. "Proved unconditionally: … Sections 4 and 6 (closed forms, …)" covers only parts of those
   sections, and every item has conditions on `Q`. "Unconditionally" means "without literature
   hypotheses".

Replacement for the text up to "the law of large numbers of p. 4." (the rest unchanged):

> The main results of the paper (Theorems 1.1, 1.2, Proposition 5.1, Corollary 5.8) and the results
> they rest on, except the kernel asymptotics, which are hypotheses of the corresponding theorems
> (stated in CountingStatistics/Defs.lean): the estimates (14)–(15), (17) that the paper quotes
> (Berman; Ameur–Hedenmalm–Makarov) and, for the general Theorem 1.2, the paper's own Lemmas 1.3
> and 1.4 in corrected form (derived in its Section 4 from the Hedenmalm–Wennman expansion (25);
> not formalized), the near-edge localization (used without proof on pp. 32–33, NOTEBOOK N-23) and
> the droplet geometry. Non-vacuity: for Theorem 1.1 every hypothesis is proved for Ginibre; for
> Theorem 1.2 the geometry is proved for the disc and the kernel hypotheses are checked for
> Ginibre in rv9 §A (exact formulas and numerics), not proved in Lean. Proved without literature hypotheses (under measurability
> or continuity of Q and (2) where needed): the matrix model (1) ⇒ the law (3); 0 < 𝒵_n < ∞; (8),
> (9); the orthonormal polynomials and 0 < Z_n < ∞; the obstacle function; the equilibrium measure
> and the droplet; formula (24); from Sections 4 and 6 the closed form of p. 17, Lemma 4.2
> (corrected), (31), Lemma 6.2, f(δ) and the constant; the counterexamples to the printed
> statements; Theorem 1.1 for Ginibre; the corrected Theorem 1.2 for the dilated Ginibre ensembles
> (by an exact Poisson formula, NOTEBOOK N-29). Proved under the kernel estimates (14)–(15), (17):
> Theorem 1.1, Proposition 5.1 (corrected), Corollary 5.8. Proved under the corrected Lemmas 1.3,
> 1.4, the near-edge localization and the droplet geometry: the corrected Theorem 1.2 for general
> Q, uniformly in δ (with Lemmas 6.1, 6.3 and the tubular coordinates). Not formalized: the kernel
> asymptotics themselves (Berman, Ameur–Hedenmalm–Makarov, Hedenmalm–Wennman, Ameur–Cronvall),
> Section 4's derivation of Lemmas 1.3, 1.4 (Lemma 4.1 and the expansion (25)), the regularity of
> the droplet, the identity σ_Q = ΔQ 𝟙_{S_Q} dA and S_Q ⊆ {Q̌ = Q} for general Q, and the law of
> large numbers of p. 4.

**F17 (major) — `fidelity.divergences` (yaml:646–660), "Generalizations: Theorem 1.1 holds for
every Borel A ⋐ S̊_Q, of finite perimeter or not (Federer); … Theorem 1.2 is uniform in δ."**
Neither is a generalization. Page 5 states Theorem 1.1 "for any Borel set `A ⋐ S̊_Q`", and p. 7
states Theorem 1.2 "uniformly for `δ ∈ ℝ` in compact sets". Both are claims of the paper whose
proofs the formalization completes (N-20, N-35). The genuine generalizations, which are weaker
hypotheses, are either missing or filed under "Hypotheses". Replacement for the sentences from
"Hypotheses:" to the end:

> Hypotheses: the kernel estimates are stated with a polarization `Q₂` of `Q` and constants uniform
> on compact subsets of the bulk (CS.KernelEstimates), (17) with some `d > 0` in place of `d_K` and
> for `n ≥ n₀`, which is implied by the paper's form; the hypotheses of the general Theorem 1.2 are
> stated in base-point form (Lemma 1.4, N-38) with a `≠ 1` guard, and the localization per δ.
> Weaker hypotheses than printed: Theorem 1.1 and Proposition 5.1 assume ΔQ > 0 only on S̊_Q (the
> paper: on S_Q); Corollary 5.8 assumes the hypotheses of Theorem 1.1 (the paper: Q real analytic
> on a neighbourhood of S_Q and ΔQ > 0 on S_Q); the orthonormal polynomials, 0 < Z_n < ∞ and
> 0 < 𝒵_n < ∞ need only continuity of Q and (2) (the paper: C²); the equilibrium problem is solved
> for lower semicontinuous Q. Claims of the paper whose proofs are completed (not generalizations):
> Theorem 1.1 for Borel A ⋐ S̊_Q of infinite perimeter (Federer's criterion, N-20) and the
> uniformity of Theorem 1.2 in δ (N-35).

**F18 (major) — review provenance: `automation.methods[0].tool_setup` (yaml:615–616),
`review.reviewers` (yaml:664) and `review.notes` (yaml:667).** These say "independent adversarial
reviews of each blueprint and of the corrected paper (Opus, 13 reviews rv0–rv12)", "reviews/rv0–rv12"
and "Each blueprint (statements, proof plans) was reviewed by a fresh agent before implementation".
This is false for M01, M01b, M02b, M04a, M07, M08, M09 (no dedicated review), for M14 (implemented
without review; reviewed after implementation here) and for `Final.lean` (written by the
coordinator; reviewed here). rv6 is a fidelity review of the definitions and the 31 ★ statements
pinned at `e588e45`. At least 13 of the current 64, the 7 M14 and 6 `Final.lean` statements, had
no review before rv13 (I did not audit which other statements were added after their module's
review). Replacements:

* `tool_setup`: "… independent adversarial reviews (Opus, 14 reviews rv0–rv13: the paper audit,
  the corrected paper, the definitions and main statements, the blueprints of M02, M03, M04,
  M05, M06, M07b, M10, M11, M12e, M13, M15, M16, M17, and, after implementation, M14 and
  Final.lean), the corrected TeX, …"
* `reviewers`: `"Independent Claude Opus 5.5 referee agents (reviews/rv0–rv13)"`
* `review.notes`, first sentence: "Most blueprints (statements, proof plans) were reviewed by a
  fresh agent before implementation (M02, M03, M04, M05, M06, M07b, M10, M11, M12e, M13, M15, M16,
  M17); M01, M01b, M02b, M04a, M07,
  M08 and M09 had no dedicated review, their main statements being checked in the fidelity review
  of the definitions and ★ statements (rv6); M14 (orthonormal polynomials) and Final.lean were
  reviewed for fidelity after implementation (rv13)." Keep the rest, with "The definitions and
  main statements were reviewed together (rv6, and rv13 for those added later)".

**F19 (minor) — other yaml wording.**
* `project.description`, item 3: "via Proposition 5.1 (…) and Corollary 5.8" suggests that
  Theorem 1.1 is derived via Cor. 5.8, but Cor. 5.8 is a separate bound. Replacement: "…, via
  Proposition 5.1 (with the corrected constant 1/(π√π)), together with Corollary 5.8 (the bound
  uniform in n), assuming …".
* `sources` entry for Hedenmalm–Wennman: `location: "the orthogonal polynomial expansion (25)"`
  cites the paper's equation number, not a location in HW. Use "the asymptotic expansion of the
  planar orthogonal polynomials (the paper's (25))", or HW's theorem number.

**F20 (minor) — the conditional Theorem 1.2: README row 83, yaml `literature_dependencies` of
`theorem12_corrected*` ("the droplet is a C² Jordan domain …") and yaml `divergences`.** In
`theorem12_corrected`, `_uniform`, `_tendstoUniformlyOn` and `_szego`, the set `S` is an arbitrary
set with the geometry `EdgeGeometry Q S ν γ L`. Likewise `φ` is any function with
`IsBoundaryAngle φ γ L τ`, `Q` is only `Measurable`, and an orthonormal system `hp` is a hypothesis.
Neither `droplet Q` nor the paper's hypotheses on `Q` (`C²`, real analytic and strictly
subharmonic near `S_Q`, `S_Q` simply connected with smooth boundary and equal to the predroplet,
p. 7) appear. `S` and `φ` are tied to the droplet and its exterior conformal map only through the
kernel hypotheses (i)–(iii). This is a legitimate generalisation, outside rv13's scope (rv9).
However, the docs describe the hypothesis as "the droplet is …", and Final.lean has no Theorem 1.2
counterpart in the paper's terms. Suggested yaml `divergences` addition:

> In the general Theorem 1.2, `S` is any closed set with the geometry (iv) and `φ` any function with
> the boundary behaviour `IsBoundaryAngle`; they are tied to the droplet `S_Q` and its exterior
> conformal map only through the kernel hypotheses (i)–(iii), and the paper's hypotheses on `Q`
> (p. 7) are not assumed (they are what the literature needs in order to supply (i)–(iii)).

Optionally (coordinator), add a `theorem12_corrected_droplet` with `S := droplet Q`, by analogy with
`Final.lean`.

## 4. NOTEBOOK candidates

* **N-24: confirmed** against p. 3 (substance right; rewording F6). Q = `2 log(1+|z|²)` meets every
  hypothesis of Theorem 1.1, so the defect is the paper's.
* **N-31: confirmed as a clarification, with the framing corrected** (F5). It is not a defect of the
  paper's hypotheses: p. 2 assumes `C²`. The corrected paper's p. 3 wording is already right.
* **N-26: confirmed** for the form used here (§2.2): `KernelEstimates` follows from (14)–(15), (17)
  as quoted.
* **N-15(d): confirmed** (p. 27 assumes analyticity on a neighbourhood of `S_Q` and `ΔQ > 0` on
  `S_Q`). The formalization uses Theorem 1.1's weaker hypotheses (F2, F17).
* **New: none** on the paper. The issues found are in the project's own documents (F5–F20).
